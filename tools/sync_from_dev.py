#!/usr/bin/env python3
"""Regenerate the Palomar edition from a checkout of the development repository.

    python3 tools/sync_from_dev.py /path/to/balian-low-asymptotics-hermitian-optimality

The development repository (github.com/JosiahPark/balian-low-asymptotics-hermitian-optimality) holds
the Lean library `BLTAudit/` as ordinary Lean files. Palomar requires every `.lean` file to use Lean's
module system. This script

1. ports the library: each file gets a `module` header, `public import` in place of `import`, and
   `@[expose] public section` before its first line of text. No statement or proof is changed;
2. copies the note (PDF), the Lake manifest and the toolchain file;
3. writes `Challenge.lean`, `Solution.lean` and `comparator.json` from the selection in
   `tools/selection.json`. Every definition and statement of `Challenge.lean` is copied verbatim
   from the library, under the `open` and `variable` lines of its source file, with the proofs of
   the statements replaced by `sorry`. A docstring listed under `docs` in the selection replaces
   the library's docstring (the Lean text after it is not touched);
4. writes the commit of the development repository to `DEV_COMMIT`.

It does not edit `README.md` or `formalization.yaml`; update the commit named there by hand
(the script prints the places). It fails if a selected declaration is missing, so a rename in
the development repository is caught here and not by Comparator.
"""
from __future__ import annotations

import json
import re
import shutil
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
LIB = "BLTAudit"
PAPER = "relative_asymptotic_optimality.pdf"

DECL = re.compile(
    r"^(?:private\s+|protected\s+|noncomputable\s+)*"
    r"(theorem|lemma|def|abbrev|structure|instance|inductive|class)\s+([^\s({\[:]+)"
)
CONTEXT = re.compile(r"^(open|variable|universe)\b")


# --------------------------------------------------------------------------- port


def port_text(text: str, path: str) -> str:
    """Add the module header to one library file."""
    lines = text.split("\n")
    if lines and lines[0].strip() == "module":
        raise SystemExit(f"{path}: already a module file")
    imports, i = [], 0
    while i < len(lines) and (lines[i].startswith("import ") or not lines[i].strip()):
        if lines[i].startswith("import "):
            imports.append("public " + lines[i])
        i += 1
    if not imports:
        raise SystemExit(f"{path}: no import line at the top")
    body = "\n".join(lines[i:])
    if re.search(r"^import ", body, flags=re.M):
        raise SystemExit(f"{path}: an import line after the first text")
    return "module\n\n" + "\n".join(imports) + "\n\n@[expose] public section\n\n" + body


ROOT_FILE = """module

public import Mathlib

@[expose] public section

/-!
# BLTAudit

Lean 4 + Mathlib companion to J. Park, "Relative asymptotic optimality of finite Hermite Gabor
windows" (25 Sep 2026; `paper/relative_asymptotic_optimality.pdf` in this repository).

Every file under `BLTAudit/` is built automatically (lakefile globs `BLTAudit.+`), so this root
file imports nothing beyond Mathlib. Shared definitions are in `BLTAudit/Basic.lean`.

This is the Palomar edition: the library of the development repository
(github.com/JosiahPark/balian-low-asymptotics-hermitian-optimality) ported to Lean's module system.
`Challenge.lean`, `Solution.lean` and `comparator.json` select the registered results; `README.md`
says which results of the note are proved and which are not.

Nothing in this library proves Theorem 1.1 (relative asymptotic optimality) or Theorem 4.1
(the universal lower bound `a_d ≥ 2π log d - 7π log log d - C`) of the note.
-/
"""


def port_library(dev: Path) -> int:
    src, dst = dev / LIB, ROOT / LIB
    if dst.exists():
        shutil.rmtree(dst)
    dst.mkdir()
    n = 0
    for f in sorted(src.glob("*.lean")):
        text = f.read_text(encoding="utf-8")
        if len(text.split("\n")) > 9990:
            raise SystemExit(f"{f}: over Palomar's 10,000-line limit once the header is added")
        (dst / f.name).write_text(port_text(text, str(f)), encoding="utf-8")
        n += 1
    (ROOT / f"{LIB}.lean").write_text(ROOT_FILE, encoding="utf-8")
    return n


# --------------------------------------------------------------------------- extraction


def scan(path: Path):
    """Top-level declarations of a development file, each with the `open` and `variable` lines
    in force where it stands. Returns {name: (kind, context lines, declaration text)}."""
    lines = path.read_text(encoding="utf-8").split("\n")
    out: dict[str, tuple[str, list[str], str]] = {}
    stack: list[list[str]] = [[]]
    i, n = 0, len(lines)
    pending: int | None = None  # first line of the docstring / attribute / `open … in` prefix

    def top(k: int) -> bool:
        return k < n and bool(lines[k].strip()) and not lines[k][0].isspace()

    while i < n:
        line = lines[i]
        if not top(i):
            i += 1
            continue
        if line.startswith("/-"):  # comment, module doc or docstring
            start = i
            while "-/" not in lines[i]:
                i += 1
            i += 1
            if not line.startswith("/--"):
                pending = None
            elif pending is None:
                pending = start
            continue
        if line.startswith("--"):
            i += 1
            continue
        if line.startswith("@[") or re.match(r"^open .* in\s*$", line):
            if pending is None:
                pending = i
            i += 1
            continue
        m = DECL.match(line)
        if m:
            start = pending if pending is not None else i
            j = i + 1
            while j < n and not top(j):
                j += 1
            text = "\n".join(lines[start:j]).rstrip()
            ctx = [c for frame in stack for c in frame]
            out[m.group(2)] = (m.group(1), ctx, text)
            pending = None
            i = j
            continue
        pending = None
        if re.match(r"^(noncomputable\s+)?section\b", line) or line.startswith("namespace "):
            stack.append([])
        elif re.match(r"^end\b", line):
            if len(stack) > 1:
                stack.pop()
        elif CONTEXT.match(line):
            j = i + 1
            while j < n and lines[j].strip() and lines[j][0].isspace():
                j += 1
            stack[-1].append("\n".join(lines[i:j]))
            i = j
            continue
        elif line.startswith("import "):
            pass
        else:
            raise SystemExit(f"{path}:{i + 1}: unexpected top-level line: {line}")
        i += 1
    return out


def statement_of(text: str, name: str) -> str:
    """The declaration text up to its top-level `:=` (docstring kept, proof dropped)."""
    k = re.search(r"^(?:private\s+)?(?:theorem|lemma)\s", text, flags=re.M)
    if not k:
        raise SystemExit(f"{name}: not a theorem")
    depth, i = 0, k.start()
    while i < len(text):
        c = text[i]
        if c in "([{⟨":
            depth += 1
        elif c in ")]}⟩":
            depth -= 1
        elif depth == 0 and text.startswith(":=", i):
            return text[:i].rstrip()
        i += 1
    raise SystemExit(f"{name}: no top-level := found")


# --------------------------------------------------------------------------- Challenge


def build_challenge(dev: Path, sel: dict) -> tuple[str, list[str], list[str]]:
    cache: dict[str, dict] = {}
    blocks: list[tuple[str, list[str], list[str]]] = []  # (file, context, texts)
    theorems: list[str] = []
    modules: list[str] = []

    def add(group: dict) -> None:
        fname = group["file"]
        if fname not in cache:
            cache[fname] = scan(dev / LIB / fname)
        for name in group["names"]:
            if name not in cache[fname]:
                raise SystemExit(f"{LIB}/{fname}: declaration {name} not found")
            kind, ctx, text = cache[fname][name]
            if name in sel.get("docs", {}):
                text = re.sub(r"\A/--.*?-/\n", "", text, flags=re.S)
                text = f"/-- {sel['docs'][name]} -/\n{text}"
            if kind in ("theorem", "lemma"):
                text = statement_of(text, name) + " := by\n  sorry"
                theorems.append(f"{sel['namespace']}.{name}")
                mod = f"{LIB}.{fname[:-5]}"
                if mod not in modules:
                    modules.append(mod)
            if blocks and blocks[-1][0] == fname and blocks[-1][1] == ctx:
                blocks[-1][2].append(text)
            else:
                blocks.append((fname, ctx, [text]))

    def flush() -> str:
        parts = []
        for fname, ctx, texts in blocks:
            head = ["section", f"-- from {LIB}/{fname}"] + ctx
            parts.append("\n".join(head) + "\n\n" + "\n\n".join(texts) + "\n\nend")
        blocks.clear()
        return "\n\n".join(parts)

    out = [
        "module",
        "",
        "public import Mathlib",
        "",
        "@[expose] public section",
        "",
        "/-!",
        (ROOT / "tools" / "challenge_header.md").read_text(encoding="utf-8").rstrip(),
        "-/",
        "",
        "noncomputable section",
        "",
        f"namespace {sel['namespace']}",
    ]
    for part in sel["parts"]:
        out += ["", f"/-! ## {part['title']} -/", ""]
        for group in part["groups"]:
            add(group)
        out.append(flush())
    out += ["", f"end {sel['namespace']}", "", "end", ""]
    return "\n".join(out), theorems, modules


def build_solution(theorems: list[str], modules: list[str]) -> str:
    names = ",\n      ".join("``" + t for t in theorems)
    imports = "\n".join(f"public import {m}" for m in modules)
    return f"""module

{imports}

/-!
# Proved results selected for Palomar

This module re-exports the {len(theorems)} library declarations selected by `comparator.json`. Their
proofs are in `{LIB}/` and its Mathlib dependency closure. It does not import `Challenge`.

The check below fails the build if any selected result transitively uses `sorryAx`,
`Lean.ofReduceBool`, or any axiom beyond the three standard permitted axioms. Comparator
additionally checks these proofs against the independent `Challenge`.
-/

open Lean Elab Command in
run_cmd
  for n in [{names}] do
    for a in (← collectAxioms n) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains a do
        throwError "Palomar result {{n}} depends on the forbidden axiom {{a}}"
"""


# --------------------------------------------------------------------------- main


def main() -> None:
    if len(sys.argv) != 2:
        raise SystemExit(__doc__)
    dev = Path(sys.argv[1]).resolve()
    if not (dev / LIB / "Basic.lean").exists():
        raise SystemExit(f"{dev} is not a checkout of the development repository")
    commit = subprocess.run(
        ["git", "-C", str(dev), "rev-parse", "HEAD"], capture_output=True, text=True, check=True
    ).stdout.strip()

    n = port_library(dev)
    (ROOT / "paper").mkdir(exist_ok=True)
    shutil.copyfile(dev / PAPER, ROOT / "paper" / PAPER)
    for f in ("lake-manifest.json", "lean-toolchain"):
        shutil.copyfile(dev / f, ROOT / f)

    sel = json.loads((ROOT / "tools" / "selection.json").read_text(encoding="utf-8"))
    challenge, theorems, modules = build_challenge(dev, sel)
    lines = challenge.count("\n")
    size = len(challenge.encode("utf-8"))
    if lines > 1000 or size > 100 * 1024:
        raise SystemExit(f"Challenge.lean is over Palomar's limit: {lines} lines, {size} bytes")
    (ROOT / "Challenge.lean").write_text(challenge, encoding="utf-8")
    (ROOT / "Solution.lean").write_text(build_solution(theorems, modules), encoding="utf-8")
    config = {
        "challenge_module": "Challenge",
        "solution_module": "Solution",
        "theorem_names": theorems,
        "definition_names": [],
        "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
        "enable_nanoda": True,
    }
    (ROOT / "comparator.json").write_text(json.dumps(config, indent=2) + "\n", encoding="utf-8")
    (ROOT / "DEV_COMMIT").write_text(commit + "\n", encoding="utf-8")

    print(f"ported {n} library files from {commit[:12]}")
    print(f"Challenge.lean: {lines} lines, {size} bytes, {len(theorems)} statements")
    print("now update the development commit named in README.md and formalization.yaml")


if __name__ == "__main__":
    main()
