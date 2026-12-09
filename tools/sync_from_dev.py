#!/usr/bin/env python3
"""Regenerate the Palomar edition from a checkout of the development repository.

    python3 tools/sync_from_dev.py /path/to/balian-low-asymptotics-hermitian-optimality

The development repository (github.com/JosiahPark/balian-low-asymptotics-hermitian-optimality) holds
the Lean library `BLTAudit/` as ordinary Lean files. Palomar requires every `.lean` file to use Lean's
module system, and Comparator requires every definition that a selected statement uses to be
identical in `Challenge.lean` and in the library. This script

1. ports the library: each file gets a `module` header, `public import` in place of `import`, and
   `@[expose] public section` before its first line of text;
2. gathers the definitions that the selected statements use into `BLTAudit/Defs.lean`, removes them
   from the files they came from, and makes `BLTAudit/Basic.lean` import `BLTAudit.Defs`. The text
   of each definition is unchanged. Why one file: Lean turns a proof inside a definition (such as
   the instance `Nat.AtLeastTwo 2` behind a real numeral `2`) into an auxiliary theorem named after
   the first declaration of the file that needed it, and reuses it for later declarations of the
   same file. The definitions of `Challenge.lean` therefore match the library's only if both files
   list the same definitions in the same order;
   A second definitions part (`"defs_file"`, for example `DefsMain`) is gathered the same way into
   its own file, which imports the library files named under `"imports"` and is imported by every
   file it took a definition from. It holds the definitions that need a proved theorem (the finite-
   Hermite window is chosen with `ground_state`), so they cannot sit in `BLTAudit/Defs.lean`, which
   `BLTAudit/Basic.lean` imports;
3. copies the note (PDF), the Lake manifest and the toolchain file, and sets the Mathlib revision
   in `lakefile.toml` to the development repository's;
4. writes `Challenge.lean`, `Solution.lean` and `comparator.json` from `tools/selection.json`.
   Every definition and statement of `Challenge.lean` is copied from the library, under the `open`
   and `variable` lines of its source file, with the proofs of the statements replaced by `sorry`.
   A docstring listed under `docs` in the selection replaces the library's docstring, in
   `Challenge.lean` and in `BLTAudit/Defs.lean` alike (the Lean text after it is not touched);
5. writes the commit of the development repository to `DEV_COMMIT`.

No statement or proof is changed. The script does not edit `README.md` or `formalization.yaml`;
update the commit named there by hand. It fails if a selected declaration is missing, so a rename
in the development repository is caught here and not by Comparator.

In `tools/selection.json`, the first part marked `"defs": true` is the content of
`BLTAudit/Defs.lean`, in order; a later part marked `"defs": true` names its file with `"defs_file"`. Names under `library_only` in a group (lemmas that a proof in that part needs) go to
`BLTAudit/Defs.lean` but not to `Challenge.lean`. A theorem in that part must be a selected
statement, because a definition uses it.
"""
from __future__ import annotations

import json
import re
import shutil
import subprocess
import sys
from dataclasses import dataclass
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
LIB = "BLTAudit"
DEFS = "Defs"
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
file imports nothing beyond Mathlib. The definitions that the registered statements use are in
`BLTAudit/Defs.lean`; the other shared definitions are in `BLTAudit/Basic.lean`.

This is the Palomar edition: the library of the development repository
(github.com/JosiahPark/balian-low-asymptotics-hermitian-optimality) ported to Lean's module system.
`Challenge.lean`, `Solution.lean` and `comparator.json` select the registered results; `README.md`
says which results of the note are proved and which are not.

The library proves Theorem 1.1 of the note, which is stated for sufficiently large odd `d`
(`main_odd_uncond`, `BLTAudit/MainUnconditional.lean`), and its Theorem 4.1 (`lowerBound_uncond`,
`zakLowerBound`, `BLTAudit/DischargeHL.lean`) with no named hypothesis. As an extension not stated
in the note, it proves the upper bound for even `d` (`BLTAudit/EvenUpperBound.lean`) and hence the
two-sided bound for every large `d` and the limit over all `d` (`main_uncond`,
`BLTAudit/MainAllD.lean`).
-/
"""

DEFS_HEADER = """# Definitions used by the statements selected for Palomar

The definitions that the statements of `Challenge.lean` use, gathered from the files named in the
comments below, each under the `open` and `variable` lines of its source file. `Challenge.lean`
repeats them in the same order. The Lean text of every definition is that of the development
repository; some docstrings are rewritten. `zakIndex_bijective`, with the two lemmas its proof
uses, is here because the definition of `zakEquiv` needs it. The definitions that need a proved
theorem (the finite-Hermite window) are in `BLTAudit/DefsMain.lean`.

Keep the order: Lean names the proofs inside a definition after the first declaration of the file
that needed them, so the order decides those names, and Comparator compares them."""


def port_library(dev: Path, defs_files: list[str]) -> int:
    src, dst = dev / LIB, ROOT / LIB
    for name in defs_files:
        if (src / f"{name}.lean").exists():
            raise SystemExit(f"the development repository now has {LIB}/{name}.lean; rename it here")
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


# --------------------------------------------------------------------------- selection


@dataclass
class Entry:
    file: str
    name: str
    kind: str
    ctx: list[str]
    text: str  # as in the development repository
    library_only: bool
    defs_file: str | None  # the gathered file it moves to, if it is in a definitions part

    @property
    def in_defs(self) -> bool:
        return self.defs_file is not None

    @property
    def is_theorem(self) -> bool:
        return self.kind in ("theorem", "lemma")


def resolve(dev: Path, sel: dict) -> list[tuple[dict, list[Entry]]]:
    cache: dict[str, dict] = {}
    seen: set[str] = set()
    parts = []
    for part in sel["parts"]:
        entries = []
        for group in part["groups"]:
            fname = group["file"]
            if fname not in cache:
                cache[fname] = scan(dev / LIB / fname)
            only = set(group.get("library_only", []))
            if only and not part.get("defs"):
                raise SystemExit(f"{fname}: library_only is for the definitions part")
            for name in group["names"]:
                if name not in cache[fname]:
                    raise SystemExit(f"{LIB}/{fname}: declaration {name} not found")
                if name in seen:
                    raise SystemExit(f"{name} is selected twice")
                seen.add(name)
                kind, ctx, text = cache[fname][name]
                entries.append(Entry(fname, name, kind, ctx, text, name in only, defs_file(part)))
        parts.append((part, entries))
    files = [defs_file(part) for part, _ in parts if part.get("defs")]
    if not files or files[0] != DEFS:
        raise SystemExit(f'the first part marked "defs": true must be {LIB}/{DEFS}.lean')
    if len(set(files)) != len(files):
        raise SystemExit("two definitions parts name the same file")
    return parts


def defs_file(part: dict) -> str | None:
    return part.get("defs_file", DEFS) if part.get("defs") else None


def render(entries: list[Entry], docs: dict[str, str], challenge: bool) -> str:
    blocks: list[tuple[str, list[str], list[str]]] = []
    for e in entries:
        if challenge and e.library_only:
            continue
        text = e.text
        if e.name in docs:
            text = re.sub(r"\A/--.*?-/\n", "", text, flags=re.S)
            text = f"/-- {docs[e.name]} -/\n{text}"
        if challenge and e.is_theorem:
            text = statement_of(text, e.name) + " := by\n  sorry"
        if blocks and blocks[-1][0] == e.file and blocks[-1][1] == e.ctx:
            blocks[-1][2].append(text)
        else:
            blocks.append((e.file, e.ctx, [text]))
    parts = []
    for fname, ctx, texts in blocks:
        head = ["section", f"-- from {LIB}/{fname}"] + ctx
        parts.append("\n".join(head) + "\n\n" + "\n\n".join(texts) + "\n\nend")
    return "\n\n".join(parts)


def module_file(doc: str, body: list[str], namespace: str, imports=("Mathlib",)) -> str:
    out = ["module", ""] + [f"public import {m}" for m in imports]
    out += ["", "@[expose] public section", ""]
    out += ["/-!", doc.rstrip(), "-/", "", "noncomputable section", "", f"namespace {namespace}"]
    out += body
    out += ["", f"end {namespace}", "", "end", ""]
    return "\n".join(out)


def build_defs(part: dict, entries: list[Entry], sel: dict) -> str:
    body = ["", render(entries, sel.get("docs", {}), False)]
    doc = DEFS_HEADER if defs_file(part) == DEFS else part["doc"]
    imports = [f"{LIB}.{m}" for m in part.get("imports", [])] or ["Mathlib"]
    return module_file(doc, body, sel["namespace"], imports)


def build_challenge(parts, sel: dict) -> str:
    body = []
    for part, entries in parts:
        body += ["", f"/-! ## {part['title']} -/", "", render(entries, sel.get("docs", {}), True)]
    header = (ROOT / "tools" / "challenge_header.md").read_text(encoding="utf-8")
    return module_file(header, body, sel["namespace"])


def move_to_defs(parts) -> None:
    """Remove the gathered declarations from the ported files they came from, and import the
    gathered file there instead (`BLTAudit/Defs.lean` through `BLTAudit/Basic.lean`)."""
    for part, entries in parts:
        if not part.get("defs"):
            continue
        target = defs_file(part)
        for e in entries:
            path = ROOT / LIB / e.file
            text = path.read_text(encoding="utf-8")
            if text.count(e.text + "\n") != 1:
                raise SystemExit(f"{LIB}/{e.file}: cannot find the text of {e.name} exactly once")
            text = text.replace(e.text + "\n", "", 1)
            path.write_text(re.sub(r"\n{3,}", "\n\n", text), encoding="utf-8")
        sources = ["Basic.lean"] if target == DEFS else sorted({e.file for e in entries})
        for f in sources:
            path = ROOT / LIB / f
            text = path.read_text(encoding="utf-8")
            imports = re.findall(r"^public import .*\n", text, flags=re.M)
            if not imports:
                raise SystemExit(f"{LIB}/{f}: no `public import` line")
            last = imports[-1]
            new = last + f"public import {LIB}.{target}\n"
            path.write_text(text.replace(last, new, 1), encoding="utf-8")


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


def sync_mathlib_rev(dev: Path) -> None:
    """Set the Mathlib `rev` of `lakefile.toml` to the development repository's."""
    rev = re.compile(r'(\[\[require\]\]\s*\nname = "mathlib"\s*\ngit = "[^"]*"\s*\nrev = ")([^"]*)(")')
    m = rev.search((dev / "lakefile.toml").read_text(encoding="utf-8"))
    if not m:
        raise SystemExit("cannot find the Mathlib rev in the development lakefile.toml")
    path = ROOT / "lakefile.toml"
    text, k = rev.subn(lambda x: x.group(1) + m.group(2) + x.group(3), path.read_text(encoding="utf-8"))
    if k != 1:
        raise SystemExit("cannot find the Mathlib rev in lakefile.toml")
    path.write_text(text, encoding="utf-8")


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

    sel = json.loads((ROOT / "tools" / "selection.json").read_text(encoding="utf-8"))
    parts = resolve(dev, sel)

    defs_parts = [(part, entries) for part, entries in parts if part.get("defs")]
    n = port_library(dev, [defs_file(part) for part, _ in defs_parts])
    move_to_defs(parts)
    for part, entries in defs_parts:
        text = build_defs(part, entries, sel)
        (ROOT / LIB / f"{defs_file(part)}.lean").write_text(text, encoding="utf-8")
    (ROOT / "paper").mkdir(exist_ok=True)
    shutil.copyfile(dev / PAPER, ROOT / "paper" / PAPER)
    for f in ("lake-manifest.json", "lean-toolchain"):
        shutil.copyfile(dev / f, ROOT / f)
    sync_mathlib_rev(dev)

    challenge = build_challenge(parts, sel)
    lines = challenge.count("\n")
    size = len(challenge.encode("utf-8"))
    if lines > 1000 or size > 100 * 1024:
        raise SystemExit(f"Challenge.lean is over Palomar's limit: {lines} lines, {size} bytes")
    (ROOT / "Challenge.lean").write_text(challenge, encoding="utf-8")

    theorems, modules = [], []
    for _, entries in parts:
        for e in entries:
            if e.is_theorem and not e.library_only:
                theorems.append(f"{sel['namespace']}.{e.name}")
                mod = f"{LIB}.{e.defs_file or e.file[:-5]}"
                if mod not in modules:
                    modules.append(mod)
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

    gathered = ", ".join(f"{LIB}/{defs_file(part)}.lean" for part, _ in defs_parts)
    print(f"ported {n} library files from {commit[:12]}; {gathered} gather the definitions")
    print(f"Challenge.lean: {lines} lines, {size} bytes, {len(theorems)} statements")
    print("now update the development commit named in README.md and formalization.yaml")


if __name__ == "__main__":
    main()
