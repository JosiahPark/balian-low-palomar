import BLTAudit.Candidates
import BLTAudit.LowerBoundZak
import BLTAudit.TotalCharge

open Lean Elab Command

run_cmd do
  let env ← getEnv
  for n in [`BLT.transl, `BLT.diffOp, `BLT.modul, `BLT.dftU, `BLT.ip, `BLT.energy, `BLT.zak, `BLT.gabor, `BLT.mag, `BLT.aQ, `BLT.aR, `BLT.zakEnergy, `BLT.gauss, `BLT.gaussZak, `BLT.Admissible, `BLT.scaledEnergy, `BLT.aMin, `BLT.plaquetteCharge, `BLT.zakIndex, `BLT.zakEquiv, `BLT.zakInv, `BLT.ph, `BLT.twistFactor, `BLT.zakExt, `BLT.gaussPhase, `BLT.gaussCand, `BLT.GaussZeroUnique] do
    match env.find? n with
    | some (.defnInfo v) =>
      IO.println s!"== {n}"
      IO.println s!"{n} hints: {repr v.hints}"
      IO.println s!"{n} safety: {repr v.safety}"
      IO.println s!"{n} all: {v.all}"
      IO.println s!"{n} lparams: {v.levelParams}"
      IO.println s!"{n} type: {repr v.type}"
      IO.println s!"{n} value: {repr v.value}"
    | some ci => IO.println s!"== {n}: not a definition; isThm {ci.isThm} isAxiom {ci.isAxiom}"
    | none => IO.println s!"== {n}: missing"
