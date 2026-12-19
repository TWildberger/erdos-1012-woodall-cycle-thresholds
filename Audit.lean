/-
Copyright 2026 Tyler Wildberger.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Solution
public meta import Lean.Util.CollectAxioms

/-!
# Compile-Time Specification, Axiom, and Declaration-Block Audit (`Audit.lean`)

Verifies at elaboration time that:
1. All five public theorems in `Solution.lean` depend strictly on standard Lean axioms inside
   `{propext, Classical.choice, Quot.sound}` (`0` `sorryAx`, `0` `Lean.ofReduceBool` /
   `native_decide`, and `0` custom axioms).
2. `Challenge.lean` and `Solution.lean` share byte-for-byte identical public definition blocks for
   `SimpleGraph.cycleLengths` and `Erdos1012.edgeThreshold`.
-/

@[expose] public section

open Lean Elab Command

run_cmd do
  let targets : List Name := [
    ``Erdos1012.erdos_1012.variants.woodall_pancyclic,
    ``Erdos1012.erdos_1012,
    ``Erdos1012.erdos_1012.variants.ore,
    ``Erdos1012.erdos_1012.variants.bondy,
    ``Erdos1012.erdos_1012.variants.sharpness
  ]
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for thm in targets do
    let axioms ← collectAxioms thm
    for ax in axioms do
      if ax ∉ allowed then
        throwError m!"Disallowed axiom in {thm}: {ax}"
  let thisFile : System.FilePath := ⟨← getFileName⟩
  let baseDir : System.FilePath := thisFile.parent.getD ⟨"."⟩
  let chalSrc ← IO.FS.readFile (baseDir / "Challenge.lean")
  let solSrc ← IO.FS.readFile (baseDir / "Solution.lean")
  let sectionAnchor := "@[expose] public section"
  let defMarker := "  (n - k - 1).choose 2 + (k + 2).choose 2 + 1"
  let chalTail := (chalSrc.splitOn sectionAnchor).drop 1
  let solTail := (solSrc.splitOn sectionAnchor).drop 1
  match chalTail, solTail with
  | [cBody], [sBody] =>
    match cBody.splitOn defMarker with
    | prefixPart :: _ =>
      if !(sBody.startsWith (prefixPart ++ defMarker)) then
        throwError "Solution.lean definition block diverges from frozen Challenge.lean prefix!"
    | [] => throwError "Definition marker missing in Challenge.lean"
  | _, _ => throwError "Expected single `@[expose] public section` block"

#check Erdos1012.erdos_1012.variants.woodall_pancyclic
#check Erdos1012.erdos_1012
#check Erdos1012.erdos_1012.variants.ore
#check Erdos1012.erdos_1012.variants.bondy
#check Erdos1012.erdos_1012.variants.sharpness
