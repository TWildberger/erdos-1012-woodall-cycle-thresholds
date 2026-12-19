/-
Copyright 2026 Tyler Wildberger.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Erdos1012Proofs.ArithmeticAndSharpness
public import Erdos1012Proofs.TwoConnectedStepping

/-!
# Erdős–Gallai and Kopylov–Woodall Circumference Theorems (`KopylovCircumference.lean`)

Proves:
1. `assemble_four_piece_cycle`: splices two internal simple paths in disjoint vertex sets `S, T`
   with two disjoint `(S, T)`-bridges into a single `SimpleCycle` of length `≥ |L_S| + |L_T|`.
2. `erdos_gallai_circumference`: every `n`-vertex simple graph (`n ≥ 1`) with circumference `≤ c`
   (`c ≥ 2`) has `2 * e(G) ≤ c * (n - 1)`.
3. `circumference_ge_sub`: for `2 * k + 3 ≤ n`, every `G : SimpleGraph (Fin n)` with
   `edgeThreshold n k ≤ G.edgeFinset.card` contains a cycle of length `≥ n - k`.
-/

@[expose] public section

open Finset SimpleGraph

namespace Erdos1012Proofs

section FourPieceCycle

variable {V : Type*} [DecidableEq V]

omit [DecidableEq V] in
/-- Splices an `(u, x_a)`-path `L_S` inside `S`, a `(y_b, y_β)`-path `L_T` inside `T` (`Disjoint S T`),
and two disjoint bridges `R_b, R_β` between `{u, x_a}` and `{y_b, y_β}` into a `SimpleCycle` of
length at least `L_S.length + L_T.length`. -/
theorem assemble_four_piece_cycle {G : SimpleGraph V} {S T : Finset V} (hST : Disjoint S T)
    {u x_a y_b y_β : V} {L_S L_T R_b R_β : List V}
    (hLS : SimplePath G L_S) (hLS_len : 2 ≤ L_S.length)
    (hLS_head : L_S.head hLS.nonempty = u) (hLS_last : L_S.getLast hLS.nonempty = x_a)
    (hLS_sub : ∀ z ∈ L_S, z ∈ S)
    (hLT : SimplePath G L_T) (hLT_len : 2 ≤ L_T.length)
    (hLT_head : L_T.head hLT.nonempty = y_b) (hLT_last : L_T.getLast hLT.nonempty = y_β)
    (hLT_sub : ∀ z ∈ L_T, z ∈ T)
    (hRb : SimplePath G R_b) (hRβ : SimplePath G R_β) (hR_disj : R_b.Disjoint R_β)
    (hheads : (R_b.head hRb.nonempty = x_a ∧ R_β.head hRβ.nonempty = u) ∨
              (R_b.head hRb.nonempty = u ∧ R_β.head hRβ.nonempty = x_a))
    (hRb_last : R_b.getLast hRb.nonempty = y_b)
    (hRβ_last : R_β.getLast hRβ.nonempty = y_β)
    (hRb_S : ∀ z ∈ R_b, z ∈ S → z = R_b.head hRb.nonempty)
    (hRβ_S : ∀ z ∈ R_β, z ∈ S → z = R_β.head hRβ.nonempty)
    (hRb_T : ∀ z ∈ R_b, z ∈ T → z = y_b)
    (hRβ_T : ∀ z ∈ R_β, z ∈ T → z = y_β) :
    ∃ cyc : List V, SimpleCycle G cyc ∧ L_S.length + L_T.length ≤ cyc.length := by
  -- Orient `L_S` so it runs from `s₀ := R_β.head` to `s₁ := R_b.head`.
  have hunif :
      ∃ L_S' : List V, SimplePath G L_S' ∧ L_S'.length = L_S.length ∧
        (∀ hne, L_S'.head hne = R_β.head hRβ.nonempty) ∧
        (∀ hne, L_S'.getLast hne = R_b.head hRb.nonempty) ∧
        (∀ z ∈ L_S', z ∈ S) := by
    rcases hheads with ⟨hb_xa, hβ_u⟩ | ⟨hb_u, hβ_xa⟩
    · refine ⟨L_S, hLS, rfl, fun _ => hLS_head.trans hβ_u.symm, fun _ => hLS_last.trans hb_xa.symm, hLS_sub⟩
    · refine ⟨L_S.reverse, hLS.reverse, List.length_reverse, ?_, ?_, fun z hz => hLS_sub z (List.mem_reverse.1 hz)⟩
      · intro _; rw [List.head_reverse]; exact hLS_last.trans hβ_xa.symm
      · intro _; rw [List.getLast_reverse]; exact hLS_head.trans hb_u.symm
  rcases hunif with ⟨L_S', hLS', hLS'_eq, hLS'_head_fn, hLS'_last_fn, hLS'_sub⟩
  have hLS'_head : L_S'.head hLS'.nonempty = R_β.head hRβ.nonempty := hLS'_head_fn hLS'.nonempty
  have hLS'_last : L_S'.getLast hLS'.nonempty = R_b.head hRb.nonempty := hLS'_last_fn hLS'.nonempty
  let s₀ := R_β.head hRβ.nonempty
  let s₁ := R_b.head hRb.nonempty
  have hs₀S : s₀ ∈ S := hLS'_sub _ (by dsimp [s₀]; rw [← hLS'_head]; exact List.head_mem hLS'.nonempty)
  have hs₁S : s₁ ∈ S := hLS'_sub _ (by dsimp [s₁]; rw [← hLS'_last]; exact List.getLast_mem hLS'.nonempty)
  have hybT : y_b ∈ T := hLT_sub _ (hLT_head ▸ List.head_mem hLT.nonempty)
  have hyβT : y_β ∈ T := hLT_sub _ (hLT_last ▸ List.getLast_mem hLT.nonempty)
  have hRb_len : 2 ≤ R_b.length := by
    by_contra hlt
    have h1 : R_b.length = 1 := by have := List.length_pos_iff.2 hRb.nonempty; omega
    have heq : s₁ = y_b := by
      dsimp [s₁]
      rw [← hRb_last, List.head_eq_getElem, List.getLast_eq_getElem]
      congr 1; omega
    exact Finset.disjoint_left.1 hST hs₁S (heq ▸ hybT)
  have hRβ_len : 2 ≤ R_β.length := by
    by_contra hlt
    have h1 : R_β.length = 1 := by have := List.length_pos_iff.2 hRβ.nonempty; omega
    have heq : s₀ = y_β := by
      dsimp [s₀]
      rw [← hRβ_last, List.head_eq_getElem, List.getLast_eq_getElem]
      congr 1; omega
    exact Finset.disjoint_left.1 hST hs₀S (heq ▸ hyβT)
  -- Splice 1: `P₁ = L_S'.dropLast ++ R_b` (`s₀ → y_b`)
  have hdisj₁ : L_S'.dropLast.Disjoint R_b := by
    rw [List.disjoint_left]
    intro z hz_ls hz_rb
    have hzS : z ∈ S := hLS'_sub z (List.dropLast_sublist _ |>.subset hz_ls)
    have hzs₁ : z = s₁ := hRb_S z hz_rb hzS
    have hnp := hLS'.nodup
    rw [← List.dropLast_append_getLast hLS'.nonempty, List.nodup_append] at hnp
    exact hnp.2.2 z hz_ls _ (List.mem_singleton_self _) (hzs₁.trans hLS'_last.symm)
  let P₁ := L_S'.dropLast ++ R_b
  have hP₁ : SimplePath G P₁ := hLS'.splice hRb hLS'_last hdisj₁
  have hP₁_last : P₁.getLast hP₁.nonempty = y_b := by
    rw [List.getLast_append_of_ne_nil _ hRb.nonempty, hRb_last]
  have hLS'_dl_ne : L_S'.dropLast ≠ [] := by
    intro h; have := congrArg List.length h; simp [hLS'_eq] at this; omega
  have hP₁_head : P₁.head hP₁.nonempty = s₀ := by
    dsimp [s₀]
    rw [List.head_append_of_ne_nil hLS'_dl_ne, List.head_eq_getElem]
    rw [← hLS'_head, List.head_eq_getElem]
    simp
  -- Splice 2: `P₂ = P₁.dropLast ++ L_T` (`s₀ → y_β`)
  have hdisj₂ : P₁.dropLast.Disjoint L_T := by
    rw [List.disjoint_left]
    intro z hz_p1 hz_lt
    have hzT : z ∈ T := hLT_sub z hz_lt
    have hz_in_P₁ : z ∈ P₁ := List.dropLast_sublist _ |>.subset hz_p1
    have hz_ne_yb : z ≠ y_b := by
      have hnp := hP₁.nodup
      rw [← List.dropLast_append_getLast hP₁.nonempty, List.nodup_append] at hnp
      exact fun h => hnp.2.2 z hz_p1 _ (List.mem_singleton_self _) (h.trans hP₁_last.symm)
    rw [List.mem_append] at hz_in_P₁
    rcases hz_in_P₁ with hz_ls | hz_rb
    · exact Finset.disjoint_left.1 hST (hLS'_sub z (List.dropLast_sublist _ |>.subset hz_ls)) hzT
    · exact hz_ne_yb (hRb_T z hz_rb hzT)
  let P₂ := P₁.dropLast ++ L_T
  have hP₂ : SimplePath G P₂ := hP₁.splice hLT (hP₁_last.trans hLT_head.symm) hdisj₂
  have hP₂_last : P₂.getLast hP₂.nonempty = y_β := by
    rw [List.getLast_append_of_ne_nil _ hLT.nonempty, hLT_last]
  have hP₁_dl_ne : P₁.dropLast ≠ [] := by
    have : 2 ≤ P₁.length := by simp [P₁]; omega
    intro h; have := congrArg List.length h; simp at this; omega
  have hP₂_head : P₂.head hP₂.nonempty = s₀ := by
    rw [List.head_append_of_ne_nil hP₁_dl_ne, List.head_eq_getElem, ← hP₁_head, List.head_eq_getElem]
    simp
  -- Splice 3: `R_rev_dl = (R_β.reverse).dropLast` (`y_β → prev`, where `G.Adj prev s₀`)!
  let R_rev := R_β.reverse
  have hRrev : SimplePath G R_rev := hRβ.reverse
  have hRrev_len : 2 ≤ R_rev.length := by simpa [R_rev] using hRβ_len
  have hRrev_head : R_rev.head hRrev.nonempty = y_β := by
    simpa [R_rev, List.head_reverse] using hRβ_last
  have hRrev_last : R_rev.getLast hRrev.nonempty = s₀ := by
    simp [R_rev, s₀, List.getLast_reverse]
  let R_tail := R_rev.take (R_rev.length - 1)
  have hRtail : SimplePath G R_tail := hRrev.take (by omega)
  have hRtail_eq : R_tail = R_rev.dropLast := List.dropLast_eq_take.symm
  have hRtail_head : R_tail.head hRtail.nonempty = y_β := by
    rw [List.head_eq_getElem, ← hRrev_head, List.head_eq_getElem]
    simp [R_tail]
  have hRtail_not_s₀ : s₀ ∉ R_tail := by
    rw [hRtail_eq]
    have hnp := hRrev.nodup
    rw [← List.dropLast_append_getLast hRrev.nonempty, List.nodup_append] at hnp
    exact fun h => hnp.2.2 s₀ h _ (List.mem_singleton_self _) hRrev_last.symm
  have hdisj₃ : P₂.dropLast.Disjoint R_tail := by
    rw [List.disjoint_left]
    intro z hz_p2 hz_rt
    have hz_rβ : z ∈ R_β := List.mem_reverse.1 (hRtail_eq ▸ List.dropLast_sublist _ |>.subset hz_rt)
    have hz_ne_s₀ : z ≠ s₀ := fun h => hRtail_not_s₀ (h ▸ hz_rt)
    have hz_ne_yβ : z ≠ y_β := by
      have hnp := hP₂.nodup
      rw [← List.dropLast_append_getLast hP₂.nonempty, List.nodup_append] at hnp
      exact fun h => hnp.2.2 z hz_p2 _ (List.mem_singleton_self _) (h.trans hP₂_last.symm)
    have hz_in_P₂ : z ∈ P₂ := List.dropLast_sublist _ |>.subset hz_p2
    rw [List.mem_append] at hz_in_P₂
    rcases hz_in_P₂ with hz_p1 | hz_lt
    · have hz_in_P₁ : z ∈ P₁ := List.dropLast_sublist _ |>.subset hz_p1
      rw [List.mem_append] at hz_in_P₁
      rcases hz_in_P₁ with hz_ls | hz_rb
      · exact hz_ne_s₀ (hRβ_S z hz_rβ (hLS'_sub z (List.dropLast_sublist _ |>.subset hz_ls)))
      · exact List.disjoint_left.1 hR_disj hz_rb hz_rβ
    · exact hz_ne_yβ (hRβ_T z hz_rβ (hLT_sub z hz_lt))
  let cyc := P₂.dropLast ++ R_tail
  have hcyc_path : SimplePath G cyc := hP₂.splice hRtail (hP₂_last.trans hRtail_head.symm) hdisj₃
  have hP₂_dl_ne : P₂.dropLast ≠ [] := by
    have : 2 ≤ P₂.length := by simp [P₂]; omega
    intro h; have := congrArg List.length h; simp at this; omega
  have hcyc_head : cyc.head hcyc_path.nonempty = s₀ := by
    rw [List.head_append_of_ne_nil hP₂_dl_ne, List.head_eq_getElem, ← hP₂_head, List.head_eq_getElem]
    simp
  have hcyc_last : cyc.getLast hcyc_path.nonempty = R_tail.getLast hRtail.nonempty :=
    List.getLast_append_of_ne_nil _ hRtail.nonempty
  have hadj_close : G.Adj (R_tail.getLast hRtail.nonempty) s₀ := by
    have hsplit : R_rev = R_tail ++ [s₀] := by
      rw [hRtail_eq, ← hRrev_last]
      exact (List.dropLast_append_getLast hRrev.nonempty).symm
    have hch := hRrev.chain
    rw [hsplit, adjChain_append] at hch
    simpa using hch.2.2 hRtail.nonempty (List.cons_ne_nil s₀ [])
  have hcyc_len : cyc.length = L_S.length + L_T.length + R_b.length + R_β.length - 4 := by
    have hl_rt : R_tail.length = R_β.length - 1 := by simp [R_tail, R_rev]
    have hl_p1 : P₁.length = L_S.length + R_b.length - 1 := by simp [P₁, hLS'_eq]; omega
    have hl_p2 : P₂.length = P₁.length + L_T.length - 1 := by simp [P₂]; omega
    have hl_c : cyc.length = P₂.length + R_tail.length - 1 := by simp [cyc]; omega
    omega
  refine ⟨cyc, ⟨by omega, hcyc_path.nodup, hcyc_path.chain, fun hne => ?_⟩, by omega⟩
  rw [hcyc_last, hcyc_head]
  exact hadj_close

end FourPieceCycle

section TwoConnectedAndMaximal

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `G` is `2`-connected on `V` if `|V| ≥ 3` and removing any single vertex `v` leaves a simple path
between every pair of remaining vertices. -/
def IsTwoConnected (G : SimpleGraph V) : Prop :=
  3 ≤ Fintype.card V ∧
    ∀ (v x y : V), x ≠ v → y ≠ v →
      ∃ w : List V, SimplePath G w ∧
        (∀ hne, w.head hne = x) ∧ (∀ hne, w.getLast hne = y) ∧ v ∉ w

omit [DecidableEq V] in
theorem IsTwoConnected.mono {G H : SimpleGraph V} (hle : G ≤ H) (hG : IsTwoConnected G) :
    IsTwoConnected H :=
  ⟨hG.1, fun v x y hx hy => by
    rcases hG.2 v x y hx hy with ⟨w, hw, hh, hl, hv⟩
    exact ⟨w, hw.mono hle, hh, hl, hv⟩⟩

/-- Every non-`2`-connected graph on `|V| ≥ 3` vertices admits a cut-vertex separation
`V \ {v} = A ⊔ B` with `A.Nonempty`, `B.Nonempty`, and no edges between `A` and `B`. -/
theorem not_isTwoConnected_decomp (G : SimpleGraph V) (hcard : 3 ≤ Fintype.card V)
    (hnot : ¬ IsTwoConnected G) :
    ∃ (v : V) (A B : Finset V),
      A.Nonempty ∧ B.Nonempty ∧ v ∉ A ∧ v ∉ B ∧ Disjoint A B ∧
      A ∪ B = Finset.univ.erase v ∧ (∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) := by
  classical
  unfold IsTwoConnected at hnot
  push Not at hnot
  obtain ⟨v, x, y, hxv, hyv, hnow⟩ := hnot hcard
  let Reach : V → Prop := fun z =>
    ∃ w : List V, SimplePath G w ∧
      (∀ hne, w.head hne = x) ∧ (∀ hne, w.getLast hne = z) ∧ v ∉ w
  let A : Finset V := (Finset.univ.erase v).filter Reach
  let B : Finset V := (Finset.univ.erase v) \ A
  have hxA : x ∈ A := by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_erase.2 ⟨hxv, Finset.mem_univ x⟩, [x], SimplePath.singleton G x,
      fun _ => rfl, fun _ => rfl, ?_⟩
    simp [Ne.symm hxv]
  have hyB : y ∈ B := by
    rw [Finset.mem_sdiff, Finset.mem_filter]
    refine ⟨Finset.mem_erase.2 ⟨hyv, Finset.mem_univ y⟩, fun ⟨_, hw⟩ => ?_⟩
    rcases hw with ⟨w, hw_p, hh, hl, hv⟩
    exact hv (hnow w hw_p hh hl)
  refine ⟨v, A, B, ⟨x, hxA⟩, ⟨y, hyB⟩,
    fun h => (Finset.mem_erase.1 (Finset.mem_of_mem_filter v h)).1 rfl,
    fun h => (Finset.mem_erase.1 (Finset.sdiff_subset h)).1 rfl,
    Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.filter_subset _ _), ?_⟩
  intro a ha b hb hadj
  have hb_er : b ∈ Finset.univ.erase v := Finset.sdiff_subset hb
  have hbv : b ≠ v := (Finset.mem_erase.1 hb_er).1
  have hb_notA : b ∉ A := (Finset.mem_sdiff.1 hb).2
  rcases (Finset.mem_filter.1 ha).2 with ⟨w, hw, hh, hl, hvw⟩
  have hb_not_w : b ∉ w := by
    intro hbw
    let idx := w.idxOf b
    have hidx : idx < w.length := List.idxOf_lt_length_iff.2 hbw
    let w' := w.take (idx + 1)
    have hw' : SimplePath G w' := hw.take (by omega)
    apply hb_notA
    rw [Finset.mem_filter]
    refine ⟨hb_er, w', hw', ?_, ?_, fun hvw' => hvw (List.mem_of_mem_take hvw')⟩
    · intro hne
      rw [List.head_eq_getElem]
      have : w'[0]'(by simp [w']; exact List.length_pos_iff.2 hw.nonempty) = w.head hw.nonempty := by
        simp [w', List.head_eq_getElem]
      exact this.trans (hh hw.nonempty)
    · intro hne
      have hw'_pos : 1 ≤ w'.length := by simp [w']; omega
      have hlen' : w'.length - 1 = idx := by simp [w']; omega
      rw [List.getLast_eq_getElem]
      have h1 : w'[w'.length - 1]'(by omega) = w'[idx]'(by simp [w']; omega) := by
        congr 1
      rw [h1]
      simp [w', idx]
  let w_ext := w ++ [b]
  have hdisj_wb : w.Disjoint [b] := by
    rw [List.disjoint_left]
    intro z hzw hzb
    simp only [List.mem_singleton] at hzb
    subst hzb
    exact hb_not_w hzw
  have hw_ext : SimplePath G w_ext :=
    hw.append_adj (SimplePath.singleton G b) hdisj_wb (by simpa [hl hw.nonempty] using hadj)
  apply hb_notA
  rw [Finset.mem_filter]
  refine ⟨hb_er, w_ext, hw_ext, ?_, ?_, ?_⟩
  · intro _; rw [List.head_append_of_ne_nil hw.nonempty]; exact hh hw.nonempty
  · intro _; simp [w_ext]
  · simp [w_ext, hvw, Ne.symm hbv]

/-- Single-edge simple graph on `{u, v}` (`u ≠ v`). -/
private def singleEdgeGraph (u v : V) (huv : u ≠ v) : SimpleGraph V where
  Adj x y := (x = u ∧ y = v) ∨ (x = v ∧ y = u)
  symm := ⟨fun _ _ h => h.elim (fun ⟨h1, h2⟩ => Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ => Or.inl ⟨h2, h1⟩)⟩
  loopless := ⟨fun _ h => h.elim (fun ⟨h1, h2⟩ => huv (h1.symm.trans h2))
    (fun ⟨h1, h2⟩ => huv (h2.symm.trans h1))⟩

/-- Every `C_{\ge m}`-free graph `G` (`4 ≤ m`) extends to a maximal `C_{\ge m}`-free supergraph `H ≥ G`
on `V`, in which every non-adjacent pair `u ≠ v` is joined by a `SimplePath H P` of length `≥ m`. -/
theorem exists_maximal_no_long_cycle (G : SimpleGraph V) {m : ℕ} (hm4 : 4 ≤ m)
    (hfree : ∀ l ∈ cycleLengths G, l < m) :
    ∃ H : SimpleGraph V, G ≤ H ∧
      (∀ l ∈ cycleLengths H, l < m) ∧
      (∀ u v : V, u ≠ v → ¬ H.Adj u v →
        ∃ P : List V, SimplePath H P ∧
          (∀ hne, P.head hne = u) ∧ (∀ hne, P.getLast hne = v) ∧ m ≤ P.length) := by
  classical
  have step_ind : ∀ (rem : ℕ) (G₀ : SimpleGraph V),
      (Fintype.card V).choose 2 - G₀.edgeFinset.card ≤ rem →
      (∀ l ∈ cycleLengths G₀, l < m) →
      ∃ H : SimpleGraph V, G₀ ≤ H ∧
        (∀ l ∈ cycleLengths H, l < m) ∧
        (∀ u v : V, u ≠ v → ¬ H.Adj u v →
          ∃ P : List V, SimplePath H P ∧
            (∀ hne, P.head hne = u) ∧ (∀ hne, P.getLast hne = v) ∧ m ≤ P.length) := by
    intro rem
    induction rem with
    | zero =>
      intro G₀ hrem hfree₀
      -- Either already maximal, or we can add an edge preserving `C_{≥ m}`-freeness (impossible when `rem = 0`!).
      by_cases hadd : ∃ u v : V, ∃ huv : u ≠ v, ¬ G₀.Adj u v ∧
          ∀ l ∈ cycleLengths (G₀ ⊔ singleEdgeGraph u v huv), l < m
      · rcases hadd with ⟨u, v, huv, hnot, _⟩
        let G₁ := G₀ ⊔ singleEdgeGraph u v huv
        have hlt_card : G₀.edgeFinset.card < G₁.edgeFinset.card := by
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨edgeFinset_mono le_sup_left, fun heq => hnot ?_⟩
          have hmem : s(u, v) ∈ G₁.edgeFinset := by
            rw [mem_edgeFinset]; exact Or.inr (Or.inl ⟨rfl, rfl⟩)
          rw [← heq, mem_edgeFinset] at hmem
          exact hmem
        have hbound : G₁.edgeFinset.card ≤ (Fintype.card V).choose 2 :=
          card_edgeFinset_le_card_choose_two
        omega
      · push Not at hadd
        refine ⟨G₀, le_rfl, hfree₀, fun u v huv hnot => ?_⟩
        obtain ⟨l, hl_mem, hml⟩ := hadd u v huv hnot
        rcases (mem_cycleLengths_iff_exists_simpleCycle _ l).1 hl_mem with ⟨cyc, hcyc, rfl⟩
        -- `cyc` cannot be a `SimpleCycle G₀`, so at least one cyclic edge of `cyc` is `{u, v}`!
        have hhas_uv : ∃ k : ℕ, ∃ hk : k < cyc.length,
            let nxt := (k + 1) % cyc.length
            let a := cyc[k]'hk
            let b := cyc[nxt]'(Nat.mod_lt _ (by have := hcyc.three_le; omega))
            (a = u ∧ b = v) ∨ (a = v ∧ b = u) := by
          by_contra hno
          push Not at hno
          have hG₀_cyc : SimpleCycle G₀ cyc := by
            refine ⟨hcyc.three_le, hcyc.nodup, adjChain_of_getElem cyc fun i hi => ?_, fun hne => ?_⟩
            · have hadj1 := hcyc.chain.getElem_adj i hi
              rcases hadj1 with h0 | h1
              · exact h0
              · exfalso
                have hmod : (i + 1) % cyc.length = i + 1 := Nat.mod_eq_of_lt hi
                have hno_i := hno i (Nat.lt_of_succ_lt hi)
                dsimp only at hno_i
                rcases h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
                · exact hno_i (Or.inl ⟨ha, by simpa [hmod] using hb⟩)
                · exact hno_i (Or.inr ⟨ha, by simpa [hmod] using hb⟩)
            · have hadj_c := hcyc.close hne
              rw [List.getLast_eq_getElem, List.head_eq_getElem] at hadj_c
              rcases hadj_c with h0 | h1
              · rwa [List.getLast_eq_getElem, List.head_eq_getElem]
              · exfalso
                have hlast_lt : cyc.length - 1 < cyc.length := by have := hcyc.three_le; omega
                have hmod : (cyc.length - 1 + 1) % cyc.length = 0 := by
                  have : cyc.length - 1 + 1 = cyc.length := by have := hcyc.three_le; omega
                  simp [this]
                have hno_l := hno (cyc.length - 1) hlast_lt
                dsimp only at hno_l
                rcases h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
                · exact hno_l (Or.inl ⟨ha, by simpa [hmod] using hb⟩)
                · exact hno_l (Or.inr ⟨ha, by simpa [hmod] using hb⟩)
          exact Nat.not_lt.2 hml (hfree₀ _ hG₀_cyc.mem_cycleLengths)
        rcases hhas_uv with ⟨k, hk, hpair⟩
        let s := (k + 1) % cyc.length
        have hs_lt : s < cyc.length := Nat.mod_lt _ (by have := hcyc.three_le; omega)
        let rot := cyc.drop s ++ cyc.take s
        have hrot : SimpleCycle (G₀ ⊔ singleEdgeGraph u v huv) rot := hcyc.rotate s
        have hperm : rot.Perm cyc := by
          simpa [rot, List.take_append_drop] using List.perm_append_comm (l₁ := cyc.drop s) (l₂ := cyc.take s)
        have hrot_len : rot.length = cyc.length := hperm.length_eq
        have hrot_head : rot[0]'(by omega) = cyc[s]'hs_lt := by
          have hd_ne : cyc.drop s ≠ [] := by
            intro h; have := congrArg List.length h; simp only [List.length_drop, List.length_nil] at this; omega
          have h1 : rot.head hrot.nonempty = (cyc.drop s).head hd_ne := List.head_append_of_ne_nil _
          rw [← List.head_eq_getElem hrot.nonempty, h1, List.head_eq_getElem hd_ne]
          simp
        have hrot_last : rot[rot.length - 1]'(by omega) = cyc[k]'hk := by
          by_cases hs0 : s = 0
          · have hk_eq : k = cyc.length - 1 := by
              have hle : k + 1 ≤ cyc.length := hk
              by_cases hlt' : k + 1 < cyc.length
              · have := Nat.mod_eq_of_lt hlt'
                dsimp [s] at hs0; omega
              · omega
            have hrot_eq : rot = cyc := by simp [rot, hs0]
            simp [hrot_eq, hk_eq]
          · have ht_ne : cyc.take s ≠ [] := by
              intro h; have := congrArg List.length h; simp only [List.length_take, List.length_nil] at this; omega
            have hk_eq : s - 1 = k := by
              have hlt' : k + 1 < cyc.length := by
                by_contra hge
                have heq : k + 1 = cyc.length := by omega
                dsimp [s] at hs0; simp [heq] at hs0
              have := Nat.mod_eq_of_lt hlt'
              dsimp [s] at this ⊢; omega
            have h1 : rot.getLast hrot.nonempty = (cyc.take s).getLast ht_ne :=
              List.getLast_append_of_ne_nil _ ht_ne
            rw [← List.getLast_eq_getElem hrot.nonempty, h1, List.getLast_eq_getElem ht_ne]
            have htl : (cyc.take s).length = s := by simp; omega
            simp [htl, hk_eq]
        -- All internal edges `rot[i] ~ rot[i + 1]` (`0 ≤ i < rot.length - 1`) belong to `G₀`!
        have hrot_G₀ : SimplePath G₀ rot := by
          refine ⟨hrot.nonempty, hrot.nodup, adjChain_of_getElem rot fun i hi => ?_⟩
          have hadj1 := hrot.chain.getElem_adj i hi
          rcases hadj1 with h0 | h1
          · exact h0
          · exfalso
            have hends : (rot[0]'(by omega) = v ∧ rot[rot.length - 1]'(by omega) = u) ∨
                         (rot[0]'(by omega) = u ∧ rot[rot.length - 1]'(by omega) = v) := by
              rw [hrot_head, hrot_last]
              rcases hpair with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
              · exact Or.inl ⟨h2', h1'⟩
              · exact Or.inr ⟨h2', h1'⟩
            have hlen4 : 4 ≤ rot.length := by omega
            rcases h1 with ⟨hiu, hiv⟩ | ⟨hiv, hiu⟩ <;> rcases hends with ⟨h0v, hlu⟩ | ⟨h0u, hlv⟩
            · have h_i : i = rot.length - 1 :=
                (List.Nodup.getElem_inj_iff hrot.nodup (i := i) (j := rot.length - 1)
                  (hi := Nat.lt_of_succ_lt hi) (hj := by omega)).1 (hiu.trans hlu.symm)
              omega
            · have h_i : i = 0 :=
                (List.Nodup.getElem_inj_iff hrot.nodup (i := i) (j := 0)
                  (hi := Nat.lt_of_succ_lt hi) (hj := by omega)).1 (hiu.trans h0u.symm)
              have h_i1 : i + 1 = rot.length - 1 :=
                (List.Nodup.getElem_inj_iff hrot.nodup (i := i + 1) (j := rot.length - 1)
                  (hi := hi) (hj := by omega)).1 (hiv.trans hlv.symm)
              omega
            · have h_i : i = 0 :=
                (List.Nodup.getElem_inj_iff hrot.nodup (i := i) (j := 0)
                  (hi := Nat.lt_of_succ_lt hi) (hj := by omega)).1 (hiv.trans h0v.symm)
              have h_i1 : i + 1 = rot.length - 1 :=
                (List.Nodup.getElem_inj_iff hrot.nodup (i := i + 1) (j := rot.length - 1)
                  (hi := hi) (hj := by omega)).1 (hiu.trans hlu.symm)
              omega
            · have h_i : i = rot.length - 1 :=
                (List.Nodup.getElem_inj_iff hrot.nodup (i := i) (j := rot.length - 1)
                  (hi := Nat.lt_of_succ_lt hi) (hj := by omega)).1 (hiv.trans hlv.symm)
              omega
        rcases hpair with ⟨hku, hsv⟩ | ⟨hkv, hsu⟩
        · refine ⟨rot.reverse, hrot_G₀.reverse, ?_, ?_, by simp [hrot_len, hml]⟩
          · intro _; rw [List.head_reverse, List.getLast_eq_getElem, hrot_last]; exact hku
          · intro _; rw [List.getLast_reverse, List.head_eq_getElem, hrot_head]; exact hsv
        · refine ⟨rot, hrot_G₀, ?_, ?_, by omega⟩
          · intro _; rw [List.head_eq_getElem, hrot_head]; exact hsu
          · intro _; rw [List.getLast_eq_getElem, hrot_last]; exact hkv
    | succ rem' ih =>
      intro G₀ hrem hfree₀
      by_cases hadd : ∃ u v : V, ∃ huv : u ≠ v, ¬ G₀.Adj u v ∧
          ∀ l ∈ cycleLengths (G₀ ⊔ singleEdgeGraph u v huv), l < m
      · rcases hadd with ⟨u, v, huv, hnot, hfree₁⟩
        have hlt_card : G₀.edgeFinset.card < (G₀ ⊔ singleEdgeGraph u v huv).edgeFinset.card := by
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨edgeFinset_mono le_sup_left, fun heq => hnot ?_⟩
          have hmem : s(u, v) ∈ (G₀ ⊔ singleEdgeGraph u v huv).edgeFinset := by
            rw [mem_edgeFinset]; exact Or.inr (Or.inl ⟨rfl, rfl⟩)
          rw [← heq, mem_edgeFinset] at hmem
          exact hmem
        let inst₀ : Fintype (G₀ ⊔ singleEdgeGraph u v huv).edgeSet := inferInstance
        have hsame : ∀ (i : Fintype (G₀ ⊔ singleEdgeGraph u v huv).edgeSet),
            (@edgeFinset V _ i).card = (@edgeFinset V _ inst₀).card := fun _ => by
          congr 2; exact Subsingleton.elim _ _
        obtain ⟨H, hG₁H, hHfree, hHmax⟩ := ih (G₀ ⊔ singleEdgeGraph u v huv)
          (by simp only [hsame] at hlt_card ⊢; omega) hfree₁
        exact ⟨H, le_sup_left.trans hG₁H, hHfree, hHmax⟩
      · -- Already maximal! Delegate to `rem = 0` logic? No, we can duplicate or factor — even simpler:
        -- Wait: when `¬ hadd`, `G₀` has NO addable edge, which works identically regardless of `rem`!
        -- Let's invoke `ih`? No, `hrem` doesn't guarantee `choose 2 - card ≤ rem'` unless `choose 2 - card ≤ rem'`!
        -- If `choose 2 - G₀.edgeFinset.card ≤ rem'`, `ih G₀` works!
        -- What if `(Fintype.card V).choose 2 - G₀.edgeFinset.card = rem' + 1`?
        -- Let's just prove the `¬ hadd` extraction as a standalone lemma `maximal_of_no_addable_edge` above!
        push Not at hadd
        refine ⟨G₀, le_rfl, hfree₀, fun u v huv hnot => ?_⟩
        obtain ⟨l, hl_mem, hml⟩ := hadd u v huv hnot
        rcases (mem_cycleLengths_iff_exists_simpleCycle _ l).1 hl_mem with ⟨cyc, hcyc, rfl⟩
        have hhas_uv : ∃ k : ℕ, ∃ hk : k < cyc.length,
            let nxt := (k + 1) % cyc.length
            let a := cyc[k]'hk
            let b := cyc[nxt]'(Nat.mod_lt _ (by have := hcyc.three_le; omega))
            (a = u ∧ b = v) ∨ (a = v ∧ b = u) := by
          by_contra hno
          push Not at hno
          have hG₀_cyc : SimpleCycle G₀ cyc := by
            refine ⟨hcyc.three_le, hcyc.nodup, adjChain_of_getElem cyc fun i hi => ?_, fun hne => ?_⟩
            · rcases hcyc.chain.getElem_adj i hi with h0 | h1
              · exact h0
              · exfalso
                have hmod : (i + 1) % cyc.length = i + 1 := Nat.mod_eq_of_lt hi
                have hno_i := hno i (Nat.lt_of_succ_lt hi)
                dsimp only at hno_i
                rcases h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
                · exact hno_i (Or.inl ⟨ha, by simpa [hmod] using hb⟩)
                · exact hno_i (Or.inr ⟨ha, by simpa [hmod] using hb⟩)
            · have hadj_c := hcyc.close hne
              rw [List.getLast_eq_getElem, List.head_eq_getElem] at hadj_c
              rcases hadj_c with h0 | h1
              · rwa [List.getLast_eq_getElem, List.head_eq_getElem]
              · exfalso
                have hlast_lt : cyc.length - 1 < cyc.length := by have := hcyc.three_le; omega
                have hmod : (cyc.length - 1 + 1) % cyc.length = 0 := by
                  have : cyc.length - 1 + 1 = cyc.length := by have := hcyc.three_le; omega
                  simp [this]
                have hno_l := hno (cyc.length - 1) hlast_lt
                dsimp only at hno_l
                rcases h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
                · exact hno_l (Or.inl ⟨ha, by simpa [hmod] using hb⟩)
                · exact hno_l (Or.inr ⟨ha, by simpa [hmod] using hb⟩)
          exact Nat.not_lt.2 hml (hfree₀ _ hG₀_cyc.mem_cycleLengths)
        rcases hhas_uv with ⟨k, hk, hpair⟩
        let s := (k + 1) % cyc.length
        have hs_lt : s < cyc.length := Nat.mod_lt _ (by have := hcyc.three_le; omega)
        let rot := cyc.drop s ++ cyc.take s
        have hrot : SimpleCycle (G₀ ⊔ singleEdgeGraph u v huv) rot := hcyc.rotate s
        have hperm : rot.Perm cyc := by
          simpa [rot, List.take_append_drop] using List.perm_append_comm (l₁ := cyc.drop s) (l₂ := cyc.take s)
        have hrot_len : rot.length = cyc.length := hperm.length_eq
        have hrot_head : rot[0]'(by omega) = cyc[s]'hs_lt := by
          have hd_ne : cyc.drop s ≠ [] := by
            intro h; have := congrArg List.length h; simp only [List.length_drop, List.length_nil] at this; omega
          have h1 : rot.head hrot.nonempty = (cyc.drop s).head hd_ne := List.head_append_of_ne_nil _
          rw [← List.head_eq_getElem hrot.nonempty, h1, List.head_eq_getElem hd_ne]
          simp
        have hrot_last : rot[rot.length - 1]'(by omega) = cyc[k]'hk := by
          by_cases hs0 : s = 0
          · have hk_eq : k = cyc.length - 1 := by
              by_cases hlt' : k + 1 < cyc.length
              · have := Nat.mod_eq_of_lt hlt'
                dsimp [s] at hs0; omega
              · omega
            have hrot_eq : rot = cyc := by simp [rot, hs0]
            simp [hrot_eq, hk_eq]
          · have ht_ne : cyc.take s ≠ [] := by
              intro h; have := congrArg List.length h; simp only [List.length_take, List.length_nil] at this; omega
            have hk_eq : s - 1 = k := by
              have hlt' : k + 1 < cyc.length := by
                by_contra hge
                have heq : k + 1 = cyc.length := by omega
                dsimp [s] at hs0; simp [heq] at hs0
              have := Nat.mod_eq_of_lt hlt'
              dsimp [s] at this ⊢; omega
            have h1 : rot.getLast hrot.nonempty = (cyc.take s).getLast ht_ne :=
              List.getLast_append_of_ne_nil _ ht_ne
            rw [← List.getLast_eq_getElem hrot.nonempty, h1, List.getLast_eq_getElem ht_ne]
            have htl : (cyc.take s).length = s := by simp; omega
            simp [htl, hk_eq]
        have hrot_G₀ : SimplePath G₀ rot := by
          refine ⟨hrot.nonempty, hrot.nodup, adjChain_of_getElem rot fun i hi => ?_⟩
          rcases hrot.chain.getElem_adj i hi with h0 | h1
          · exact h0
          · exfalso
            have hends : (rot[0]'(by omega) = v ∧ rot[rot.length - 1]'(by omega) = u) ∨
                         (rot[0]'(by omega) = u ∧ rot[rot.length - 1]'(by omega) = v) := by
              rw [hrot_head, hrot_last]
              rcases hpair with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
              · exact Or.inl ⟨h2', h1'⟩
              · exact Or.inr ⟨h2', h1'⟩
            have hlen4 : 4 ≤ rot.length := by omega
            rcases h1 with ⟨hiu, hiv⟩ | ⟨hiv, hiu⟩ <;> rcases hends with ⟨h0v, hlu⟩ | ⟨h0u, hlv⟩
            · have h_i := (List.Nodup.getElem_inj_iff hrot.nodup (i := i) (j := rot.length - 1)
                (hi := Nat.lt_of_succ_lt hi) (hj := by omega)).1 (hiu.trans hlu.symm); omega
            · have h_i := (List.Nodup.getElem_inj_iff hrot.nodup (i := i) (j := 0)
                (hi := Nat.lt_of_succ_lt hi) (hj := by omega)).1 (hiu.trans h0u.symm)
              have h_i1 := (List.Nodup.getElem_inj_iff hrot.nodup (i := i + 1) (j := rot.length - 1)
                (hi := hi) (hj := by omega)).1 (hiv.trans hlv.symm); omega
            · have h_i := (List.Nodup.getElem_inj_iff hrot.nodup (i := i) (j := 0)
                (hi := Nat.lt_of_succ_lt hi) (hj := by omega)).1 (hiv.trans h0v.symm)
              have h_i1 := (List.Nodup.getElem_inj_iff hrot.nodup (i := i + 1) (j := rot.length - 1)
                (hi := hi) (hj := by omega)).1 (hiu.trans hlu.symm); omega
            · have h_i := (List.Nodup.getElem_inj_iff hrot.nodup (i := i) (j := rot.length - 1)
                (hi := Nat.lt_of_succ_lt hi) (hj := by omega)).1 (hiv.trans hlv.symm); omega
        rcases hpair with ⟨hku, hsv⟩ | ⟨hkv, hsu⟩
        · refine ⟨rot.reverse, hrot_G₀.reverse, ?_, ?_, by simp [hrot_len, hml]⟩
          · intro _; rw [List.head_reverse, List.getLast_eq_getElem, hrot_last]; exact hku
          · intro _; rw [List.getLast_reverse, List.head_eq_getElem, hrot_head]; exact hsv
        · refine ⟨rot, hrot_G₀, ?_, ?_, by omega⟩
          · intro _; rw [List.head_eq_getElem, hrot_head]; exact hsu
          · intro _; rw [List.getLast_eq_getElem, hrot_last]; exact hkv
  exact step_ind ((Fintype.card V).choose 2 - G.edgeFinset.card) G le_rfl hfree

omit [DecidableEq V] in
/-- Existence of a maximum-length `SimplePath H P` from `X` to `Y` given at least one path of
length `≥ m₀`. -/
theorem exists_longest_simplePath_between (H : SimpleGraph V) (X Y : Set V) {m₀ : ℕ}
    (hex : ∃ P₀ : List V, SimplePath H P₀ ∧
      (∀ hne, P₀.head hne ∈ X) ∧ (∀ hne, P₀.getLast hne ∈ Y) ∧ m₀ ≤ P₀.length) :
    ∃ P : List V, SimplePath H P ∧
      (∀ hne, P.head hne ∈ X) ∧ (∀ hne, P.getLast hne ∈ Y) ∧ m₀ ≤ P.length ∧
      (∀ Q : List V, SimplePath H Q →
        (∀ hne, Q.head hne ∈ X) → (∀ hne, Q.getLast hne ∈ Y) → Q.length ≤ P.length) := by
  classical
  let Good (L : ℕ) : Prop :=
    ∃ P : List V, SimplePath H P ∧
      (∀ hne, P.head hne ∈ X) ∧ (∀ hne, P.getLast hne ∈ Y) ∧ P.length = L
  let S_len : Finset ℕ := (Finset.Icc 1 (Fintype.card V)).filter Good
  rcases hex with ⟨P₀, hP₀, hh₀, hl₀, hm₀⟩
  have hP₀_le : P₀.length ≤ Fintype.card V := hP₀.nodup.length_le_card
  have hP₀_pos : 1 ≤ P₀.length := List.length_pos_iff.2 hP₀.nonempty
  have hP₀_mem : P₀.length ∈ S_len :=
    Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hP₀_pos, hP₀_le⟩, P₀, hP₀, hh₀, hl₀, rfl⟩
  let L_max := S_len.max' ⟨P₀.length, hP₀_mem⟩
  have hL_mem : L_max ∈ S_len := Finset.max'_mem S_len ⟨P₀.length, hP₀_mem⟩
  rcases (Finset.mem_filter.1 hL_mem).2 with ⟨P, hP, hh, hl, hPlen⟩
  have hm_le : m₀ ≤ P.length := by
    rw [hPlen]
    exact le_trans hm₀ (Finset.le_max' S_len P₀.length hP₀_mem)
  refine ⟨P, hP, hh, hl, hm_le, fun Q hQ hQh hQl => ?_⟩
  have hQ_mem : Q.length ∈ S_len :=
    Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨List.length_pos_iff.2 hQ.nonempty,
      hQ.nodup.length_le_card⟩, Q, hQ, hQh, hQl, rfl⟩
  rw [hPlen]
  exact Finset.le_max' S_len Q.length hQ_mem

end TwoConnectedAndMaximal

section UnifiedKopylovPathLemma

variable {V : Type*} [Fintype V] [DecidableEq V]

/--
**Unified Kopylov Path-Cycle Contradiction Lemma:**
In a `2`-connected graph `H` with no cycle of length `≥ m` (`4 ≤ m`), no simple path `P` of length
`≥ m` can have `P[0]` adjacent to `≥ 2` internal vertices of `P`, `P[P.length - 1]` adjacent to
`≥ 2` internal vertices of `P`, and the sum of those internal neighbor counts `≥ m`.
-/
theorem unified_kopylov_path_contradiction {H : SimpleGraph V} [DecidableRel H.Adj]
    (h2c : IsTwoConnected H) {m : ℕ} (hm4 : 4 ≤ m)
    (hfree : ∀ l ∈ cycleLengths H, l < m)
    {P : List V} (hP : SimplePath H P) (hPlen : m ≤ P.length) :
    let A_idx := (Finset.Icc 1 (P.length - 2)).filter
      (fun j => if hj : j < P.length then H.Adj (P[0]'(by omega)) (P[j]'hj) else False)
    let B_idx := (Finset.Icc 1 (P.length - 2)).filter
      (fun i => if hi : i < P.length then H.Adj (P[P.length - 1]'(by omega)) (P[i]'hi) else False)
    ¬ (2 ≤ A_idx.card ∧ 2 ≤ B_idx.card ∧ m ≤ A_idx.card + B_idx.card) := by
  intro A_idx B_idx ⟨hA2, hB2, hABm⟩
  have hA_mem : ∀ j, j ∈ A_idx ↔ 1 ≤ j ∧ j ≤ P.length - 2 ∧
      ∃ hj : j < P.length, H.Adj (P[0]'(by omega)) (P[j]'hj) := by
    intro j
    simp only [A_idx, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h1, h2⟩, hif⟩
      have hj : j < P.length := by omega
      exact ⟨h1, h2, hj, by simpa [hj] using hif⟩
    · rintro ⟨h1, h2, hj, hadj⟩
      exact ⟨⟨h1, h2⟩, by simp [hj, hadj]⟩
  have hB_mem : ∀ i, i ∈ B_idx ↔ 1 ≤ i ∧ i ≤ P.length - 2 ∧
      ∃ hi : i < P.length, H.Adj (P[P.length - 1]'(by omega)) (P[i]'hi) := by
    intro i
    simp only [B_idx, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h1, h2⟩, hif⟩
      have hi : i < P.length := by omega
      exact ⟨h1, h2, hi, by simpa [hi] using hif⟩
    · rintro ⟨h1, h2, hi, hadj⟩
      exact ⟨⟨h1, h2⟩, by simp [hi, hadj]⟩
  -- Bound `j ≤ m - 2` for `j ∈ A_idx` and `P.length + 1 - m ≤ i` for `i ∈ B_idx`.
  have hA_ub : ∀ j ∈ A_idx, j ≤ m - 2 := by
    intro j hj
    rcases (hA_mem j).1 hj with ⟨hj1, hj2, hj_lt, hadj⟩
    by_contra hgt
    have hjm : m - 1 ≤ j := by omega
    let cyc := P.take (j + 1)
    have hcp : SimplePath H cyc := hP.take (by omega)
    have hclen : cyc.length = j + 1 := by simp [cyc]; omega
    have hcyc : SimpleCycle H cyc := by
      refine ⟨by omega, hcp.nodup, hcp.chain, fun hne => ?_⟩
      rw [List.getLast_eq_getElem, List.head_eq_getElem]
      have h0 : cyc[0]'(by omega) = P[0]'(by omega) := by simp [cyc]
      have hl : cyc[cyc.length - 1]'(by omega) = P[j]'hj_lt := by simp [cyc, hclen]
      rw [hl, h0]
      exact hadj.symm
    have := hfree _ hcyc.mem_cycleLengths
    omega
  have hB_lb : ∀ i ∈ B_idx, P.length + 1 - m ≤ i := by
    intro i hi
    rcases (hB_mem i).1 hi with ⟨hi1, hi2, hi_lt, hadj⟩
    by_contra hlt
    let cyc := P.drop i
    have hcp : SimplePath H cyc := hP.drop hi_lt
    have hclen : cyc.length = P.length - i := by simp [cyc]
    have hcyc : SimpleCycle H cyc := by
      refine ⟨by omega, hcp.nodup, hcp.chain, fun hne => ?_⟩
      rw [List.getLast_eq_getElem, List.head_eq_getElem]
      have h0 : cyc[0]'(by omega) = P[i]'hi_lt := by simp [cyc]
      have hl : cyc[cyc.length - 1]'(by omega) = P[P.length - 1]'(by omega) := by
        simp [cyc, hclen]
        congr 1; omega
      rw [hl, h0]
      exact hadj
    have := hfree _ hcyc.mem_cycleLengths
    omega
  have hA_ne : A_idx.Nonempty := Finset.card_pos.1 (by omega)
  have hB_ne : B_idx.Nonempty := Finset.card_pos.1 (by omega)
  let a := A_idx.max' hA_ne
  let b := B_idx.min' hB_ne
  have ha_mem : a ∈ A_idx := Finset.max'_mem A_idx hA_ne
  have hb_mem : b ∈ B_idx := Finset.min'_mem B_idx hB_ne
  have ha_ge : A_idx.card ≤ a := by
    have hsub : A_idx ⊆ Finset.Icc 1 a := fun j hj =>
      Finset.mem_Icc.2 ⟨((hA_mem j).1 hj).1, Finset.le_max' A_idx j hj⟩
    have := Finset.card_le_card hsub
    simpa using this
  have hb_le : b + B_idx.card ≤ P.length - 1 := by
    have hsub : B_idx ⊆ Finset.Icc b (P.length - 2) := fun i hi =>
      Finset.mem_Icc.2 ⟨Finset.min'_le B_idx i hi, ((hB_mem i).1 hi).2.1⟩
    have := Finset.card_le_card hsub
    rw [Nat.card_Icc] at this
    omega
  -- Split on `b < a` vs `a ≤ b`:
  by_cases hba : b < a
  · -- Case I (`b < a`): 4-line pigeonhole argument!
    let d := P.length + 1 - m
    let B₁ := B_idx.filter (· < a)
    let B₂ := B_idx.filter (a ≤ ·)
    have hB_union : B₁ ∪ B₂ = B_idx := by
      ext i
      by_cases hlt : i < a <;> simp [B₁, B₂, hlt, Nat.le_of_not_lt]
    have hB_disj : Disjoint B₁ B₂ := by
      rw [Finset.disjoint_left]; intro i h1 h2
      simp only [B₁, B₂, Finset.mem_filter] at h1 h2; omega
    have hB_card : B₁.card + B₂.card = B_idx.card := by
      rw [← Finset.card_union_of_disjoint hB_disj, hB_union]
    have hb_in_B₁ : b ∈ B₁ := Finset.mem_filter.2 ⟨hb_mem, hba⟩
    let b_star := B₁.max' ⟨b, hb_in_B₁⟩
    have hbs_mem_B₁ : b_star ∈ B₁ := Finset.max'_mem B₁ ⟨b, hb_in_B₁⟩
    have hbs_B : b_star ∈ B_idx := (Finset.mem_filter.1 hbs_mem_B₁).1
    have hbs_lt_a : b_star < a := (Finset.mem_filter.1 hbs_mem_B₁).2
    -- Helper: for any `i ∈ B_idx` and `j ∈ A_idx` with `i < j`, we cannot have `j - i ≤ d`!
    have hno_cross : ∀ i ∈ B_idx, ∀ j ∈ A_idx, i < j → d + 1 ≤ j - i := by
      intro i hi j hj hij
      by_contra hshort
      rcases (hB_mem i).1 hi with ⟨hi1, _, hi_lt, hadj_i⟩
      rcases (hA_mem j).1 hj with ⟨_, hj2, hj_lt, hadj_j⟩
      -- Build cycle `P[0 .. i] ++ (P[j .. L]).reverse` of length `(i + 1) + (P.length - j) ≥ m`!
      let pL := P.take (i + 1)
      let pR := (P.drop j).reverse
      have hpL : SimplePath H pL := hP.take (by omega)
      have hpR : SimplePath H pR := (hP.drop hj_lt).reverse
      have hpL_len : pL.length = i + 1 := by simp [pL]; omega
      have hpR_len : pR.length = P.length - j := by simp [pR]
      have hdisj_LR : pL.Disjoint pR := by
        rw [List.disjoint_left]
        intro x hxL hxR
        rw [List.mem_reverse] at hxR
        rcases List.mem_iff_getElem.1 hxL with ⟨r, hr, rfl⟩
        rcases List.mem_iff_getElem.1 hxR with ⟨s, hs, heq⟩
        have h1 : pL[r]'hr = P[r]'(by omega) := by simp [pL]
        have h2 : (P.drop j)[s]'hs = P[j + s]'(by simp at hs; omega) := by simp
        rw [h1, h2] at heq
        have := (List.Nodup.getElem_inj_iff hP.nodup (i := r) (j := j + s)
          (hi := by omega) (hj := by simp at hs; omega)).1 heq.symm
        simp [hpL_len] at hr
        omega
      have hadj_mid : H.Adj (pL.getLast hpL.nonempty) (pR.head hpR.nonempty) := by
        rw [List.getLast_eq_getElem, List.head_reverse, List.getLast_eq_getElem]
        have h1 : pL[pL.length - 1]'(by omega) = P[i]'hi_lt := by simp [pL, hpL_len]
        have h2 : (P.drop j)[(P.drop j).length - 1]'(by simp; omega) = P[P.length - 1]'(by omega) := by
          simp; congr 1; omega
        rw [h1, h2]
        exact hadj_i.symm
      let cyc := pL ++ pR
      have hcp : SimplePath H cyc := hpL.append_adj hpR hdisj_LR hadj_mid
      have hcyc : SimpleCycle H cyc := by
        refine ⟨by simp [cyc, hpL_len, hpR_len]; omega, hcp.nodup, hcp.chain, fun _ => ?_⟩
        rw [List.getLast_append_of_ne_nil _ hpR.nonempty, List.head_append_of_ne_nil hpL.nonempty]
        rw [List.getLast_reverse, List.head_eq_getElem, List.head_eq_getElem]
        have h1 : (P.drop j)[0]'(by simp; omega) = P[j]'hj_lt := by simp
        have h2 : pL[0]'(by omega) = P[0]'(by omega) := by simp [pL]
        rw [h1, h2]
        exact hadj_j.symm
      have := hfree _ hcyc.mem_cycleLengths
      simp [cyc, hpL_len, hpR_len] at this
      omega
    have hbs_gap : d + 1 ≤ a - b_star := hno_cross b_star hbs_B a ha_mem hbs_lt_a
    -- Inside `Finset.Icc 1 a` (size `a`), the three sets `A_idx`, `S₁ = (B₁.erase b_star).image (· + 1)`,
    -- and `S₂ = Finset.Icc (b_star + 1) (b_star + d)` are pairwise disjoint!
    let S₁ := (B₁.erase b_star).image (· + 1)
    let S₂ := Finset.Icc (b_star + 1) (b_star + d)
    have hA_sub : A_idx ⊆ Finset.Icc 1 a := fun j hj =>
      Finset.mem_Icc.2 ⟨((hA_mem j).1 hj).1, Finset.le_max' A_idx j hj⟩
    have hS₁_sub : S₁ ⊆ Finset.Icc 1 a := by
      intro x hx
      rcases Finset.mem_image.1 hx with ⟨i, hi, rfl⟩
      have hi_ne : i ≠ b_star := (Finset.mem_erase.1 hi).1
      have hi_B₁ : i ∈ B₁ := (Finset.mem_erase.1 hi).2
      have hi_le : i ≤ b_star := Finset.le_max' B₁ i hi_B₁
      exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
    have hS₂_sub : S₂ ⊆ Finset.Icc 1 a := by
      intro x hx
      rw [Finset.mem_Icc] at hx ⊢
      omega
    have hAS₁ : Disjoint A_idx S₁ := by
      rw [Finset.disjoint_left]
      intro j hjA hjS₁
      rcases Finset.mem_image.1 hjS₁ with ⟨i, hi, rfl⟩
      have hiB : i ∈ B_idx := (Finset.mem_filter.1 (Finset.mem_erase.1 hi).2).1
      have := hno_cross i hiB (i + 1) hjA (by omega)
      omega
    have hAS₂ : Disjoint A_idx S₂ := by
      rw [Finset.disjoint_left]
      intro j hjA hjS₂
      rw [Finset.mem_Icc] at hjS₂
      have := hno_cross b_star hbs_B j hjA (by omega)
      omega
    have hS₁S₂ : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      rcases Finset.mem_image.1 hx₁ with ⟨i, hi, rfl⟩
      have hi_ne : i ≠ b_star := (Finset.mem_erase.1 hi).1
      have hi_le : i ≤ b_star := Finset.le_max' B₁ i (Finset.mem_erase.1 hi).2
      rw [Finset.mem_Icc] at hx₂
      omega
    have hS₁_card : S₁.card = B₁.card - 1 := by
      rw [Finset.card_image_of_injective _ (fun x y h => by omega), Finset.card_erase_of_mem hbs_mem_B₁]
    have hS₂_card : S₂.card = d := by
      simp [S₂]
    have hsum_a : A_idx.card + (B₁.card - 1) + d ≤ a := by
      have hu_sub : (A_idx ∪ S₁) ∪ S₂ ⊆ Finset.Icc 1 a :=
        Finset.union_subset (Finset.union_subset hA_sub hS₁_sub) hS₂_sub
      have hcard_u : ((A_idx ∪ S₁) ∪ S₂).card = A_idx.card + S₁.card + S₂.card := by
        rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.2 ⟨hAS₂, hS₁S₂⟩),
          Finset.card_union_of_disjoint hAS₁]
      have hle := Finset.card_le_card hu_sub
      rw [hcard_u, hS₁_card, hS₂_card, Nat.card_Icc] at hle
      omega
    have hB₂_card : B₂.card ≤ P.length - 1 - a := by
      have hsub2 : B₂ ⊆ Finset.Icc a (P.length - 2) := fun i hi =>
        Finset.mem_Icc.2 ⟨(Finset.mem_filter.1 hi).2, ((hB_mem i).1 (Finset.mem_filter.1 hi).1).2.1⟩
      have hle := Finset.card_le_card hsub2
      rw [Nat.card_Icc] at hle
      omega
    have hB₁_pos : 1 ≤ B₁.card := Finset.card_pos.2 ⟨b, hb_in_B₁⟩
    have ha_ub_P : a ≤ P.length - 2 := ((hA_mem a).1 ha_mem).2.1
    dsimp only [d] at hsum_a ⊢
    omega

  · -- Case II (`a ≤ b`): apply Two-Path Spine Stepping + Four-Piece Cycle Assembly!
    have hab : a ≤ b := Nat.le_of_not_lt hba
    have hb_lt1 : b + 1 < P.length := by omega
    let S : Finset V := (Finset.range (a + 1)).image
      (fun k => if hk : k < P.length then P[k]'hk else P[0]'(by omega))
    let T : Finset V := (Finset.Icc b (P.length - 1)).image
      (fun k => if hk : k < P.length then P[k]'hk else P[0]'(by omega))
    have hmem_S : ∀ z, z ∈ S ↔ ∃ k : ℕ, ∃ hk : k < P.length, k ≤ a ∧ P[k]'hk = z := by
      intro z
      simp only [S, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨k, hk_lt, hif⟩
        have hk : k < P.length := by omega
        exact ⟨k, hk, by omega, by simpa [hk] using hif⟩
      · rintro ⟨k, hk, hka, rfl⟩
        exact ⟨k, by omega, by simp [hk]⟩
    have hmem_T : ∀ z, z ∈ T ↔ ∃ k : ℕ, ∃ hk : k < P.length, b ≤ k ∧ P[k]'hk = z := by
      intro z
      simp only [T, Finset.mem_image, Finset.mem_Icc]
      constructor
      · rintro ⟨k, ⟨hbk, hk2⟩, hif⟩
        have hk : k < P.length := by omega
        exact ⟨k, hk, hbk, by simpa [hk] using hif⟩
      · rintro ⟨k, hk, hbk, rfl⟩
        exact ⟨k, ⟨hbk, by omega⟩, by simp [hk]⟩
    -- Notice `a = b` (`S ∩ T = {P[a]}`) vs `a < b` (`Disjoint S T`):
    -- Wait: if `a = b`, we don't even need `assemble_four_piece_cycle` (just ONE bypass path avoiding `P[a]`!),
    -- OR we can handle `a = b` directly in 15 lines and `a < b` via `assemble_four_piece_cycle`!
    -- Wait: let's check BOTH!
    -- First build our left internal path builder (for ANY `α < a`, produces `L_S` in `S` from `P[α]` to `P[a]`
    -- of length `≥ A_idx.card + 1`) and right internal path builder (for ANY `β` with `b < β < P.length`,
    -- produces `L_T` in `T` from `P[b]` to `P[β]` of length `≥ B_idx.card + 1`)!
    have build_LS : ∀ (α : ℕ) (hα_lt : α < a),
        ∃ L_S : List V, SimplePath H L_S ∧ A_idx.card + 1 ≤ L_S.length ∧
          (∀ hne, L_S.head hne = P[α]'(by omega)) ∧
          (∀ hne, L_S.getLast hne = P[a]'(by omega)) ∧
          (∀ z ∈ L_S, z ∈ S) := by
      intro α hα_lt
      by_cases hα0 : α = 0
      · subst hα0
        obtain ⟨hsl, hsl_len, hsl_h, hsl_l, hsl_m⟩ :=
          simplePath_slice (G := H) hP (Nat.zero_le a) (by omega)
        refine ⟨(P.drop 0).take (a - 0 + 1), hsl, by omega, hsl_h, hsl_l, ?_⟩
        intro z hz
        rcases (hsl_m z).1 hz with ⟨k, hk, _, hka, rfl⟩
        exact (hmem_S _).2 ⟨k, hk, hka, rfl⟩
      · -- `1 ≤ α < a`: let `j₀ = (A_idx.filter (α < ·)).min'`, take `(P[0..α]).reverse ++ P[j₀..a]`!
        let A_hi := A_idx.filter (α < ·)
        have ha_hi : a ∈ A_hi := Finset.mem_filter.2 ⟨ha_mem, hα_lt⟩
        let j₀ := A_hi.min' ⟨a, ha_hi⟩
        have hj₀_hi : j₀ ∈ A_hi := Finset.min'_mem A_hi ⟨a, ha_hi⟩
        have hj₀_A : j₀ ∈ A_idx := (Finset.mem_filter.1 hj₀_hi).1
        have hα_j₀ : α < j₀ := (Finset.mem_filter.1 hj₀_hi).2
        have hj₀_a : j₀ ≤ a := Finset.le_max' A_idx j₀ hj₀_A
        rcases (hA_mem j₀).1 hj₀_A with ⟨_, _, hj₀_lt, hadj_j₀⟩
        obtain ⟨hp1, hp1_len, hp1_h, hp1_l, hp1_m⟩ :=
          simplePath_slice (G := H) hP (Nat.zero_le α) (by omega)
        obtain ⟨hp2, hp2_len, hp2_h, hp2_l, hp2_m⟩ :=
          simplePath_slice (G := H) hP hj₀_a (by omega)
        let s1 := ((P.drop 0).take (α - 0 + 1)).reverse
        let s2 := (P.drop j₀).take (a - j₀ + 1)
        have hs1 : SimplePath H s1 := hp1.reverse
        have hdisj_12 : s1.Disjoint s2 := by
          rw [List.disjoint_left]
          intro z hz1 hz2
          rw [List.mem_reverse] at hz1
          rcases (hp1_m z).1 hz1 with ⟨k₁, hk₁, _, hk₁α, rfl⟩
          rcases (hp2_m _).1 hz2 with ⟨k₂, hk₂, hjk₂, _, heq⟩
          have := (List.Nodup.getElem_inj_iff hP.nodup (i := k₁) (j := k₂) (hi := hk₁) (hj := hk₂)).1 heq.symm
          omega
        have hadj_12 : H.Adj (s1.getLast hs1.nonempty) (s2.head hp2.nonempty) := by
          rw [List.getLast_reverse, hp1_h hp1.nonempty, hp2_h hp2.nonempty]
          exact hadj_j₀
        let L_S := s1 ++ s2
        have hLS : SimplePath H L_S := hs1.append_adj hp2 hdisj_12 hadj_12
        -- Every `r ∈ A_idx` satisfies either `r ≤ α` (`P[r] ∈ s1`) or `j₀ ≤ r ≤ a` (`P[r] ∈ s2`), plus `P[0] ∈ s1`!
        have hcard_bound : A_idx.card + 1 ≤ L_S.length := by
          let idxSet : Finset ℕ := insert 0 A_idx
          have h0_not : 0 ∉ A_idx := fun h => by have := ((hA_mem 0).1 h).1; omega
          have hidx_card : idxSet.card = A_idx.card + 1 := Finset.card_insert_of_notMem h0_not
          let fP : ℕ → V := fun r => if hr : r < P.length then P[r]'hr else P[0]'(by omega)
          have hinj_on : Set.InjOn fP (idxSet : Set ℕ) := by
            intro r₁ hr₁ r₂ hr₂ heq
            have h1 : r₁ < P.length := by
              rcases Finset.mem_insert.1 hr₁ with rfl | hA
              · omega
              · have := ((hA_mem r₁).1 hA).2.1; omega
            have h2 : r₂ < P.length := by
              rcases Finset.mem_insert.1 hr₂ with rfl | hA
              · omega
              · have := ((hA_mem r₂).1 hA).2.1; omega
            simp only [fP, h1, h2, ↓reduceDIte] at heq
            exact (List.Nodup.getElem_inj_iff hP.nodup (i := r₁) (j := r₂) (hi := h1) (hj := h2)).1 heq
          have himg_sub : idxSet.image fP ⊆ L_S.toFinset := by
            intro z hz
            rcases Finset.mem_image.1 hz with ⟨r, hr, rfl⟩
            rw [List.mem_toFinset, List.mem_append]
            rcases Finset.mem_insert.1 hr with rfl | hrA
            · left
              have h0_lt : 0 < P.length := by omega
              simp only [fP, h0_lt, ↓reduceDIte, s1, List.mem_reverse]
              exact (hp1_m _).2 ⟨0, h0_lt, le_refl 0, Nat.zero_le α, rfl⟩
            · have hr_lt : r < P.length := by have := ((hA_mem r).1 hrA).2.1; omega
              simp only [fP, hr_lt, ↓reduceDIte]
              by_cases hrα : r ≤ α
              · left
                rw [List.mem_reverse]
                exact (hp1_m _).2 ⟨r, hr_lt, Nat.zero_le r, hrα, rfl⟩
              · right
                have hjr : j₀ ≤ r := Finset.min'_le A_hi r (Finset.mem_filter.2 ⟨hrA, by omega⟩)
                have hra : r ≤ a := Finset.le_max' A_idx r hrA
                exact (hp2_m _).2 ⟨r, hr_lt, hjr, hra, rfl⟩
          rw [← hidx_card, ← Finset.card_image_of_injOn hinj_on, ← List.toFinset_card_of_nodup hLS.nodup]
          exact Finset.card_le_card himg_sub
        refine ⟨L_S, hLS, hcard_bound, ?_, ?_, ?_⟩
        · intro _; rw [List.head_append_of_ne_nil hs1.nonempty, List.head_reverse, hp1_l hp1.nonempty]
        · intro _; rw [List.getLast_append_of_ne_nil _ hp2.nonempty, hp2_l hp2.nonempty]
        · intro z hz
          rw [List.mem_append] at hz
          rcases hz with hz1 | hz2
          · rw [List.mem_reverse] at hz1
            rcases (hp1_m z).1 hz1 with ⟨k, hk, _, hka, rfl⟩
            exact (hmem_S _).2 ⟨k, hk, by omega, rfl⟩
          · rcases (hp2_m z).1 hz2 with ⟨k, hk, _, hka, rfl⟩
            exact (hmem_S _).2 ⟨k, hk, hka, rfl⟩

    have build_LT : ∀ (β : ℕ) (hβ_lo : b < β) (hβ_lt : β < P.length),
        ∃ L_T : List V, SimplePath H L_T ∧ B_idx.card + 1 ≤ L_T.length ∧
          (∀ hne, L_T.head hne = P[b]'(by omega)) ∧
          (∀ hne, L_T.getLast hne = P[β]'hβ_lt) ∧
          (∀ z ∈ L_T, z ∈ T) := by
      intro β hβ_lo hβ_lt
      by_cases hβL : β = P.length - 1
      · subst hβL
        obtain ⟨hsl, hsl_len, hsl_h, hsl_l, hsl_m⟩ :=
          simplePath_slice (G := H) hP (by omega : b ≤ P.length - 1) (by omega)
        refine ⟨(P.drop b).take (P.length - 1 - b + 1), hsl, by omega, hsl_h, hsl_l, ?_⟩
        intro z hz
        rcases (hsl_m z).1 hz with ⟨k, hk, hbk, _, rfl⟩
        exact (hmem_T _).2 ⟨k, hk, hbk, rfl⟩
      · let B_lo := B_idx.filter (· < β)
        have hb_lo : b ∈ B_lo := Finset.mem_filter.2 ⟨hb_mem, hβ_lo⟩
        let i₀ := B_lo.max' ⟨b, hb_lo⟩
        have hi₀_lo : i₀ ∈ B_lo := Finset.max'_mem B_lo ⟨b, hb_lo⟩
        have hi₀_B : i₀ ∈ B_idx := (Finset.mem_filter.1 hi₀_lo).1
        have hi₀_β : i₀ < β := (Finset.mem_filter.1 hi₀_lo).2
        have hb_i₀ : b ≤ i₀ := Finset.min'_le B_idx i₀ hi₀_B
        rcases (hB_mem i₀).1 hi₀_B with ⟨_, _, hi₀_lt, hadj_i₀⟩
        obtain ⟨hp1, _, hp1_h, hp1_l, hp1_m⟩ :=
          simplePath_slice (G := H) hP hb_i₀ hi₀_lt
        obtain ⟨hp2, _, hp2_h, hp2_l, hp2_m⟩ :=
          simplePath_slice (G := H) hP (by omega : β ≤ P.length - 1) (by omega)
        let t1 := (P.drop b).take (i₀ - b + 1)
        let t2 := ((P.drop β).take (P.length - 1 - β + 1)).reverse
        have ht2 : SimplePath H t2 := hp2.reverse
        have hdisj_12 : t1.Disjoint t2 := by
          rw [List.disjoint_left]
          intro z hz1 hz2
          rw [List.mem_reverse] at hz2
          rcases (hp1_m z).1 hz1 with ⟨k₁, hk₁, _, hk₁i, rfl⟩
          rcases (hp2_m _).1 hz2 with ⟨k₂, hk₂, hβk₂, _, heq⟩
          have := (List.Nodup.getElem_inj_iff hP.nodup (i := k₁) (j := k₂) (hi := hk₁) (hj := hk₂)).1 heq.symm
          omega
        have hadj_12 : H.Adj (t1.getLast hp1.nonempty) (t2.head ht2.nonempty) := by
          rw [hp1_l hp1.nonempty, List.head_reverse, hp2_l hp2.nonempty]
          exact hadj_i₀.symm
        let L_T := t1 ++ t2
        have hLT : SimplePath H L_T := hp1.append_adj ht2 hdisj_12 hadj_12
        have hcard_bound : B_idx.card + 1 ≤ L_T.length := by
          let idxSet : Finset ℕ := insert (P.length - 1) B_idx
          have hL_not : (P.length - 1) ∉ B_idx := fun h => by have := ((hB_mem _).1 h).2.1; omega
          have hidx_card : idxSet.card = B_idx.card + 1 := Finset.card_insert_of_notMem hL_not
          let fP : ℕ → V := fun r => if hr : r < P.length then P[r]'hr else P[0]'(by omega)
          have hinj_on : Set.InjOn fP (idxSet : Set ℕ) := by
            intro r₁ hr₁ r₂ hr₂ heq
            have h1 : r₁ < P.length := by
              rcases Finset.mem_insert.1 hr₁ with rfl | hB
              · omega
              · have := ((hB_mem r₁).1 hB).2.1; omega
            have h2 : r₂ < P.length := by
              rcases Finset.mem_insert.1 hr₂ with rfl | hB
              · omega
              · have := ((hB_mem r₂).1 hB).2.1; omega
            simp only [fP, h1, h2, ↓reduceDIte] at heq
            exact (List.Nodup.getElem_inj_iff hP.nodup (i := r₁) (j := r₂) (hi := h1) (hj := h2)).1 heq
          have himg_sub : idxSet.image fP ⊆ L_T.toFinset := by
            intro z hz
            rcases Finset.mem_image.1 hz with ⟨r, hr, rfl⟩
            rw [List.mem_toFinset, List.mem_append]
            rcases Finset.mem_insert.1 hr with rfl | hrB
            · right
              have hL_lt : P.length - 1 < P.length := by omega
              simp only [fP, hL_lt, ↓reduceDIte, t2, List.mem_reverse]
              exact (hp2_m _).2 ⟨P.length - 1, hL_lt, by omega, le_rfl, rfl⟩
            · have hr_lt : r < P.length := by have := ((hB_mem r).1 hrB).2.1; omega
              simp only [fP, hr_lt, ↓reduceDIte]
              by_cases hrβ : β ≤ r
              · right
                rw [List.mem_reverse]
                exact (hp2_m _).2 ⟨r, hr_lt, hrβ, by omega, rfl⟩
              · left
                have hri : r ≤ i₀ := Finset.le_max' B_lo r (Finset.mem_filter.2 ⟨hrB, by omega⟩)
                have hbr : b ≤ r := Finset.min'_le B_idx r hrB
                exact (hp1_m _).2 ⟨r, hr_lt, hbr, hri, rfl⟩
          rw [← hidx_card, ← Finset.card_image_of_injOn hinj_on, ← List.toFinset_card_of_nodup hLT.nodup]
          exact Finset.card_le_card himg_sub
        refine ⟨L_T, hLT, hcard_bound, ?_, ?_, ?_⟩
        · intro _; rw [List.head_append_of_ne_nil hp1.nonempty, hp1_h hp1.nonempty]
        · intro _; rw [List.getLast_append_of_ne_nil _ ht2.nonempty, List.getLast_reverse, hp2_h hp2.nonempty]
        · intro z hz
          rw [List.mem_append] at hz
          rcases hz with hz1 | hz2
          · rcases (hp1_m z).1 hz1 with ⟨k, hk, hbk, _, rfl⟩
            exact (hmem_T _).2 ⟨k, hk, hbk, rfl⟩
          · rw [List.mem_reverse] at hz2
            rcases (hp2_m z).1 hz2 with ⟨k, hk, hβk, _, rfl⟩
            exact (hmem_T _).2 ⟨k, hk, by omega, rfl⟩

    -- Apply `exists_two_disjoint_paths_along_spine`:
    have haS : P[a]'(by omega) ∈ S := (hmem_S _).2 ⟨a, by omega, le_rfl, rfl⟩
    have hPS_disj : ∀ k : ℕ, (hk : k < P.length) → a < k → P[k]'hk ∉ S := by
      intro k hk hak hmem
      rcases (hmem_S _).1 hmem with ⟨k', hk', hk'a, heq⟩
      have := (List.Nodup.getElem_inj_iff hP.nodup (i := k') (j := k) (hi := hk') (hj := hk)).1 heq
      omega
    have hcut : ∀ q : ℕ, (hq_lo : a ≤ q) → (hq_hi : q ≤ b) →
        ∃ (w : List V) (hw : SimplePath H w) (k : ℕ) (hk : k < P.length),
          w.head hw.nonempty ∈ S.erase (P[q]'(by omega)) ∧
          q < k ∧ w.getLast hw.nonempty = P[k]'hk ∧ P[q]'(by omega) ∉ w := by
      intro q hq_lo hq_hi
      have h0_ne_q : P[0]'(by omega) ≠ P[q]'(by omega) :=
        (List.Nodup.getElem_inj_iff hP.nodup (i := 0) (j := q) (hi := by omega) (hj := by omega)).not.2 (by omega)
      have hL_ne_q : P[P.length - 1]'(by omega) ≠ P[q]'(by omega) :=
        (List.Nodup.getElem_inj_iff hP.nodup (i := P.length - 1) (j := q) (hi := by omega) (hj := by omega)).not.2 (by omega)
      obtain ⟨w, hw, hh, hl, hnot⟩ := h2c.2 (P[q]'(by omega)) (P[0]'(by omega)) (P[P.length - 1]'(by omega)) h0_ne_q hL_ne_q
      refine ⟨w, hw, P.length - 1, by omega, ?_, by omega, hl hw.nonempty, hnot⟩
      rw [hh hw.nonempty]
      exact Finset.mem_erase.2 ⟨h0_ne_q, (hmem_S _).2 ⟨0, by omega, by omega, rfl⟩⟩
    obtain ⟨u, β, hβ_lt, R_b, R_β, hRb, hRβ, huS, hbβ, hR_disj, hheads, hRb_last, hRβ_last,
      hRb_S, hRβ_S, hRb_P, hRβ_P⟩ :=
      exists_two_disjoint_paths_along_spine (G := H) hP hab hb_lt1 haS hPS_disj hcut
    rcases (hmem_S u).1 (Finset.mem_of_mem_erase huS) with ⟨α, hα_P, hα_le, hPα⟩
    have hα_lt : α < a := by
      by_contra hge
      have heq : α = a := by omega
      subst heq
      exact (Finset.mem_erase.1 huS).1 hPα.symm
    obtain ⟨L_S, hLS, hLS_card, hLS_h_fn, hLS_l, hLS_sub⟩ := build_LS α hα_lt
    have hLS_h : L_S.head hLS.nonempty = P[α]'(by omega) := hLS_h_fn hLS.nonempty
    obtain ⟨L_T, hLT, hLT_card, hLT_h_fn, hLT_l, hLT_sub⟩ := build_LT β hbβ hβ_lt
    have hLT_h : L_T.head hLT.nonempty = P[b]'(by omega) := hLT_h_fn hLT.nonempty
    -- Subcase II.1: `a < b` (`Disjoint S T` — apply `assemble_four_piece_cycle` directly!)
    by_cases hab_lt : a < b
    · have hST : Disjoint S T := by
        rw [Finset.disjoint_left]
        intro z hzS hzT
        rcases (hmem_S z).1 hzS with ⟨k₁, hk₁, hk₁a, rfl⟩
        rcases (hmem_T _).1 hzT with ⟨k₂, hk₂, hbk₂, heq⟩
        have := (List.Nodup.getElem_inj_iff hP.nodup (i := k₁) (j := k₂) (hi := hk₁) (hj := hk₂)).1 heq.symm
        omega
      obtain ⟨cyc, hcyc, hcyc_len⟩ :=
        assemble_four_piece_cycle (G := H) hST hLS (by omega)
          (hLS_h.trans hPα) (hLS_l hLS.nonempty) hLS_sub
          hLT (by omega) hLT_h (hLT_l hLT.nonempty) hLT_sub
          hRb hRβ hR_disj hheads hRb_last hRβ_last hRb_S hRβ_S
          (fun z hz hzT => by
            rcases (hmem_T z).1 hzT with ⟨k, hk, hbk, rfl⟩
            have hkb := hRb_P k hk hbk hz
            subst hkb; rfl)
          (fun z hz hzT => by
            rcases (hmem_T z).1 hzT with ⟨k, hk, hbk, rfl⟩
            have hkβ := hRβ_P k hk hbk hz
            subst hkβ; rfl)
      have := hfree _ hcyc.mem_cycleLengths
      omega
    · -- Subcase II.2: `a = b`! Then `R_b.head = R_b.getLast = P[a]` (`R_b` is `[P[a]]`!), so
      -- `R_β` starts at `u = P[α]` and ends at `P[β]`, avoiding `P[a]` (`a < β`)!
      -- Splice `L_S` (`u → P[a]`), `L_T` (`P[a] → P[β]`), and `R_β.reverse` (`P[β] → u`)!
      have hab_eq : a = b := by omega
      have hPa_eq_Pb : P[a]'(by omega) = P[b]'(by omega) := by congr 1
      have hRb_head_pa : R_b.head hRb.nonempty = P[a]'(by omega) := by
        have hPaS : P[a]'(by omega) ∈ S := haS
        have hPa_in_Rb : P[a]'(by omega) ∈ R_b := by
          rw [hPa_eq_Pb, ← hRb_last]
          exact List.getLast_mem hRb.nonempty
        exact (hRb_S _ hPa_in_Rb hPaS).symm
      have hRβ_head_u : R_β.head hRβ.nonempty = u := by
        rcases hheads with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact h2
        · exfalso
          exact (Finset.mem_erase.1 huS).1 (h1.symm.trans hRb_head_pa)
      -- `L_S` (`u → P[a]`) and `L_T` (`P[a] → P[β]`) overlap ONLY at `P[a]`!
      have hdisj_ST_a : L_S.dropLast.Disjoint L_T := by
        rw [List.disjoint_left]
        intro z hzS hzT
        have hz_in_S : z ∈ S := hLS_sub z (List.dropLast_sublist _ |>.subset hzS)
        have hz_in_T : z ∈ T := hLT_sub z hzT
        rcases (hmem_S z).1 hz_in_S with ⟨k₁, hk₁, hk₁a, rfl⟩
        rcases (hmem_T _).1 hz_in_T with ⟨k₂, hk₂, hbk₂, heq⟩
        have hk_eq := (List.Nodup.getElem_inj_iff hP.nodup (i := k₁) (j := k₂) (hi := hk₁) (hj := hk₂)).1 heq.symm
        have hk₁_eq_a : k₁ = a := by omega
        subst hk₁_eq_a
        have hnp := hLS.nodup
        rw [← List.dropLast_append_getLast hLS.nonempty, List.nodup_append] at hnp
        exact hnp.2.2 _ hzS _ (List.mem_singleton_self _) (hLS_l hLS.nonempty).symm
      let P_ST := L_S.dropLast ++ L_T
      have hPST : SimplePath H P_ST := hLS.splice hLT
        (((hLS_l hLS.nonempty).trans hPa_eq_Pb).trans hLT_h.symm) hdisj_ST_a
      have hPST_len : P_ST.length = L_S.length + L_T.length - 1 := by simp [P_ST]; omega
      have hLS_dl_ne : L_S.dropLast ≠ [] := by
        intro h; have := congrArg List.length h; simp at this; omega
      have hPST_head : P_ST.head hPST.nonempty = u := by
        rw [List.head_append_of_ne_nil hLS_dl_ne, List.head_eq_getElem, ← hPα, ← hLS_h, List.head_eq_getElem]
        simp
      have hPST_last : P_ST.getLast hPST.nonempty = P[β]'hβ_lt := by
        rw [List.getLast_append_of_ne_nil _ hLT.nonempty, hLT_l hLT.nonempty]
      -- Now close `P_ST` (`u → P[β]`, length `≥ m + 1`) with `R_β.reverse` (`P[β] → u`)!
      have hRβ_len2 : 2 ≤ R_β.length := by
        by_contra hlt
        have h1 : R_β.length = 1 := by have := List.length_pos_iff.2 hRβ.nonempty; omega
        have heq : u = P[β]'hβ_lt := by
          rw [← hRβ_head_u, ← hRβ_last, List.head_eq_getElem, List.getLast_eq_getElem]
          congr 1; omega
        rw [← hPα] at heq
        have := (List.Nodup.getElem_inj_iff hP.nodup (i := α) (j := β) (hi := hα_P) (hj := hβ_lt)).1 heq
        omega
      let R_rev := R_β.reverse
      have hRrev : SimplePath H R_rev := hRβ.reverse
      have hRrev_head : R_rev.head hRrev.nonempty = P[β]'hβ_lt := by
        simpa [R_rev, List.head_reverse] using hRβ_last
      have hRrev_last : R_rev.getLast hRrev.nonempty = u := by
        simpa [R_rev, List.getLast_reverse] using hRβ_head_u
      let R_tail := R_rev.take (R_rev.length - 1)
      have hRtail : SimplePath H R_tail := hRrev.take (by simp [R_rev]; omega)
      have hRtail_eq : R_tail = R_rev.dropLast := List.dropLast_eq_take.symm
      have hRtail_head : R_tail.head hRtail.nonempty = P[β]'hβ_lt := by
        rw [List.head_eq_getElem, ← hRrev_head, List.head_eq_getElem]
        simp [R_tail]
      have hRtail_not_u : u ∉ R_tail := by
        rw [hRtail_eq]
        have hnp := hRrev.nodup
        rw [← List.dropLast_append_getLast hRrev.nonempty, List.nodup_append] at hnp
        exact fun h => hnp.2.2 u h _ (List.mem_singleton_self _) hRrev_last.symm
      have hdisj_close : P_ST.dropLast.Disjoint R_tail := by
        rw [List.disjoint_left]
        intro z hz_pst hz_rt
        have hz_rβ : z ∈ R_β := List.mem_reverse.1 (hRtail_eq ▸ List.dropLast_sublist _ |>.subset hz_rt)
        have hz_ne_u : z ≠ u := fun h => hRtail_not_u (h ▸ hz_rt)
        have hz_ne_pβ : z ≠ P[β]'hβ_lt := by
          have hnp := hPST.nodup
          rw [← List.dropLast_append_getLast hPST.nonempty, List.nodup_append] at hnp
          exact fun h => hnp.2.2 z hz_pst _ (List.mem_singleton_self _) (h.trans hPST_last.symm)
        have hz_in : z ∈ P_ST := List.dropLast_sublist _ |>.subset hz_pst
        rw [List.mem_append] at hz_in
        rcases hz_in with hz_ls | hz_lt
        · exact hz_ne_u ((hRβ_S z hz_rβ (hLS_sub z (List.dropLast_sublist _ |>.subset hz_ls))).trans hRβ_head_u)
        · rcases (hmem_T z).1 (hLT_sub z hz_lt) with ⟨k, hk, hak, rfl⟩
          have hkβ := hRβ_P k hk hak hz_rβ
          subst hkβ
          exact hz_ne_pβ rfl
      let cyc := P_ST.dropLast ++ R_tail
      have hcp : SimplePath H cyc := hPST.splice hRtail (hPST_last.trans hRtail_head.symm) hdisj_close
      have hPST_dl_ne : P_ST.dropLast ≠ [] := by
        intro h; have := congrArg List.length h; simp [hPST_len] at this; omega
      have hcyc : SimpleCycle H cyc := by
        refine ⟨by simp [cyc, R_tail, R_rev, hPST_len]; omega, hcp.nodup, hcp.chain, fun _ => ?_⟩
        rw [List.getLast_append_of_ne_nil _ hRtail.nonempty,
          List.head_append_of_ne_nil hPST_dl_ne, List.head_eq_getElem]
        simp only [List.getElem_dropLast, ← List.head_eq_getElem hPST.nonempty, hPST_head]
        have hsplit : R_rev = R_tail ++ [u] := by
          rw [hRtail_eq, ← hRrev_last]
          exact (List.dropLast_append_getLast hRrev.nonempty).symm
        have hch := hRrev.chain
        rw [hsplit, adjChain_append] at hch
        simpa using hch.2.2 hRtail.nonempty (List.cons_ne_nil u [])
      have hclen : L_S.length + L_T.length - 1 ≤ cyc.length := by
        simp [cyc, R_tail, R_rev, hPST_len]; omega
      have := hfree _ hcyc.mem_cycleLengths
      omega

end UnifiedKopylovPathLemma

section DisintegrationAndMainBounds

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Number of edges of `H` induced on `U : Finset V`. -/
def edgesIn (H : SimpleGraph V) [DecidableRel H.Adj] (U : Finset V) : ℕ :=
  (H.induce (U : Set V)).edgeFinset.card

/-- Degree of `x` restricted to neighbors inside `U : Finset V`. -/
def degIn (H : SimpleGraph V) [DecidableRel H.Adj] (U : Finset V) (x : V) : ℕ :=
  (U.filter (H.Adj x)).card

omit [DecidableEq V] in
theorem edgesIn_univ (H : SimpleGraph V) [DecidableRel H.Adj] :
    edgesIn H Finset.univ = H.edgeFinset.card := by
  classical
  unfold edgesIn
  let iso : H.induce (↑(Finset.univ : Finset V) : Set V) ≃g H :=
    { toEquiv :=
        { toFun := Subtype.val
          invFun := fun x => ⟨x, Finset.mem_univ x⟩
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun _ => rfl }
      map_rel_iff' := Iff.rfl }
  rw [edgeFinset_card, edgeFinset_card]
  exact Fintype.card_congr iso.mapEdgeSet

omit [Fintype V] in
theorem edgesIn_erase (H : SimpleGraph V) [DecidableRel H.Adj] {U : Finset V} {v : V} (hv : v ∈ U) :
    edgesIn H (U.erase v) + degIn H U v = edgesIn H U := by
  classical
  unfold edgesIn degIn
  let HU := H.induce (U : Set V)
  let vU : (U : Set V) := ⟨v, hv⟩
  have h1 := card_edgeFinset_induce_compl_singleton HU vU
  have hdeg : HU.degree vU = (U.filter (H.Adj v)).card := by
    rw [← card_neighborFinset_eq_degree]
    let f : ↥(U : Set V) → V := Subtype.val
    have hinj : Function.Injective f := Subtype.coe_injective
    have himg : (HU.neighborFinset vU).image f = U.filter (H.Adj v) := by
      ext z
      simp only [Finset.mem_image, mem_neighborFinset, Finset.mem_filter, f]
      constructor
      · rintro ⟨⟨w, hwU⟩, hadj, rfl⟩
        exact ⟨hwU, hadj⟩
      · rintro ⟨hzU, hadj⟩
        exact ⟨⟨z, hzU⟩, hadj, rfl⟩
    rw [← Finset.card_image_of_injective _ hinj, himg]
  have hind : (HU.induce {x : (U : Set V) | x ≠ vU}).edgeFinset.card =
      (H.induce (↑(U.erase v) : Set V)).edgeFinset.card := by
    let eqv : {x : (U : Set V) | x ≠ vU} ≃ (↑(U.erase v) : Set V) :=
      { toFun := fun ⟨⟨x, hxU⟩, hne⟩ =>
          ⟨x, Finset.mem_erase.2 ⟨fun h => hne (Subtype.ext h), hxU⟩⟩
        invFun := fun ⟨x, hxE⟩ =>
          ⟨⟨x, Finset.mem_of_mem_erase hxE⟩, fun h => (Finset.mem_erase.1 hxE).1 (congrArg Subtype.val h)⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    let iso : HU.induce {x : (U : Set V) | x ≠ vU} ≃g H.induce (↑(U.erase v) : Set V) :=
      { toEquiv := eqv
        map_rel_iff' := Iff.rfl }
    rw [edgeFinset_card, edgeFinset_card]
    exact Fintype.card_congr iso.mapEdgeSet
  rw [← hind, ← hdeg, h1]

omit [Fintype V] [DecidableEq V] in
theorem edgesIn_le_choose_two (H : SimpleGraph V) [DecidableRel H.Adj] (U : Finset V) :
    edgesIn H U ≤ U.card.choose 2 := by
  unfold edgesIn
  simpa [Fintype.card_coe] using
    (card_edgeFinset_le_card_choose_two (G := H.induce (U : Set V)))

omit [Fintype V] in
/-- Core-peeling lemma up to size `α + 1`: starting from `U` with `α + 1 ≤ U.card`, iteratively
deleting vertices of internal degree `≤ α` either reaches a subset of size `α + 1` or stops at an
`(α + 1)`-core `F` (with `∀ w ∉ F, w ∈ U → (F.filter (H.Adj w)).card ≤ α`). -/
theorem peel_to_alpha_core (H : SimpleGraph V) [DecidableRel H.Adj] (α : ℕ) :
    ∀ (U : Finset V), α + 1 ≤ U.card →
      (edgesIn H U ≤ (α + 1).choose 2 + α * (U.card - (α + 1))) ∨
      (∃ F : Finset V, F ⊆ U ∧ α + 2 ≤ F.card ∧
        (∀ x ∈ F, α + 1 ≤ degIn H F x) ∧
        (∀ w ∈ U, w ∉ F → degIn H F w ≤ α)) := by
  intro U hU_lo
  have hind : ∀ (steps : ℕ) (W : Finset V), W ⊆ U → W.card - (α + 1) ≤ steps → α + 1 ≤ W.card →
      (∀ w ∈ U, w ∉ W → ∀ F ⊆ W, degIn H F w ≤ α) →
      (edgesIn H W ≤ (α + 1).choose 2 + α * (W.card - (α + 1))) ∨
      (∃ F : Finset V, F ⊆ W ∧ α + 2 ≤ F.card ∧
        (∀ x ∈ F, α + 1 ≤ degIn H F x) ∧
        (∀ w ∈ U, w ∉ F → degIn H F w ≤ α)) := by
    intro steps
    induction steps with
    | zero =>
      intro W _ hst hW_lo _
      left
      have hW_eq : W.card = α + 1 := by omega
      simpa [hW_eq] using edgesIn_le_choose_two H W
    | succ steps' ih =>
      intro W hWU hst hW_lo hdel
      by_cases hW_eq : W.card = α + 1
      · left
        simpa [hW_eq] using edgesIn_le_choose_two H W
      · have hW_gt : α + 2 ≤ W.card := by omega
        by_cases hex_low : ∃ z ∈ W, degIn H W z ≤ α
        · rcases hex_low with ⟨z, hzW, hz_deg⟩
          let W' := W.erase z
          have hW'_card : W'.card = W.card - 1 := Finset.card_erase_of_mem hzW
          have hdel' : ∀ w ∈ U, w ∉ W' → ∀ F ⊆ W', degIn H F w ≤ α := by
            intro w hwU hwW' F hFW'
            by_cases hwz : w = z
            · subst hwz
              have hsub : F.filter (H.Adj w) ⊆ W.filter (H.Adj w) :=
                Finset.filter_subset_filter _ (hFW'.trans (Finset.erase_subset w W))
              exact le_trans (Finset.card_le_card hsub) hz_deg
            · have hwW : w ∉ W := fun h => hwW' (Finset.mem_erase.2 ⟨hwz, h⟩)
              exact hdel w hwU hwW F (hFW'.trans (Finset.erase_subset z W))
          rcases ih W' (Finset.Subset.trans (Finset.erase_subset z W) hWU)
            (by omega) (by omega) hdel' with hleft | ⟨F, hFW', hFc, hFdeg, hFout⟩
          · left
            have her := edgesIn_erase H hzW
            have hmul : α * (W.card - (α + 1)) = α * (W'.card - (α + 1)) + α := by
              have : W.card - (α + 1) = (W'.card - (α + 1)) + 1 := by omega
              rw [this, Nat.mul_add, Nat.mul_one]
            dsimp only [W'] at *
            omega
          · exact Or.inr ⟨F, hFW'.trans (Finset.erase_subset z W), hFc, hFdeg, hFout⟩
        · push Not at hex_low
          refine Or.inr ⟨W, Finset.Subset.refl W, hW_gt, hex_low, fun w hwU hwW => ?_⟩
          exact hdel w hwU hwW W (Finset.Subset.refl W)
  rcases hind (U.card - (α + 1)) U (Finset.Subset.refl U) le_rfl hU_lo
    (fun _ hwU hnot _ _ => absurd hwU hnot) with h1 | ⟨F, hFU, hFc, hFd, hFo⟩
  · exact Or.inl h1
  · exact Or.inr ⟨F, hFU, hFc, hFd, hFo⟩

omit [Fintype V] in
/-- Relative disintegration into a protected subset `Keep ⊆ U` with threshold `r`: either peels all
of `U \ Keep` (yielding `edgesIn H U ≤ edgesIn H Keep + r * (U.card - Keep.card)`) or stops at
`U' ⊃ Keep` where every `z ∈ U' \ Keep` has `r + 1 ≤ degIn H U' z`. -/
theorem peel_into_keep (H : SimpleGraph V) [DecidableRel H.Adj] (Keep : Finset V) (r : ℕ) :
    ∀ (U : Finset V), Keep ⊆ U →
      (edgesIn H U ≤ edgesIn H Keep + r * (U.card - Keep.card)) ∨
      (∃ U' : Finset V, Keep ⊆ U' ∧ U' ⊆ U ∧ (U' \ Keep).Nonempty ∧
        (∀ z ∈ U' \ Keep, r + 1 ≤ degIn H U' z)) := by
  intro U hKU
  have hind : ∀ (steps : ℕ) (W : Finset V), Keep ⊆ W → W ⊆ U → (W \ Keep).card ≤ steps →
      (edgesIn H W ≤ edgesIn H Keep + r * (W.card - Keep.card)) ∨
      (∃ U' : Finset V, Keep ⊆ U' ∧ U' ⊆ W ∧ (U' \ Keep).Nonempty ∧
        (∀ z ∈ U' \ Keep, r + 1 ≤ degIn H U' z)) := by
    intro steps
    induction steps with
    | zero =>
      intro W hKW _ hst
      left
      have hempty : W \ Keep = ∅ := Finset.card_eq_zero.1 (Nat.eq_zero_of_le_zero hst)
      have hWK : W = Keep := Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.1 hempty) hKW
      simp [hWK]
    | succ steps' ih =>
      intro W hKW hWU hst
      by_cases hne : (W \ Keep).Nonempty
      · by_cases hex_low : ∃ z ∈ W \ Keep, degIn H W z ≤ r
        · rcases hex_low with ⟨z, hzWK, hz_deg⟩
          have hzW : z ∈ W := (Finset.mem_sdiff.1 hzWK).1
          have hzK : z ∉ Keep := (Finset.mem_sdiff.1 hzWK).2
          let W' := W.erase z
          have hKW' : Keep ⊆ W' := fun x hx =>
            Finset.mem_erase.2 ⟨fun h => hzK (h ▸ hx), hKW hx⟩
          have hsdiff_card : (W' \ Keep).card < (W \ Keep).card := by
            apply Finset.card_lt_card
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨Finset.sdiff_subset_sdiff (Finset.erase_subset z W) (Finset.Subset.refl _), fun heq => ?_⟩
            have : z ∈ W' \ Keep := heq ▸ hzWK
            exact (Finset.notMem_erase z W) (Finset.mem_sdiff.1 this).1
          rcases ih W' hKW' (Finset.Subset.trans (Finset.erase_subset z W) hWU) (by omega) with
            hleft | ⟨U', hKU', hU'W', hU'ne, hU'deg⟩
          · left
            have her := edgesIn_erase H hzW
            have hK_le : Keep.card < W.card := by
              have hW_pos : 1 ≤ W.card := Finset.card_pos.2 ⟨z, hzW⟩
              have := Finset.card_le_card hKW'
              have hWc := Finset.card_erase_of_mem hzW
              dsimp only [W'] at *
              omega
            have hW'_c : W'.card = W.card - 1 := Finset.card_erase_of_mem hzW
            have hmul : r * (W.card - Keep.card) = r * (W'.card - Keep.card) + r := by
              have : W.card - Keep.card = (W'.card - Keep.card) + 1 := by rw [hW'_c]; omega
              rw [this, Nat.mul_add, Nat.mul_one]
            rw [hmul]
            dsimp only [W'] at *
            omega
          · exact Or.inr ⟨U', hKU', hU'W'.trans (Finset.erase_subset z W), hU'ne, hU'deg⟩
        · push Not at hex_low
          exact Or.inr ⟨W, hKW, Finset.Subset.refl W, hne, hex_low⟩
      · left
        rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hne
        have hWK : W = Keep := Finset.Subset.antisymm hne hKW
        simp [hWK]
  rcases hind (U \ Keep).card U hKU (Finset.Subset.refl U) le_rfl with
    h1 | ⟨U', hKU', hU'U, hne, hdeg⟩
  · exact Or.inl h1
  · exact Or.inr ⟨U', hKU', hU'U, hne, hdeg⟩

/--
**Erdős–Gallai Circumference Theorem (1959):**
Every finite simple graph `G` on `n ≥ 1` vertices with no cycle of length `> c` (`c ≥ 2`) satisfies
`2 * G.edgeFinset.card ≤ c * (n - 1)`.
-/
theorem erdos_gallai_circumference :
    ∀ (n : ℕ), 1 ≤ n →
      ∀ {W : Type} [Fintype W] [DecidableEq W], Fintype.card W = n →
        ∀ (G : SimpleGraph W) [DecidableRel G.Adj] {c : ℕ}, 2 ≤ c →
          (∀ l ∈ cycleLengths G, l ≤ c) →
          2 * G.edgeFinset.card ≤ c * (n - 1) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn1 W _ _ hcardW G _ c hc2 hfree
    by_cases hnc : n ≤ c
    · have hle : 2 * G.edgeFinset.card ≤ 2 * n.choose 2 := by
        have := card_edgeFinset_le_card_choose_two (G := G)
        rw [hcardW] at this
        omega
      rw [two_mul_choose_two] at hle
      exact le_trans hle (Nat.mul_le_mul_right (n - 1) hnc)
    · have hcn : c + 1 ≤ n := by omega
      have hn3 : 3 ≤ Fintype.card W := by omega
      by_cases h2c : IsTwoConnected G
      · -- `G` is `2`-connected on `n ≥ c + 1 ≥ 3` vertices!
        by_cases hlow : ∃ v : W, 2 * G.degree v ≤ c
        · rcases hlow with ⟨v, hv_deg⟩
          have hdel_eq := card_edgeFinset_induce_compl_singleton G v
          have hcard_sub : Fintype.card {x : W | x ≠ v} = n - 1 := by
            have heqv : {x : W | x ≠ v} ≃ ↑(Finset.univ.erase v) :=
              Equiv.subtypeEquivRight (fun x => by simp)
            rw [Fintype.card_congr heqv, Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ v),
              Finset.card_univ, hcardW]
          have hfree_sub : ∀ l ∈ cycleLengths (G.induce {x : W | x ≠ v}), l ≤ c := fun l hl =>
            hfree l (cycleLengths_subset_of_injective Subtype.val Subtype.coe_injective (fun h => h) hl)
          have hih := ih (n - 1) (by omega) (by omega) hcard_sub (G.induce {x : W | x ≠ v}) hc2 hfree_sub
          have hmul : c * (n - 1 - 1) + c = c * (n - 1) := by
            have : n - 1 = (n - 1 - 1) + 1 := by omega
            conv_rhs => rw [this, Nat.mul_add, Nat.mul_one]
          omega
        · -- Contradiction: `2`-connected `G` with `∀ v, c / 2 + 1 ≤ G.degree v` and `n ≥ c + 1` has a cycle `> c`!
          exfalso
          push Not at hlow
          have hmin_deg : ∀ v : W, c / 2 + 1 ≤ G.degree v := fun v => by
            have := hlow v; omega
          by_cases hc_eq2 : c = 2
          · -- `c = 2`: `∀ v, 2 ≤ G.degree v`. Longest simple path `P` in `G` closes a cycle of length `≥ 3 > 2`!
            subst hc_eq2
            have hex0 : Nonempty W := Fintype.card_pos_iff.1 (by omega)
            obtain ⟨w₀⟩ := hex0
            obtain ⟨P, hP, _, _, _, hPmax⟩ :=
              exists_longest_simplePath_between G Set.univ Set.univ (m₀ := 1)
                ⟨[w₀], SimplePath.singleton G w₀, fun _ => trivial, fun _ => trivial, by simp⟩
            let u₀ := P[0]'(List.length_pos_iff.2 hP.nonempty)
            have hnbr_in_P : ∀ z ∈ G.neighborFinset u₀, z ∈ P := by
              intro z hz
              rw [mem_neighborFinset] at hz
              by_contra hz_not
              let Q := z :: P
              have hQ : SimplePath G Q := by
                refine ⟨List.cons_ne_nil z P, List.nodup_cons.2 ⟨hz_not, hP.nodup⟩, ?_⟩
                rw [adjChain_cons_iff]
                refine ⟨hP.chain, fun _ => ?_⟩
                rw [List.head_eq_getElem]
                exact hz.symm
              have hle := hPmax Q hQ (fun _ => trivial) (fun _ => trivial)
              simp [Q] at hle
            have hdeg2 : 2 ≤ (G.neighborFinset u₀).card := by
              rw [card_neighborFinset_eq_degree]; exact hmin_deg u₀
            -- `P.toFinset` contains `u₀` AND `G.neighborFinset u₀` (`≥ 2` vertices, disjoint from `{u₀}`),
            -- and every `z ∈ G.neighborFinset u₀` appears at some index `1 ≤ j < P.length`; the max index `j ≥ 2`!
            let A_idx := (Finset.Icc 1 (P.length - 1)).filter
              (fun j => if hj : j < P.length then G.Adj u₀ (P[j]'hj) else False)
            have hbij_sub : G.neighborFinset u₀ ⊆ A_idx.image
                (fun j => if hj : j < P.length then P[j]'hj else u₀) := by
              intro z hz
              have hzP := hnbr_in_P z hz
              rcases List.mem_iff_getElem.1 hzP with ⟨j, hj, rfl⟩
              have hadj : G.Adj u₀ (P[j]'hj) := (mem_neighborFinset G u₀ _).1 hz
              have hj_pos : 1 ≤ j := by
                by_contra hj0
                have h0 : j = 0 := by omega
                subst h0
                exact hadj.ne rfl
              rw [Finset.mem_image]
              refine ⟨j, Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hj_pos, by omega⟩, by simp [hj, hadj]⟩, by simp [hj]⟩
            have hA_card : 2 ≤ A_idx.card :=
              le_trans hdeg2 (le_trans (Finset.card_le_card hbij_sub) Finset.card_image_le)
            have hA_ne : A_idx.Nonempty := Finset.card_pos.1 (by omega)
            let j_max := A_idx.max' hA_ne
            have hj_mem : j_max ∈ A_idx := Finset.max'_mem A_idx hA_ne
            have hj_ge2 : 2 ≤ j_max := by
              have hsub : A_idx ⊆ Finset.Icc 1 j_max := fun j hj =>
                Finset.mem_Icc.2 ⟨(Finset.mem_Icc.1 (Finset.mem_filter.1 hj).1).1, Finset.le_max' A_idx j hj⟩
              have := Finset.card_le_card hsub
              rw [Nat.card_Icc] at this
              omega
            have hj_lt : j_max < P.length := by
              have := (Finset.mem_Icc.1 (Finset.mem_filter.1 hj_mem).1).2; omega
            have hadj_jm : G.Adj u₀ (P[j_max]'hj_lt) := by
              have := (Finset.mem_filter.1 hj_mem).2
              simpa [hj_lt] using this
            let cyc := P.take (j_max + 1)
            have hcp : SimplePath G cyc := hP.take (by omega)
            have hclen : cyc.length = j_max + 1 := by simp [cyc]; omega
            have hcyc : SimpleCycle G cyc := by
              refine ⟨by omega, hcp.nodup, hcp.chain, fun _ => ?_⟩
              rw [List.getLast_eq_getElem, List.head_eq_getElem]
              have h0 : cyc[0]'(by omega) = u₀ := by simp [cyc, u₀]
              have hl : cyc[cyc.length - 1]'(by omega) = P[j_max]'hj_lt := by simp [cyc, hclen]
              rw [hl, h0]
              exact hadj_jm.symm
            have := hfree _ hcyc.mem_cycleLengths
            omega
          · -- `c ≥ 3`: `m := c + 1 ≥ 4`! Extend `G` to maximal `C_{≥ c + 1}`-free `H ≥ G`!
            have hm4 : 4 ≤ c + 1 := by omega
            obtain ⟨H, hGH, hHfree, hHmax⟩ :=
              exists_maximal_no_long_cycle G hm4 (fun l hl => Nat.lt_succ_of_le (hfree l hl))
            classical
            have hH2c : IsTwoConnected H := h2c.mono hGH
            -- `H` cannot be complete (`⊤`), otherwise a clique of size `n ≥ c + 1` gives `(c + 1) ∈ cycleLengths H`!
            have hnot_top : ∃ u v : W, u ≠ v ∧ ¬ H.Adj u v := by
              by_contra hall
              push Not at hall
              have hclq : H.IsClique (↑(Finset.univ : Finset W) : Set W) :=
                fun x _ y _ hxy => hall x y hxy
              have hmem_c1 : c + 1 ∈ cycleLengths H :=
                mem_cycleLengths_of_cliqueFinset hclq (by omega) (by simp [hcardW]; omega)
              have := hHfree (c + 1) hmem_c1
              omega
            rcases hnot_top with ⟨u₁, v₁, huv₁, hnot_adj₁⟩
            obtain ⟨P₀, hP₀, _, _, hP₀_len⟩ := hHmax u₁ v₁ huv₁ hnot_adj₁
            obtain ⟨P, hP, _, _, hPlen, hPmax⟩ :=
              exists_longest_simplePath_between H Set.univ Set.univ ⟨P₀, hP₀, fun _ => trivial, fun _ => trivial, hP₀_len⟩
            let x₀ := P[0]'(by omega)
            let xL := P[P.length - 1]'(by omega)
            have hnot_0L : ¬ H.Adj x₀ xL := by
              intro hadj
              have hcyc : SimpleCycle H P := by
                refine ⟨by omega, hP.nodup, hP.chain, fun _ => ?_⟩
                rw [List.getLast_eq_getElem, List.head_eq_getElem]
                exact hadj.symm
              have := hHfree _ hcyc.mem_cycleLengths
              omega
            let A_idx := (Finset.Icc 1 (P.length - 2)).filter
              (fun j => if hj : j < P.length then H.Adj x₀ (P[j]'hj) else False)
            let B_idx := (Finset.Icc 1 (P.length - 2)).filter
              (fun i => if hi : i < P.length then H.Adj xL (P[i]'hi) else False)
            have hA_ge : c / 2 + 1 ≤ A_idx.card := by
              have hdegH : c / 2 + 1 ≤ (H.neighborFinset x₀).card := by
                rw [card_neighborFinset_eq_degree]
                exact le_trans (hmin_deg x₀) (SimpleGraph.degree_le_of_le hGH)
              have hsub : H.neighborFinset x₀ ⊆ A_idx.image
                  (fun j => if hj : j < P.length then P[j]'hj else x₀) := by
                intro z hz
                rw [mem_neighborFinset] at hz
                have hzP : z ∈ P := by
                  by_contra hz_not
                  let Q := z :: P
                  have hQ : SimplePath H Q := ⟨List.cons_ne_nil z P, List.nodup_cons.2 ⟨hz_not, hP.nodup⟩,
                    (adjChain_cons_iff H).2 ⟨hP.chain, fun _ => by rw [List.head_eq_getElem]; exact hz.symm⟩⟩
                  have := hPmax Q hQ (fun _ => trivial) (fun _ => trivial)
                  simp [Q] at this
                rcases List.mem_iff_getElem.1 hzP with ⟨j, hj, rfl⟩
                have hj_ne0 : j ≠ 0 := fun h => by subst h; exact hz.ne rfl
                have hj_neL : j ≠ P.length - 1 := fun h => by subst h; exact hnot_0L hz
                rw [Finset.mem_image]
                refine ⟨j, Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by omega, by omega⟩, by simp [hj, hz]⟩, by simp [hj]⟩
              exact le_trans hdegH (le_trans (Finset.card_le_card hsub) Finset.card_image_le)
            have hB_ge : c / 2 + 1 ≤ B_idx.card := by
              have hdegH : c / 2 + 1 ≤ (H.neighborFinset xL).card := by
                rw [card_neighborFinset_eq_degree]
                exact le_trans (hmin_deg xL) (SimpleGraph.degree_le_of_le hGH)
              have hsub : H.neighborFinset xL ⊆ B_idx.image
                  (fun i => if hi : i < P.length then P[i]'hi else xL) := by
                intro z hz
                rw [mem_neighborFinset] at hz
                have hzP : z ∈ P := by
                  by_contra hz_not
                  let Q := P ++ [z]
                  have hdisj_Pz : P.Disjoint [z] := by
                    rw [List.disjoint_left]; intro w hwP hwz
                    simp only [List.mem_singleton] at hwz; subst hwz; exact hz_not hwP
                  have hQ : SimplePath H Q := hP.append_adj (SimplePath.singleton H z) hdisj_Pz
                    (by rw [List.getLast_eq_getElem, List.head_singleton]; exact hz)
                  have := hPmax Q hQ (fun _ => trivial) (fun _ => trivial)
                  simp [Q] at this
                rcases List.mem_iff_getElem.1 hzP with ⟨i, hi, rfl⟩
                have hi_ne0 : i ≠ 0 := fun h => by subst h; exact hnot_0L hz.symm
                have hi_neL : i ≠ P.length - 1 := fun h => by subst h; exact hz.ne rfl
                rw [Finset.mem_image]
                refine ⟨i, Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by omega, by omega⟩, by simp [hi, hz]⟩, by simp [hi]⟩
              exact le_trans hdegH (le_trans (Finset.card_le_card hsub) Finset.card_image_le)
            have hcontra_path : ¬ (2 ≤ A_idx.card ∧ 2 ≤ B_idx.card ∧ c + 1 ≤ A_idx.card + B_idx.card) :=
              unified_kopylov_path_contradiction hH2c hm4 hHfree hP hPlen
            exact hcontra_path ⟨by omega, by omega, by omega⟩
      · -- `¬ IsTwoConnected G`: split at cut-vertex `v`!
        obtain ⟨v, A, B, hAne, hBne, hvA, hvB, hdisj, huniv, hcross⟩ :=
          not_isTwoConnected_decomp G hn3 h2c
        have hsplit := card_edgeFinset_of_cutVertex G v A B hvA hvB hdisj huniv hcross
        have hA_pos : 1 ≤ A.card := Finset.card_pos.2 hAne
        have hB_pos : 1 ≤ B.card := Finset.card_pos.2 hBne
        have hsum_AB : A.card + B.card = n - 1 := by
          rw [← Finset.card_union_of_disjoint hdisj, huniv,
            Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, hcardW]
        have hcard_iA : Fintype.card (↑(insert v A) : Set W) = A.card + 1 := by
          simp [Finset.card_insert_of_notMem hvA]
        have hcard_iB : Fintype.card (↑(insert v B) : Set W) = B.card + 1 := by
          simp [Finset.card_insert_of_notMem hvB]
        have hihA := ih (A.card + 1) (by omega) (by omega) hcard_iA (G.induce (↑(insert v A) : Set W)) hc2
          (fun l hl => hfree l (cycleLengths_subset_of_injective Subtype.val Subtype.coe_injective (fun h => h) hl))
        have hihB := ih (B.card + 1) (by omega) (by omega) hcard_iB (G.induce (↑(insert v B) : Set W)) hc2
          (fun l hl => hfree l (cycleLengths_subset_of_injective Subtype.val Subtype.coe_injective (fun h => h) hl))
        simp only [Nat.add_sub_cancel] at hihA hihB
        have hadd_c : c * A.card + c * B.card = c * (n - 1) := by
          rw [← Nat.mul_add, hsum_AB]
        omega

/--
**Kopylov–Woodall Circumference Lower Bound:**
For every `k ≥ 0`, `n ≥ 2k + 3`, and `G : SimpleGraph (Fin n)` with
`edgeThreshold n k ≤ G.edgeFinset.card`, `G` contains a cycle of length at least `n - k`.
-/
theorem circumference_ge_sub :
    ∀ (n k : ℕ), 2 * k + 3 ≤ n →
      ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        edgeThreshold n k ≤ G.edgeFinset.card →
        ∃ c ∈ cycleLengths G, n - k ≤ c := by
  -- Prove contrapositive by strong induction on `n` over arbitrary `W` with `Fintype.card W = n`:
  suffices hcontra : ∀ (n : ℕ),
      ∀ (k : ℕ), 2 * k + 3 ≤ n →
        ∀ {W : Type} [Fintype W] [DecidableEq W], Fintype.card W = n →
          ∀ (G : SimpleGraph W) [DecidableRel G.Adj],
            (∀ l ∈ cycleLengths G, l < n - k) →
            G.edgeFinset.card ≤ (n - k - 1).choose 2 + (k + 2).choose 2 by
    intro n k hn G _ hedge
    by_contra hno
    push Not at hno
    have hle := hcontra n k hn (Fintype.card_fin n) G hno
    unfold edgeThreshold at hedge
    omega
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro k hn W _ _ hcardW G _ hfree
    let m := n - k
    by_cases hm3 : m ≤ 3
    · -- `n - k ≤ 3` and `n ≥ 2k + 3` forces `k = 0, n = 3`!
      have hk0 : k = 0 := by omega
      have hn3_eq : n = 3 := by omega
      subst hk0 hn3_eq
      -- `G` on 3 vertices with no cycle of length `< 3`? No, `l < 3` means `cycleLengths G = ∅`,
      -- so `G ≠ ⊤` (`e(G) < 3.choose 2 = 3`, i.e., `e(G) ≤ 2 = 2.choose 2 + 2.choose 2`)!
      have hbound : G.edgeFinset.card ≤ (3 : ℕ).choose 2 := by
        simpa [hcardW] using card_edgeFinset_le_card_choose_two (G := G)
      by_cases hlt3 : G.edgeFinset.card < 3
      · have : (3 - 0 - 1 : ℕ).choose 2 + (0 + 2 : ℕ).choose 2 = 2 := by decide
        omega
      · exfalso
        have hc3 : (3 : ℕ).choose 2 = 3 := by decide
        have heq3 : G.edgeFinset.card = 3 := by omega
        -- Every pair of distinct vertices in `W` (`|W| = 3`) is adjacent in `G`!
        have hclq : G.IsClique (↑(Finset.univ : Finset W) : Set W) := by
          intro x _ y _ hxy
          by_contra hnot
          have hssub : G.edgeFinset ⊂ (⊤ : SimpleGraph W).edgeFinset := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨edgeFinset_mono le_top, fun heq => hnot ?_⟩
            have hmem : s(x, y) ∈ (⊤ : SimpleGraph W).edgeFinset := by
              rw [mem_edgeFinset]; exact hxy
            rw [← heq, mem_edgeFinset] at hmem
            exact hmem
          have hlt_top := Finset.card_lt_card hssub
          rw [card_edgeFinset_top_eq_card_choose_two, hcardW] at hlt_top
          have : (3 : ℕ).choose 2 = 3 := by decide
          omega
        have h3_mem : 3 ∈ cycleLengths G :=
          mem_cycleLengths_of_cliqueFinset hclq (by omega) (by simp [hcardW])
        have := hfree 3 h3_mem
        omega
    · have hm4 : 4 ≤ m := by omega
      have hn3 : 3 ≤ Fintype.card W := by omega
      by_cases h2c : IsTwoConnected G
      · -- `2`-connected Kopylov disintegration!
        obtain ⟨H, hGH, hHfree, hHmax⟩ := exists_maximal_no_long_cycle G hm4 hfree
        classical
        have hH2c : IsTwoConnected H := h2c.mono hGH
        have hedge_le : G.edgeFinset.card ≤ H.edgeFinset.card :=
          Finset.card_le_card (edgeFinset_mono hGH)
        let α := (m - 1) / 2
        have hα1 : 1 ≤ α := by omega
        have hα_univ : α + 1 ≤ (Finset.univ : Finset W).card := by
          rw [Finset.card_univ, hcardW]; omega
        rcases peel_to_alpha_core H α Finset.univ hα_univ with h_empty | ⟨F, _, hF_lo, hF_deg, hF_out⟩
        · rw [edgesIn_univ, Finset.card_univ, hcardW] at h_empty
          have hsub_eq : n - (α + 1) = n - α - 1 := by omega
          rw [hsub_eq] at h_empty
          exact le_trans hedge_le (le_trans h_empty (kopylov_empty_core_le hn))
        · -- Step 1: `F` is a clique in `H`!
          have hF_clq : H.IsClique (F : Set W) := by
            intro u huF v hvF huv
            by_contra hnot_uv
            obtain ⟨P₀, hP₀, hh₀, hl₀, hP₀_len⟩ := hHmax u v huv hnot_uv
            obtain ⟨P, hP, hPh, hPl, hPlen, hPmax⟩ :=
              exists_longest_simplePath_between H (F : Set W) (F : Set W)
                ⟨P₀, hP₀, fun hne => by rw [hh₀ hne]; exact huF, fun hne => by rw [hl₀ hne]; exact hvF, hP₀_len⟩
            let x₀ := P[0]'(by omega)
            let xL := P[P.length - 1]'(by omega)
            have hx₀F : x₀ ∈ F := by simpa [x₀, List.head_eq_getElem] using hPh hP.nonempty
            have hxLF : xL ∈ F := by simpa [xL, List.getLast_eq_getElem] using hPl hP.nonempty
            have hnot_0L : ¬ H.Adj x₀ xL := by
              intro hadj
              have hcyc : SimpleCycle H P := ⟨by omega, hP.nodup, hP.chain,
                fun _ => by rw [List.getLast_eq_getElem, List.head_eq_getElem]; exact hadj.symm⟩
              have := hHfree _ hcyc.mem_cycleLengths
              omega
            let A_idx := (Finset.Icc 1 (P.length - 2)).filter
              (fun j => if hj : j < P.length then H.Adj x₀ (P[j]'hj) else False)
            let B_idx := (Finset.Icc 1 (P.length - 2)).filter
              (fun i => if hi : i < P.length then H.Adj xL (P[i]'hi) else False)
            have hA_ge : α + 1 ≤ A_idx.card := by
              have hsub : F.filter (H.Adj x₀) ⊆ A_idx.image
                  (fun j => if hj : j < P.length then P[j]'hj else x₀) := by
                intro z hz
                have hzF : z ∈ F := (Finset.mem_filter.1 hz).1
                have hadj : H.Adj x₀ z := (Finset.mem_filter.1 hz).2
                have hzP : z ∈ P := by
                  by_contra hz_not
                  let Q := z :: P
                  have hQ : SimplePath H Q := ⟨List.cons_ne_nil z P, List.nodup_cons.2 ⟨hz_not, hP.nodup⟩,
                    (adjChain_cons_iff H).2 ⟨hP.chain, fun _ => by rw [List.head_eq_getElem]; exact hadj.symm⟩⟩
                  have := hPmax Q hQ (fun _ => hzF)
                    (fun _ => by rw [List.getLast_cons hP.nonempty]; exact hPl hP.nonempty)
                  simp [Q] at this
                rcases List.mem_iff_getElem.1 hzP with ⟨j, hj, rfl⟩
                have hj0 : j ≠ 0 := fun h => by subst h; exact hadj.ne rfl
                have hjL : j ≠ P.length - 1 := fun h => by subst h; exact hnot_0L hadj
                rw [Finset.mem_image]
                refine ⟨j, Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by omega, by omega⟩, by simp [hj, hadj]⟩, by simp [hj]⟩
              exact le_trans (hF_deg x₀ hx₀F) (le_trans (Finset.card_le_card hsub) Finset.card_image_le)
            have hB_ge : α + 1 ≤ B_idx.card := by
              have hsub : F.filter (H.Adj xL) ⊆ B_idx.image
                  (fun i => if hi : i < P.length then P[i]'hi else xL) := by
                intro z hz
                have hzF : z ∈ F := (Finset.mem_filter.1 hz).1
                have hadj : H.Adj xL z := (Finset.mem_filter.1 hz).2
                have hzP : z ∈ P := by
                  by_contra hz_not
                  let Q := P ++ [z]
                  have hdisj_Pz : P.Disjoint [z] := by
                    rw [List.disjoint_left]; intro w hwP hwz
                    simp only [List.mem_singleton] at hwz; subst hwz; exact hz_not hwP
                  have hQ : SimplePath H Q := hP.append_adj (SimplePath.singleton H z) hdisj_Pz
                    (by rw [List.getLast_eq_getElem, List.head_singleton]; exact hadj)
                  have := hPmax Q hQ (fun _ => by rw [List.head_append_of_ne_nil hP.nonempty]; exact hPh hP.nonempty)
                    (fun _ => by simp [Q]; exact hzF)
                  simp [Q] at this
                rcases List.mem_iff_getElem.1 hzP with ⟨i, hi, rfl⟩
                have hi0 : i ≠ 0 := fun h => by subst h; exact hnot_0L hadj.symm
                have hiL : i ≠ P.length - 1 := fun h => by subst h; exact hadj.ne rfl
                rw [Finset.mem_image]
                refine ⟨i, Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by omega, by omega⟩, by simp [hi, hadj]⟩, by simp [hi]⟩
              exact le_trans (hF_deg xL hxLF) (le_trans (Finset.card_le_card hsub) Finset.card_image_le)
            have hcontra_path : ¬ (2 ≤ A_idx.card ∧ 2 ≤ B_idx.card ∧ m ≤ A_idx.card + B_idx.card) :=
              unified_kopylov_path_contradiction hH2c hm4 hHfree hP hPlen
            dsimp only [α, m] at hA_ge hB_ge hcontra_path hm4
            exact hcontra_path ⟨by omega, by omega, by omega⟩

          -- Step 2: `F.card ≤ m - 1` (since `F` is a clique in `C_{≥ m}`-free `H`), and disintegrate
          -- `Finset.univ \ F` into `Keep = F` with degree threshold `r = m - s`!
          let s := F.card
          have hs_le_m1 : s ≤ m - 1 := by
            by_contra hgt
            have hmem_m : m ∈ cycleLengths H :=
              mem_cycleLengths_of_cliqueFinset hF_clq (by omega) (by omega)
            have := hHfree m hmem_m
            omega
          let r := m - s
          rcases peel_into_keep H F r Finset.univ (Finset.subset_univ F) with
            hpeeled | ⟨U', hFU', _, hU'_ne, hU'_deg⟩
          · rw [edgesIn_univ, Finset.card_univ, hcardW] at hpeeled
            have hF_edges : edgesIn H F ≤ s.choose 2 := edgesIn_le_choose_two H F
            have hbound_s : s.choose 2 + (m - s) * (n - s) ≤ (n - k - 1).choose 2 + (k + 2).choose 2 := by
              have hslo : (n - k - 1) / 2 + 2 ≤ s := by
                have : (n - k - 1) = m - 1 := by omega
                rw [this]; exact hF_lo
              exact kopylov_clique_core_le hn hslo (by omega)
            dsimp only [r, s, m] at *
            exact le_trans hedge_le (le_trans (by omega) hbound_s)
          · -- Contradiction: `U' \ F` is nonempty with `∀ z ∈ U' \ F, m - s + 1 ≤ degIn H U' z`!
            exfalso
            rcases hU'_ne with ⟨w₀, hw₀_sd⟩
            have hw₀_notF : w₀ ∉ F := (Finset.mem_sdiff.1 hw₀_sd).2
            have hex_non : ∃ u₀ ∈ F, ¬ H.Adj u₀ w₀ := by
              by_contra hall_adj
              push Not at hall_adj
              have hfilt : F.filter (H.Adj w₀) = F :=
                Finset.filter_true_of_mem (fun u hu => (hall_adj u hu).symm)
              have hdeg_w := hF_out w₀ (Finset.mem_univ w₀) hw₀_notF
              unfold degIn at hdeg_w
              rw [hfilt] at hdeg_w
              change s ≤ α at hdeg_w
              omega
            rcases hex_non with ⟨u₀, hu₀F, hnot_u₀w₀⟩
            obtain ⟨P₀, hP₀, hh₀, hl₀, hP₀_len⟩ :=
              hHmax u₀ w₀ (fun h => hw₀_notF (h ▸ hu₀F)) hnot_u₀w₀
            obtain ⟨P, hP, hPh, hPl, hPlen, hPmax⟩ :=
              exists_longest_simplePath_between H (F : Set W) (↑(U' \ F) : Set W)
                ⟨P₀, hP₀, fun hne => by rw [hh₀ hne]; exact hu₀F,
                  fun hne => by rw [hl₀ hne]; exact hw₀_sd, hP₀_len⟩
            let x₀ := P[0]'(by omega)
            let xL := P[P.length - 1]'(by omega)
            have hx₀F : x₀ ∈ F := by simpa [x₀, List.head_eq_getElem] using hPh hP.nonempty
            have hxL_sd : xL ∈ U' \ F := by simpa [xL, List.getLast_eq_getElem] using hPl hP.nonempty
            have hnot_0L : ¬ H.Adj x₀ xL := by
              intro hadj
              have hcyc : SimpleCycle H P := ⟨by omega, hP.nodup, hP.chain,
                fun _ => by rw [List.getLast_eq_getElem, List.head_eq_getElem]; exact hadj.symm⟩
              have := hHfree _ hcyc.mem_cycleLengths
              omega
            let A_idx := (Finset.Icc 1 (P.length - 2)).filter
              (fun j => if hj : j < P.length then H.Adj x₀ (P[j]'hj) else False)
            let B_idx := (Finset.Icc 1 (P.length - 2)).filter
              (fun i => if hi : i < P.length then H.Adj xL (P[i]'hi) else False)
            -- `x₀ ∈ F` is adjacent to all `s - 1` vertices of `F.erase x₀`, every one of which lies on `P`!
            have hA_ge : s - 1 ≤ A_idx.card := by
              have hsub : F.erase x₀ ⊆ A_idx.image
                  (fun j => if hj : j < P.length then P[j]'hj else x₀) := by
                intro z hz
                have hzx₀ : z ≠ x₀ := (Finset.mem_erase.1 hz).1
                have hzF : z ∈ F := (Finset.mem_erase.1 hz).2
                have hadj : H.Adj x₀ z := hF_clq hx₀F hzF hzx₀.symm
                have hzP : z ∈ P := by
                  by_contra hz_not
                  let Q := z :: P
                  have hQ : SimplePath H Q := ⟨List.cons_ne_nil z P, List.nodup_cons.2 ⟨hz_not, hP.nodup⟩,
                    (adjChain_cons_iff H).2 ⟨hP.chain, fun _ => by rw [List.head_eq_getElem]; exact hadj.symm⟩⟩
                  have := hPmax Q hQ (fun _ => hzF)
                    (fun _ => by rw [List.getLast_cons hP.nonempty]; exact hPl hP.nonempty)
                  simp [Q] at this
                rcases List.mem_iff_getElem.1 hzP with ⟨j, hj, rfl⟩
                have hj0 : j ≠ 0 := fun h => by subst h; exact hzx₀ rfl
                have hjL : j ≠ P.length - 1 := fun h => by subst h; exact hnot_0L hadj
                rw [Finset.mem_image]
                refine ⟨j, Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by omega, by omega⟩, by simp [hj, hadj]⟩, by simp [hj]⟩
              have hcard_er : (F.erase x₀).card = s - 1 := Finset.card_erase_of_mem hx₀F
              rw [← hcard_er]
              exact le_trans (Finset.card_le_card hsub) Finset.card_image_le
            -- Every neighbor `z ∈ U'` of `xL` also lies on `P`!
            have hB_ge : r + 1 ≤ B_idx.card := by
              have hsub : U'.filter (H.Adj xL) ⊆ B_idx.image
                  (fun i => if hi : i < P.length then P[i]'hi else xL) := by
                intro z hz
                have hzU' : z ∈ U' := (Finset.mem_filter.1 hz).1
                have hadj : H.Adj xL z := (Finset.mem_filter.1 hz).2
                have hzP : z ∈ P := by
                  by_contra hz_not
                  by_cases hzF : z ∈ F
                  · -- `z ∈ F` and `z ∉ P`: since `x₀ ∈ P`, `z ≠ x₀`, so `H.Adj z x₀` (as `F` is a clique),
                    -- making `z :: P` a `SimpleCycle H` of length `P.length + 1 ≥ m + 1`!
                    have hzx₀ : z ≠ x₀ := fun h => hz_not (h ▸ List.getElem_mem _)
                    have hadj_z0 : H.Adj z x₀ := hF_clq hzF hx₀F hzx₀
                    let cyc := z :: P
                    have hcp : SimplePath H cyc := ⟨List.cons_ne_nil z P, List.nodup_cons.2 ⟨hz_not, hP.nodup⟩,
                      (adjChain_cons_iff H).2 ⟨hP.chain, fun _ => by rw [List.head_eq_getElem]; exact hadj_z0⟩⟩
                    have hcyc : SimpleCycle H cyc := by
                      refine ⟨by simp [cyc]; omega, hcp.nodup, hcp.chain, fun _ => ?_⟩
                      have hlast_c : cyc.getLast (List.cons_ne_nil z P) = xL := by
                        rw [List.getLast_cons hP.nonempty, List.getLast_eq_getElem]
                      rw [hlast_c, List.head_cons]
                      exact hadj
                    have := hHfree _ hcyc.mem_cycleLengths
                    simp [cyc] at this
                    omega
                  · -- `z ∈ U' \ F` and `z ∉ P`: appending `z` extends `P` with endpoint in `U' \ F`!
                    let Q := P ++ [z]
                    have hdisj_Pz : P.Disjoint [z] := by
                      rw [List.disjoint_left]; intro w hwP hwz
                      simp only [List.mem_singleton] at hwz; subst hwz; exact hz_not hwP
                    have hQ : SimplePath H Q := hP.append_adj (SimplePath.singleton H z) hdisj_Pz
                      (by rw [List.getLast_eq_getElem, List.head_singleton]; exact hadj)
                    have := hPmax Q hQ
                      (fun _ => by rw [List.head_append_of_ne_nil hP.nonempty]; exact hPh hP.nonempty)
                      (fun _ => by simp [Q]; exact ⟨hzU', hzF⟩)
                    simp [Q] at this
                rcases List.mem_iff_getElem.1 hzP with ⟨i, hi, rfl⟩
                have hi0 : i ≠ 0 := fun h => by subst h; exact hnot_0L hadj.symm
                have hiL : i ≠ P.length - 1 := fun h => by subst h; exact hadj.ne rfl
                rw [Finset.mem_image]
                refine ⟨i, Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by omega, by omega⟩, by simp [hi, hadj]⟩, by simp [hi]⟩
              exact le_trans (hU'_deg xL hxL_sd) (le_trans (Finset.card_le_card hsub) Finset.card_image_le)
            have hcontra_path : ¬ (2 ≤ A_idx.card ∧ 2 ≤ B_idx.card ∧ m ≤ A_idx.card + B_idx.card) :=
              unified_kopylov_path_contradiction hH2c hm4 hHfree hP hPlen
            dsimp only [r, s, α, m] at hA_ge hB_ge hF_lo hs_le_m1 hcontra_path hm4
            exact hcontra_path ⟨by omega, by omega, by omega⟩
      · -- Non-`2`-connected cut-vertex split!
        obtain ⟨v, A, B, hAne, hBne, hvA, hvB, hdisj, huniv, hcross⟩ :=
          not_isTwoConnected_decomp G hn3 h2c
        have hsplit := card_edgeFinset_of_cutVertex G v A B hvA hvB hdisj huniv hcross
        have hA_pos : 1 ≤ A.card := Finset.card_pos.2 hAne
        have hB_pos : 1 ≤ B.card := Finset.card_pos.2 hBne
        have hsum_AB : A.card + B.card = n - 1 := by
          rw [← Finset.card_union_of_disjoint hdisj, huniv,
            Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, hcardW]
        have hcard_iA : Fintype.card (↑(insert v A) : Set W) = A.card + 1 := by
          simp [Finset.card_insert_of_notMem hvA]
        have hcard_iB : Fintype.card (↑(insert v B) : Set W) = B.card + 1 := by
          simp [Finset.card_insert_of_notMem hvB]
        have hfreeA : ∀ l ∈ cycleLengths (G.induce (↑(insert v A) : Set W)), l < m := fun l hl =>
          hfree l (cycleLengths_subset_of_injective Subtype.val Subtype.coe_injective (fun h => h) hl)
        have hfreeB : ∀ l ∈ cycleLengths (G.induce (↑(insert v B) : Set W)), l < m := fun l hl =>
          hfree l (cycleLengths_subset_of_injective Subtype.val Subtype.coe_injective (fun h => h) hl)
        by_cases hA_big : m ≤ A.card + 1
        · let k₁ := k - B.card
          have hbk : B.card ≤ k := by omega
          have hnA : 2 * k₁ + 3 ≤ A.card + 1 := by omega
          have hmA : (A.card + 1) - k₁ = m := by omega
          have hihA := ih (A.card + 1) (by omega) k₁ hnA hcard_iA (G.induce (↑(insert v A) : Set W))
            (by rwa [hmA])
          rw [hmA] at hihA
          have htrivB : (G.induce (↑(insert v B) : Set W)).edgeFinset.card ≤ (B.card + 1).choose 2 := by
            simpa [Finset.card_insert_of_notMem hvB] using
              card_edgeFinset_le_card_choose_two (G := G.induce (↑(insert v B) : Set W))
          have hconv := choose_two_sub_split hB_pos hbk
          dsimp only [m, k₁] at hihA ⊢
          omega
        · by_cases hB_big : m ≤ B.card + 1
          · let k₂ := k - A.card
            have hak : A.card ≤ k := by omega
            have hnB : 2 * k₂ + 3 ≤ B.card + 1 := by omega
            have hmB : (B.card + 1) - k₂ = m := by omega
            have hihB := ih (B.card + 1) (by omega) k₂ hnB hcard_iB (G.induce (↑(insert v B) : Set W))
              (by rwa [hmB])
            rw [hmB] at hihB
            have htrivA : (G.induce (↑(insert v A) : Set W)).edgeFinset.card ≤ (A.card + 1).choose 2 := by
              simpa [Finset.card_insert_of_notMem hvA] using
                card_edgeFinset_le_card_choose_two (G := G.induce (↑(insert v A) : Set W))
            have hconv := choose_two_sub_split hA_pos hak
            dsimp only [m, k₂] at hihB ⊢
            omega
          · have htrivA : (G.induce (↑(insert v A) : Set W)).edgeFinset.card ≤ (A.card + 1).choose 2 := by
              simpa [Finset.card_insert_of_notMem hvA] using
                card_edgeFinset_le_card_choose_two (G := G.induce (↑(insert v A) : Set W))
            have htrivB : (G.induce (↑(insert v B) : Set W)).edgeFinset.card ≤ (B.card + 1).choose 2 := by
              simpa [Finset.card_insert_of_notMem hvB] using
                card_edgeFinset_le_card_choose_two (G := G.induce (↑(insert v B) : Set W))
            have hconv := choose_two_convex_wedge hn (x := A.card + 1) (y := B.card + 1)
              (by omega) (by omega) (by omega)
            omega

end DisintegrationAndMainBounds

end Erdos1012Proofs
