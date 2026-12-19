/-
Copyright 2026 Tyler Wildberger.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Erdos1012Proofs.WalkCycles

/-!
# Two-Path Stepping Lemma Along a Spine Path (`TwoConnectedStepping.lean`)

Proves an elementary, self-contained two-disjoint-paths stepping theorem along a given simple spine
path `P` without invoking Menger's theorem or max-flow libraries. Used both in Kopylov's
2-connected circumference disintegration proof and in Bondy's outside-cycle edge bound.
-/

@[expose] public section

open Finset SimpleGraph

namespace Erdos1012Proofs

section CleanBridge

/-- Given any simple path `w` from `Left` to `Right` (disjoint sets) avoiding `Forbidden`, trimming
at the first hit in `Right` and then the last hit in `Left` produces a simple path `W` whose *only*
vertex in `Left` is `W.head` and whose *only* vertex in `Right` is `W.getLast`. -/
theorem exists_clean_bridge {V : Type*} {G : SimpleGraph V} {Left Right : Set V}
    [DecidablePred (· ∈ Left)] [DecidablePred (· ∈ Right)]
    (hLR : Disjoint Left Right) {Forbidden : Set V}
    {w : List V} (hw : SimplePath G w)
    (hhead : w.head hw.nonempty ∈ Left) (hlast : w.getLast hw.nonempty ∈ Right)
    (hforb : ∀ x ∈ w, x ∉ Forbidden) :
    ∃ W : List V, ∃ hW : SimplePath G W,
      2 ≤ W.length ∧
      W.head hW.nonempty ∈ Left ∧
      W.getLast hW.nonempty ∈ Right ∧
      (∀ x ∈ W, x ∉ Forbidden) ∧
      (∀ i : ℕ, (hi : i < W.length) → W[i]'hi ∈ Left → i = 0) ∧
      (∀ i : ℕ, (hi : i < W.length) → W[i]'hi ∈ Right → i = W.length - 1) := by
  have hexR : ∃ i : ℕ, ∃ hi : i < w.length, w[i]'hi ∈ Right := by
    refine ⟨w.length - 1, Nat.sub_lt (List.length_pos_iff.2 hw.nonempty) Nat.one_pos, ?_⟩
    simpa [List.getLast_eq_getElem] using hlast
  let i₀ := Nat.find hexR
  have hi₀_spec := Nat.find_spec hexR
  have hi₀_lt : i₀ < w.length := hi₀_spec.1
  have hi₀_R : w[i₀]'hi₀_lt ∈ Right := hi₀_spec.2
  have hi₀_min : ∀ r : ℕ, (hr : r < i₀) → w[r]'(lt_trans hr hi₀_lt) ∉ Right := by
    intro r hr hmem
    exact Nat.find_min hexR hr ⟨lt_trans hr hi₀_lt, hmem⟩
  let w₁ := w.take (i₀ + 1)
  have hw₁ : SimplePath G w₁ := hw.take (Nat.succ_le_succ (Nat.zero_le i₀))
  have hw₁_len : w₁.length = i₀ + 1 := by simp [w₁]; omega
  have hw₁_0 : w₁[0]'(by omega) ∈ Left := by
    have : w₁[0]'(by omega) = w.head hw.nonempty := by
      simp [w₁, List.head_eq_getElem]
    rwa [this]
  have hexL : ∃ d : ℕ, ∃ _ : d ≤ i₀, w₁[i₀ - d]'(by omega) ∈ Left :=
    ⟨i₀, le_refl i₀, by
      have h0 : w₁[i₀ - i₀]'(by omega) = w₁[0]'(by omega) := by congr 1; omega
      rwa [h0]⟩
  let d₀ := Nat.find hexL
  have hd₀_spec := Nat.find_spec hexL
  have hd₀_le : d₀ ≤ i₀ := hd₀_spec.1
  let j₀ := i₀ - d₀
  have hj₀_L : w₁[j₀]'(by omega) ∈ Left := hd₀_spec.2
  have hj₀_lt : j₀ < i₀ := by
    by_contra hge
    have heq : j₀ = i₀ := by omega
    have h1 : w₁[j₀]'(by omega) = w₁[i₀]'(by omega) := by congr 1
    have h2 : w₁[i₀]'(by omega) = w[i₀]'hi₀_lt := by simp [w₁]
    have hL : w[i₀]'hi₀_lt ∈ Left := by rwa [← h2, ← h1]
    exact Set.disjoint_left.1 hLR hL hi₀_R
  have hj₀_max : ∀ r : ℕ, j₀ < r → (hr : r ≤ i₀) → w₁[r]'(by omega) ∉ Left := by
    intro r hjr hri hmem
    have hd_lt : i₀ - r < d₀ := by omega
    have hget_eq : w₁[i₀ - (i₀ - r)]'(by omega) = w₁[r]'(by omega) := by congr 1; omega
    exact Nat.find_min hexL hd_lt ⟨Nat.sub_le i₀ r, by rwa [hget_eq]⟩
  let W := w₁.drop j₀
  have hW : SimplePath G W := hw₁.drop (by omega)
  have hW_len : W.length = i₀ + 1 - j₀ := by simp [W, hw₁_len]
  have hW_2 : 2 ≤ W.length := by omega
  have hW_sub : ∀ x ∈ W, x ∈ w := fun x hx =>
    List.mem_of_mem_take (List.mem_of_mem_drop hx)
  refine ⟨W, hW, hW_2, ?_, ?_, fun x hx => hforb x (hW_sub x hx), ?_, ?_⟩
  · rw [List.head_eq_getElem]
    have h0 : W[0]'(by omega) = w₁[j₀]'(by omega) := by simp [W]
    rwa [h0]
  · rw [List.getLast_eq_getElem]
    have h1 : W[W.length - 1]'(by omega) = w₁[j₀ + (W.length - 1)]'(by omega) := by
      simp [W]
    have h2 : w₁[j₀ + (W.length - 1)]'(by omega) = w₁[i₀]'(by omega) := by congr 1; omega
    have h3 : w₁[i₀]'(by omega) = w[i₀]'hi₀_lt := by simp [w₁]
    rwa [h1, h2, h3]
  · intro i hi hmemL
    by_contra hi0
    have h1 : W[i]'hi = w₁[j₀ + i]'(by omega) := by simp [W]
    rw [h1] at hmemL
    exact hj₀_max (j₀ + i) (by omega) (by omega) hmemL
  · intro i hi hmemR
    by_contra hine
    have h1 : W[i]'hi = w[j₀ + i]'(by omega) := by simp [W, w₁]
    rw [h1] at hmemR
    exact hi₀_min (j₀ + i) (by omega) hmemR

end CleanBridge

section SpineStepping

/-- Slice `P[i .. j]` (`i ≤ j < P.length`) of a `SimplePath G P` is a `SimplePath` from `P[i]`
to `P[j]` whose vertices are precisely `{P[k] | i ≤ k ≤ j}`. -/
theorem simplePath_slice {V : Type*} {G : SimpleGraph V} {P : List V} (hP : SimplePath G P)
    {i j : ℕ} (hij : i ≤ j) (hj : j < P.length) :
    SimplePath G ((P.drop i).take (j - i + 1)) ∧
    ((P.drop i).take (j - i + 1)).length = j - i + 1 ∧
    (∀ hne, ((P.drop i).take (j - i + 1)).head hne = P[i]'(by omega)) ∧
    (∀ hne, ((P.drop i).take (j - i + 1)).getLast hne = P[j]'hj) ∧
    (∀ x, x ∈ (P.drop i).take (j - i + 1) ↔
      ∃ k : ℕ, ∃ hk : k < P.length, i ≤ k ∧ k ≤ j ∧ P[k]'hk = x) := by
  have hdrop : SimplePath G (P.drop i) := hP.drop (by omega)
  have hslice : SimplePath G ((P.drop i).take (j - i + 1)) := hdrop.take (by omega)
  have hlen : ((P.drop i).take (j - i + 1)).length = j - i + 1 := by simp; omega
  refine ⟨hslice, hlen, ?_, ?_, ?_⟩
  · intro hne
    rw [List.head_eq_getElem]
    simp
  · intro hne
    rw [List.getLast_eq_getElem]
    simp [hlen]
    congr 1; omega
  · intro x
    rw [List.mem_iff_getElem]
    simp only [hlen]
    constructor
    · rintro ⟨r, hr, rfl⟩
      refine ⟨i + r, by omega, by omega, by omega, ?_⟩
      simp
    · rintro ⟨k, hk, hik, hkj, rfl⟩
      refine ⟨k - i, by omega, ?_⟩
      have hsum : i + (k - i) = k := by omega
      simp [hsum]

variable {V : Type*} [DecidableEq V]

/-- Helper packaging the two-path invariant at frontier index `q` (`a < q < P.length`) along
a simple spine path `P`. -/
private structure SpinePair {G : SimpleGraph V} (P : List V) (S : Finset V) (a p q : ℕ) : Prop where
  hap : a ≤ p
  hpq : p < q
  hq_lt : q < P.length
  exists_paths :
    ∃ (u : V) (R_lo R_hi : List V) (hRlo : SimplePath G R_lo) (hRhi : SimplePath G R_hi),
      u ∈ S.erase (P[a]'(by omega)) ∧
      R_lo.Disjoint R_hi ∧
      ((R_lo.head hRlo.nonempty = P[a]'(by omega) ∧ R_hi.head hRhi.nonempty = u) ∨
       (R_lo.head hRlo.nonempty = u ∧ R_hi.head hRhi.nonempty = P[a]'(by omega))) ∧
      R_lo.getLast hRlo.nonempty = P[p]'(by omega) ∧
      R_hi.getLast hRhi.nonempty = P[q]'(by omega) ∧
      (∀ x ∈ R_lo, x ∈ S → x = R_lo.head hRlo.nonempty) ∧
      (∀ x ∈ R_hi, x ∈ S → x = R_hi.head hRhi.nonempty) ∧
      (∀ k : ℕ, (hk : k < P.length) → p < k → P[k]'hk ∉ R_lo) ∧
      (∀ k : ℕ, (hk : k < P.length) → p < k → k ≠ q → P[k]'hk ∉ R_hi)

/--
**Two-Path Spine Stepping Theorem:**
Let `P` be a simple path in `G`, `S` a vertex finset containing `P[a]` and disjoint from
`{P[k] | a < k < P.length}`, and `a ≤ b` with `b + 1 < P.length`.
Suppose that for every `q ∈ [a, b]`, deleting the single vertex `P[q]` does not disconnect
`S.erase P[q]` from `{P[k] | q < k < P.length}`.
Then there exist `u ∈ S.erase P[a]`, `β` with `b < β < P.length`, and two vertex-disjoint simple
paths `R_b, R_β` connecting `{u, P[a]}` to `P[b]` and `P[β]` respectively, whose internal vertices
avoid `S ∪ {P[k] | b ≤ k < P.length}`.
-/
theorem exists_two_disjoint_paths_along_spine {G : SimpleGraph V}
    {P : List V} (hP : SimplePath G P) {S : Finset V} {a b : ℕ}
    (hab : a ≤ b) (hb_lt : b + 1 < P.length)
    (haS : P[a]'(by omega) ∈ S)
    (hPS_disj : ∀ k : ℕ, (hk : k < P.length) → a < k → P[k]'hk ∉ S)
    (hcut : ∀ q : ℕ, (hq_lo : a ≤ q) → (hq_hi : q ≤ b) →
      ∃ (w : List V) (hw : SimplePath G w) (k : ℕ) (hk : k < P.length),
        w.head hw.nonempty ∈ S.erase (P[q]'(by omega)) ∧
        q < k ∧
        w.getLast hw.nonempty = P[k]'hk ∧
        P[q]'(by omega) ∉ w) :
    ∃ (u : V) (β : ℕ) (hβ : β < P.length) (R_b R_β : List V)
      (hRb : SimplePath G R_b) (hRβ : SimplePath G R_β),
      u ∈ S.erase (P[a]'(by omega)) ∧
      b < β ∧
      R_b.Disjoint R_β ∧
      ((R_b.head hRb.nonempty = P[a]'(by omega) ∧ R_β.head hRβ.nonempty = u) ∨
       (R_b.head hRb.nonempty = u ∧ R_β.head hRβ.nonempty = P[a]'(by omega))) ∧
      R_b.getLast hRb.nonempty = P[b]'(by omega) ∧
      R_β.getLast hRβ.nonempty = P[β]'hβ ∧
      (∀ x ∈ R_b, x ∈ S → x = R_b.head hRb.nonempty) ∧
      (∀ x ∈ R_β, x ∈ S → x = R_β.head hRβ.nonempty) ∧
      (∀ k : ℕ, (hk : k < P.length) → b ≤ k → P[k]'hk ∈ R_b → k = b) ∧
      (∀ k : ℕ, (hk : k < P.length) → b ≤ k → P[k]'hk ∈ R_β → k = β) := by
  let _ := haS
  -- Step 1: Base `SpinePair P S a a q₁` for some `q₁ > a`.
  have hbase : ∃ p q : ℕ, p ≤ b ∧ SpinePair (G := G) P S a p q := by
    obtain ⟨w, hw, k, hk, hw_head, hak, hw_last, hw_avoid⟩ := hcut a (le_refl a) hab
    let LeftFin : Finset V := S.erase (P[a]'(by omega))
    let RightFin : Finset V :=
      (Finset.Ioo a P.length).image (fun r => if hr : r < P.length then P[r]'hr else P[a]'(by omega))
    have hmem_R : ∀ z, z ∈ RightFin ↔ ∃ r : ℕ, ∃ hr : r < P.length, a < r ∧ P[r]'hr = z := by
      intro z
      simp only [RightFin, Finset.mem_image, Finset.mem_Ioo]
      constructor
      · rintro ⟨r, ⟨har, hrL⟩, hif⟩; exact ⟨r, hrL, har, by simpa [hrL] using hif⟩
      · rintro ⟨r, hr, har, rfl⟩; exact ⟨r, ⟨har, hr⟩, by simp [hr]⟩
    have hLR : Disjoint (LeftFin : Set V) (RightFin : Set V) := by
      rw [Set.disjoint_left]
      intro z hzL hzR
      rcases (hmem_R z).1 hzR with ⟨r, hr, har, rfl⟩
      exact hPS_disj r hr har (Finset.mem_of_mem_erase hzL)
    obtain ⟨W, hW, _, hW_head, hW_last, hW_forb, hW_L, hW_R⟩ :=
      exists_clean_bridge (Left := (LeftFin : Set V)) (Right := (RightFin : Set V))
        (Forbidden := {P[a]'(by omega)}) hLR hw hw_head
        ((hmem_R _).2 ⟨k, hk, hak, hw_last.symm⟩)
        (fun x hx hxa => hw_avoid (by simpa [Set.mem_singleton_iff] using hxa ▸ hx))
    rcases (hmem_R _).1 hW_last with ⟨q₁, hq₁, haq₁, hq₁_eq⟩
    let u := W.head hW.nonempty
    let R_lo : List V := [P[a]'(by omega)]
    have hRlo : SimplePath G R_lo := SimplePath.singleton G _
    have hdisj : R_lo.Disjoint W := by
      rw [List.disjoint_left]
      intro x hx hxW
      simp only [R_lo, List.mem_singleton] at hx
      subst hx
      exact hW_forb _ hxW rfl
    refine ⟨a, q₁, hab, ⟨le_refl a, haq₁, hq₁, u, R_lo, W, hRlo, hW, hW_head, hdisj,
      Or.inl ⟨rfl, rfl⟩, rfl, hq₁_eq.symm, ?_, ?_, ?_, ?_⟩⟩
    · intro x hx _; simp only [R_lo, List.mem_singleton] at hx; exact hx
    · intro x hxW hxS
      have hx_ne_pa : x ≠ P[a]'(by omega) := fun h => hW_forb x hxW h
      have hxL : x ∈ (LeftFin : Set V) := Finset.mem_erase.2 ⟨hx_ne_pa, hxS⟩
      rcases List.mem_iff_getElem.1 hxW with ⟨idx, hidx, rfl⟩
      have hidx0 : idx = 0 := hW_L idx hidx hxL
      simp [hidx0, List.head_eq_getElem]
    · intro r hr har hmem
      simp only [R_lo, List.mem_singleton] at hmem
      have := (List.Nodup.getElem_inj_iff hP.nodup (i := r) (j := a)
        (hi := hr) (hj := by omega)).1 hmem
      omega
    · intro r hr har hrne hmem
      rcases List.mem_iff_getElem.1 hmem with ⟨idx, hidx, hget⟩
      have hrR : W[idx]'hidx ∈ (RightFin : Set V) := (hmem_R _).2 ⟨r, hr, har, hget.symm⟩
      have hidx_last : idx = W.length - 1 := hW_R idx hidx hrR
      have hlast_eq : W[idx]'hidx = P[q₁]'hq₁ := by
        simpa [hidx_last, List.getLast_eq_getElem] using hq₁_eq.symm
      exact hrne ((List.Nodup.getElem_inj_iff hP.nodup (i := r) (j := q₁)
        (hi := hr) (hj := hq₁)).1 (hget.symm.trans hlast_eq))

  -- Step 2: Advance `q` strictly whenever `q ≤ b`.
  have hstep : ∀ p q : ℕ, p ≤ b → q ≤ b → SpinePair (G := G) P S a p q →
      ∃ p' q' : ℕ, p' ≤ b ∧ q < q' ∧ SpinePair (G := G) P S a p' q' := by
    intro p q hpb hqb hpair
    rcases hpair with ⟨hap, hpq, hq_lt, u, R_lo, R_hi, hRlo, hRhi, huS, hdisj_R, hheads,
      hlast_lo, hlast_hi, hS_lo, hS_hi, hP_lo, hP_hi⟩
    obtain ⟨w, hw, k_end, hk_end, hw_head, hqk, hw_last, hw_avoid⟩ :=
      hcut q (by omega) hqb
    let MidP : Finset V :=
      (Finset.Ioo p q).image (fun r => if hr : r < P.length then P[r]'hr else P[a]'(by omega))
    let LeftFin : Finset V :=
      (S.erase (P[q]'hq_lt)) ∪ R_lo.toFinset ∪ (R_hi.toFinset.erase (P[q]'hq_lt)) ∪ MidP
    let RightFin : Finset V :=
      (Finset.Ioo q P.length).image (fun r => if hr : r < P.length then P[r]'hr else P[a]'(by omega))
    have hmem_MidP : ∀ z, z ∈ MidP ↔ ∃ r : ℕ, ∃ hr : r < P.length, p < r ∧ r < q ∧ P[r]'hr = z := by
      intro z
      simp only [MidP, Finset.mem_image, Finset.mem_Ioo]
      constructor
      · rintro ⟨r, ⟨hpr, hrq⟩, hif⟩
        have hr : r < P.length := by omega
        exact ⟨r, hr, hpr, hrq, by simpa [hr] using hif⟩
      · rintro ⟨r, hr, hpr, hrq, rfl⟩
        exact ⟨r, ⟨hpr, hrq⟩, by simp [hr]⟩
    have hmem_RightFin : ∀ z, z ∈ RightFin ↔ ∃ r : ℕ, ∃ hr : r < P.length, q < r ∧ P[r]'hr = z := by
      intro z
      simp only [RightFin, Finset.mem_image, Finset.mem_Ioo]
      constructor
      · rintro ⟨r, ⟨hqr, hrL⟩, hif⟩; exact ⟨r, hrL, hqr, by simpa [hrL] using hif⟩
      · rintro ⟨r, hr, hqr, rfl⟩; exact ⟨r, ⟨hqr, hr⟩, by simp [hr]⟩
    have hLR : Disjoint (LeftFin : Set V) (RightFin : Set V) := by
      rw [Set.disjoint_left]
      intro z hzL hzR
      rcases (hmem_RightFin z).1 hzR with ⟨r, hr, hqr, rfl⟩
      have hzL' : P[r]'hr ∈ LeftFin := hzL
      simp only [LeftFin, Finset.mem_union, Finset.mem_erase, List.mem_toFinset] at hzL'
      rcases hzL' with (((⟨_, hrS⟩ | hr_lo) | ⟨_, hr_hi⟩) | hr_mid)
      · exact hPS_disj r hr (by omega) hrS
      · exact hP_lo r hr (by omega) hr_lo
      · exact hP_hi r hr (by omega) (by omega) hr_hi
      · rcases (hmem_MidP _).1 hr_mid with ⟨r', hr', _, hr'q, heq⟩
        have := (List.Nodup.getElem_inj_iff hP.nodup (i := r') (j := r) (hi := hr') (hj := hr)).1 heq
        omega
    have hw_headL : w.head hw.nonempty ∈ (LeftFin : Set V) := by
      change w.head hw.nonempty ∈ LeftFin
      simp only [LeftFin, Finset.mem_union]
      exact Or.inl (Or.inl (Or.inl hw_head))
    have hw_lastR : w.getLast hw.nonempty ∈ (RightFin : Set V) :=
      (hmem_RightFin _).2 ⟨k_end, hk_end, hqk, hw_last.symm⟩
    obtain ⟨W, hW, _, hW_head, hW_last, hW_forb, hW_L, hW_R⟩ :=
      exists_clean_bridge (Left := (LeftFin : Set V)) (Right := (RightFin : Set V))
        (Forbidden := {P[q]'hq_lt}) hLR hw hw_headL hw_lastR
        (fun x hx hxq => hw_avoid (by simpa [Set.mem_singleton_iff] using hxq ▸ hx))
    rcases (hmem_RightFin _).1 hW_last with ⟨q', hq', hqq', hW_last_eq⟩
    let z := W.head hW.nonempty
    have hzL : z ∈ LeftFin := hW_head
    have hW_tail_notL : ∀ x ∈ W.tail, x ∉ LeftFin := by
      intro x hx hxL
      rcases List.mem_iff_getElem.1 hx with ⟨t, ht, rfl⟩
      cases hW_cases : W with
      | nil => exact absurd hW_cases hW.nonempty
      | cons z0 wt =>
        have ht' : t < wt.length := by simpa [hW_cases] using ht
        have hget : W[t + 1]'(by simp [hW_cases]; exact ht') = (W.tail)[t]'ht := by
          simp [hW_cases]
        have := hW_L (t + 1) (by simp [hW_cases]; exact ht') (by rwa [hget])
        omega
    have hW_not_Pq : P[q]'hq_lt ∉ W := fun h => hW_forb _ h rfl
    have hW_not_S_tail : ∀ x ∈ W.tail, x ∉ S := by
      intro x hx hxS
      have hne_Pq : x ≠ P[q]'hq_lt := by
        intro h; subst h
        exact hW_not_Pq ((List.cons_head_tail hW.nonempty) ▸ List.mem_cons_of_mem z hx)
      apply hW_tail_notL x hx
      simp only [LeftFin, Finset.mem_union]
      exact Or.inl (Or.inl (Or.inl (Finset.mem_erase.2 ⟨hne_Pq, hxS⟩)))
    have hW_P_above : ∀ r : ℕ, (hr : r < P.length) → q < r → r ≠ q' → P[r]'hr ∉ W := by
      intro r hr hqr hrne hmem
      rcases List.mem_iff_getElem.1 hmem with ⟨idx, hidx, hget⟩
      have hrR : W[idx]'hidx ∈ (RightFin : Set V) := (hmem_RightFin _).2 ⟨r, hr, hqr, hget.symm⟩
      have hidx_last : idx = W.length - 1 := hW_R idx hidx hrR
      have hlast_eq : W[idx]'hidx = P[q']'hq' := by
        simpa [hidx_last, List.getLast_eq_getElem] using hW_last_eq.symm
      exact hrne ((List.Nodup.getElem_inj_iff hP.nodup (i := r) (j := q')
        (hi := hr) (hj := hq')).1 (hget.symm.trans hlast_eq))

    -- Branch A: `z ∈ R_lo`
    by_cases hz_lo : z ∈ R_lo
    · let idx_z := R_lo.idxOf z
      have hidx_z : idx_z < R_lo.length := List.idxOf_lt_length_iff.2 hz_lo
      let pref := R_lo.take (idx_z + 1)
      have hpref : SimplePath G pref := hRlo.take (by omega)
      have hpref_sub : ∀ x ∈ pref, x ∈ R_lo := fun x hx => List.mem_of_mem_take hx
      have hpref_head : pref.head hpref.nonempty = R_lo.head hRlo.nonempty := by
        simp [pref, List.head_eq_getElem]
      have hpref_last : pref.getLast hpref.nonempty = z := by
        have hlen_p : pref.length = idx_z + 1 := by simp [pref]; omega
        rw [List.getLast_eq_getElem]
        have h1 : pref[pref.length - 1]'(by omega) = pref[idx_z]'(by omega) := by congr 1; omega
        have h2 : pref[idx_z]'(by omega) = R_lo[idx_z]'hidx_z := by simp [pref]
        rw [h1, h2, List.getElem_idxOf hidx_z]
      have hdisj_splice : pref.dropLast.Disjoint W := by
        rw [List.disjoint_left]
        intro x hx hxW
        have hx_lo : x ∈ R_lo := hpref_sub x (List.dropLast_sublist _ |>.subset hx)
        have hx_ne_z : x ≠ z := by
          have hnp := hpref.nodup
          rw [← List.dropLast_append_getLast hpref.nonempty, List.nodup_append] at hnp
          exact fun h => hnp.2.2 x hx _ (List.mem_singleton_self _) (h.trans hpref_last.symm)
        have hx_tail : x ∈ W.tail := by
          have := (List.cons_head_tail hW.nonempty) ▸ hxW
          rcases List.mem_cons.1 this with rfl | ht
          · exact absurd rfl hx_ne_z
          · exact ht
        apply hW_tail_notL x hx_tail
        simp only [LeftFin, Finset.mem_union, List.mem_toFinset]
        exact Or.inl (Or.inl (Or.inr hx_lo))
      let R_hi' := pref.dropLast ++ W
      have hRhi' : SimplePath G R_hi' := hpref.splice hW hpref_last hdisj_splice
      have hRhi'_head : R_hi'.head hRhi'.nonempty = R_lo.head hRlo.nonempty := by
        by_cases hp_empty : pref.dropLast = []
        · have hlen1 : pref.length ≤ 1 := by
            have hdl := congrArg List.length hp_empty
            simp at hdl; omega
          have hzeq : z = R_lo.head hRlo.nonempty := by
            rw [← hpref_head, ← hpref_last, List.head_eq_getElem, List.getLast_eq_getElem]
            congr 1; omega
          simpa [R_hi', hp_empty] using hzeq
        · rw [List.head_append_of_ne_nil hp_empty, List.head_eq_getElem, ← hpref_head, List.head_eq_getElem]
          exact List.getElem_dropLast ..
      have hRhi'_last : R_hi'.getLast hRhi'.nonempty = P[q']'hq' := by
        rw [List.getLast_append_of_ne_nil _ hW.nonempty]
        exact hW_last_eq.symm
      have hdisj_new : R_hi.Disjoint R_hi' := by
        rw [List.disjoint_left]
        intro x hx_hi hx_new
        rw [List.mem_append] at hx_new
        rcases hx_new with hx_pr | hx_W
        · exact List.disjoint_left.1 hdisj_R (hpref_sub x (List.dropLast_sublist _ |>.subset hx_pr)) hx_hi
        · have hx_ne_z : x ≠ z := fun h => List.disjoint_left.1 hdisj_R hz_lo (h ▸ hx_hi)
          have hx_tail : x ∈ W.tail := by
            have := (List.cons_head_tail hW.nonempty) ▸ hx_W
            rcases List.mem_cons.1 this with rfl | ht
            · exact absurd rfl hx_ne_z
            · exact ht
          have hx_ne_Pq : x ≠ P[q]'hq_lt := fun h => hW_not_Pq (h ▸ hx_W)
          apply hW_tail_notL x hx_tail
          simp only [LeftFin, Finset.mem_union, Finset.mem_erase, List.mem_toFinset]
          exact Or.inl (Or.inr ⟨hx_ne_Pq, hx_hi⟩)
      refine ⟨q, q', hqb, hqq', ⟨by omega, hqq', hq', u, R_hi, R_hi', hRhi, hRhi', huS, hdisj_new,
        ?_, hlast_hi, hRhi'_last, hS_hi, ?_, ?_, ?_⟩⟩
      · rw [hRhi'_head]
        rcases hheads with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inr ⟨h2, h1⟩
        · exact Or.inl ⟨h2, h1⟩
      · intro x hx hxS
        rw [hRhi'_head]
        rw [List.mem_append] at hx
        rcases hx with hx_pr | hx_W
        · exact hS_lo x (hpref_sub x (List.dropLast_sublist _ |>.subset hx_pr)) hxS
        · have := (List.cons_head_tail hW.nonempty) ▸ hx_W
          rcases List.mem_cons.1 this with rfl | ht
          · exact hS_lo z hz_lo hxS
          · exact absurd hxS (hW_not_S_tail x ht)
      · intro r hr hqr hmem
        exact hP_hi r hr (by omega) (by omega) hmem
      · intro r hr hqr hrne hmem
        rw [List.mem_append] at hmem
        rcases hmem with hx_pr | hx_W
        · exact hP_lo r hr (by omega) (hpref_sub _ (List.dropLast_sublist _ |>.subset hx_pr))
        · exact hW_P_above r hr hqr hrne hx_W

    -- Branch B: `z ∈ R_hi`
    by_cases hz_hi : z ∈ R_hi
    · let idx_z := R_hi.idxOf z
      have hidx_z : idx_z < R_hi.length := List.idxOf_lt_length_iff.2 hz_hi
      have hz_ne_Pq : z ≠ P[q]'hq_lt := fun h => hW_not_Pq (h ▸ List.head_mem hW.nonempty)
      have hidx_lt_last : idx_z < R_hi.length - 1 := by
        by_contra hge
        have heq : idx_z = R_hi.length - 1 := by omega
        have : z = P[q]'hq_lt := by
          have h1 : R_hi[idx_z]'hidx_z = z := List.getElem_idxOf hidx_z
          rw [← h1, ← hlast_hi, List.getLast_eq_getElem]
          congr 1
        exact hz_ne_Pq this
      let pref := R_hi.take (idx_z + 1)
      have hpref : SimplePath G pref := hRhi.take (by omega)
      have hpref_sub : ∀ x ∈ pref, x ∈ R_hi := fun x hx => List.mem_of_mem_take hx
      have hpref_not_Pq : P[q]'hq_lt ∉ pref := by
        intro hmem
        rcases List.mem_iff_getElem.1 hmem with ⟨t, ht, hget⟩
        have ht_le : t ≤ idx_z := by simp [pref] at ht; omega
        have h1 : R_hi[t]'(by omega) = P[q]'hq_lt := by simpa [pref] using hget
        have h2 : R_hi[R_hi.length - 1]'(by have := List.length_pos_iff.2 hRhi.nonempty; omega) = P[q]'hq_lt := by
          simpa [List.getLast_eq_getElem] using hlast_hi
        have := (List.Nodup.getElem_inj_iff hRhi.nodup (i := t) (j := R_hi.length - 1)
          (hi := by omega) (hj := by have := List.length_pos_iff.2 hRhi.nonempty; omega)).1 (h1.trans h2.symm)
        omega
      have hpref_head : pref.head hpref.nonempty = R_hi.head hRhi.nonempty := by
        simp [pref, List.head_eq_getElem]
      have hpref_last : pref.getLast hpref.nonempty = z := by
        have hlen_p : pref.length = idx_z + 1 := by simp [pref]; omega
        rw [List.getLast_eq_getElem]
        have h1 : pref[pref.length - 1]'(by omega) = pref[idx_z]'(by omega) := by congr 1; omega
        have h2 : pref[idx_z]'(by omega) = R_hi[idx_z]'hidx_z := by simp [pref]
        rw [h1, h2, List.getElem_idxOf hidx_z]
      have hdisj_splice : pref.dropLast.Disjoint W := by
        rw [List.disjoint_left]
        intro x hx hxW
        have hx_p : x ∈ pref := List.dropLast_sublist _ |>.subset hx
        have hx_hi : x ∈ R_hi := hpref_sub x hx_p
        have hx_ne_Pq : x ≠ P[q]'hq_lt := fun h => hpref_not_Pq (h ▸ hx_p)
        have hx_ne_z : x ≠ z := by
          have hnp := hpref.nodup
          rw [← List.dropLast_append_getLast hpref.nonempty, List.nodup_append] at hnp
          exact fun h => hnp.2.2 x hx _ (List.mem_singleton_self _) (h.trans hpref_last.symm)
        have hx_tail : x ∈ W.tail := by
          have := (List.cons_head_tail hW.nonempty) ▸ hxW
          rcases List.mem_cons.1 this with rfl | ht
          · exact absurd rfl hx_ne_z
          · exact ht
        apply hW_tail_notL x hx_tail
        simp only [LeftFin, Finset.mem_union, Finset.mem_erase, List.mem_toFinset]
        exact Or.inl (Or.inr ⟨hx_ne_Pq, hx_hi⟩)
      let R_hi' := pref.dropLast ++ W
      have hRhi' : SimplePath G R_hi' := hpref.splice hW hpref_last hdisj_splice
      have hRhi'_head : R_hi'.head hRhi'.nonempty = R_hi.head hRhi.nonempty := by
        by_cases hp_empty : pref.dropLast = []
        · have hlen1 : pref.length ≤ 1 := by
            have hdl := congrArg List.length hp_empty
            simp at hdl; omega
          have hzeq : z = R_hi.head hRhi.nonempty := by
            rw [← hpref_head, ← hpref_last, List.head_eq_getElem, List.getLast_eq_getElem]
            congr 1; omega
          simpa [R_hi', hp_empty] using hzeq
        · rw [List.head_append_of_ne_nil hp_empty, List.head_eq_getElem, ← hpref_head, List.head_eq_getElem]
          exact List.getElem_dropLast ..
      have hRhi'_last : R_hi'.getLast hRhi'.nonempty = P[q']'hq' := by
        rw [List.getLast_append_of_ne_nil _ hW.nonempty]
        exact hW_last_eq.symm
      have hdisj_new : R_lo.Disjoint R_hi' := by
        rw [List.disjoint_left]
        intro x hx_lo hx_new
        rw [List.mem_append] at hx_new
        rcases hx_new with hx_pr | hx_W
        · exact List.disjoint_left.1 hdisj_R hx_lo (hpref_sub x (List.dropLast_sublist _ |>.subset hx_pr))
        · have hx_ne_z : x ≠ z := fun h => hz_lo (h ▸ hx_lo)
          have hx_tail : x ∈ W.tail := by
            have := (List.cons_head_tail hW.nonempty) ▸ hx_W
            rcases List.mem_cons.1 this with rfl | ht
            · exact absurd rfl hx_ne_z
            · exact ht
          apply hW_tail_notL x hx_tail
          simp only [LeftFin, Finset.mem_union, List.mem_toFinset]
          exact Or.inl (Or.inl (Or.inr hx_lo))
      refine ⟨p, q', hpb, hqq', ⟨hap, by omega, hq', u, R_lo, R_hi', hRlo, hRhi', huS, hdisj_new,
        by rwa [hRhi'_head], hlast_lo, hRhi'_last, hS_lo, ?_, hP_lo, ?_⟩⟩
      · intro x hx hxS
        rw [hRhi'_head]
        rw [List.mem_append] at hx
        rcases hx with hx_pr | hx_W
        · exact hS_hi x (hpref_sub x (List.dropLast_sublist _ |>.subset hx_pr)) hxS
        · have := (List.cons_head_tail hW.nonempty) ▸ hx_W
          rcases List.mem_cons.1 this with rfl | ht
          · exact hS_hi z hz_hi hxS
          · exact absurd hxS (hW_not_S_tail x ht)
      · intro r hr hpr hrne hmem
        rw [List.mem_append] at hmem
        rcases hmem with hx_pr | hx_W
        · have hx_p : P[r]'hr ∈ pref := List.dropLast_sublist _ |>.subset hx_pr
          by_cases hrq : r = q
          · subst r; exact hpref_not_Pq hx_p
          · exact hP_hi r hr hpr hrq (hpref_sub _ hx_p)
        · by_cases hrq : r = q
          · subst r; exact hW_not_Pq hx_W
          · by_cases hlt : r < q
            · have := (List.cons_head_tail hW.nonempty) ▸ hx_W
              rcases List.mem_cons.1 this with hrz | ht
              · exact hP_hi r hr hpr hrq (hrz.symm ▸ hz_hi)
              · apply hW_tail_notL (P[r]'hr) ht
                simp only [LeftFin, Finset.mem_union]
                exact Or.inr ((hmem_MidP _).2 ⟨r, hr, hpr, hlt, rfl⟩)
            · exact hW_P_above r hr (by omega) hrne hx_W

    -- Branch C: `z ∈ MidP`
    by_cases hz_mid : z ∈ MidP
    · rcases (hmem_MidP z).1 hz_mid with ⟨r₀, hr₀, hpr₀, hr₀q, hPr₀⟩
      obtain ⟨hslice, hslice_len, hslice_head, hslice_last, hslice_mem⟩ :=
        simplePath_slice (G := G) hP (le_of_lt hpr₀) hr₀
      let seg := (P.drop p).take (r₀ - p + 1)
      have hdisj_lo_seg : R_lo.dropLast.Disjoint seg := by
        rw [List.disjoint_left]
        intro x hx_lo hx_seg
        rcases (hslice_mem x).1 hx_seg with ⟨k, hk, _, _, rfl⟩
        by_cases hkp : k = p
        · subst k
          have hnp := hRlo.nodup
          rw [← List.dropLast_append_getLast hRlo.nonempty, List.nodup_append] at hnp
          exact hnp.2.2 _ hx_lo _ (List.mem_singleton_self _) hlast_lo.symm
        · exact hP_lo k hk (by omega) (List.dropLast_sublist _ |>.subset hx_lo)
      let ext₁ := R_lo.dropLast ++ seg
      have hext₁ : SimplePath G ext₁ :=
        hRlo.splice hslice (hlast_lo.trans (hslice_head hslice.nonempty).symm) hdisj_lo_seg
      have hext₁_last : ext₁.getLast hext₁.nonempty = z := by
        rw [List.getLast_append_of_ne_nil _ hslice.nonempty, hslice_last hslice.nonempty, hPr₀]
      have hdisj_ext₁_W : ext₁.dropLast.Disjoint W := by
        rw [List.disjoint_left]
        intro x hx_e hxW
        have hx_sub : x ∈ ext₁ := List.dropLast_sublist _ |>.subset hx_e
        have hx_ne_z : x ≠ z := by
          have hnp := hext₁.nodup
          rw [← List.dropLast_append_getLast hext₁.nonempty, List.nodup_append] at hnp
          exact fun h => hnp.2.2 x hx_e _ (List.mem_singleton_self _) (h.trans hext₁_last.symm)
        have hx_tail : x ∈ W.tail := by
          have := (List.cons_head_tail hW.nonempty) ▸ hxW
          rcases List.mem_cons.1 this with rfl | ht
          · exact absurd rfl hx_ne_z
          · exact ht
        apply hW_tail_notL x hx_tail
        rw [List.mem_append] at hx_sub
        rcases hx_sub with hx_lo | hx_seg
        · simp only [LeftFin, Finset.mem_union, List.mem_toFinset]
          exact Or.inl (Or.inl (Or.inr (List.dropLast_sublist _ |>.subset hx_lo)))
        · rcases (hslice_mem x).1 hx_seg with ⟨k, hk, _, _, rfl⟩
          by_cases hkp : k = p
          · subst k
            simp only [LeftFin, Finset.mem_union, List.mem_toFinset]
            exact Or.inl (Or.inl (Or.inr (hlast_lo ▸ List.getLast_mem hRlo.nonempty)))
          · simp only [LeftFin, Finset.mem_union]
            exact Or.inr ((hmem_MidP _).2 ⟨k, hk, by omega, by omega, rfl⟩)
      let R_hi' := ext₁.dropLast ++ W
      have hRhi' : SimplePath G R_hi' := hext₁.splice hW hext₁_last hdisj_ext₁_W
      have hext₁_head : ext₁.head hext₁.nonempty = R_lo.head hRlo.nonempty := by
        by_cases hdl : R_lo.dropLast = []
        · have hlen1 : R_lo.length ≤ 1 := by
            cases R_lo with
            | nil => simp
            | cons _ t₁ => cases t₁ with | nil => simp | cons _ _ => exfalso; exact List.cons_ne_nil _ _ hdl
          have hpeq : R_lo.head hRlo.nonempty = P[p]'(by omega) := by
            rw [← hlast_lo, List.head_eq_getElem, List.getLast_eq_getElem]
            congr 1; omega
          simpa [ext₁, hdl, hpeq] using hslice_head hslice.nonempty
        · rw [List.head_append_of_ne_nil hdl, List.head_eq_getElem, List.head_eq_getElem]
          exact List.getElem_dropLast ..
      have hRhi'_head : R_hi'.head hRhi'.nonempty = R_lo.head hRlo.nonempty := by
        have hext₁_dl_ne : ext₁.dropLast ≠ [] := by
          have : 2 ≤ seg.length := by simp [seg, hslice_len]; omega
          have : 2 ≤ ext₁.length := by simp [ext₁]; omega
          intro h
          have := congrArg List.length h
          simp at this; omega
        rw [List.head_append_of_ne_nil hext₁_dl_ne, List.head_eq_getElem, ← hext₁_head, List.head_eq_getElem]
        exact List.getElem_dropLast ..
      have hRhi'_last : R_hi'.getLast hRhi'.nonempty = P[q']'hq' := by
        rw [List.getLast_append_of_ne_nil _ hW.nonempty]
        exact hW_last_eq.symm
      have hdisj_new : R_hi.Disjoint R_hi' := by
        rw [List.disjoint_left]
        intro x hx_hi hx_new
        rw [List.mem_append] at hx_new
        rcases hx_new with hx_e | hx_W
        · have hx_sub := List.dropLast_sublist _ |>.subset hx_e
          rw [List.mem_append] at hx_sub
          rcases hx_sub with hx_lo | hx_seg
          · exact List.disjoint_left.1 hdisj_R (List.dropLast_sublist _ |>.subset hx_lo) hx_hi
          · rcases (hslice_mem x).1 hx_seg with ⟨k, hk, _, _, rfl⟩
            by_cases hkp : k = p
            · subst k
              exact List.disjoint_left.1 hdisj_R (hlast_lo ▸ List.getLast_mem hRlo.nonempty) hx_hi
            · exact hP_hi k hk (by omega) (by omega) hx_hi
        · have hx_ne_z : x ≠ z := fun h => hz_hi (h ▸ hx_hi)
          have hx_tail : x ∈ W.tail := by
            have := (List.cons_head_tail hW.nonempty) ▸ hx_W
            rcases List.mem_cons.1 this with rfl | ht
            · exact absurd rfl hx_ne_z
            · exact ht
          have hx_ne_Pq : x ≠ P[q]'hq_lt := fun h => hW_not_Pq (h ▸ hx_W)
          apply hW_tail_notL x hx_tail
          simp only [LeftFin, Finset.mem_union, Finset.mem_erase, List.mem_toFinset]
          exact Or.inl (Or.inr ⟨hx_ne_Pq, hx_hi⟩)
      refine ⟨q, q', hqb, hqq', ⟨by omega, hqq', hq', u, R_hi, R_hi', hRhi, hRhi', huS, hdisj_new,
        ?_, hlast_hi, hRhi'_last, hS_hi, ?_, ?_, ?_⟩⟩
      · rw [hRhi'_head]
        rcases hheads with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inr ⟨h2, h1⟩
        · exact Or.inl ⟨h2, h1⟩
      · intro x hx hxS
        rw [hRhi'_head]
        rw [List.mem_append] at hx
        rcases hx with hx_e | hx_W
        · have hx_sub := List.dropLast_sublist _ |>.subset hx_e
          rw [List.mem_append] at hx_sub
          rcases hx_sub with hx_lo | hx_seg
          · exact hS_lo x (List.dropLast_sublist _ |>.subset hx_lo) hxS
          · rcases (hslice_mem x).1 hx_seg with ⟨k, hk, _, _, rfl⟩
            by_cases hka : k = a
            · subst k
              have hpa : p = a := by omega
              subst p
              exact hS_lo _ (hlast_lo ▸ List.getLast_mem hRlo.nonempty) hxS
            · exact absurd hxS (hPS_disj k hk (by omega))
        · have := (List.cons_head_tail hW.nonempty) ▸ hx_W
          rcases List.mem_cons.1 this with rfl | ht
          · exact absurd (hPr₀ ▸ hxS) (hPS_disj r₀ hr₀ (by omega))
          · exact absurd hxS (hW_not_S_tail x ht)
      · intro r hr hqr hmem
        exact hP_hi r hr (by omega) (by omega) hmem
      · intro r hr hqr hrne hmem
        rw [List.mem_append] at hmem
        rcases hmem with hx_e | hx_W
        · have hx_sub := List.dropLast_sublist _ |>.subset hx_e
          rw [List.mem_append] at hx_sub
          rcases hx_sub with hx_lo | hx_seg
          · exact hP_lo r hr (by omega) (List.dropLast_sublist _ |>.subset hx_lo)
          · rcases (hslice_mem _).1 hx_seg with ⟨k, hk, _, _, heq⟩
            have := (List.Nodup.getElem_inj_iff hP.nodup (i := k) (j := r) (hi := hk) (hj := hr)).1 heq
            omega
        · exact hW_P_above r hr hqr hrne hx_W

    -- Branch D: `z ∈ S.erase P[q]` and `z ∉ R_lo ∪ R_hi ∪ MidP`!
    · have hzS : z ∈ S := by
        simp only [LeftFin, Finset.mem_union, Finset.mem_erase, List.mem_toFinset] at hzL
        rcases hzL with (((⟨_, hs⟩ | hlo) | ⟨_, hhi⟩) | hmid)
        · exact hs
        · exact absurd hlo hz_lo
        · exact absurd hhi hz_hi
        · exact absurd hmid hz_mid
      have hW_S : ∀ x ∈ W, x ∈ S → x = W.head hW.nonempty := by
        intro x hxW hxS
        have := (List.cons_head_tail hW.nonempty) ▸ hxW
        rcases List.mem_cons.1 this with rfl | ht
        · rfl
        · exact absurd hxS (hW_not_S_tail x ht)
      rcases hheads with ⟨hlo_pa, _⟩ | ⟨_, hhi_pa⟩
      · have hz_ne_Pa : z ≠ P[a]'(by omega) :=
          fun h => hz_lo (h ▸ hlo_pa ▸ List.head_mem hRlo.nonempty)
        have hz_erase : z ∈ S.erase (P[a]'(by omega)) := Finset.mem_erase.2 ⟨hz_ne_Pa, hzS⟩
        have hdisj_lo_W : R_lo.Disjoint W := by
          rw [List.disjoint_left]
          intro x hx_lo hxW
          have := (List.cons_head_tail hW.nonempty) ▸ hxW
          rcases List.mem_cons.1 this with rfl | ht
          · exact hz_lo hx_lo
          · apply hW_tail_notL x ht
            simp only [LeftFin, Finset.mem_union, List.mem_toFinset]
            exact Or.inl (Or.inl (Or.inr hx_lo))
        refine ⟨p, q', hpb, hqq', ⟨hap, by omega, hq', z, R_lo, W, hRlo, hW, hz_erase, hdisj_lo_W,
          Or.inl ⟨hlo_pa, rfl⟩, hlast_lo, hW_last_eq.symm, hS_lo, hW_S, hP_lo, ?_⟩⟩
        intro r hr hpr hrne hmem
        by_cases hrq : r = q
        · subst r; exact hW_not_Pq hmem
        · by_cases hlt : r < q
          · have hmid : P[r]'hr ∈ MidP := (hmem_MidP _).2 ⟨r, hr, hpr, hlt, rfl⟩
            have := (List.cons_head_tail hW.nonempty) ▸ hmem
            rcases List.mem_cons.1 this with hrz | ht
            · have hrz' : P[r]'hr = z := hrz
              exact hz_mid (hrz' ▸ hmid)
            · apply hW_tail_notL (P[r]'hr) ht
              simp only [LeftFin, Finset.mem_union]
              exact Or.inr hmid
          · exact hW_P_above r hr (by omega) hrne hmem
      · have hz_ne_Pa : z ≠ P[a]'(by omega) :=
          fun h => hz_hi (h ▸ hhi_pa ▸ List.head_mem hRhi.nonempty)
        have hz_erase : z ∈ S.erase (P[a]'(by omega)) := Finset.mem_erase.2 ⟨hz_ne_Pa, hzS⟩
        have hdisj_hi_W : R_hi.Disjoint W := by
          rw [List.disjoint_left]
          intro x hx_hi hxW
          have := (List.cons_head_tail hW.nonempty) ▸ hxW
          rcases List.mem_cons.1 this with rfl | ht
          · exact hz_hi hx_hi
          · have hx_ne_Pq : x ≠ P[q]'hq_lt := fun h => hW_not_Pq (h ▸ hxW)
            apply hW_tail_notL x ht
            simp only [LeftFin, Finset.mem_union, Finset.mem_erase, List.mem_toFinset]
            exact Or.inl (Or.inr ⟨hx_ne_Pq, hx_hi⟩)
        refine ⟨q, q', hqb, hqq', ⟨by omega, hqq', hq', z, R_hi, W, hRhi, hW, hz_erase, hdisj_hi_W,
          Or.inl ⟨hhi_pa, rfl⟩, hlast_hi, hW_last_eq.symm, hS_hi, hW_S, ?_, ?_⟩⟩
        · intro r hr hqr hmem
          exact hP_hi r hr (by omega) (by omega) hmem
        · intro r hr hqr hrne hmem
          exact hW_P_above r hr hqr hrne hmem

  -- Step 3: Iterate `hstep` by decreasing measure `b + 1 - q` until `q > b`!
  have hreach : ∀ (rem : ℕ) (p q : ℕ), b + 1 - q ≤ rem → p ≤ b → SpinePair (G := G) P S a p q →
      ∃ p_f β : ℕ, p_f ≤ b ∧ b < β ∧ SpinePair (G := G) P S a p_f β := by
    intro rem
    induction rem with
    | zero =>
      intro p q hrem hpb hpair
      exact ⟨p, q, hpb, by omega, hpair⟩
    | succ rem' ih =>
      intro p q hrem hpb hpair
      by_cases hqb : q ≤ b
      · obtain ⟨p', q', hp'b, hqq', hpair'⟩ := hstep p q hpb hqb hpair
        exact ih p' q' (by omega) hp'b hpair'
      · exact ⟨p, q, hpb, by omega, hpair⟩
  rcases hbase with ⟨p₀, q₀, hp₀b, hpair₀⟩
  obtain ⟨p_f, β, hpf_b, hbβ, hpair_f⟩ := hreach (b + 1) p₀ q₀ (by omega) hp₀b hpair₀
  rcases hpair_f with ⟨hap_f, _, hβ_lt, u, R_lo, R_hi, hRlo, hRhi, huS, hdisj_R, hheads,
    hlast_lo, hlast_hi, hS_lo, hS_hi, hP_lo, hP_hi⟩
  obtain ⟨hslice, _, hslice_head, hslice_last, hslice_mem⟩ :=
    simplePath_slice (G := G) hP hpf_b (by omega : b < P.length)
  let seg_b := (P.drop p_f).take (b - p_f + 1)
  have hdisj_lo_segb : R_lo.dropLast.Disjoint seg_b := by
    rw [List.disjoint_left]
    intro x hx_lo hx_seg
    rcases (hslice_mem x).1 hx_seg with ⟨k, hk, _, _, rfl⟩
    by_cases hkp : k = p_f
    · subst k
      have hnp := hRlo.nodup
      rw [← List.dropLast_append_getLast hRlo.nonempty, List.nodup_append] at hnp
      exact hnp.2.2 _ hx_lo _ (List.mem_singleton_self _) hlast_lo.symm
    · exact hP_lo k hk (by omega) (List.dropLast_sublist _ |>.subset hx_lo)
  let R_b := R_lo.dropLast ++ seg_b
  have hRb : SimplePath G R_b :=
    hRlo.splice hslice (hlast_lo.trans (hslice_head hslice.nonempty).symm) hdisj_lo_segb
  have hRb_head : R_b.head hRb.nonempty = R_lo.head hRlo.nonempty := by
    by_cases hdl : R_lo.dropLast = []
    · have hlen1 : R_lo.length ≤ 1 := by
        cases R_lo with
        | nil => simp
        | cons _ t₁ => cases t₁ with | nil => simp | cons _ _ => simp at hdl
      have hpeq : R_lo.head hRlo.nonempty = P[p_f]'(by omega) := by
        rw [← hlast_lo, List.head_eq_getElem, List.getLast_eq_getElem]
        congr 1; omega
      simpa [R_b, hdl, hpeq] using hslice_head hslice.nonempty
    · rw [List.head_append_of_ne_nil hdl, List.head_eq_getElem, List.head_eq_getElem]
      exact List.getElem_dropLast ..
  have hRb_last : R_b.getLast hRb.nonempty = P[b]'(by omega) := by
    rw [List.getLast_append_of_ne_nil _ hslice.nonempty, hslice_last hslice.nonempty]
  have hdisj_final : R_b.Disjoint R_hi := by
    rw [List.disjoint_left]
    intro x hx_b hx_hi
    rw [List.mem_append] at hx_b
    rcases hx_b with hx_lo | hx_seg
    · exact List.disjoint_left.1 hdisj_R (List.dropLast_sublist _ |>.subset hx_lo) hx_hi
    · rcases (hslice_mem x).1 hx_seg with ⟨k, hk, _, _, rfl⟩
      by_cases hkp : k = p_f
      · subst k
        exact List.disjoint_left.1 hdisj_R (hlast_lo ▸ List.getLast_mem hRlo.nonempty) hx_hi
      · exact hP_hi k hk (by omega) (by omega) hx_hi
  refine ⟨u, β, hβ_lt, R_b, R_hi, hRb, hRhi, huS, hbβ, hdisj_final,
    by rwa [hRb_head], hRb_last, hlast_hi, ?_, hS_hi, ?_, ?_⟩
  · intro x hx hxS
    rw [hRb_head]
    rw [List.mem_append] at hx
    rcases hx with hx_lo | hx_seg
    · exact hS_lo x (List.dropLast_sublist _ |>.subset hx_lo) hxS
    · rcases (hslice_mem x).1 hx_seg with ⟨k, hk, _, _, rfl⟩
      by_cases hka : k = a
      · subst k
        have hpa : p_f = a := by omega
        subst hpa
        exact hS_lo _ (hlast_lo ▸ List.getLast_mem hRlo.nonempty) hxS
      · exact absurd hxS (hPS_disj k hk (by omega))
  · intro k hk hbk hmem
    rw [List.mem_append] at hmem
    rcases hmem with hx_lo | hx_seg
    · by_cases hkp : k = p_f
      · omega
      · exfalso
        exact hP_lo k hk (by omega) (List.dropLast_sublist _ |>.subset hx_lo)
    · rcases (hslice_mem _).1 hx_seg with ⟨k', hk', _, _, heq⟩
      have := (List.Nodup.getElem_inj_iff hP.nodup (i := k') (j := k) (hi := hk') (hj := hk)).1 heq
      omega
  · intro k hk hbk hmem
    by_contra hkβ
    by_cases hkp : k = p_f
    · subst k
      have hkb : p_f = b := by omega
      subst hkb
      exact List.disjoint_left.1 hdisj_final (hRb_last ▸ List.getLast_mem hRb.nonempty) hmem
    · exact hP_hi k hk (by omega) hkβ hmem

end SpineStepping

end Erdos1012Proofs
