/-
Copyright 2026 Tyler Wildberger.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Erdos1012Proofs.KopylovCircumference

/-!
# Bondy's Weak Pancyclicity Theorem and Woodall's Pancyclic-Range Theorem (`BondyPancyclic.lean`)

Proves:
1. `pancyclic_of_consecutive_degree_sum` & `hamiltonian_pancyclic` (Bondy 1971, *Pancyclic graphs I*):
   every `c`-vertex Hamiltonian graph (`c ≥ 3`) with `c^2 < 4 * e(H)` contains a cycle of length `l`
   for every `3 ≤ l ≤ c`, established via a clean `(c - 4)`-element chord bijection.
2. `outside_cycle_edges_le`: for any maximum-length cycle `C` of length `c ≥ 3` in an `n`-vertex
   graph `G`, `2 * e(G) ≤ 2 * e(G[C]) + c * (n - c)`.
3. `woodall_pancyclic_main`, `erdos_1012_main`, `erdos_1012_ore`, and `erdos_1012_bondy`, completing
   every target theorem of `Challenge.lean`.
-/

@[expose] public section

open Finset SimpleGraph

namespace Erdos1012Proofs

section HamiltonianPancyclicity

variable {W : Type} [Fintype W] [DecidableEq W]

/--
**Bondy's Consecutive-Vertex Lemma (1971):**
If `H` on `c` vertices (`c ≥ 3`) has a Hamiltonian cycle `cyc` (`cyc.length = c`) whose first two
vertices satisfy `c + 1 ≤ H.degree cyc[0] + H.degree cyc[1]`, then `H` contains a cycle of every
length `l ∈ [3, c]`.
-/
theorem pancyclic_of_consecutive_degree_sum {H : SimpleGraph W} [DecidableRel H.Adj]
    {c : ℕ} (hcW : Fintype.card W = c)
    {cyc : List W} (hcyc : SimpleCycle H cyc) (hclen : cyc.length = c)
    (hdeg_sum : c + 1 ≤ H.degree (cyc[0]'(by have := hcyc.three_le; omega)) +
                        H.degree (cyc[1]'(by have := hcyc.three_le; omega)))
    {l : ℕ} (hl3 : 3 ≤ l) (hlc : l ≤ c) :
    l ∈ cycleLengths H := by
  have hc3 : 3 ≤ c := hclen ▸ hcyc.three_le
  by_cases hleq : l = c
  · subst hleq; rw [← hclen]; exact hcyc.mem_cycleLengths
  have hl_lt : l ≤ c - 1 := by omega
  have hc4 : 4 ≤ c := by omega
  let v₀ := cyc[0]'(by omega)
  let v₁ := cyc[1]'(by omega)
  -- Bijection `g : Fin c → W` given by `i ↦ cyc[i]`.
  let g : Fin c → W := fun i => cyc[i.val]'(hclen ▸ i.isLt)
  have hg_inj : Function.Injective g := fun i j hij =>
    Fin.ext ((List.Nodup.getElem_inj_iff hcyc.nodup (i := i.val) (j := j.val)
      (hi := hclen ▸ i.isLt) (hj := hclen ▸ j.isLt)).1 hij)
  have hg_bij : Function.Bijective g :=
    (Fintype.bijective_iff_injective_and_card g).2 ⟨hg_inj, by simp [hcW]⟩
  have hg_surj : Function.Surjective g := hg_bij.2
  -- Express `H.degree v₀` and `H.degree v₁` via index sets `A ⊆ [2, c - 2]` and `B ⊆ [3, c - 1]`.
  let A : Finset ℕ := (Finset.Icc 2 (c - 2)).filter
    (fun k => if hk : k < cyc.length then H.Adj v₀ (cyc[k]'hk) else False)
  let B : Finset ℕ := (Finset.Icc 3 (c - 1)).filter
    (fun b => if hb : b < cyc.length then H.Adj v₁ (cyc[b]'hb) else False)
  have hA_mem : ∀ k, k ∈ A ↔ 2 ≤ k ∧ k ≤ c - 2 ∧ ∃ hk : k < cyc.length, H.Adj v₀ (cyc[k]'hk) := by
    intro k
    simp only [A, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h1, h2⟩, hif⟩
      have hk : k < cyc.length := by omega
      exact ⟨h1, h2, hk, by simpa [hk] using hif⟩
    · rintro ⟨h1, h2, hk, hadj⟩
      exact ⟨⟨h1, h2⟩, by simp [hk, hadj]⟩
  have hB_mem : ∀ b, b ∈ B ↔ 3 ≤ b ∧ b ≤ c - 1 ∧ ∃ hb : b < cyc.length, H.Adj v₁ (cyc[b]'hb) := by
    intro b
    simp only [B, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h1, h2⟩, hif⟩
      have hb : b < cyc.length := by omega
      exact ⟨h1, h2, hb, by simpa [hb] using hif⟩
    · rintro ⟨h1, h2, hb, hadj⟩
      exact ⟨⟨h1, h2⟩, by simp [hb, hadj]⟩
  have hadj_01 : H.Adj v₀ v₁ := hcyc.chain.getElem_adj 0 (by omega)
  have hadj_12 : H.Adj v₁ (cyc[2]'(by omega)) := hcyc.chain.getElem_adj 1 (by omega)
  have hadj_last0 : H.Adj (cyc[c - 1]'(by omega)) v₀ := by
    have hcl := hcyc.close hcyc.nonempty
    rw [List.getLast_eq_getElem, List.head_eq_getElem] at hcl
    have hsub : cyc[cyc.length - 1]'(by omega) = cyc[c - 1]'(by omega) := by congr 1; omega
    rwa [← hsub]
  have hdeg_v₀ : H.degree v₀ = 2 + A.card := by
    rw [← card_neighborFinset_eq_degree]
    let All₀ : Finset ℕ := insert 1 (insert (c - 1) A)
    have h1_not : 1 ∉ insert (c - 1) A := by
      simp only [Finset.mem_insert]
      rintro (h1 | h2)
      · omega
      · have := ((hA_mem 1).1 h2).1; omega
    have hc1_not : c - 1 ∉ A := fun h => by have := ((hA_mem _).1 h).2.1; omega
    have hAll₀_card : All₀.card = 2 + A.card := by
      dsimp [All₀]
      rw [Finset.card_insert_of_notMem h1_not, Finset.card_insert_of_notMem hc1_not]
      omega
    let fC : ℕ → W := fun k => if hk : k < cyc.length then cyc[k]'hk else v₀
    have hinj₀ : Set.InjOn fC (All₀ : Set ℕ) := by
      intro k₁ hk₁ k₂ hk₂ heq
      have hlt₁ : k₁ < cyc.length := by
        simp only [All₀, Finset.mem_coe, Finset.mem_insert] at hk₁
        rcases hk₁ with rfl | rfl | hA
        · omega
        · omega
        · have := ((hA_mem k₁).1 hA).2.1; omega
      have hlt₂ : k₂ < cyc.length := by
        simp only [All₀, Finset.mem_coe, Finset.mem_insert] at hk₂
        rcases hk₂ with rfl | rfl | hA
        · omega
        · omega
        · have := ((hA_mem k₂).1 hA).2.1; omega
      simp only [fC, hlt₁, hlt₂, ↓reduceDIte] at heq
      exact (List.Nodup.getElem_inj_iff hcyc.nodup (i := k₁) (j := k₂) (hi := hlt₁) (hj := hlt₂)).1 heq
    have himg₀ : All₀.image fC = H.neighborFinset v₀ := by
      ext w
      simp only [Finset.mem_image, mem_neighborFinset]
      constructor
      · rintro ⟨k, hk, rfl⟩
        simp only [All₀, Finset.mem_insert] at hk
        rcases hk with rfl | rfl | hkA
        · have h1 : 1 < cyc.length := by omega
          simpa [fC, h1] using hadj_01
        · have hc1 : c - 1 < cyc.length := by omega
          simpa [fC, hc1] using hadj_last0.symm
        · rcases (hA_mem k).1 hkA with ⟨_, _, hkl, hadj⟩
          simpa [fC, hkl] using hadj
      · intro hadj
        obtain ⟨⟨k, hk_c⟩, rfl⟩ := hg_surj w
        have hk_len : k < cyc.length := by omega
        have hk_ne0 : k ≠ 0 := fun h => by subst k; exact hadj.ne rfl
        refine ⟨k, ?_, by simp [fC, hk_len, g]⟩
        simp only [All₀, Finset.mem_insert]
        by_cases hk1 : k = 1
        · exact Or.inl hk1
        · by_cases hkc1 : k = c - 1
          · exact Or.inr (Or.inl hkc1)
          · exact Or.inr (Or.inr ((hA_mem k).2 ⟨by omega, by omega, hk_len, hadj⟩))
    rw [← himg₀, Finset.card_image_of_injOn hinj₀, hAll₀_card]
  have hdeg_v₁ : H.degree v₁ = 2 + B.card := by
    rw [← card_neighborFinset_eq_degree]
    let All₁ : Finset ℕ := insert 0 (insert 2 B)
    have h0_not : 0 ∉ insert 2 B := by
      simp only [Finset.mem_insert]
      rintro (h1 | h2)
      · omega
      · have := ((hB_mem 0).1 h2).1; omega
    have h2_not : 2 ∉ B := fun h => by have := ((hB_mem 2).1 h).1; omega
    have hAll₁_card : All₁.card = 2 + B.card := by
      dsimp [All₁]
      rw [Finset.card_insert_of_notMem h0_not, Finset.card_insert_of_notMem h2_not]
      omega
    let fC : ℕ → W := fun k => if hk : k < cyc.length then cyc[k]'hk else v₀
    have hinj₁ : Set.InjOn fC (All₁ : Set ℕ) := by
      intro k₁ hk₁ k₂ hk₂ heq
      have hlt₁ : k₁ < cyc.length := by
        simp only [All₁, Finset.mem_coe, Finset.mem_insert] at hk₁
        rcases hk₁ with rfl | rfl | hB
        · omega
        · omega
        · have := ((hB_mem k₁).1 hB).2.1; omega
      have hlt₂ : k₂ < cyc.length := by
        simp only [All₁, Finset.mem_coe, Finset.mem_insert] at hk₂
        rcases hk₂ with rfl | rfl | hB
        · omega
        · omega
        · have := ((hB_mem k₂).1 hB).2.1; omega
      simp only [fC, hlt₁, hlt₂, ↓reduceDIte] at heq
      exact (List.Nodup.getElem_inj_iff hcyc.nodup (i := k₁) (j := k₂) (hi := hlt₁) (hj := hlt₂)).1 heq
    have himg₁ : All₁.image fC = H.neighborFinset v₁ := by
      ext w
      simp only [Finset.mem_image, mem_neighborFinset]
      constructor
      · rintro ⟨k, hk, rfl⟩
        simp only [All₁, Finset.mem_insert] at hk
        rcases hk with rfl | rfl | hkB
        · have h0 : 0 < cyc.length := by omega
          simpa [fC, h0] using hadj_01.symm
        · have h2 : 2 < cyc.length := by omega
          simpa [fC, h2] using hadj_12
        · rcases (hB_mem k).1 hkB with ⟨_, _, hkl, hadj⟩
          simpa [fC, hkl] using hadj
      · intro hadj
        obtain ⟨⟨k, hk_c⟩, rfl⟩ := hg_surj w
        have hk_len : k < cyc.length := by omega
        have hk_ne1 : k ≠ 1 := fun h => by subst k; exact hadj.ne rfl
        refine ⟨k, ?_, by simp [fC, hk_len, g]⟩
        simp only [All₁, Finset.mem_insert]
        by_cases hk0 : k = 0
        · exact Or.inl hk0
        · by_cases hk2 : k = 2
          · exact Or.inr (Or.inl hk2)
          · exact Or.inr (Or.inr ((hB_mem k).2 ⟨by omega, by omega, hk_len, hadj⟩))
    rw [← himg₁, Finset.card_image_of_injOn hinj₁, hAll₁_card]

  -- Suppose by contradiction `l ∉ cycleLengths H`!
  by_contra hmiss
  have hcyc_path : SimplePath H cyc := ⟨hcyc.nonempty, hcyc.nodup, hcyc.chain⟩
  -- Helper to verify a list of distinct indices `idxs : List ℕ` (`∀ k ∈ idxs, k < c`) forms an `l`-cycle!
  have mk_index_cycle : ∀ (idxs : List ℕ),
      idxs.length = l → idxs.Nodup → (hibound : ∀ k ∈ idxs, k < c) →
      (∀ i : ℕ, (hi : i < idxs.length) →
        let k₁ := idxs[i]'hi
        let k₂ := idxs[(i + 1) % idxs.length]'(Nat.mod_lt _ (by omega))
        H.Adj (cyc[k₁]'(by have := hibound _ (List.getElem_mem hi); omega))
              (cyc[k₂]'(by have := hibound _ (List.getElem_mem (Nat.mod_lt (i + 1) (by omega))); omega))) →
      False := by
    intro idxs hilen hinodup hibound hiadj
    let fIdx : ℕ → W := fun k => if hk : k < cyc.length then cyc[k]'hk else v₀
    let cl := idxs.map fIdx
    have hcl_len : cl.length = l := by simp [cl, hilen]
    have hcl_nodup : cl.Nodup := by
      rw [List.nodup_iff_injective_getElem]
      intro ⟨i, hi⟩ ⟨j, hj⟩ heq
      dsimp only at heq
      have hi' : i < idxs.length := by simpa [cl] using hi
      have hj' : j < idxs.length := by simpa [cl] using hj
      have hk1 : idxs[i]'hi' < cyc.length := by have := hibound _ (List.getElem_mem hi'); omega
      have hk2 : idxs[j]'hj' < cyc.length := by have := hibound _ (List.getElem_mem hj'); omega
      have hget : cyc[idxs[i]'hi']'hk1 = cyc[idxs[j]'hj']'hk2 := by
        simpa [cl, fIdx, hk1, hk2] using heq
      have hk_eq := (List.Nodup.getElem_inj_iff hcyc.nodup (hi := hk1) (hj := hk2)).1 hget
      exact Fin.ext ((List.Nodup.getElem_inj_iff hinodup (hi := hi') (hj := hj')).1 hk_eq)
    have hcl_cyc : SimpleCycle H cl := by
      refine ⟨by omega, hcl_nodup, adjChain_of_getElem cl fun i hi => ?_, fun hne => ?_⟩
      · have hi' : i + 1 < idxs.length := by simpa [cl] using hi
        have hk1 : idxs[i]'(Nat.lt_of_succ_lt hi') < cyc.length := by
          have := hibound _ (List.getElem_mem (Nat.lt_of_succ_lt hi')); omega
        have hk2 : idxs[i + 1]'hi' < cyc.length := by
          have := hibound _ (List.getElem_mem hi'); omega
        have hk2_mod : idxs[(i + 1) % idxs.length]'(Nat.mod_lt _ (by omega)) < cyc.length := by
          have := hibound _ (List.getElem_mem (Nat.mod_lt (i + 1) (by omega))); omega
        have hmod : (i + 1) % idxs.length = i + 1 := Nat.mod_eq_of_lt hi'
        have hadj := hiadj i (Nat.lt_of_succ_lt hi')
        dsimp only at hadj
        have h2_eq : cyc[idxs[(i + 1) % idxs.length]'(Nat.mod_lt _ (by omega))]'hk2_mod =
            cyc[idxs[i + 1]'hi']'hk2 := by
          congr 1; simp [hmod]
        rw [h2_eq] at hadj
        simpa [cl, fIdx, hk1, hk2] using hadj
      · rw [List.getLast_eq_getElem, List.head_eq_getElem]
        have hlast_i : idxs.length - 1 < idxs.length := by omega
        have h0_i : 0 < idxs.length := by omega
        have hk1 : idxs[idxs.length - 1]'hlast_i < cyc.length := by
          have := hibound _ (List.getElem_mem hlast_i); omega
        have hk2 : idxs[0]'h0_i < cyc.length := by
          have := hibound _ (List.getElem_mem h0_i); omega
        have hk2_mod : idxs[(idxs.length - 1 + 1) % idxs.length]'(Nat.mod_lt _ (by omega)) < cyc.length := by
          have := hibound _ (List.getElem_mem (Nat.mod_lt (idxs.length - 1 + 1) (by omega))); omega
        have hmod : (idxs.length - 1 + 1) % idxs.length = 0 := by
          have : idxs.length - 1 + 1 = idxs.length := by omega
          simp [this]
        have hadj := hiadj (idxs.length - 1) hlast_i
        dsimp only at hadj
        have h2_eq : cyc[idxs[(idxs.length - 1 + 1) % idxs.length]'(Nat.mod_lt _ (by omega))]'hk2_mod =
            cyc[idxs[0]'h0_i]'hk2 := by
          congr 1; simp [hmod]
        rw [h2_eq] at hadj
        have hcl_last : cl[cl.length - 1]'(by omega) = cyc[idxs[idxs.length - 1]'hlast_i]'hk1 := by
          simp [cl, fIdx, hk1]
        have hcl_0 : cl[0]'(by omega) = cyc[idxs[0]'h0_i]'hk2 := by
          simp [cl, fIdx, hk2]
        rw [hcl_last, hcl_0]
        exact hadj
    exact hmiss (hcl_len ▸ hcl_cyc.mem_cycleLengths)

  -- Helper for cycle edges on `cyc`: `|x - y| = 1` or `{x, y} = {0, c - 1}` gives `H.Adj cyc[x] cyc[y]`!
  have cyc_adj_of_consec : ∀ (x y : ℕ) (hx : x < cyc.length) (hy : y < cyc.length),
      (y = x + 1 ∨ x = y + 1 ∨ (x = 0 ∧ y = c - 1) ∨ (x = c - 1 ∧ y = 0)) →
      H.Adj (cyc[x]'hx) (cyc[y]'hy) := by
    intro x y hx hy hcond
    rcases hcond with rfl | rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hcyc.chain.getElem_adj x hy
    · exact (hcyc.chain.getElem_adj y hx).symm
    · exact hadj_last0.symm
    · exact hadj_last0

  -- 1. Single chord `l - 1 ∉ A`: `0 — 1 — ... — (l - 1) — 0`!
  have hl1_not_A : l - 1 ∉ A := by
    intro hmem
    rcases (hA_mem _).1 hmem with ⟨_, _, hkl, hadj⟩
    let idxs := List.range l
    apply mk_index_cycle idxs (List.length_range) (List.nodup_range)
      (fun k hk => by rw [List.mem_range] at hk; omega)
    intro i hi
    dsimp only
    by_cases hilt : i + 1 < l
    · have h1 : idxs[i]'hi = i := by simp [idxs]
      have h2 : idxs[(i + 1) % idxs.length]'(Nat.mod_lt _ (by omega)) = i + 1 := by
        simp [idxs, Nat.mod_eq_of_lt hilt]
      apply cyc_adj_of_consec
      left
      rw [h1, h2]
    · have hi_eq : i = l - 1 := by simp [idxs] at hi; omega
      have h1 : idxs[i]'hi = l - 1 := by simp [idxs, hi_eq]
      have h2 : idxs[(i + 1) % idxs.length]'(Nat.mod_lt _ (by omega)) = 0 := by
        have : i + 1 = l := by omega
        simp [idxs, this]
      have heq1 : cyc[idxs[i]'hi]'(by omega) = cyc[l - 1]'hkl := by congr 1
      have heq2 : cyc[idxs[(i + 1) % idxs.length]'(Nat.mod_lt _ (by omega))]'(by omega) = v₀ := by
        dsimp [v₀]; congr 1
      rw [heq1, heq2]
      exact hadj.symm

  -- 2. Single chord `c - l + 2 ∉ B`: `1 — 0 — (c - 1) — ... — (c - l + 2) — 1`!
  have hcl2_not_B : c - l + 2 ∉ B := by
    intro hmem
    rcases (hB_mem _).1 hmem with ⟨_, _, hbl, hadj⟩
    let tail_rev := ((List.range c).drop (c - l + 2)).reverse
    let idxs := [1, 0] ++ tail_rev
    have htr_len : tail_rev.length = l - 2 := by simp [tail_rev]; omega
    have hilen : idxs.length = l := by simp [idxs, htr_len]; omega
    have hinodup : idxs.Nodup := by
      have h10 : ([1, 0] : List ℕ).Nodup := by decide
      have htr_nd : tail_rev.Nodup :=
        List.nodup_reverse.2 ((List.nodup_range).sublist (List.drop_sublist _ _))
      refine List.nodup_append'.2 ⟨h10, htr_nd, ?_⟩
      rw [List.disjoint_left]
      intro x hx10 hxt
      simp only [tail_rev, List.mem_reverse] at hxt
      rcases List.mem_iff_getElem.1 hxt with ⟨r, hr, rfl⟩
      have hval : ((List.range c).drop (c - l + 2))[r]'hr = c - l + 2 + r := by simp
      rw [hval] at hx10
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx10
      omega
    have hibound : ∀ k ∈ idxs, k < c := by
      intro k hk
      simp only [idxs, tail_rev, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        List.mem_reverse] at hk
      rcases hk with (rfl | rfl) | hkt
      · omega
      · omega
      · exact List.mem_range.1 (List.mem_of_mem_drop hkt)
    apply mk_index_cycle idxs hilen hinodup hibound
    intro i hi
    dsimp only
    have hget_tr : ∀ r : ℕ, (hr : r < l - 2) → idxs[2 + r]'(by omega) = c - 1 - r := by
      intro r hr
      have h1 : idxs[2 + r]'(by omega) = tail_rev[r]'(by omega) := by
        have := List.getElem_append_right (as := [1, 0]) (bs := tail_rev) (i := 2 + r)
          (h₁ := by simp) (h₂ := by simp [htr_len]; omega)
        simpa [idxs] using this
      rw [h1]
      simp only [tail_rev, List.getElem_reverse, List.length_drop, List.length_range,
        List.getElem_drop, List.getElem_range]
      omega
    by_cases hi0 : i = 0
    · subst i
      have hm : (0 + 1) % idxs.length = 1 := Nat.mod_eq_of_lt (by omega)
      have h0 : idxs[0]'hi = 1 := rfl
      have h1 : idxs[(0 + 1) % idxs.length]'(Nat.mod_lt _ (by omega)) = 0 := by
        have : idxs[(0 + 1) % idxs.length]'(Nat.mod_lt _ (by omega)) = idxs[1]'(by omega) := by
          congr 1
        rw [this]; rfl
      apply cyc_adj_of_consec; right; left
      rw [h0, h1]
    · by_cases hi1 : i = 1
      · subst i
        have hm : (1 + 1) % idxs.length = 2 := Nat.mod_eq_of_lt (by omega)
        apply cyc_adj_of_consec; right; right; left
        have h0 : idxs[1]'hi = 0 := rfl
        have h2 : idxs[2]'(by omega) = c - 1 := by simpa using hget_tr 0 (by omega)
        have h2' : idxs[(1 + 1) % idxs.length]'(Nat.mod_lt _ (by omega)) = c - 1 := by
          have : idxs[(1 + 1) % idxs.length]'(Nat.mod_lt _ (by omega)) = idxs[2]'(by omega) := by
            congr 1
          rw [this, h2]
        exact ⟨h0, h2'⟩
      · by_cases hilast : i = l - 1
        · have hm : (i + 1) % idxs.length = 0 := by
            rw [hilen]; have : i + 1 = l := by omega
            simp [this]
          have h1 : idxs[i]'hi = c - l + 2 := by
            have htr_l := hget_tr (l - 3) (by omega)
            have heq : idxs[i]'hi = idxs[2 + (l - 3)]'(by omega) := by congr 1; omega
            rw [heq, htr_l]; omega
          have h2 : idxs[(i + 1) % idxs.length]'(Nat.mod_lt _ (by omega)) = 1 := by
            have heq : idxs[(i + 1) % idxs.length]'(Nat.mod_lt _ (by omega)) = idxs[0]'(by omega) := by
              congr 1
            rw [heq]; rfl
          have heq1 : cyc[idxs[i]'hi]'(by omega) = cyc[c - l + 2]'hbl := by congr 1
          have heq2 : cyc[idxs[(i + 1) % idxs.length]'(Nat.mod_lt _ (by omega))]'(by omega) = v₁ := by
            dsimp [v₁]; congr 1
          rw [heq1, heq2]
          exact hadj.symm
        · -- Internal step `2 ≤ i < l - 1`: `c - 1 - (i - 2)` down to `c - 1 - (i - 1)`!
          have hm : (i + 1) % idxs.length = i + 1 := Nat.mod_eq_of_lt (by omega)
          apply cyc_adj_of_consec; right; left
          have htr1 := hget_tr (i - 2) (by omega)
          have htr2 := hget_tr (i - 1) (by omega)
          have h1 : idxs[i]'hi = c - 1 - (i - 2) := by
            have : idxs[i]'hi = idxs[2 + (i - 2)]'(by omega) := by congr 1; omega
            rw [this, htr1]
          have h2 : idxs[(i + 1) % idxs.length]'(Nat.mod_lt _ (by omega)) = c - 1 - (i - 1) := by
            have : idxs[(i + 1) % idxs.length]'(Nat.mod_lt _ (by omega)) = idxs[2 + (i - 1)]'(by omega) := by
              congr 1; omega
            rw [this, htr2]
          rw [h1, h2]
          omega

  -- 3. Define Bondy's bijection `f : Dom → Cod` of size `c - 4`!
  let Dom : Finset ℕ := (Finset.Icc 2 (c - 2)).erase (l - 1)
  let Cod : Finset ℕ := (Finset.Icc 3 (c - 1)).erase (c - l + 2)
  let f : ℕ → ℕ := fun k => if k < l - 1 then k + c + 1 - l else k - l + 3
  have hA_Dom : A ⊆ Dom := fun k hk =>
    Finset.mem_erase.2 ⟨fun h => hl1_not_A (h ▸ hk),
      Finset.mem_Icc.2 ⟨((hA_mem k).1 hk).1, ((hA_mem k).1 hk).2.1⟩⟩
  have hB_Cod : B ⊆ Cod := fun b hb =>
    Finset.mem_erase.2 ⟨fun h => hcl2_not_B (h ▸ hb),
      Finset.mem_Icc.2 ⟨((hB_mem b).1 hb).1, ((hB_mem b).1 hb).2.1⟩⟩
  have hf_maps : ∀ k ∈ Dom, f k ∈ Cod := by
    intro k hk
    have hne : k ≠ l - 1 := (Finset.mem_erase.1 hk).1
    have hI : 2 ≤ k ∧ k ≤ c - 2 := Finset.mem_Icc.1 (Finset.mem_erase.1 hk).2
    rw [Finset.mem_erase, Finset.mem_Icc]
    dsimp [f]
    split_ifs with hlt
    · refine ⟨by omega, by omega, by omega⟩
    · refine ⟨by omega, by omega, by omega⟩
  have hf_inj : Set.InjOn f (Dom : Set ℕ) := by
    intro k₁ hk₁ k₂ hk₂ heq
    have hne₁ : k₁ ≠ l - 1 := (Finset.mem_erase.1 hk₁).1
    have hI₁ : 2 ≤ k₁ ∧ k₁ ≤ c - 2 := Finset.mem_Icc.1 (Finset.mem_erase.1 hk₁).2
    have hne₂ : k₂ ≠ l - 1 := (Finset.mem_erase.1 hk₂).1
    have hI₂ : 2 ≤ k₂ ∧ k₂ ≤ c - 2 := Finset.mem_Icc.1 (Finset.mem_erase.1 hk₂).2
    dsimp [f] at heq
    split_ifs at heq with h1 h2 h2 <;> omega
  have hCod_card : Cod.card = c - 4 := by
    have hmem : c - l + 2 ∈ Finset.Icc 3 (c - 1) := Finset.mem_Icc.2 ⟨by omega, by omega⟩
    rw [Finset.card_erase_of_mem hmem, Nat.card_Icc]
    omega
  -- Verify `Disjoint (A.image f) B`:
  have hdisj_fAB : Disjoint (A.image f) B := by
    rw [Finset.disjoint_left]
    intro b hbf hbB
    rcases Finset.mem_image.1 hbf with ⟨k, hkA, rfl⟩
    have hkDom := hA_Dom hkA
    have hk_ne : k ≠ l - 1 := (Finset.mem_erase.1 hkDom).1
    rcases (hA_mem k).1 hkA with ⟨hk2, hkc2, hkl, hadj_0k⟩
    rcases (hB_mem (f k)).1 hbB with ⟨hf3, hfc1, hfl, hadj_1f⟩
    dsimp [f] at hadj_1f hfl hf3 hfc1
    by_cases hk_lt : k < l - 1
    · -- Case C3 (`2 ≤ k ≤ l - 2`, `b = k + c + 1 - l`):
      -- Cycle `[0] ++ ((range c).drop b).reverse ++ ((range (k + 1)).drop 1)` (`0 — (c-1) — ... — b — 1 — 2 — ... — k — 0`)!
      let b := k + c + 1 - l
      have hb_eq : (if k < l - 1 then k + c + 1 - l else k - l + 3) = b := by simp [hk_lt, b]
      have hb_lt_len : b < cyc.length := by rw [← hb_eq]; exact hfl
      have hadj_1b : H.Adj v₁ (cyc[b]'hb_lt_len) := by simpa [hb_eq] using hadj_1f
      let p_hi := ((List.range c).drop b).reverse
      let p_lo := (List.range (k + 1)).drop 1
      let idxs := ([0] ++ p_hi) ++ p_lo
      have hphi_len : p_hi.length = c - b := by simp [p_hi]
      have hplo_len : p_lo.length = k := by simp [p_lo]
      have hilen : idxs.length = l := by simp [idxs, hphi_len, hplo_len]; omega
      have hinodup : idxs.Nodup := by
        have hnd1 : ([0] ++ p_hi).Nodup := by
          refine List.nodup_append'.2 ⟨List.nodup_singleton 0,
            List.nodup_reverse.2 ((List.nodup_range).sublist (List.drop_sublist _ _)), ?_⟩
          rw [List.disjoint_left]
          intro x hx0 hxp
          simp only [List.mem_singleton] at hx0; subst x
          simp only [p_hi, List.mem_reverse] at hxp
          rcases List.mem_iff_getElem.1 hxp with ⟨r, hr, hget⟩
          simp at hget; omega
        refine List.nodup_append'.2 ⟨hnd1, (List.nodup_range).sublist (List.drop_sublist _ _), ?_⟩
        rw [List.disjoint_left]
        intro x hx1 hx2
        rcases List.mem_iff_getElem.1 hx2 with ⟨s, hs, rfl⟩
        have hs_lt : s < k := by simpa [p_lo] using hs
        have hval2 : p_lo[s]'hs = 1 + s := by simp [p_lo]
        rw [hval2, List.mem_append, List.mem_singleton] at hx1
        rcases hx1 with h0 | hphi
        · omega
        · simp only [p_hi, List.mem_reverse] at hphi
          rcases List.mem_iff_getElem.1 hphi with ⟨r, hr, hget⟩
          simp at hget; omega
      have hibound : ∀ x ∈ idxs, x < c := by
        intro x hx
        simp only [idxs, p_hi, p_lo, List.mem_append, List.mem_singleton, List.mem_reverse] at hx
        rcases hx with (rfl | hx1) | hx2
        · omega
        · exact List.mem_range.1 (List.mem_of_mem_drop hx1)
        · have := List.mem_range.1 (List.mem_of_mem_drop hx2); omega
      apply mk_index_cycle idxs hilen hinodup hibound
      intro i hi
      dsimp only
      have hget_idx : ∀ r : ℕ, (hr : r < l) →
          idxs[r]'(by omega) =
            if r = 0 then 0
            else if r ≤ c - b then c - r
            else r - (c - b) := by
        intro r hr
        by_cases hr0 : r = 0
        · subst r; simp [idxs]
        · by_cases hr1 : r ≤ c - b
          · have h1 : idxs[r]'(by omega) = ([0] ++ p_hi)[r]'(by simp [hphi_len]; omega) :=
              List.getElem_append_left (by simp [hphi_len]; omega)
            have h2 : ([0] ++ p_hi)[r]'(by simp [hphi_len]; omega) = p_hi[r - 1]'(by omega) :=
              List.getElem_append_right (by simp; omega)
            rw [h1, h2]
            simp only [hr0, hr1, ↓reduceIte, p_hi, List.getElem_reverse, List.length_drop,
              List.length_range, List.getElem_drop, List.getElem_range]
            omega
          · have h1 : idxs[r]'(by omega) = p_lo[r - (c - b + 1)]'(by simp [hplo_len]; dsimp [b]; omega) := by
              have := List.getElem_append_right (as := [0] ++ p_hi) (bs := p_lo) (i := r)
                (h₁ := by simp [hphi_len]; omega)
                (h₂ := by simp [hphi_len, hplo_len]; dsimp [b] at *; omega)
              simpa [idxs, hphi_len] using this
            rw [h1]
            simp only [hr0, hr1, ↓reduceIte, p_lo, List.getElem_drop, List.getElem_range]
            omega
      by_cases hi_last : i = l - 1
      · have hm : (i + 1) % idxs.length = 0 := by
          rw [hilen]; have : i + 1 = l := by omega
          simp [this]
        have h1 : idxs[i]'hi = k := by
          rw [hget_idx i (by omega)]; dsimp only [b]; split_ifs <;> omega
        have h2 : idxs[(i + 1) % idxs.length]'(Nat.mod_lt _ (by omega)) = 0 := by
          have heq0 : idxs[(i + 1) % idxs.length]'(Nat.mod_lt _ (by omega)) = idxs[0]'(by omega) := by
            congr 1
          rw [heq0, hget_idx 0 (by omega)]; simp
        have heq1 : cyc[idxs[i]'hi]'(by omega) = cyc[k]'hkl := by congr 1
        have heq2 : cyc[idxs[(i + 1) % idxs.length]'(Nat.mod_lt _ (by omega))]'(by omega) = v₀ := by
          dsimp [v₀]; congr 1
        rw [heq1, heq2]
        exact hadj_0k.symm
      · have hm : (i + 1) % idxs.length = i + 1 := Nat.mod_eq_of_lt (by omega)
        have h_i := hget_idx i (by omega)
        have h_i1 : idxs[(i + 1) % idxs.length]'(Nat.mod_lt _ (by omega)) =
            if i + 1 = 0 then 0 else if i + 1 ≤ c - b then c - (i + 1) else i + 1 - (c - b) := by
          have heq1 : idxs[(i + 1) % idxs.length]'(Nat.mod_lt _ (by omega)) =
              idxs[i + 1]'(by omega) := by congr 1
          rw [heq1, hget_idx (i + 1) (by omega)]
        by_cases hi0 : i = 0
        · apply cyc_adj_of_consec; right; right; left
          refine ⟨by rw [h_i]; simp [hi0], ?_⟩
          have h1cb : 1 ≤ c - b := by dsimp [b]; omega
          rw [h_i1]
          simp [hi0, h1cb]
        · by_cases hi_cb : i = c - b
          · -- Transition `b` to `1`!
            have h1 : idxs[i]'hi = b := by
              have hcb_ne0 : c - b ≠ 0 := by omega
              rw [h_i]; simp only [hi_cb, hcb_ne0, le_rfl, ↓reduceIte]; dsimp [b]; omega
            have h2 : idxs[(i + 1) % idxs.length]'(Nat.mod_lt _ (by omega)) = 1 := by
              have hnot_le : ¬ (c - b + 1 ≤ c - b) := by omega
              rw [h_i1]; simp [hi_cb, hnot_le]
            have heq1 : cyc[idxs[i]'hi]'(by omega) = cyc[b]'hb_lt_len := by congr 1
            have heq2 : cyc[idxs[(i + 1) % idxs.length]'(Nat.mod_lt _ (by omega))]'(by omega) = v₁ := by
              dsimp [v₁]; congr 1
            rw [heq1, heq2]
            exact hadj_1b.symm
          · by_cases hi_lt_cb : i < c - b
            · apply cyc_adj_of_consec; right; left
              have hle1 : i ≤ c - b := Nat.le_of_lt hi_lt_cb
              have hle2 : i + 1 ≤ c - b := hi_lt_cb
              have hic : i + 1 ≤ c := by dsimp [b] at hi_lt_cb; omega
              rw [h_i, h_i1]
              simp only [hi0, hle1, hle2, Nat.succ_ne_zero, ↓reduceIte]
              omega
            · apply cyc_adj_of_consec; left
              have hnle1 : ¬ (i ≤ c - b) := by omega
              have hnle2 : ¬ (i + 1 ≤ c - b) := by omega
              have hgt1 : c - b ≤ i := by omega
              rw [h_i, h_i1]
              simp only [hi0, hnle1, hnle2, Nat.succ_ne_zero, ↓reduceIte]
              omega
    · -- Case C2 (`l ≤ k ≤ c - 2`, `b = k - l + 3`):
      -- Cycle `[0] ++ (((range (k + 1)).drop b).reverse) ++ [1]` (`0 — k — (k-1) — ... — b — 1 — 0`)!
      have hlk : l ≤ k := by omega
      let b := k - l + 3
      have hb_eq : (if k < l - 1 then k + c + 1 - l else k - l + 3) = b := by simp [hk_lt, b]
      have hb_lt_len : b < cyc.length := by rw [← hb_eq]; exact hfl
      have hadj_1b : H.Adj v₁ (cyc[b]'hb_lt_len) := by simpa [hb_eq] using hadj_1f
      let mid := ((List.range (k + 1)).drop b).reverse
      let idxs := ([0] ++ mid) ++ [1]
      have hmid_len : mid.length = l - 2 := by simp [mid, b]; omega
      have hilen : idxs.length = l := by simp [idxs, hmid_len]; omega
      have hinodup : idxs.Nodup := by
        have hnd1 : ([0] ++ mid).Nodup := by
          refine List.nodup_append'.2 ⟨List.nodup_singleton 0,
            List.nodup_reverse.2 ((List.nodup_range).sublist (List.drop_sublist _ _)), ?_⟩
          rw [List.disjoint_left]
          intro x hx0 hxm
          simp only [List.mem_singleton] at hx0; subst x
          simp only [mid, List.mem_reverse] at hxm
          rcases List.mem_iff_getElem.1 hxm with ⟨r, hr, hget⟩
          simp [b] at hget
        refine List.nodup_append'.2 ⟨hnd1, List.nodup_singleton 1, ?_⟩
        rw [List.disjoint_left]
        intro x hx1 hx2
        simp only [List.mem_singleton] at hx2; subst x
        rw [List.mem_append, List.mem_singleton] at hx1
        rcases hx1 with h0 | hxm
        · omega
        · simp only [mid, List.mem_reverse] at hxm
          rcases List.mem_iff_getElem.1 hxm with ⟨r, hr, hget⟩
          simp [b] at hget; omega
      have hibound : ∀ x ∈ idxs, x < c := by
        intro x hx
        simp only [idxs, mid, List.mem_append, List.mem_singleton, List.mem_reverse] at hx
        rcases hx with (rfl | hxm) | rfl
        · omega
        · have := List.mem_range.1 (List.mem_of_mem_drop hxm); omega
        · omega
      apply mk_index_cycle idxs hilen hinodup hibound
      intro i hi
      dsimp only
      have hget_idx : ∀ r : ℕ, (hr : r < l) →
          idxs[r]'(by omega) =
            if r = 0 then 0 else if r = l - 1 then 1 else k + 1 - r := by
        intro r hr
        by_cases hr0 : r = 0
        · subst r; simp [idxs]
        · by_cases hrl : r = l - 1
          · subst r
            have h1 : idxs[l - 1]'(by omega) = ([1] : List ℕ)[0]'(by simp) := by
              have := List.getElem_append_right (as := [0] ++ mid) (bs := [1]) (i := l - 1)
                (h₁ := by simp [hmid_len]; omega)
                (h₂ := by simp [hmid_len]; omega)
              have hsub : l - 1 - ([0] ++ mid).length = 0 := by simp [hmid_len]; omega
              simpa [idxs, hsub] using this
            rw [h1]
            simp [hr0]
          · have h1 : idxs[r]'(by omega) = ([0] ++ mid)[r]'(by simp [hmid_len]; omega) :=
              List.getElem_append_left (by simp [hmid_len]; omega)
            have h2 : ([0] ++ mid)[r]'(by simp [hmid_len]; omega) = mid[r - 1]'(by omega) :=
              List.getElem_append_right (by simp; omega)
            rw [h1, h2]
            simp only [hr0, hrl, ↓reduceIte, mid, List.getElem_reverse, List.length_drop,
              List.length_range, List.getElem_drop, List.getElem_range]
            dsimp only [b]; omega
      by_cases hi_last : i = l - 1
      · have hm : (i + 1) % idxs.length = 0 := by
          rw [hilen]; have : i + 1 = l := by omega
          simp [this]
        apply cyc_adj_of_consec; right; left
        have h1 : idxs[i]'hi = 1 := by rw [hget_idx i (by omega)]; split_ifs <;> omega
        have h2 : idxs[(i + 1) % idxs.length]'(Nat.mod_lt _ (by omega)) = 0 := by
          have heq0 : idxs[(i + 1) % idxs.length]'(Nat.mod_lt _ (by omega)) = idxs[0]'(by omega) := by
            congr 1
          rw [heq0, hget_idx 0 (by omega)]; simp
        rw [h1, h2]
      · have hm : (i + 1) % idxs.length = i + 1 := Nat.mod_eq_of_lt (by omega)
        have h_i := hget_idx i (by omega)
        have h_i1 : idxs[(i + 1) % idxs.length]'(Nat.mod_lt _ (by omega)) =
            if i + 1 = 0 then 0 else if i + 1 = l - 1 then 1 else k + 1 - (i + 1) := by
          have heq1 : idxs[(i + 1) % idxs.length]'(Nat.mod_lt _ (by omega)) =
              idxs[i + 1]'(by omega) := by congr 1
          rw [heq1, hget_idx (i + 1) (by omega)]
        by_cases hi0 : i = 0
        · -- `0` to `k`!
          have h1 : idxs[i]'hi = 0 := by rw [h_i]; simp [hi0]
          have h2 : idxs[(i + 1) % idxs.length]'(Nat.mod_lt _ (by omega)) = k := by
            have h1_ne : 1 ≠ l - 1 := by omega
            rw [h_i1]; simp [hi0, h1_ne]
          have heq1 : cyc[idxs[i]'hi]'(by omega) = v₀ := by dsimp [v₀]; congr 1
          have heq2 : cyc[idxs[(i + 1) % idxs.length]'(Nat.mod_lt _ (by omega))]'(by omega) = cyc[k]'hkl := by congr 1
          rw [heq1, heq2]
          exact hadj_0k
        · by_cases hi_l2 : i = l - 2
          · -- `b` to `1`!
            have h1 : idxs[i]'hi = b := by
              rw [h_i]; simp only [hi0, hi_last, ↓reduceIte]; dsimp [b]; omega
            have h2 : idxs[(i + 1) % idxs.length]'(Nat.mod_lt _ (by omega)) = 1 := by
              have h_eq : i + 1 = l - 1 := by omega
              have hl1_ne0 : l - 1 ≠ 0 := by omega
              rw [h_i1]; simp [h_eq, hl1_ne0]
            have heq1 : cyc[idxs[i]'hi]'(by omega) = cyc[b]'hb_lt_len := by congr 1
            have heq2 : cyc[idxs[(i + 1) % idxs.length]'(Nat.mod_lt _ (by omega))]'(by omega) = v₁ := by
              dsimp [v₁]; congr 1
            rw [heq1, heq2]
            exact hadj_1b.symm
          · apply cyc_adj_of_consec; right; left
            have h_i1_ne : i + 1 ≠ l - 1 := by omega
            have hi_le_k : i + 1 ≤ k + 1 := by omega
            rw [h_i, h_i1]
            simp only [hi0, hi_last, h_i1_ne, Nat.succ_ne_zero, ↓reduceIte]
            omega

  -- Now `A.image f` and `B` are disjoint subsets of `Cod` (`Cod.card = c - 4`), and `f` is injective on `A ⊆ Dom`!
  have hfA_card : (A.image f).card = A.card :=
    Finset.card_image_of_injOn (hf_inj.mono (Finset.coe_subset.2 hA_Dom))
  have hunion_sub : A.image f ∪ B ⊆ Cod :=
    Finset.union_subset (fun x hx => by
      rcases Finset.mem_image.1 hx with ⟨k, hk, rfl⟩
      exact hf_maps k (hA_Dom hk)) hB_Cod
  have hsum_le : A.card + B.card ≤ c - 4 := by
    rw [← hfA_card, ← Finset.card_union_of_disjoint hdisj_fAB, ← hCod_card]
    exact Finset.card_le_card hunion_sub
  change c + 1 ≤ H.degree v₀ + H.degree v₁ at hdeg_sum
  rw [hdeg_v₀, hdeg_v₁] at hdeg_sum
  omega

/--
**Bondy's Hamiltonian Pancyclicity Theorem (1971):**
Every `c`-vertex simple graph (`c ≥ 3`) with a Hamiltonian cycle (`c ∈ cycleLengths H`) and
`c * c < 4 * H.edgeFinset.card` contains cycles of all lengths `l ∈ [3, c]`.
-/
theorem hamiltonian_pancyclic {H : SimpleGraph W} [DecidableRel H.Adj]
    {c : ℕ} (hcW : Fintype.card W = c) (hc_mem : c ∈ cycleLengths H)
    (hedges : c * c < 4 * H.edgeFinset.card)
    {l : ℕ} (hl3 : 3 ≤ l) (hlc : l ≤ c) :
    l ∈ cycleLengths H := by
  rcases (mem_cycleLengths_iff_exists_simpleCycle H c).1 hc_mem with ⟨cyc, hcyc, hclen⟩
  have hc3 : 3 ≤ c := hclen ▸ hcyc.three_le
  let g : Fin c → W := fun i => cyc[i.val]'(hclen ▸ i.isLt)
  have hg_inj : Function.Injective g := fun i j hij =>
    Fin.ext ((List.Nodup.getElem_inj_iff hcyc.nodup (i := i.val) (j := j.val)
      (hi := hclen ▸ i.isLt) (hj := hclen ▸ j.isLt)).1 hij)
  have hg_bij : Function.Bijective g :=
    (Fintype.bijective_iff_injective_and_card g).2 ⟨hg_inj, by simp [hcW]⟩
  let eqv : Fin c ≃ W := Equiv.ofBijective g hg_bij
  have hsum1 : ∑ i : Fin c, H.degree (g i) = 2 * H.edgeFinset.card := by
    have := Fintype.sum_equiv eqv (fun i => H.degree (g i)) (fun w => H.degree w) (fun _ => rfl)
    rw [this, SimpleGraph.sum_degrees_eq_twice_card_edges]
  let shift : Fin c ≃ Fin c :=
    { toFun := fun i => ⟨(i.val + 1) % c, Nat.mod_lt _ (by omega)⟩
      invFun := fun i => ⟨(i.val + c - 1) % c, Nat.mod_lt _ (by omega)⟩
      left_inv := fun ⟨i, hi⟩ => by
        ext; dsimp
        by_cases hlt : i + 1 < c
        · rw [Nat.mod_eq_of_lt hlt]
          have : i + 1 + c - 1 = i + c := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
        · have heq : i = c - 1 := by omega
          subst heq
          have h1 : c - 1 + 1 = c := by omega
          rw [h1, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
      right_inv := fun ⟨i, hi⟩ => by
        ext; dsimp
        by_cases hi0 : i = 0
        · subst hi0
          rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega : c - 1 < c)]
          have h2 : c - 1 + 1 = c := by omega
          rw [h2, Nat.mod_self]
        · have h1 : (i + c - 1) % c = i - 1 := by
            have : i + c - 1 = (i - 1) + c := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [h1]
          have h2 : i - 1 + 1 = i := by omega
          rw [h2, Nat.mod_eq_of_lt hi] }
  have hsum2 : ∑ i : Fin c, H.degree (g (shift i)) = 2 * H.edgeFinset.card := by
    have := Fintype.sum_equiv shift (fun i => H.degree (g (shift i))) (fun j => H.degree (g j)) (fun _ => rfl)
    rw [this, hsum1]
  have hsum_pair : ∑ i : Fin c, c < ∑ i : Fin c, (H.degree (g i) + H.degree (g (shift i))) := by
    rw [Finset.sum_add_distrib, hsum1, hsum2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    omega
  obtain ⟨k, _, hk_gt⟩ := Finset.exists_lt_of_sum_lt hsum_pair
  -- Rotate `cyc` by `k.val` so `rot[0] = g k` and `rot[1] = g (shift k)`!
  let rot := cyc.drop k.val ++ cyc.take k.val
  have hrot : SimpleCycle H rot := hcyc.rotate k.val
  have hperm : rot.Perm cyc := by
    simpa [rot, List.take_append_drop] using List.perm_append_comm (l₁ := cyc.drop k.val) (l₂ := cyc.take k.val)
  have hrot_len : rot.length = c := hperm.length_eq.trans hclen
  have hrot0 : rot[0]'(by omega) = g k := by
    have h1 : rot[0]'(by omega) = (cyc.drop k.val)[0]'(by simp; omega) :=
      List.getElem_append_left (by simp; omega)
    rw [h1]
    simp [g]
  have hrot1 : rot[1]'(by omega) = g (shift k) := by
    by_cases hk_last : k.val + 1 < c
    · have h1 : rot[1]'(by omega) = (cyc.drop k.val)[1]'(by simp; omega) :=
        List.getElem_append_left (by simp; omega)
      rw [h1]
      have hm : (k.val + 1) % c = k.val + 1 := Nat.mod_eq_of_lt hk_last
      dsimp [g, shift]
      simp only [List.getElem_drop]
      congr 1; omega
    · have hk_eq : k.val = c - 1 := by omega
      have h1 : rot[1]'(by omega) = (cyc.take k.val)[0]'(by simp; omega) := by
        have happ := List.getElem_append_right (as := cyc.drop k.val) (bs := cyc.take k.val) (i := 1)
          (h₁ := by simp [hclen, hk_eq]; omega) (h₂ := by simp [hclen, hk_eq]; omega)
        have hsub : 1 - (cyc.drop k.val).length = 0 := by simp [hclen, hk_eq]; omega
        dsimp only [rot]
        rw [happ]
        congr 1
      rw [h1]
      have hm : (k.val + 1) % c = 0 := by
        have : k.val + 1 = c := by omega
        simp [this]
      dsimp [g, shift]
      simp only [List.getElem_take]
      congr 1; omega
  apply pancyclic_of_consecutive_degree_sum hcW hrot hrot_len _ hl3 hlc
  rw [hrot0, hrot1]
  omega

end HamiltonianPancyclicity

section OutsideCycleEdgeBound

/-- Any subset `S ⊆ Finset.Ico lo (lo + len)` with no consecutive integers `r, r + 1 ∈ S` satisfies
`2 * S.card ≤ len + 1`. -/
private theorem two_mul_card_indep_Ico_le :
    ∀ (len lo : ℕ) (S : Finset ℕ),
      S ⊆ Finset.Ico lo (lo + len) →
      (∀ r ∈ S, r + 1 ∉ S) →
      2 * S.card ≤ len + 1
  | 0, lo, S, hsub, _ => by
    have : S = ∅ := Finset.subset_empty.1 (by simpa using hsub)
    simp [this]
  | 1, lo, S, hsub, _ => by
    have hcard : S.card ≤ (Finset.Ico lo (lo + 1)).card := Finset.card_le_card hsub
    rw [Nat.card_Ico] at hcard
    omega
  | len' + 2, lo, S, hsub, hindep => by
    let S_head := S.filter (· < lo + 2)
    let S_tail := S.filter (lo + 2 ≤ ·)
    have hu : S_head ∪ S_tail = S := by
      ext x
      by_cases hlt : x < lo + 2 <;> simp [S_head, S_tail, hlt, Nat.le_of_not_lt]
    have hd : Disjoint S_head S_tail := by
      rw [Finset.disjoint_left]; intro x h1 h2
      simp only [S_head, S_tail, Finset.mem_filter] at h1 h2; omega
    have hcard_split : S.card = S_head.card + S_tail.card := by
      rw [← hu, Finset.card_union_of_disjoint hd]
    have hhead_le1 : S_head.card ≤ 1 := by
      have hsub_pair : S_head ⊆ {lo, lo + 1} := by
        intro x hx
        have hxS : x ∈ S := (Finset.mem_filter.1 hx).1
        have hx_lt : x < lo + 2 := (Finset.mem_filter.1 hx).2
        have hx_ge : lo ≤ x := (Finset.mem_Ico.1 (hsub hxS)).1
        simp only [Finset.mem_insert, Finset.mem_singleton]
        omega
      by_contra hgt1
      have hge2 : 2 ≤ S_head.card := by omega
      have hpair_card : ({lo, lo + 1} : Finset ℕ).card ≤ 2 := Finset.card_insert_le _ _
      have heq : S_head = {lo, lo + 1} :=
        Finset.eq_of_subset_of_card_le hsub_pair (by omega)
      have hlo : lo ∈ S := (Finset.mem_filter.1 (heq ▸ Finset.mem_insert_self lo {lo + 1})).1
      have hlo1 : lo + 1 ∈ S := (Finset.mem_filter.1 (heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).1
      exact hindep lo hlo hlo1
    have htail_sub : S_tail ⊆ Finset.Ico (lo + 2) ((lo + 2) + len') := by
      intro x hx
      have hxS : x ∈ S := (Finset.mem_filter.1 hx).1
      have hx_lo : lo + 2 ≤ x := (Finset.mem_filter.1 hx).2
      have hx_hi : x < lo + (len' + 2) := (Finset.mem_Ico.1 (hsub hxS)).2
      exact Finset.mem_Ico.2 ⟨hx_lo, by omega⟩
    have htail_ind : ∀ r ∈ S_tail, r + 1 ∉ S_tail := fun r hr h1 =>
      hindep r (Finset.mem_filter.1 hr).1 (Finset.mem_filter.1 h1).1
    have hih := two_mul_card_indep_Ico_le len' (lo + 2) S_tail htail_sub htail_ind
    omega

/--
**Bondy's Outside-Cycle Edge Bound (1971):**
If `cyc` is a maximum-length simple cycle of length `c` (`3 ≤ c`, `∀ l ∈ cycleLengths G, l ≤ c`) in
an `n`-vertex simple graph `G`, then `2 * G.edgeFinset.card ≤ 2 * edgesIn G cyc.toFinset + c * (n - c)`.
-/
theorem outside_cycle_edges_le :
    ∀ (rem : ℕ) {W : Type} [Fintype W] [DecidableEq W]
      (G : SimpleGraph W) [DecidableRel G.Adj]
      {cyc : List W}, SimpleCycle G cyc →
      let c := cyc.length
      (∀ l ∈ cycleLengths G, l ≤ c) →
      Fintype.card W - c ≤ rem →
      2 * G.edgeFinset.card ≤ 2 * edgesIn G cyc.toFinset + c * (Fintype.card W - c) := by
  intro rem
  induction rem with
  | zero =>
    intro W _ _ G _ cyc hcyc c _ hrem
    have hC_card : cyc.toFinset.card = c := List.toFinset_card_of_nodup hcyc.nodup
    have hC_le : c ≤ Fintype.card W := by
      rw [← hC_card, ← Finset.card_univ]
      exact Finset.card_le_card (Finset.subset_univ _)
    have hW_eq_c : Fintype.card W = c := by omega
    have hC_univ : cyc.toFinset = Finset.univ :=
      Finset.eq_univ_of_card cyc.toFinset (hC_card.trans hW_eq_c.symm)
    rw [hC_univ, edgesIn_univ, hW_eq_c]
    simp
  | succ rem' ih =>
    intro W _ _ G _ cyc hcyc c hmax hrem
    have hc3 : 3 ≤ c := hcyc.three_le
    let C_set : Finset W := cyc.toFinset
    have hC_card : C_set.card = c := List.toFinset_card_of_nodup hcyc.nodup
    let n := Fintype.card W
    have hcn_le : c ≤ n := by
      dsimp [n]
      rw [← hC_card, ← Finset.card_univ]
      exact Finset.card_le_card (Finset.subset_univ _)
    by_cases hcn_eq : n = c
    · have hC_univ : C_set = Finset.univ :=
        Finset.eq_univ_of_card C_set (hC_card.trans hcn_eq.symm)
      change 2 * G.edgeFinset.card ≤ 2 * edgesIn G C_set + c * (n - c)
      rw [hC_univ, edgesIn_univ, hcn_eq]
      simp
    have hcn_lt : c < n := by omega
    let Out : Finset W := Finset.univ \ C_set
    have hOut_card : Out.card = n - c := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ C_set), Finset.card_univ, hC_card]
    have hOut_ne : Out.Nonempty := Finset.card_pos.1 (by omega)

    -- Helper to apply IH on `G.induce (Keep : Set W)` whenever `C_set ⊆ Keep` and `Keep.card < n`!
    have apply_ih_on_keep : ∀ (Keep : Finset W), C_set ⊆ Keep → Keep.card < n →
        2 * edgesIn G Keep ≤ 2 * edgesIn G C_set + c * (Keep.card - c) := by
      intro Keep hCK hK_lt
      let GK := G.induce (Keep : Set W)
      -- Lift `cyc` into `↥(Keep : Set W)` via `List.attach`!
      have hcyc_in_K : ∀ x ∈ cyc, x ∈ Keep := fun x hx => hCK (List.mem_toFinset.2 hx)
      let cycK : List ↥(Keep : Set W) := cyc.attach.map (fun ⟨x, hx⟩ => ⟨x, hcyc_in_K x hx⟩)
      have hcycK_map : cycK.map Subtype.val = cyc := by
        simp [cycK, Function.comp_def]
      have hcycK_len : cycK.length = c := by simp [cycK]; rfl
      have hcycK : SimpleCycle GK cycK := by
        have hnd : cycK.Nodup := List.Nodup.of_map Subtype.val (hcycK_map ▸ hcyc.nodup)
        refine ⟨by omega, hnd, adjChain_of_getElem cycK fun i hi => ?_, fun hne => ?_⟩
        · have hi_c : i + 1 < cyc.length := by simpa [hcycK_len] using hi
          change G.Adj (cycK[i]'(Nat.lt_of_succ_lt hi)).val (cycK[i + 1]'hi).val
          have h1 : (cycK[i]'(Nat.lt_of_succ_lt hi)).val = cyc[i]'(Nat.lt_of_succ_lt hi_c) := by
            simp [cycK]
          have h2 : (cycK[i + 1]'hi).val = cyc[i + 1]'hi_c := by
            simp [cycK]
          rw [h1, h2]
          exact hcyc.chain.getElem_adj i hi_c
        · rw [List.getLast_eq_getElem, List.head_eq_getElem]
          change G.Adj (cycK[cycK.length - 1]'(by omega)).val (cycK[0]'(by omega)).val
          have h1 : (cycK[cycK.length - 1]'(by omega)).val = cyc[cyc.length - 1]'(by omega) := by
            simp [cycK]
          have h2 : (cycK[0]'(by omega)).val = cyc[0]'(by omega) := by
            simp [cycK]
          rw [h1, h2, ← List.getLast_eq_getElem hcyc.nonempty, ← List.head_eq_getElem hcyc.nonempty]
          exact hcyc.close hcyc.nonempty
      have hmaxK : ∀ l ∈ cycleLengths GK, l ≤ cycK.length := fun l hl => by
        rw [hcycK_len]
        exact hmax l (cycleLengths_subset_of_injective Subtype.val Subtype.coe_injective (fun h => h) hl)
      have hK_card : Fintype.card ↥(Keep : Set W) = Keep.card := by simp
      have hih_K := ih GK hcycK hmaxK (by rw [hK_card, hcycK_len]; omega)
      -- Match `edgesIn GK cycK.toFinset = edgesIn G C_set`!
      have hedges_eq : edgesIn GK cycK.toFinset = edgesIn G C_set := by
        classical
        unfold edgesIn
        let eqv : ↥(↑(cycK.toFinset) : Set ↥(Keep : Set W)) ≃ ↥(C_set : Set W) :=
          { toFun := fun ⟨x, hx⟩ =>
              ⟨x.val, by
                simp only [Finset.mem_coe, List.mem_toFinset] at hx
                have : x.val ∈ cycK.map Subtype.val := List.mem_map_of_mem hx
                exact List.mem_toFinset.2 (hcycK_map ▸ this)⟩
            invFun := fun ⟨w, hw⟩ =>
              ⟨⟨w, hCK hw⟩, by
                simp only [Finset.mem_coe, List.mem_toFinset]
                have hw_map : w ∈ cycK.map Subtype.val := hcycK_map.symm ▸ List.mem_toFinset.1 hw
                rcases List.mem_map.1 hw_map with ⟨x, hx, hval⟩
                have : x = ⟨w, hCK hw⟩ := Subtype.ext hval
                rwa [← this]⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        let iso : GK.induce (↑(cycK.toFinset) : Set ↥(Keep : Set W)) ≃g G.induce (C_set : Set W) :=
          { toEquiv := eqv
            map_rel_iff' := Iff.rfl }
        rw [edgeFinset_card, edgeFinset_card]
        exact Fintype.card_congr iso.mapEdgeSet
      rw [hedges_eq, hK_card, hcycK_len] at hih_K
      exact hih_K

    -- Case 1: `∃ v ∈ Out, 2 * G.degree v ≤ c`!
    by_cases hlow : ∃ v ∈ Out, 2 * G.degree v ≤ c
    · rcases hlow with ⟨v, hvOut, hv_deg⟩
      have hv_notC : v ∉ C_set := (Finset.mem_sdiff.1 hvOut).2
      let Keep := Finset.univ.erase v
      have hCK : C_set ⊆ Keep := fun x hx =>
        Finset.mem_erase.2 ⟨fun h => hv_notC (h ▸ hx), Finset.mem_univ x⟩
      have hK_card : Keep.card = n - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
      have hih_v := apply_ih_on_keep Keep hCK (by omega)
      have her := edgesIn_erase G (Finset.mem_univ v)
      rw [edgesIn_univ] at her
      have hdeg_eq : degIn G Finset.univ v = G.degree v := by
        unfold degIn
        rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
      rw [hdeg_eq] at her
      have hmul : c * (n - 1 - c) + c = c * (n - c) := by
        have : n - c = (n - 1 - c) + 1 := by omega
        conv_rhs => rw [this, Nat.mul_add, Nat.mul_one]
      rw [hK_card] at hih_v
      dsimp only [Keep] at hih_v
      change 2 * G.edgeFinset.card ≤ 2 * edgesIn G C_set + c * (n - c)
      rw [← hmul]
      omega

    -- Case 2: Some nonempty `B ⊆ Out` has `≤ 1` neighbor outside `B`!
    let extNbr (B : Finset W) : Finset W :=
      (Finset.univ \ B).filter (fun z => ∃ x ∈ B, G.Adj x z)
    by_cases hcutB : ∃ B : Finset W, B.Nonempty ∧ B ⊆ Out ∧ (extNbr B).card ≤ 1
    · rcases hcutB with ⟨B, hBne, hBOut, hB_ext⟩
      have hB_pos : 1 ≤ B.card := Finset.card_pos.2 hBne
      have hBC_disj : Disjoint C_set B := by
        rw [Finset.disjoint_left]
        intro x hxC hxB
        exact (Finset.mem_sdiff.1 (hBOut hxB)).2 hxC
      let Keep := Finset.univ \ B
      have hCK : C_set ⊆ Keep := fun x hxC =>
        Finset.mem_sdiff.2 ⟨Finset.mem_univ x, Finset.disjoint_left.1 hBC_disj hxC⟩
      have hK_card : Keep.card = n - B.card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ B), Finset.card_univ]
      have hB_le : c ≤ Keep.card := le_trans (by rw [hC_card]) (Finset.card_le_card hCK)
      have hih_K := apply_ih_on_keep Keep hCK (by omega)
      by_cases hext0 : (extNbr B).card = 0
      · -- Disjoint cut `Keep ⊔ B`!
        have hempty : extNbr B = ∅ := Finset.card_eq_zero.1 hext0
        have hcross : ∀ a ∈ Keep, ∀ b ∈ B, ¬ G.Adj a b := by
          intro a ha b hb hadj
          have hmem : a ∈ extNbr B := Finset.mem_filter.2 ⟨ha, b, hb, hadj.symm⟩
          simp [hempty] at hmem
        have hsplit := card_edgeFinset_of_disjoint_cut G Keep B
          sdiff_disjoint (Finset.sdiff_union_of_subset (Finset.subset_univ B)) hcross
        have hcard_B : Fintype.card ↥(B : Set W) = B.card := by simp
        have hEG_B := erdos_gallai_circumference B.card hB_pos hcard_B
          (G.induce (B : Set W)) (c := c) (by omega)
          (fun l hl => hmax l (cycleLengths_subset_of_injective Subtype.val Subtype.coe_injective (fun h => h) hl))
        have hmul_B : c * (B.card - 1) ≤ c * B.card := Nat.mul_le_mul_left c (Nat.sub_le _ _)
        have hmul_add : c * (n - B.card - c) + c * B.card = c * (n - c) := by
          rw [← Nat.mul_add]
          congr 1; omega
        rw [hK_card] at hih_K
        change 2 * G.edgeFinset.card ≤ 2 * edgesIn G C_set + c * (n - c)
        unfold edgesIn at hih_K ⊢
        omega
      · -- Cut-vertex `w` with `extNbr B = {w}` (`w ∈ Keep = Finset.univ \ B`)!
        have hext1 : (extNbr B).card = 1 := by omega
        rcases Finset.card_eq_one.1 hext1 with ⟨w, hw_eq⟩
        have hw_mem : w ∈ extNbr B := hw_eq ▸ Finset.mem_singleton_self w
        have hw_Keep : w ∈ Keep := (Finset.mem_filter.1 hw_mem).1
        have hw_notB : w ∉ B := (Finset.mem_sdiff.1 hw_Keep).2
        let A_rest := Keep.erase w
        have hins_w : insert w A_rest = Keep := Finset.insert_erase hw_Keep
        have hw_notA : w ∉ A_rest := Finset.notMem_erase w Keep
        have hdisj_AB : Disjoint A_rest B :=
          Finset.disjoint_of_subset_left (Finset.erase_subset w Keep) sdiff_disjoint
        have huniv_AB : A_rest ∪ B = Finset.univ.erase w := by
          ext x
          simp only [A_rest, Keep, Finset.mem_union, Finset.mem_erase, Finset.mem_sdiff,
            Finset.mem_univ, true_and]
          constructor
          · rintro (⟨hxw, _⟩ | hxB)
            · exact ⟨hxw, trivial⟩
            · exact ⟨fun h => hw_notB (h ▸ hxB), trivial⟩
          · rintro ⟨hxw, _⟩
            by_cases hxB : x ∈ B
            · exact Or.inr hxB
            · exact Or.inl ⟨hxw, hxB⟩
        have hcross_AB : ∀ a ∈ A_rest, ∀ b ∈ B, ¬ G.Adj a b := by
          intro a ha b hb hadj
          have ha_Keep : a ∈ Keep := (Finset.mem_erase.1 ha).2
          have ha_ne_w : a ≠ w := (Finset.mem_erase.1 ha).1
          have ha_ext : a ∈ extNbr B := Finset.mem_filter.2 ⟨ha_Keep, b, hb, hadj.symm⟩
          rw [hw_eq, Finset.mem_singleton] at ha_ext
          exact ha_ne_w ha_ext
        have hsplit := card_edgeFinset_of_cutVertex G w A_rest B hw_notA hw_notB hdisj_AB huniv_AB hcross_AB
        rw [hins_w] at hsplit
        have hcard_wB : Fintype.card ↥(↑(insert w B) : Set W) = B.card + 1 := by
          simp [Finset.card_insert_of_notMem hw_notB]
        have hEG_wB := erdos_gallai_circumference (B.card + 1) (by omega) hcard_wB
          (G.induce (↑(insert w B) : Set W)) (c := c) (by omega)
          (fun l hl => hmax l (cycleLengths_subset_of_injective Subtype.val Subtype.coe_injective (fun h => h) hl))
        simp only [Nat.add_sub_cancel] at hEG_wB
        have hmul_add : c * (n - B.card - c) + c * B.card = c * (n - c) := by
          rw [← Nat.mul_add]
          congr 1; omega
        rw [hK_card] at hih_K
        change 2 * G.edgeFinset.card ≤ 2 * edgesIn G C_set + c * (n - c)
        unfold edgesIn at hih_K ⊢
        omega

    -- Case 3 (Contradiction!): Every `x ∈ Out` has `c + 1 ≤ 2 * G.degree x`, AND every nonempty
    -- `B ⊆ Out` has `2 ≤ (extNbr B).card`!
    · exfalso
      push Not at hlow hcutB
      -- First get at least one edge between `C_set` and `Out` by applying `hcutB Out`!
      have hOut_ext : 2 ≤ (extNbr Out).card := hcutB Out hOut_ne (Finset.Subset.refl Out)
      obtain ⟨y₀_init, hy₀_ext⟩ := Finset.card_pos.1 (by omega : 0 < (extNbr Out).card)
      have hy₀_C_init : y₀_init ∈ C_set := by
        have := (Finset.mem_sdiff.1 (Finset.mem_filter.1 hy₀_ext).1).2
        by_contra hnotC
        exact this (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hnotC⟩)
      rcases (Finset.mem_filter.1 hy₀_ext).2 with ⟨y₁_init, hy₁_Out, hadj_init⟩
      -- Choose a MAXIMUM-LENGTH `SimplePath G Q` with `Q[0] ∈ C_set` and `Q[1..s] ⊆ Out`!
      classical
      let GoodTail (L : ℕ) : Prop :=
        ∃ Q : List W, SimplePath G Q ∧ 2 ≤ Q.length ∧ Q.length = L ∧
          (∀ hne, Q.head hne ∈ C_set) ∧
          (∀ k : ℕ, (hk : k < Q.length) → 1 ≤ k → Q[k]'hk ∈ Out)
      have hgood2 : GoodTail 2 := by
        let Q₀ := [y₀_init, y₁_init]
        have hne_01 : y₀_init ≠ y₁_init := fun h => (Finset.mem_sdiff.1 hy₁_Out).2 (h ▸ hy₀_C_init)
        have hQ₀ : SimplePath G Q₀ :=
          ⟨by simp [Q₀], by simp [Q₀, hne_01], ⟨hadj_init.symm, trivial⟩⟩
        refine ⟨Q₀, hQ₀, by simp [Q₀], by simp [Q₀], fun _ => hy₀_C_init, fun k hk hk1 => ?_⟩
        have hk_eq : k = 1 := by simp [Q₀] at hk; omega
        subst k; simpa [Q₀] using hy₁_Out
      let S_Q : Finset ℕ := (Finset.Icc 2 n).filter GoodTail
      have h2_mem : 2 ∈ S_Q := Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨le_refl 2, by omega⟩, hgood2⟩
      let L_Q := S_Q.max' ⟨2, h2_mem⟩
      rcases (Finset.mem_filter.1 (Finset.max'_mem S_Q ⟨2, h2_mem⟩)).2 with
        ⟨Q, hQ, hQ2, hQlen_eq, hQ_head, hQ_tail⟩
      have hQmax : ∀ (Q' : List W), SimplePath G Q' → 2 ≤ Q'.length →
          (∀ hne, Q'.head hne ∈ C_set) →
          (∀ k : ℕ, (hk : k < Q'.length) → 1 ≤ k → Q'[k]'hk ∈ Out) →
          Q'.length ≤ Q.length := by
        intro Q' hQ' hQ'2 hh' ht'
        have hmem : Q'.length ∈ S_Q :=
          Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hQ'2, hQ'.nodup.length_le_card⟩,
            Q', hQ', hQ'2, rfl, hh', ht'⟩
        rw [hQlen_eq]
        exact Finset.le_max' S_Q Q'.length hmem

      let s := Q.length - 1
      have hs_pos : 1 ≤ s := by omega
      let y₀ := Q[0]'(by omega)
      let y_s := Q[s]'(by omega)
      have hy₀_C : y₀ ∈ C_set := by simpa [y₀, List.head_eq_getElem] using hQ_head hQ.nonempty
      have hys_Out : y_s ∈ Out := hQ_tail s (by omega) hs_pos
      -- Rotate `cyc` so `rot[0] = y₀` (`rot.toFinset = C_set`!).
      have hy₀_cyc : y₀ ∈ cyc := List.mem_toFinset.1 hy₀_C
      let idx₀ := cyc.idxOf y₀
      have hidx₀_lt : idx₀ < cyc.length := List.idxOf_lt_length_iff.2 hy₀_cyc
      let rot := cyc.drop idx₀ ++ cyc.take idx₀
      have hrot : SimpleCycle G rot := hcyc.rotate idx₀
      have hperm_rot : rot.Perm cyc := by
        simpa [rot, List.take_append_drop] using List.perm_append_comm (l₁ := cyc.drop idx₀) (l₂ := cyc.take idx₀)
      have hrot_len : rot.length = c := hperm_rot.length_eq
      have hrot_set : rot.toFinset = C_set := by
        ext x; simp [C_set, hperm_rot.mem_iff]
      have hrot0 : rot[0]'(by omega) = y₀ := by
        have h1 : rot[0]'(by omega) = (cyc.drop idx₀)[0]'(by simp [hidx₀_lt]) :=
          List.getElem_append_left (by simp [hidx₀_lt])
        rw [h1]; simp [idx₀]

      -- Every neighbor of `y_s` in `Out` lies in `{Q[1], ..., Q[s - 1]}`!
      let B_Q : Finset ℕ := (Finset.Icc 1 (s - 1)).filter
        (fun i => if hi : i < Q.length then G.Adj y_s (Q[i]'hi) else False)
      have hBQ_mem : ∀ i, i ∈ B_Q ↔ 1 ≤ i ∧ i ≤ s - 1 ∧ ∃ hi : i < Q.length, G.Adj y_s (Q[i]'hi) := by
        intro i
        simp only [B_Q, Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨⟨h1, h2⟩, hif⟩
          have hi : i < Q.length := by omega
          exact ⟨h1, h2, hi, by simpa [hi] using hif⟩
        · rintro ⟨h1, h2, hi, hadj⟩
          exact ⟨⟨h1, h2⟩, by simp [hi, hadj]⟩
      have hOut_nbrs_in_BQ : (Out.filter (G.Adj y_s)).card ≤ B_Q.card := by
        have hsub : Out.filter (G.Adj y_s) ⊆ B_Q.image
            (fun i => if hi : i < Q.length then Q[i]'hi else y_s) := by
          intro z hz
          have hzOut : z ∈ Out := (Finset.mem_filter.1 hz).1
          have hadj : G.Adj y_s z := (Finset.mem_filter.1 hz).2
          have hzQ : z ∈ Q := by
            by_contra hz_not
            let Q' := Q ++ [z]
            have hdisj_Qz : Q.Disjoint [z] := by
              rw [List.disjoint_left]; intro w hwQ hwz
              simp only [List.mem_singleton] at hwz; subst z; exact hz_not hwQ
            have hQ' : SimplePath G Q' := hQ.append_adj (SimplePath.singleton G z) hdisj_Qz
              (by rw [List.getLast_eq_getElem, List.head_singleton]; exact hadj)
            have hle := hQmax Q' hQ' (by simp [Q']; omega)
              (fun _ => by rw [List.head_append_of_ne_nil hQ.nonempty]; exact hQ_head hQ.nonempty)
              (fun k hk hk1 => by
                by_cases hkl : k < Q.length
                · have : Q'[k]'hk = Q[k]'hkl := List.getElem_append_left hkl
                  rw [this]; exact hQ_tail k hkl hk1
                · have hk_eq : k = Q.length := by simp [Q'] at hk; omega
                  subst k; simpa [Q'] using hzOut)
            simp [Q'] at hle
          rcases List.mem_iff_getElem.1 hzQ with ⟨i, hi, rfl⟩
          have hi_ne0 : i ≠ 0 := fun h => by
            subst i; exact (Finset.mem_sdiff.1 hzOut).2 hy₀_C
          have hi_nes : i ≠ s := fun h => by subst i; exact hadj.ne rfl
          rw [Finset.mem_image]
          refine ⟨i, (hBQ_mem i).2 ⟨by omega, by omega, hi, hadj⟩, by simp [hi]⟩
        exact le_trans (Finset.card_le_card hsub) Finset.card_image_le

      -- Bound `(C_set.filter (G.Adj y_s)).card` by analyzing indices `r ∈ Finset.range c` with `G.Adj y_s rot[r]`!
      let A_C : Finset ℕ := (Finset.Icc 1 (c - 1)).filter
        (fun r => if hr : r < rot.length then G.Adj y_s (rot[r]'hr) else False)
      have hAC_mem : ∀ r, r ∈ A_C ↔ 1 ≤ r ∧ r ≤ c - 1 ∧ ∃ hr : r < rot.length, G.Adj y_s (rot[r]'hr) := by
        intro r
        simp only [A_C, Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨⟨h1, h2⟩, hif⟩
          have hr : r < rot.length := by omega
          exact ⟨h1, h2, hr, by simpa [hr] using hif⟩
        · rintro ⟨h1, h2, hr, hadj⟩
          exact ⟨⟨h1, h2⟩, by simp [hr, hadj]⟩
      -- Any `r ∈ A_C` must satisfy `s + 1 ≤ r` and `r ≤ c - s - 1`, and `A_C` has no consecutive `r, r + 1`!
      have hrot_path : SimplePath G rot := ⟨hrot.nonempty, hrot.nodup, hrot.chain⟩
      have hAC_bounds : ∀ r ∈ A_C, s + 1 ≤ r ∧ r + s + 1 ≤ c := by
        intro r hrA
        rcases (hAC_mem r).1 hrA with ⟨hr1, hrc1, hr_lt, hadj_r⟩
        constructor
        · -- If `r ≤ s`, `Q ++ (rot.drop r)` (`y₀ — y_1 — ... — y_s — rot[r] — ... — rot[c - 1] — y₀`) has length `(s + 1) + (c - r) ≥ c + 1`!
          by_contra hlt_s
          let segC := rot.drop r
          have hsegC : SimplePath G segC := hrot_path.drop hr_lt
          have hdisj_Qseg : Q.Disjoint segC := by
            rw [List.disjoint_left]
            intro x hxQ hxS
            rcases List.mem_iff_getElem.1 hxQ with ⟨k, hk, rfl⟩
            by_cases hk0 : k = 0
            · subst k
              rcases List.mem_iff_getElem.1 hxS with ⟨t, ht, hget⟩
              have h1 : segC[t]'ht = rot[r + t]'(by simp [segC] at ht; omega) := by simp [segC]
              have hrot0' : rot[0]'(by omega) = Q[0]'(by omega) := hrot0
              rw [h1, ← hrot0'] at hget
              have := (List.Nodup.getElem_inj_iff hrot.nodup (i := r + t) (j := 0)
                (hi := by simp [segC] at ht; omega) (hj := by omega)).1 hget
              omega
            · have hxOut : Q[k]'hk ∈ Out := hQ_tail k hk (by omega)
              have hxC : Q[k]'hk ∈ C_set := hrot_set ▸ List.mem_toFinset.2 (List.mem_of_mem_drop hxS)
              exact (Finset.mem_sdiff.1 hxOut).2 hxC
          have hadj_join : G.Adj (Q.getLast hQ.nonempty) (segC.head hsegC.nonempty) := by
            rw [List.getLast_eq_getElem, List.head_eq_getElem]
            have h1 : Q[Q.length - 1]'(by omega) = y_s := rfl
            have h2 : segC[0]'(by simp [segC]; omega) = rot[r]'hr_lt := by simp [segC]
            rw [h1, h2]
            exact hadj_r
          let cyc_long := Q ++ segC
          have hcp : SimplePath G cyc_long := hQ.append_adj hsegC hdisj_Qseg hadj_join
          have hclen_long : cyc_long.length = (s + 1) + (c - r) := by
            simp [cyc_long, segC, hrot_len]; omega
          have hcyc_long : SimpleCycle G cyc_long := by
            refine ⟨by omega, hcp.nodup, hcp.chain, fun _ => ?_⟩
            rw [List.getLast_append_of_ne_nil _ hsegC.nonempty,
              List.head_append_of_ne_nil hQ.nonempty]
            have h1 : segC.getLast hsegC.nonempty = rot.getLast hrot.nonempty :=
              List.getLast_drop hsegC.nonempty
            have h2 : Q.head hQ.nonempty = rot.head hrot.nonempty := by
              rw [List.head_eq_getElem, List.head_eq_getElem, hrot0]
            rw [h1, h2]
            exact hrot.close hrot.nonempty
          have := hmax _ hcyc_long.mem_cycleLengths
          omega
        · -- If `c < r + s + 1`, `(rot.take (r + 1)) ++ (Q.drop 1).reverse` (`y₀ — ... — rot[r] — y_s — ... — y_1 — y₀`) has length `(r + 1) + s ≥ c + 1`!
          by_contra hgt_s
          let segC := rot.take (r + 1)
          let tailQ := (Q.drop 1).reverse
          have hsegC : SimplePath G segC := hrot_path.take (by omega)
          have htailQ : SimplePath G tailQ := (hQ.drop (by omega)).reverse
          have hdisj_segQ : segC.Disjoint tailQ := by
            rw [List.disjoint_left]
            intro x hxS hxT
            rw [List.mem_reverse] at hxT
            rcases List.mem_iff_getElem.1 hxT with ⟨t, ht, rfl⟩
            have hxOut : (Q.drop 1)[t]'ht ∈ Out := by
              have h1t : 1 + t < Q.length := by simp only [List.length_drop] at ht; omega
              have h1 : (Q.drop 1)[t]'ht = Q[1 + t]'h1t := by simp; congr 1; omega
              rw [h1]; exact hQ_tail (1 + t) h1t (by omega)
            have hxC : (Q.drop 1)[t]'ht ∈ C_set :=
              hrot_set ▸ List.mem_toFinset.2 (List.mem_of_mem_take hxS)
            exact (Finset.mem_sdiff.1 hxOut).2 hxC
          have hadj_join : G.Adj (segC.getLast hsegC.nonempty) (tailQ.head htailQ.nonempty) := by
            rw [List.getLast_eq_getElem, List.head_reverse, List.getLast_eq_getElem]
            have hsl : segC.length = r + 1 := by simp [segC]; omega
            have h1 : segC[segC.length - 1]'(by omega) = rot[r]'hr_lt := by simp [segC, hsl]
            have h2 : (Q.drop 1)[(Q.drop 1).length - 1]'(by simp; omega) = y_s := by
              simp [y_s, s]; congr 1; omega
            rw [h1, h2]
            exact hadj_r.symm
          let cyc_long := segC ++ tailQ
          have hcp : SimplePath G cyc_long := hsegC.append_adj htailQ hdisj_segQ hadj_join
          have hclen_long : cyc_long.length = (r + 1) + s := by
            simp [cyc_long, segC, tailQ]; omega
          have hcyc_long : SimpleCycle G cyc_long := by
            refine ⟨by omega, hcp.nodup, hcp.chain, fun _ => ?_⟩
            rw [List.getLast_append_of_ne_nil _ htailQ.nonempty,
              List.head_append_of_ne_nil hsegC.nonempty, List.getLast_reverse,
              List.head_eq_getElem, List.head_eq_getElem]
            have h1 : (Q.drop 1)[0]'(by simp; omega) = Q[1]'(by omega) := by simp
            have h2 : segC[0]'(by simp [segC]; omega) = Q[0]'(by omega) := by simp [segC, hrot0, y₀]
            rw [h1, h2]
            exact (hQ.chain.getElem_adj 0 (by omega)).symm
          have := hmax _ hcyc_long.mem_cycleLengths
          omega

      have hAC_indep : ∀ r ∈ A_C, r + 1 ∉ A_C := by
        intro r hr1 hr2
        rcases (hAC_mem r).1 hr1 with ⟨_, _, hr_lt, hadj1⟩
        rcases (hAC_mem (r + 1)).1 hr2 with ⟨_, _, hr1_lt, hadj2⟩
        -- Insert `y_s` between `rot[r]` and `rot[r + 1]` to get a `(c + 1)`-cycle!
        let p1 := rot.take (r + 1)
        let p2 := rot.drop (r + 1)
        have hp1 : SimplePath G p1 := hrot_path.take (by omega)
        have hp2 : SimplePath G p2 := hrot_path.drop hr1_lt
        have hp1_ys : p1.Disjoint [y_s] := by
          rw [List.disjoint_left]; intro x hx1 hxy
          simp only [List.mem_singleton] at hxy; subst x
          exact (Finset.mem_sdiff.1 hys_Out).2 (hrot_set ▸ List.mem_toFinset.2 (List.mem_of_mem_take hx1))
        have hp1y : SimplePath G (p1 ++ [y_s]) := hp1.append_adj (SimplePath.singleton G y_s) hp1_ys
          (by rw [List.getLast_eq_getElem, List.head_singleton]
              have hsl : p1.length = r + 1 := by simp [p1]; omega
              have h1 : p1[p1.length - 1]'(by omega) = rot[r]'hr_lt := by simp [p1, hsl]
              rw [h1]; exact hadj1.symm)
        have hp1y_p2 : (p1 ++ [y_s]).Disjoint p2 := by
          rw [List.disjoint_left]; intro x hx1 hx2
          rw [List.mem_append, List.mem_singleton] at hx1
          rcases hx1 with hxp1 | rfl
          · have hnd := hrot.nodup
            rw [← List.take_append_drop (r + 1) rot, List.nodup_append'] at hnd
            exact List.disjoint_left.1 hnd.2.2 hxp1 hx2
          · exact (Finset.mem_sdiff.1 hys_Out).2 (hrot_set ▸ List.mem_toFinset.2 (List.mem_of_mem_drop hx2))
        let cyc_ins := (p1 ++ [y_s]) ++ p2
        have hcp : SimplePath G cyc_ins := hp1y.append_adj hp2 hp1y_p2
          (by rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil y_s []), List.getLast_singleton,
                List.head_eq_getElem]
              have h1 : p2[0]'(by simp [p2]; omega) = rot[r + 1]'hr1_lt := by simp [p2]
              rw [h1]; exact hadj2)
        have hclen_ins : cyc_ins.length = c + 1 := by
          have : p1.length + p2.length = c := by
            rw [← List.length_append, List.take_append_drop, hrot_len]
          simp [cyc_ins]; omega
        have hcyc_ins : SimpleCycle G cyc_ins := by
          refine ⟨by omega, hcp.nodup, hcp.chain, fun _ => ?_⟩
          rw [List.getLast_append_of_ne_nil _ hp2.nonempty,
            List.head_append_of_ne_nil hp1y.nonempty, List.head_append_of_ne_nil hp1.nonempty]
          rw [List.getLast_drop hp2.nonempty, List.head_take hp1.nonempty]
          exact hrot.close hrot.nonempty
        have := hmax _ hcyc_ins.mem_cycleLengths
        omega

      -- Relate `(C_set.filter (G.Adj y_s)).card` to `A_C.card` (`≤ 1 + A_C.card`)!
      have hC_nbrs_le : (C_set.filter (G.Adj y_s)).card ≤ 1 + A_C.card := by
        let AllC := insert 0 A_C
        have hsub : C_set.filter (G.Adj y_s) ⊆ AllC.image
            (fun r => if hr : r < rot.length then rot[r]'hr else y₀) := by
          intro z hz
          have hz_rot : z ∈ rot := List.mem_toFinset.1 (hrot_set.symm ▸ (Finset.mem_filter.1 hz).1)
          have hadj : G.Adj y_s z := (Finset.mem_filter.1 hz).2
          rcases List.mem_iff_getElem.1 hz_rot with ⟨r, hr, rfl⟩
          rw [Finset.mem_image]
          refine ⟨r, ?_, by simp [hr]⟩
          rw [Finset.mem_insert]
          by_cases hr0 : r = 0
          · exact Or.inl hr0
          · exact Or.inr ((hAC_mem r).2 ⟨by omega, by omega, hr, hadj⟩)
        have hcard_AllC : AllC.card ≤ 1 + A_C.card := by
          dsimp only [AllC]
          have := Finset.card_insert_le 0 A_C
          omega
        exact le_trans (Finset.card_le_card hsub) (le_trans Finset.card_image_le hcard_AllC)

      -- Split degree of `y_s` into `C_set` + `Out`!
      have hdeg_ys_split : G.degree y_s = (C_set.filter (G.Adj y_s)).card + (Out.filter (G.Adj y_s)).card := by
        rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
        have hu : C_set.filter (G.Adj y_s) ∪ Out.filter (G.Adj y_s) = Finset.univ.filter (G.Adj y_s) := by
          rw [← Finset.filter_union, Finset.union_sdiff_of_subset (Finset.subset_univ C_set)]
        have hd : Disjoint (C_set.filter (G.Adj y_s)) (Out.filter (G.Adj y_s)) :=
          Finset.disjoint_filter_filter disjoint_sdiff_self_right
        rw [← hu, Finset.card_union_of_disjoint hd]
      have hdeg_ys_lo : c + 1 ≤ 2 * G.degree y_s := hlow y_s hys_Out
      -- Show `A_C = ∅` (because if `2 * s ≤ c - 2`, `2 * A_C.card ≤ c - 2 * s` and `B_Q.card ≤ s - 1`
      -- give `2 * deg(y_s) ≤ c`, contradicting `c + 1 ≤ 2 * deg(y_s)`!)!
      have hBQ_le : B_Q.card ≤ s - 1 := by
        have hsub : B_Q ⊆ Finset.Icc 1 (s - 1) := Finset.filter_subset _ _
        have := Finset.card_le_card hsub
        rw [Nat.card_Icc] at this
        omega
      have hAC_empty : A_C = ∅ := by
        by_cases h2s : 2 * s + 2 ≤ c
        · exfalso
          have hsub_ico : A_C ⊆ Finset.Ico (s + 1) ((s + 1) + (c - 2 * s - 1)) := by
            intro r hr
            have hb := hAC_bounds r hr
            exact Finset.mem_Ico.2 ⟨hb.1, by omega⟩
          have h2AC := two_mul_card_indep_Ico_le (c - 2 * s - 1) (s + 1) A_C hsub_ico hAC_indep
          omega
        · ext r
          simp only [Finset.notMem_empty, iff_false]
          intro hr
          have hb := hAC_bounds r hr
          omega
      have hC_le1 : (C_set.filter (G.Adj y_s)).card ≤ 1 := by
        simpa [hAC_empty] using hC_nbrs_le
      have hBQ_ge : c / 2 ≤ B_Q.card ∧ 1 ≤ B_Q.card := by omega

      -- Now `B_Q.card ≥ max 1 (c / 2)`! Let `i₀ := B_Q.min'`, apply `exists_two_disjoint_paths_along_spine`
      -- to `P := Q`, `S := C_set`, `a := 0`, `b := i₀`, and `assemble_four_piece_cycle`!
      have hBQ_ne : B_Q.Nonempty := Finset.card_pos.1 hBQ_ge.2
      let i₀ := B_Q.min' hBQ_ne
      have hi₀_mem : i₀ ∈ B_Q := Finset.min'_mem B_Q hBQ_ne
      have hi₀_pos : 1 ≤ i₀ := ((hBQ_mem i₀).1 hi₀_mem).1
      have hi₀_ub : i₀ + B_Q.card ≤ s := by
        have hsub : B_Q ⊆ Finset.Icc i₀ (s - 1) := fun i hi =>
          Finset.mem_Icc.2 ⟨Finset.min'_le B_Q i hi, ((hBQ_mem i).1 hi).2.1⟩
        have := Finset.card_le_card hsub
        rw [Nat.card_Icc] at this
        omega
      have hi₀_lt1 : i₀ + 1 < Q.length := by omega
      have hQC_disj : ∀ k : ℕ, (hk : k < Q.length) → 0 < k → Q[k]'hk ∉ C_set := fun k hk hk0 =>
        (Finset.mem_sdiff.1 (hQ_tail k hk hk0)).2
      -- Prove `hcut` for `0 ≤ q ≤ i₀` using `hcutB` (`2 ≤ (extNbr Reach_s).card`)!
      have hcut_Q : ∀ q : ℕ, 0 ≤ q → (hq_hi : q ≤ i₀) →
          ∃ (w : List W) (hw : SimplePath G w) (k : ℕ) (hk : k < Q.length),
            w.head hw.nonempty ∈ C_set.erase (Q[q]'(by omega)) ∧
            q < k ∧ w.getLast hw.nonempty = Q[k]'hk ∧ Q[q]'(by omega) ∉ w := by
        intro q _ hq_hi
        let qv := Q[q]'(by omega)
        let Reach_s : Finset W := Out.filter (fun z =>
          ∃ (p : List W) (hp : SimplePath G p),
            p.head hp.nonempty = y_s ∧ p.getLast hp.nonempty = z ∧
            (∀ u ∈ p, u ∈ Out) ∧ qv ∉ p)
        have hys_ne_qv : y_s ≠ qv :=
          (List.Nodup.getElem_inj_iff hQ.nodup (i := s) (j := q)
            (hi := by omega) (hj := by omega)).not.2 (by omega)
        have hys_R : y_s ∈ Reach_s := by
          rw [Finset.mem_filter]
          refine ⟨hys_Out, [y_s], SimplePath.singleton G y_s, rfl, rfl, ?_, by simp [hys_ne_qv.symm]⟩
          intro u hu
          simp only [List.mem_singleton] at hu
          rwa [hu]
        have hR_sub : Reach_s ⊆ Out := Finset.filter_subset _ _
        have hR_ext2 : 2 ≤ (extNbr Reach_s).card := hcutB Reach_s ⟨y_s, hys_R⟩ hR_sub
        have hex_v : ((extNbr Reach_s).erase qv).Nonempty := by
          apply Finset.card_pos.1
          by_cases hqv_in : qv ∈ extNbr Reach_s
          · rw [Finset.card_erase_of_mem hqv_in]; omega
          · rw [Finset.erase_eq_of_notMem hqv_in]; omega
        rcases hex_v with ⟨v_ext, hv_er⟩
        have hv_ne_qv : v_ext ≠ qv := (Finset.mem_erase.1 hv_er).1
        have hv_ext : v_ext ∈ extNbr Reach_s := (Finset.mem_erase.1 hv_er).2
        have hv_notR : v_ext ∉ Reach_s := (Finset.mem_sdiff.1 (Finset.mem_filter.1 hv_ext).1).2
        rcases (Finset.mem_filter.1 hv_ext).2 with ⟨x_in, hx_R, hadj_xv⟩
        rcases (Finset.mem_filter.1 hx_R).2 with ⟨p, hp, hp_h, hp_l, hp_Out, hp_not_qv⟩
        have hv_not_p : v_ext ∉ p := by
          intro hvp
          let idx := p.idxOf v_ext
          have hidx : idx < p.length := List.idxOf_lt_length_iff.2 hvp
          let p' := p.take (idx + 1)
          have hp' : SimplePath G p' := hp.take (by omega)
          apply hv_notR
          rw [Finset.mem_filter]
          refine ⟨hp_Out v_ext hvp, p', hp', ?_, ?_,
            fun u hu => hp_Out u (List.mem_of_mem_take hu),
            fun hqv_p' => hp_not_qv (List.mem_of_mem_take hqv_p')⟩
          · rw [List.head_eq_getElem]
            have h0 : p'[0]'(by simp [p']; exact List.length_pos_iff.2 hp.nonempty) =
                p.head hp.nonempty := by simp [p', List.head_eq_getElem]
            exact h0.trans hp_h
          · have hp'_pos : 1 ≤ p'.length := by simp [p']; omega
            have hlen' : p'.length - 1 = idx := by simp [p']; omega
            rw [List.getLast_eq_getElem]
            have h1 : p'[p'.length - 1]'(by omega) = p'[idx]'(by simp [p']; omega) := by congr 1
            rw [h1]
            simp [p', idx]
        have hdisj_pv : p.Disjoint [v_ext] := by
          rw [List.disjoint_left]
          intro z hzp hzv
          simp only [List.mem_singleton] at hzv
          subst hzv
          exact hv_not_p hzp
        have hp_ext : SimplePath G (p ++ [v_ext]) :=
          hp.append_adj (SimplePath.singleton G v_ext) hdisj_pv (by simpa [hp_l] using hadj_xv)
        have hv_in_C : v_ext ∈ C_set := by
          by_contra hv_notC
          have hv_Out : v_ext ∈ Out := Finset.mem_sdiff.2 ⟨Finset.mem_univ v_ext, hv_notC⟩
          apply hv_notR
          rw [Finset.mem_filter]
          refine ⟨hv_Out, p ++ [v_ext], hp_ext,
            by rw [List.head_append_of_ne_nil hp.nonempty]; exact hp_h,
            by simp,
            fun u hu => ?_,
            by simp [hp_not_qv, hv_ne_qv.symm]⟩
          rw [List.mem_append, List.mem_singleton] at hu
          rcases hu with hup | rfl
          · exact hp_Out u hup
          · exact hv_Out
        let w := (p ++ [v_ext]).reverse
        have hw : SimplePath G w := hp_ext.reverse
        refine ⟨w, hw, s, by omega, ?_, by omega, ?_, ?_⟩
        · rw [List.head_reverse, List.getLast_append_of_ne_nil _ (List.cons_ne_nil v_ext []),
            List.getLast_singleton]
          exact Finset.mem_erase.2 ⟨hv_ne_qv, hv_in_C⟩
        · rw [List.getLast_reverse, List.head_append_of_ne_nil hp.nonempty, hp_h]
        · change qv ∉ w
          simp [w, hp_not_qv, hv_ne_qv.symm]

      -- Step along spine `Q` from `(0, C_set)` to `b = i₀`!
      obtain ⟨u, β, hβ_lt, R_b, R_β, hRb, hRβ, huC, hi₀_β, hR_disj, hheads, hRb_last, hRβ_last,
        hRb_C, hRβ_C, hRb_Q, hRβ_Q⟩ :=
        exists_two_disjoint_paths_along_spine (G := G) hQ (Nat.zero_le i₀) hi₀_lt1 hy₀_C hQC_disj hcut_Q

      -- Piece 1 (`L_S`): longer arc of `rot` from `u` to `y₀ = rot[0]` inside `C_set` (`length ≥ (c + 1) / 2 + 1`)!
      have hu_ne_y₀ : u ≠ y₀ := (Finset.mem_erase.1 huC).1
      have hu_in_rot : u ∈ rot := List.mem_toFinset.1 (hrot_set.symm ▸ (Finset.mem_erase.1 huC).2)
      let idx_u := rot.idxOf u
      have hidx_u_lt : idx_u < rot.length := List.idxOf_lt_length_iff.2 hu_in_rot
      have hrot_u : rot[idx_u]'hidx_u_lt = u := List.getElem_idxOf hidx_u_lt
      have hidx_u_pos : 1 ≤ idx_u := by
        by_contra h0
        have heq0 : idx_u = 0 := by omega
        have : rot[idx_u]'hidx_u_lt = rot[0]'(by omega) := by congr 1
        rw [hrot_u, hrot0] at this
        exact hu_ne_y₀ this
      have hLS_ex :
          ∃ L_S : List W, SimplePath G L_S ∧ (c + 1) / 2 + 1 ≤ L_S.length ∧
            (∀ hne, L_S.head hne = u) ∧ (∀ hne, L_S.getLast hne = y₀) ∧
            (∀ z ∈ L_S, z ∈ C_set) := by
        by_cases harc : (c + 1) / 2 ≤ idx_u
        · -- Reverse prefix `(rot.take (idx_u + 1)).reverse` (`length = idx_u + 1`)!
          let arc1 := (rot.take (idx_u + 1)).reverse
          have htk : SimplePath G (rot.take (idx_u + 1)) := hrot_path.take (by omega)
          have harc1 : SimplePath G arc1 := htk.reverse
          have hlen1 : arc1.length = idx_u + 1 := by simp [arc1]; omega
          refine ⟨arc1, harc1, by omega, ?_, ?_, ?_⟩
          · intro _
            rw [List.head_reverse, List.getLast_eq_getElem]
            have htk_l : (rot.take (idx_u + 1)).length - 1 = idx_u := by simp; omega
            have h1 : (rot.take (idx_u + 1))[(rot.take (idx_u + 1)).length - 1]'(by simp; omega) =
                (rot.take (idx_u + 1))[idx_u]'(by simp; omega) := by congr 1
            rw [h1, List.getElem_take]
            exact hrot_u
          · intro _
            rw [List.getLast_reverse, List.head_eq_getElem]
            simp [hrot0]
          · intro z hz
            rw [List.mem_reverse] at hz
            exact hrot_set ▸ List.mem_toFinset.2 (List.mem_of_mem_take hz)
        · -- Suffix `(rot.drop idx_u) ++ [y₀]` (`length = c - idx_u + 1 ≥ (c + 1) / 2 + 1`)!
          let dr := rot.drop idx_u
          have hdr : SimplePath G dr := hrot_path.drop hidx_u_lt
          have hy₀_not_dr : y₀ ∉ dr := by
            intro hmem
            rcases List.mem_iff_getElem.1 hmem with ⟨t, ht, hget⟩
            have h1 : dr[t]'ht = rot[idx_u + t]'(by simp [dr] at ht; omega) := by simp [dr]
            rw [h1, ← hrot0] at hget
            have := (List.Nodup.getElem_inj_iff hrot.nodup (i := idx_u + t) (j := 0)
              (hi := by simp [dr] at ht; omega) (hj := by omega)).1 hget
            omega
          have hdisj_dr : dr.Disjoint [y₀] := by
            rw [List.disjoint_left]; intro z hzd hzy
            simp only [List.mem_singleton] at hzy; subst hzy; exact hy₀_not_dr hzd
          have hadj_dr : G.Adj (dr.getLast hdr.nonempty) y₀ := by
            have h1 : dr.getLast hdr.nonempty = rot.getLast hrot.nonempty :=
              List.getLast_drop hdr.nonempty
            have h2 : rot.head hrot.nonempty = y₀ := by rw [List.head_eq_getElem, hrot0]
            rw [h1, ← h2]
            exact hrot.close hrot.nonempty
          let arc2 := dr ++ [y₀]
          have harc2 : SimplePath G arc2 :=
            hdr.append_adj (SimplePath.singleton G y₀) hdisj_dr (by simpa using hadj_dr)
          have hlen2 : arc2.length = c - idx_u + 1 := by simp [arc2, dr, hrot_len]
          refine ⟨arc2, harc2, by omega, ?_, ?_, ?_⟩
          · intro _
            rw [List.head_append_of_ne_nil hdr.nonempty, List.head_eq_getElem]
            simp [dr, hrot_u]
          · intro _; simp [arc2]
          · intro z hz
            rw [List.mem_append, List.mem_singleton] at hz
            rcases hz with hzd | rfl
            · exact hrot_set ▸ List.mem_toFinset.2 (List.mem_of_mem_drop hzd)
            · exact hy₀_C
      obtain ⟨L_S, hLS, hLS_len, hLS_h, hLS_l, hLS_sub⟩ := hLS_ex

      -- Piece 2 (`L_T`): path inside `T_Q := {Q[k] | i₀ ≤ k ≤ s}` from `Q[i₀]` to `Q[β]` of length `≥ B_Q.card + 1`!
      let T_Q : Finset W := (Finset.Icc i₀ s).image
        (fun k => if hk : k < Q.length then Q[k]'hk else y₀)
      have hmem_TQ : ∀ z, z ∈ T_Q ↔ ∃ k : ℕ, ∃ hk : k < Q.length, i₀ ≤ k ∧ Q[k]'hk = z := by
        intro z
        simp only [T_Q, Finset.mem_image, Finset.mem_Icc]
        constructor
        · rintro ⟨k, ⟨hik, hks⟩, hif⟩
          have hk : k < Q.length := by omega
          exact ⟨k, hk, hik, by simpa [hk] using hif⟩
        · rintro ⟨k, hk, hik, rfl⟩
          exact ⟨k, ⟨hik, by omega⟩, by simp [hk]⟩
      have hCT_disj : Disjoint C_set T_Q := by
        rw [Finset.disjoint_left]
        intro z hzC hzT
        rcases (hmem_TQ z).1 hzT with ⟨k, hk, hik, rfl⟩
        exact hQC_disj k hk (by omega) hzC
      have hLT_ex :
          ∃ L_T : List W, SimplePath G L_T ∧ B_Q.card + 1 ≤ L_T.length ∧
            (∀ hne, L_T.head hne = Q[i₀]'(by omega)) ∧
            (∀ hne, L_T.getLast hne = Q[β]'hβ_lt) ∧
            (∀ z ∈ L_T, z ∈ T_Q) := by
        by_cases hβs : β = s
        · subst hβs
          obtain ⟨hsl, hsl_len, hsl_h, hsl_l, hsl_m⟩ :=
            simplePath_slice (G := G) hQ (by omega : i₀ ≤ s) (by omega)
          refine ⟨(Q.drop i₀).take (s - i₀ + 1), hsl, by omega, hsl_h, hsl_l, ?_⟩
          intro z hz
          rcases (hsl_m z).1 hz with ⟨k, hk, hik, _, rfl⟩
          exact (hmem_TQ _).2 ⟨k, hk, hik, rfl⟩
        · let B_lo := B_Q.filter (· < β)
          have hi₀_lo : i₀ ∈ B_lo := Finset.mem_filter.2 ⟨hi₀_mem, hi₀_β⟩
          let j_max := B_lo.max' ⟨i₀, hi₀_lo⟩
          have hjm_lo : j_max ∈ B_lo := Finset.max'_mem B_lo ⟨i₀, hi₀_lo⟩
          have hjm_B : j_max ∈ B_Q := (Finset.mem_filter.1 hjm_lo).1
          have hjm_β : j_max < β := (Finset.mem_filter.1 hjm_lo).2
          have hi₀_jm : i₀ ≤ j_max := Finset.min'_le B_Q j_max hjm_B
          rcases (hBQ_mem j_max).1 hjm_B with ⟨_, _, hjm_lt, hadj_jm⟩
          obtain ⟨hp1, _, hp1_h, hp1_l, hp1_m⟩ :=
            simplePath_slice (G := G) hQ hi₀_jm hjm_lt
          obtain ⟨hp2, _, hp2_h, hp2_l, hp2_m⟩ :=
            simplePath_slice (G := G) hQ (by omega : β ≤ s) (by omega)
          let t1 := (Q.drop i₀).take (j_max - i₀ + 1)
          let t2 := ((Q.drop β).take (s - β + 1)).reverse
          have ht2 : SimplePath G t2 := hp2.reverse
          have hdisj_12 : t1.Disjoint t2 := by
            rw [List.disjoint_left]
            intro z hz1 hz2
            rw [List.mem_reverse] at hz2
            rcases (hp1_m z).1 hz1 with ⟨k₁, hk₁, _, hk₁j, rfl⟩
            rcases (hp2_m _).1 hz2 with ⟨k₂, hk₂, hβk₂, _, heq⟩
            have := (List.Nodup.getElem_inj_iff hQ.nodup (i := k₁) (j := k₂) (hi := hk₁) (hj := hk₂)).1 heq.symm
            omega
          have hadj_12 : G.Adj (t1.getLast hp1.nonempty) (t2.head ht2.nonempty) := by
            rw [hp1_l hp1.nonempty, List.head_reverse, hp2_l hp2.nonempty]
            exact hadj_jm.symm
          let L_T := t1 ++ t2
          have hLT : SimplePath G L_T := hp1.append_adj ht2 hdisj_12 hadj_12
          have hcard_bound : B_Q.card + 1 ≤ L_T.length := by
            let idxSet : Finset ℕ := insert s B_Q
            have hs_not : s ∉ B_Q := fun h => by have := ((hBQ_mem s).1 h).2.1; omega
            have hidx_card : idxSet.card = B_Q.card + 1 := Finset.card_insert_of_notMem hs_not
            let fQ : ℕ → W := fun r => if hr : r < Q.length then Q[r]'hr else y₀
            have hinj_on : Set.InjOn fQ (idxSet : Set ℕ) := by
              intro r₁ hr₁ r₂ hr₂ heq
              have h1 : r₁ < Q.length := by
                rcases Finset.mem_insert.1 hr₁ with rfl | hB
                · omega
                · have := ((hBQ_mem r₁).1 hB).2.1; omega
              have h2 : r₂ < Q.length := by
                rcases Finset.mem_insert.1 hr₂ with rfl | hB
                · omega
                · have := ((hBQ_mem r₂).1 hB).2.1; omega
              simp only [fQ, h1, h2, ↓reduceDIte] at heq
              exact (List.Nodup.getElem_inj_iff hQ.nodup (i := r₁) (j := r₂) (hi := h1) (hj := h2)).1 heq
            have himg_sub : idxSet.image fQ ⊆ L_T.toFinset := by
              intro z hz
              rcases Finset.mem_image.1 hz with ⟨r, hr, rfl⟩
              rw [List.mem_toFinset, List.mem_append]
              rcases Finset.mem_insert.1 hr with rfl | hrB
              · right
                have hs_lt : s < Q.length := by omega
                simp only [fQ, hs_lt, ↓reduceDIte, t2, List.mem_reverse]
                exact (hp2_m _).2 ⟨s, hs_lt, by omega, le_rfl, rfl⟩
              · have hr_lt : r < Q.length := by have := ((hBQ_mem r).1 hrB).2.1; omega
                simp only [fQ, hr_lt, ↓reduceDIte]
                by_cases hrβ : β ≤ r
                · right
                  rw [List.mem_reverse]
                  exact (hp2_m _).2 ⟨r, hr_lt, hrβ, by omega, rfl⟩
                · left
                  have hrj : r ≤ j_max := Finset.le_max' B_lo r (Finset.mem_filter.2 ⟨hrB, by omega⟩)
                  have hir : i₀ ≤ r := Finset.min'_le B_Q r hrB
                  exact (hp1_m _).2 ⟨r, hr_lt, hir, hrj, rfl⟩
            rw [← hidx_card, ← Finset.card_image_of_injOn hinj_on, ← List.toFinset_card_of_nodup hLT.nodup]
            exact Finset.card_le_card himg_sub
          refine ⟨L_T, hLT, hcard_bound, ?_, ?_, ?_⟩
          · intro _; rw [List.head_append_of_ne_nil hp1.nonempty, hp1_h hp1.nonempty]
          · intro _; rw [List.getLast_append_of_ne_nil _ ht2.nonempty, List.getLast_reverse, hp2_h hp2.nonempty]
          · intro z hz
            rw [List.mem_append] at hz
            rcases hz with hz1 | hz2
            · rcases (hp1_m z).1 hz1 with ⟨k, hk, hik, _, rfl⟩
              exact (hmem_TQ _).2 ⟨k, hk, hik, rfl⟩
            · rw [List.mem_reverse] at hz2
              rcases (hp2_m z).1 hz2 with ⟨k, hk, hβk, _, rfl⟩
              exact (hmem_TQ _).2 ⟨k, hk, by omega, rfl⟩
      obtain ⟨L_T, hLT, hLT_len, hLT_h, hLT_l, hLT_sub⟩ := hLT_ex

      -- Assemble the four-piece cycle of length `≥ L_S.length + L_T.length ≥ c + 2 > c`!
      obtain ⟨cyc_new, hcyc_new, hcyc_new_len⟩ :=
        assemble_four_piece_cycle (G := G) hCT_disj hLS (by omega)
          (hLS_h hLS.nonempty) (hLS_l hLS.nonempty) hLS_sub
          hLT (by omega) (hLT_h hLT.nonempty) (hLT_l hLT.nonempty) hLT_sub
          hRb hRβ hR_disj hheads hRb_last hRβ_last hRb_C hRβ_C
          (fun z hz hzT => by
            rcases (hmem_TQ z).1 hzT with ⟨k, hk, hik, rfl⟩
            have hki := hRb_Q k hk hik hz
            subst hki; rfl)
          (fun z hz hzT => by
            rcases (hmem_TQ z).1 hzT with ⟨k, hk, hik, rfl⟩
            have hkβ := hRβ_Q k hk hik hz
            subst hkβ; rfl)
      have hle_max := hmax _ hcyc_new.mem_cycleLengths
      omega

end OutsideCycleEdgeBound

section MainTheorems

/-- Lifting a `SimpleCycle G cyc` to the induced subgraph `G.induce (cyc.toFinset : Set W)` yields
a Hamiltonian cycle of length `cyc.length`. -/
private theorem mem_cycleLengths_induce_toFinset {W : Type} [DecidableEq W]
    {G : SimpleGraph W} {cyc : List W} (hcyc : SimpleCycle G cyc) :
    cyc.length ∈ cycleLengths (G.induce (↑cyc.toFinset : Set W)) := by
  let S := cyc.toFinset
  have hin : ∀ x ∈ cyc, x ∈ S := fun x hx => List.mem_toFinset.2 hx
  let cycS : List ↥(S : Set W) := cyc.attach.map (fun ⟨x, hx⟩ => ⟨x, hin x hx⟩)
  have hmap : cycS.map Subtype.val = cyc := by simp [cycS, Function.comp_def]
  have hlen : cycS.length = cyc.length := by simp [cycS]
  have hnd : cycS.Nodup := List.Nodup.of_map Subtype.val (hmap ▸ hcyc.nodup)
  have hcycS : SimpleCycle (G.induce (S : Set W)) cycS := by
    refine ⟨by have := hcyc.three_le; omega, hnd, adjChain_of_getElem cycS fun i hi => ?_, fun _ => ?_⟩
    · have hi_c : i + 1 < cyc.length := by simpa [hlen] using hi
      change G.Adj (cycS[i]'(Nat.lt_of_succ_lt hi)).val (cycS[i + 1]'hi).val
      have h1 : (cycS[i]'(Nat.lt_of_succ_lt hi)).val = cyc[i]'(Nat.lt_of_succ_lt hi_c) := by simp [cycS]
      have h2 : (cycS[i + 1]'hi).val = cyc[i + 1]'hi_c := by simp [cycS]
      rw [h1, h2]
      exact hcyc.chain.getElem_adj i hi_c
    · rw [List.getLast_eq_getElem, List.head_eq_getElem]
      change G.Adj (cycS[cycS.length - 1]'(by have := hcyc.three_le; omega)).val
        (cycS[0]'(by have := hcyc.three_le; omega)).val
      have h1 : (cycS[cycS.length - 1]'(by have := hcyc.three_le; omega)).val =
          cyc[cyc.length - 1]'(by have := hcyc.three_le; omega) := by simp [cycS, hlen]
      have h2 : (cycS[0]'(by have := hcyc.three_le; omega)).val =
          cyc[0]'(by have := hcyc.three_le; omega) := by simp [cycS]
      rw [h1, h2, ← List.getLast_eq_getElem hcyc.nonempty, ← List.head_eq_getElem hcyc.nonempty]
      exact hcyc.close hcyc.nonempty
  rw [← hlen]
  exact hcycS.mem_cycleLengths

/--
**Woodall's Pancyclic-Range Theorem (1972):**
For all `k, n : ℕ` with `2 * k + 3 ≤ n`, every `G : SimpleGraph (Fin n)` with
`edgeThreshold n k ≤ G.edgeFinset.card` contains cycles of every length `l` with `3 ≤ l ≤ n - k`.
-/
theorem woodall_pancyclic_main {k n : ℕ} (hn : 2 * k + 3 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hedge : edgeThreshold n k ≤ G.edgeFinset.card)
    {l : ℕ} (hl3 : 3 ≤ l) (hl_hi : l ≤ n - k) :
    l ∈ cycleLengths G := by
  classical
  obtain ⟨c₀, hc₀_mem, hc₀_ge⟩ := circumference_ge_sub n k hn G hedge
  let S_cyc : Finset ℕ := (Finset.Icc 3 n).filter (· ∈ cycleLengths G)
  have hc₀_in : c₀ ∈ S_cyc := by
    rcases (mem_cycleLengths_iff_exists_simpleCycle G c₀).1 hc₀_mem with ⟨cyc₀, hcyc₀, rfl⟩
    exact Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hcyc₀.three_le,
      by simpa using hcyc₀.nodup.length_le_card⟩, hc₀_mem⟩
  let c := S_cyc.max' ⟨c₀, hc₀_in⟩
  have hc_in : c ∈ S_cyc := Finset.max'_mem S_cyc ⟨c₀, hc₀_in⟩
  have hc_bounds : 3 ≤ c ∧ c ≤ n := Finset.mem_Icc.1 (Finset.mem_filter.1 hc_in).1
  have hc_mem : c ∈ cycleLengths G := (Finset.mem_filter.1 hc_in).2
  have hc_ge : n - k ≤ c := le_trans hc₀_ge (Finset.le_max' S_cyc c₀ hc₀_in)
  have hmax : ∀ m ∈ cycleLengths G, m ≤ c := by
    intro m hm
    rcases (mem_cycleLengths_iff_exists_simpleCycle G m).1 hm with ⟨cm, hcm, rfl⟩
    have hm_in : cm.length ∈ S_cyc :=
      Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hcm.three_le,
        by simpa using hcm.nodup.length_le_card⟩, hm⟩
    exact Finset.le_max' S_cyc cm.length hm_in
  rcases (mem_cycleLengths_iff_exists_simpleCycle G c).1 hc_mem with ⟨cyc, hcyc, hclen⟩
  have hout := outside_cycle_edges_le (n - cyc.length) G hcyc
    (by simpa [hclen] using hmax) (by simp)
  rw [Fintype.card_fin, hclen] at hout
  have hdisc := four_mul_edgeThreshold_gt_bondy hn hc_bounds.2
  have h4_in : c * c < 4 * edgesIn G cyc.toFinset := by
    have h2nc : c ≤ 2 * n := by omega
    have h2 : c * (2 * n - c) = c * c + 2 * (c * (n - c)) := by
      zify [hc_bounds.2, h2nc]
      ring
    omega
  let HC := G.induce (↑cyc.toFinset : Set (Fin n))
  have hcard_HC : Fintype.card ↥(↑cyc.toFinset : Set (Fin n)) = c :=
    (Fintype.card_coe cyc.toFinset).trans ((List.toFinset_card_of_nodup hcyc.nodup).trans hclen)
  have hc_HC : c ∈ cycleLengths HC := by
    rw [← hclen]
    exact mem_cycleLengths_induce_toFinset hcyc
  have hedges_HC : c * c < 4 * HC.edgeFinset.card := by
    let inst₀ : Fintype HC.edgeSet := inferInstance
    have heq_ef : ∀ (i : Fintype HC.edgeSet),
        (@edgeFinset _ HC i).card = (@edgeFinset _ HC inst₀).card := fun _ => by
      congr 2; exact Subsingleton.elim _ _
    unfold edgesIn at h4_in
    dsimp only [HC] at inst₀ heq_ef ⊢
    simp only [heq_ef] at h4_in ⊢
    exact h4_in
  have hl_HC : l ∈ cycleLengths HC :=
    hamiltonian_pancyclic hcard_HC hc_HC hedges_HC hl3 (le_trans hl_hi hc_ge)
  exact cycleLengths_subset_of_injective Subtype.val Subtype.coe_injective (fun h => h) hl_HC

/--
**Erdős Problem #1012 (Erdős 1962 / Woodall 1972):**
For all `k : ℕ`, `n ≥ 1`, and `G : SimpleGraph (Fin n)` with
`edgeThreshold n k ≤ G.edgeFinset.card`, `n - k ∈ cycleLengths G`.
-/
theorem erdos_1012_main (k n : ℕ) (_hn : 1 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hedge : edgeThreshold n k ≤ G.edgeFinset.card) :
    n - k ∈ cycleLengths G := by
  by_cases h1 : n ≤ k + 2
  · exfalso
    have hmax_e : G.edgeFinset.card ≤ n.choose 2 := by
      simpa using card_edgeFinset_le_card_choose_two (G := G)
    have hgt := edgeThreshold_gt_choose_two_of_le h1
    omega
  · by_cases h2 : n ≤ 2 * k + 2
    · obtain ⟨hn', hl3, hl_hi, heq_th⟩ := edgeThreshold_duality (by omega) h2
      exact woodall_pancyclic_main hn' G (by rwa [heq_th]) hl3 hl_hi
    · exact woodall_pancyclic_main (by omega) G hedge (by omega) le_rfl

/-- **Ore's Edge-Threshold Hamiltonian Cycle Theorem (1961, `k = 0`):** -/
theorem erdos_1012_ore (n : ℕ) (hn : 1 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hedge : (n - 1).choose 2 + 2 ≤ G.edgeFinset.card) :
    n ∈ cycleLengths G := by
  simpa using erdos_1012_main 0 n hn G (by rwa [edgeThreshold_zero])

/-- **Bondy's `(n - 1)`-Cycle Edge-Threshold Theorem (1971, `k = 1`):** -/
theorem erdos_1012_bondy (n : ℕ) (hn : 1 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hedge : (n - 2).choose 2 + 4 ≤ G.edgeFinset.card) :
    n - 1 ∈ cycleLengths G :=
  erdos_1012_main 1 n hn G (by rwa [edgeThreshold_one])

end MainTheorems

end Erdos1012Proofs
