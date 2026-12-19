/-
Copyright 2026 Tyler Wildberger.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Erdos1012Proofs.WalkCycles
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Zify

/-!
# Extremal Algebra Identities and Wedge-of-Cliques Sharpness (`ArithmeticAndSharpness.lean`)

Establishes all binomial quadratic inequalities required for Kopylov's disintegration theorem,
Bondy's weak-pancyclicity discriminant check, and the `k' = n - k - 3` duality, and constructs the
extremal cut-vertex wedge graph `K_{n-k-1} ∧ K_{k+2}` proving `Erdos1012.erdos_1012.variants.sharpness`.
-/

@[expose] public section

open Finset SimpleGraph

namespace Erdos1012Proofs

section BinomialAlgebra

theorem two_mul_choose_two (m : ℕ) : 2 * m.choose 2 = m * (m - 1) := by
  rw [Nat.choose_two_right]
  rcases m with _ | m'
  · simp
  · simp only [Nat.add_sub_cancel]
    have hev : Even ((m' + 1) * m') := by
      rcases Nat.even_or_odd m' with ⟨r, rfl⟩ | ⟨r, rfl⟩
      · exact ⟨(r + r + 1) * r, by ring⟩
      · exact ⟨(r + 1) * (2 * r + 1), by ring⟩
    rcases hev with ⟨q, hq⟩
    rw [hq]
    omega

theorem two_mul_choose_two_int (m : ℕ) :
    (2 * (m.choose 2 : ℤ)) = (m : ℤ) * ((m : ℤ) - 1) := by
  rcases m with _ | m'
  · simp
  · have h := two_mul_choose_two (m' + 1)
    have hz : ((2 * (m' + 1).choose 2 : ℕ) : ℤ) = (((m' + 1) * m' : ℕ) : ℤ) := by
      simpa using congrArg (Nat.cast (R := ℤ)) h
    push_cast at hz ⊢
    linarith

/-- `4 * edgeThreshold n k > c * (2 * n - c)` for all `2 * k + 3 ≤ n` and `c ≤ n`. -/
theorem four_mul_edgeThreshold_gt_bondy {k n c : ℕ} (hn : 2 * k + 3 ≤ n) (hc : c ≤ n) :
    c * (2 * n - c) < 4 * edgeThreshold n k := by
  unfold edgeThreshold
  have h1 := two_mul_choose_two_int (n - k - 1)
  have h2 := two_mul_choose_two_int (k + 2)
  have hsub1 : ((n - k - 1 : ℕ) : ℤ) = (n : ℤ) - (k : ℤ) - 1 := by omega
  have hsub2 : ((2 * n - c : ℕ) : ℤ) = 2 * (n : ℤ) - (c : ℤ) := by omega
  zify
  rw [hsub2]
  rw [hsub1] at h1
  push_cast at h2
  have hident :
      4 * (((n - k - 1).choose 2 : ℤ) + ((k + 2).choose 2 : ℤ) + 1) -
        (c : ℤ) * (2 * (n : ℤ) - (c : ℤ)) =
      ((n : ℤ) - (2 * (k : ℤ) + 3)) ^ 2 + ((n : ℤ) - (c : ℤ)) ^ 2 + 3 := by
    linear_combination 2 * h1 + 2 * h2
  have hsq1 : (0 : ℤ) ≤ ((n : ℤ) - (2 * (k : ℤ) + 3)) ^ 2 := sq_nonneg _
  have hsq2 : (0 : ℤ) ≤ ((n : ℤ) - (c : ℤ)) ^ 2 := sq_nonneg _
  linarith

theorem edgeThreshold_gt_choose_two_of_le {k n : ℕ} (hn : n ≤ k + 2) :
    n.choose 2 < edgeThreshold n k := by
  unfold edgeThreshold
  have hle : n.choose 2 ≤ (k + 2).choose 2 := Nat.choose_le_choose 2 hn
  omega

theorem edgeThreshold_duality {k n : ℕ} (hlo : k + 3 ≤ n) (hhi : n ≤ 2 * k + 2) :
    2 * (n - k - 3) + 3 ≤ n ∧
    3 ≤ n - k ∧
    n - k ≤ n - (n - k - 3) ∧
    edgeThreshold n (n - k - 3) = edgeThreshold n k := by
  refine ⟨by omega, by omega, by omega, ?_⟩
  unfold edgeThreshold
  have h1 : n - (n - k - 3) - 1 = k + 2 := by omega
  have h2 : (n - k - 3) + 2 = n - k - 1 := by omega
  rw [h1, h2]
  omega

theorem edgeThreshold_zero (n : ℕ) : edgeThreshold n 0 = (n - 1).choose 2 + 2 := by
  unfold edgeThreshold
  have hsub : n - 0 - 1 = n - 1 := by omega
  have hc2 : (2 : ℕ).choose 2 = 1 := by decide
  rw [hsub, hc2]

theorem edgeThreshold_one (n : ℕ) : edgeThreshold n 1 = (n - 2).choose 2 + 4 := by
  unfold edgeThreshold
  have hsub : n - 1 - 1 = n - 2 := by omega
  have hc3 : (3 : ℕ).choose 2 = 3 := by decide
  rw [hsub, hc3]

/-- Kopylov empty-core inequality:
`((m - 1)/2 + 1).choose 2 + ((m - 1)/2) * (n - (m - 1)/2 - 1) ≤ (n - k - 1).choose 2 + (k + 2).choose 2`
for `m = n - k` and `2 * k + 3 ≤ n`. -/
theorem kopylov_empty_core_le {k n : ℕ} (hn : 2 * k + 3 ≤ n) :
    let m := n - k
    let α := (m - 1) / 2
    (α + 1).choose 2 + α * (n - α - 1) ≤ (n - k - 1).choose 2 + (k + 2).choose 2 := by
  intro m α
  have hα_pos : 1 ≤ α := by dsimp [α, m]; omega
  have hα_hi : 2 * α ≤ n - k - 1 := by dsimp [α, m]; omega
  have hα_lo2 : n - k - 2 ≤ 2 * α := by dsimp [α, m]; omega
  have hα_n : α + 1 ≤ n := by omega
  have h1 := two_mul_choose_two_int (α + 1)
  have h2 := two_mul_choose_two_int (n - k - 1)
  have h3 := two_mul_choose_two_int (k + 2)
  have hs1 : ((n - α - 1 : ℕ) : ℤ) = (n : ℤ) - (α : ℤ) - 1 := by omega
  have hs2 : ((n - k - 1 : ℕ) : ℤ) = (n : ℤ) - (k : ℤ) - 1 := by omega
  have hd : ((n : ℤ) - (k : ℤ) - 1 - 2 * (α : ℤ)) = 0 ∨
            ((n : ℤ) - (k : ℤ) - 1 - 2 * (α : ℤ)) = 1 := by omega
  have hαk : (1 : ℤ) ≤ (α : ℤ) := by omega
  have hnk : 2 * (k : ℤ) + 3 ≤ (n : ℤ) := by omega
  have hK0 : (0 : ℤ) ≤ (k : ℤ) := by omega
  zify
  rw [hs1]
  rw [hs2] at h2
  push_cast at h1 h3
  rcases hd with hd0 | hd1
  · have hn_eq : (n : ℤ) = (k : ℤ) + 2 * (α : ℤ) + 1 := by linarith
    rw [hn_eq] at h2 ⊢
    have hident0 :
        2 * (((n - k - 1).choose 2 : ℤ) + ((k + 2).choose 2 : ℤ)) -
          2 * (((α + 1).choose 2 : ℤ) + (α : ℤ) * ((k : ℤ) + 2 * (α : ℤ) + 1 - (α : ℤ) - 1)) =
        ((α : ℤ) - (k : ℤ) - 1) * ((α : ℤ) - (k : ℤ) - 2) := by
      linear_combination h2 + h3 - h1
    let t : ℤ := (α : ℤ) - (k : ℤ) - 1
    have hprod0 : (0 : ℤ) ≤ t * (t - 1) := by
      by_cases ht : 1 ≤ t
      · exact mul_nonneg (by omega) (by omega)
      · have hneg : (0 : ℤ) ≤ (-t) * (1 - t) := mul_nonneg (by omega) (by omega)
        have heq : (-t) * (1 - t) = t * (t - 1) := by ring
        linarith
    have heq0 : t * (t - 1) = ((α : ℤ) - (k : ℤ) - 1) * ((α : ℤ) - (k : ℤ) - 2) := by
      dsimp [t]; ring
    linarith
  · have hn_eq : (n : ℤ) = (k : ℤ) + 2 * (α : ℤ) + 2 := by linarith
    rw [hn_eq] at h2 ⊢
    let t : ℤ := (α : ℤ) - (k : ℤ) - 1
    have hident1 :
        2 * (((n - k - 1).choose 2 : ℤ) + ((k + 2).choose 2 : ℤ)) -
          2 * (((α + 1).choose 2 : ℤ) + (α : ℤ) * ((k : ℤ) + 2 * (α : ℤ) + 2 - (α : ℤ) - 1)) =
        t * (t + 1) + 2 * (k : ℤ) + 2 := by
      dsimp [t]
      linear_combination h2 + h3 - h1
    have hprod1 : (0 : ℤ) ≤ t * (t + 1) := by
      by_cases ht : 0 ≤ t
      · exact mul_nonneg ht (by omega)
      · have hneg : (0 : ℤ) ≤ (-t) * (-t - 1) := mul_nonneg (by omega) (by omega)
        have heq : (-t) * (-t - 1) = t * (t + 1) := by ring
        linarith
    linarith

/-- Kopylov clique-core inequality:
`s.choose 2 + (m - s) * (n - s) ≤ (n - k - 1).choose 2 + (k + 2).choose 2`
for `m = n - k`, `2 * k + 3 ≤ n`, `(m - 1) / 2 + 2 ≤ s`, and `s ≤ m - 1`. -/
theorem kopylov_clique_core_le {k n s : ℕ} (hn : 2 * k + 3 ≤ n)
    (hslo : (n - k - 1) / 2 + 2 ≤ s) (hshi : s ≤ n - k - 1) :
    s.choose 2 + (n - k - s) * (n - s) ≤ (n - k - 1).choose 2 + (k + 2).choose 2 := by
  by_cases hsm1 : s = n - k - 1
  · -- At `s = n - k - 1`, `n - k - s = 1` and `n - s = k + 1 ≤ (k + 2).choose 2`!
    subst hsm1
    have h1 : n - k - (n - k - 1) = 1 := by omega
    have h2 : n - (n - k - 1) = k + 1 := by omega
    rw [h1, h2, Nat.one_mul]
    have h3 := two_mul_choose_two_int (k + 2)
    have hk_le : k + 1 ≤ (k + 2).choose 2 := by
      have hk0 : (0 : ℤ) ≤ (k : ℤ) := by omega
      have hprod : (0 : ℤ) ≤ (k : ℤ) * ((k : ℤ) + 1) := mul_nonneg hk0 (by linarith)
      zify
      push_cast at h3
      linarith
    omega
  · have hshi2 : s ≤ n - k - 2 := by omega
    have hdiv : n - k - 2 ≤ 2 * ((n - k - 1) / 2) := by omega
    have h2s_lo : n - k + 2 ≤ 2 * s := by omega
    by_cases hm6 : n - k = 6
    · have hs4 : s = 4 := by omega
      subst hs4
      have hsub1 : n - k - 4 = 2 := by omega
      have hsub2 : n - 4 = k + 2 := by omega
      have hsub3 : n - k - 1 = 5 := by omega
      rw [hsub1, hsub2, hsub3]
      have hc4 : (4 : ℕ).choose 2 = 6 := by decide
      have hc5 : (5 : ℕ).choose 2 = 10 := by decide
      rw [hc4, hc5]
      have h3 := two_mul_choose_two_int (k + 2)
      have hk0 : (0 : ℤ) ≤ (k : ℤ) := by omega
      have hsq : (0 : ℤ) ≤ ((k : ℤ) - 1) ^ 2 := sq_nonneg _
      zify
      push_cast at h3
      have hid6 :
          2 * ((10 : ℤ) + ((k + 2).choose 2 : ℤ)) - 2 * ((6 : ℤ) + 2 * ((k : ℤ) + 2)) =
          ((k : ℤ) - 1) ^ 2 + (k : ℤ) + 1 := by
        linear_combination h3
      linarith
    · have hm7_nat : 7 ≤ n - k := by omega
      have h1 := two_mul_choose_two_int s
      have h2 := two_mul_choose_two_int (n - k - 1)
      have h3 := two_mul_choose_two_int (k + 2)
      have hs_sub1 : ((n - k - s : ℕ) : ℤ) = (n : ℤ) - (k : ℤ) - (s : ℤ) := by omega
      have hs_sub2 : ((n - s : ℕ) : ℤ) = (n : ℤ) - (s : ℤ) := by omega
      have hs_sub3 : ((n - k - 1 : ℕ) : ℤ) = (n : ℤ) - (k : ℤ) - 1 := by omega
      let mZ : ℤ := (n : ℤ) - (k : ℤ)
      let u : ℤ := 2 * (s : ℤ) - (mZ + 2)
      let v : ℤ := 2 * (mZ - 2) - 2 * (s : ℤ)
      have hm7 : (7 : ℤ) ≤ mZ := by dsimp [mZ]; omega
      have hu : 0 ≤ u := by dsimp [u, mZ]; omega
      have hv : 0 ≤ v := by dsimp [v, mZ]; omega
      have huv_pos : 0 < u + v := by dsimp [u, v, mZ]; omega
      have hM_hi : 0 ≤ 4 * (mZ - 2) + 2 * ((k : ℤ) + 2) * ((k : ℤ) - 3) := by
        rcases k with _ | _ | _ | k'
        · push_cast; linarith
        · push_cast; linarith
        · push_cast; linarith
        · have hp : (0 : ℤ) ≤ (((k' + 3 : ℕ) : ℤ) + 2) * (((k' + 3 : ℕ) : ℤ) - 3) :=
            mul_nonneg (by omega) (by omega)
          linarith
      have hN_lo : 0 ≤ (mZ - 2 * (k : ℤ) - 3) ^ 2 + 8 * (k : ℤ) - 1 := by
        rcases k with _ | k'
        · have h4 : (4 : ℤ) ≤ mZ - 2 * ((0 : ℕ) : ℤ) - 3 := by push_cast; linarith
          have hdiff16 :
              (mZ - 2 * ((0 : ℕ) : ℤ) - 3) ^ 2 - 16 =
              ((mZ - 2 * ((0 : ℕ) : ℤ) - 3) - 4) * ((mZ - 2 * ((0 : ℕ) : ℤ) - 3) + 4) := by
            ring
          have hp : (0 : ℤ) ≤
              ((mZ - 2 * ((0 : ℕ) : ℤ) - 3) - 4) * ((mZ - 2 * ((0 : ℕ) : ℤ) - 3) + 4) :=
            mul_nonneg (by linarith) (by linarith)
          push_cast at hdiff16 hp ⊢
          linarith
        · have hk1 : (1 : ℤ) ≤ ((k' + 1 : ℕ) : ℤ) := by omega
          have hsq : (0 : ℤ) ≤ (mZ - 2 * ((k' + 1 : ℕ) : ℤ) - 3) ^ 2 := sq_nonneg _
          linarith
      zify
      rw [hs_sub1, hs_sub2]
      rw [hs_sub3] at h2
      push_cast at h3
      have hconv_id :
          (u + v) * (8 * (((n - k - 1).choose 2 : ℤ) + ((k + 2).choose 2 : ℤ)) -
            8 * ((s.choose 2 : ℤ) + (mZ - (s : ℤ)) * ((n : ℤ) - (s : ℤ)))) =
          v * ((mZ - 2 * (k : ℤ) - 3) ^ 2 + 8 * (k : ℤ) - 1) +
          2 * u * (4 * (mZ - 2) + 2 * ((k : ℤ) + 2) * ((k : ℤ) - 3)) +
          3 * u * v * (u + v) := by
        dsimp [u, v, mZ]
        linear_combination
          (2 * (n : ℤ) - 2 * (k : ℤ) - 12) * (2 * h2 + 2 * h3 - 2 * h1)
      have ht1 : 0 ≤ v * ((mZ - 2 * (k : ℤ) - 3) ^ 2 + 8 * (k : ℤ) - 1) :=
        mul_nonneg hv hN_lo
      have ht2 : 0 ≤ 2 * u * (4 * (mZ - 2) + 2 * ((k : ℤ) + 2) * ((k : ℤ) - 3)) :=
        mul_nonneg (by linarith) hM_hi
      have ht3 : 0 ≤ 3 * u * v * (u + v) :=
        mul_nonneg (mul_nonneg (by linarith) hv) (le_of_lt huv_pos)
      have hprod_nonneg :
          0 ≤ (u + v) * (8 * (((n - k - 1).choose 2 : ℤ) + ((k + 2).choose 2 : ℤ)) -
            8 * ((s.choose 2 : ℤ) + (mZ - (s : ℤ)) * ((n : ℤ) - (s : ℤ)))) := by
        rw [hconv_id]
        linarith
      have h8 : 0 ≤ 8 * (((n - k - 1).choose 2 : ℤ) + ((k + 2).choose 2 : ℤ)) -
          8 * ((s.choose 2 : ℤ) + (mZ - (s : ℤ)) * ((n : ℤ) - (s : ℤ))) :=
        nonneg_of_mul_nonneg_right hprod_nonneg huv_pos
      dsimp [mZ] at h8
      linarith

/-- Convexity of `x.choose 2` on `[2, n - k - 1]` when `x + y = n + 1`:
`x.choose 2 + y.choose 2 ≤ (n - k - 1).choose 2 + (k + 2).choose 2`. -/
theorem choose_two_convex_wedge {k n x y : ℕ} (hn : 2 * k + 3 ≤ n)
    (hsum : x + y = n + 1) (hx_hi : x ≤ n - k - 1) (hy_hi : y ≤ n - k - 1) :
    x.choose 2 + y.choose 2 ≤ (n - k - 1).choose 2 + (k + 2).choose 2 := by
  have hx_lo : k + 2 ≤ x := by omega
  have h1 := two_mul_choose_two_int x
  have h2 := two_mul_choose_two_int y
  have h3 := two_mul_choose_two_int (n - k - 1)
  have h4 := two_mul_choose_two_int (k + 2)
  have hs : ((n - k - 1 : ℕ) : ℤ) = (n : ℤ) - (k : ℤ) - 1 := by omega
  have hy_eq : (y : ℤ) = (n : ℤ) + 1 - (x : ℤ) := by omega
  have hx_loZ : (k : ℤ) + 2 ≤ (x : ℤ) := by omega
  have hx_hiZ : (x : ℤ) ≤ (n : ℤ) - (k : ℤ) - 1 := by omega
  zify
  rw [hs] at h3
  rw [hy_eq] at h2
  push_cast at h4
  have hdiff :
      2 * (((n - k - 1).choose 2 : ℤ) + ((k + 2).choose 2 : ℤ)) -
        2 * ((x.choose 2 : ℤ) + (y.choose 2 : ℤ)) =
      2 * ((x : ℤ) - ((k : ℤ) + 2)) * (((n : ℤ) - (k : ℤ) - 1) - (x : ℤ)) := by
    linear_combination h3 + h4 - h1 - h2
  have hp : (0 : ℤ) ≤ ((x : ℤ) - ((k : ℤ) + 2)) * (((n : ℤ) - (k : ℤ) - 1) - (x : ℤ)) :=
    mul_nonneg (by linarith) (by linarith)
  linarith

theorem choose_two_sub_split {k b : ℕ} (hb1 : 1 ≤ b) (hbk : b ≤ k) :
    (k - b + 2).choose 2 + (b + 1).choose 2 ≤ (k + 2).choose 2 := by
  have h1 := two_mul_choose_two_int (k - b + 2)
  have h2 := two_mul_choose_two_int (b + 1)
  have h3 := two_mul_choose_two_int (k + 2)
  have hs : ((k - b + 2 : ℕ) : ℤ) = (k : ℤ) - (b : ℤ) + 2 := by omega
  have hbZ : (1 : ℤ) ≤ (b : ℤ) := by omega
  have hbkZ : (b : ℤ) ≤ (k : ℤ) := by omega
  zify
  rw [hs] at h1
  push_cast at h2 h3
  have hdiff :
      2 * ((k + 2).choose 2 : ℤ) - 2 * (((k - b + 2).choose 2 : ℤ) + ((b + 1).choose 2 : ℤ)) =
      2 * (b : ℤ) * ((k : ℤ) - (b : ℤ) + 1) := by
    linear_combination h3 - h1 - h2
  have hp : (0 : ℤ) ≤ (b : ℤ) * ((k : ℤ) - (b : ℤ) + 1) :=
    mul_nonneg (by linarith) (by linarith)
  linarith

theorem edgeThreshold_delete_low_deg {k n : ℕ} (hk : 1 ≤ k) (hn : 2 * k + 3 ≤ n) :
    edgeThreshold (n - 1) (k - 1) + (k + 1) = edgeThreshold n k := by
  unfold edgeThreshold
  have h1 : n - 1 - (k - 1) - 1 = n - k - 1 := by omega
  have h2 : k - 1 + 2 = k + 1 := by omega
  rw [h1, h2]
  have h3 := two_mul_choose_two_int (k + 1)
  have h4 := two_mul_choose_two_int (k + 2)
  zify
  push_cast at h3 h4
  linarith

end BinomialAlgebra

section WedgeSharpness

/-- Left clique `A = {i : Fin n | i.val ≤ k + 1}` (size `k + 2`, containing vertex `0`). -/
def wedgeCliqueA (k n : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun i : Fin n => i.val ≤ k + 1)

/-- Right clique `B = {i : Fin n | i.val = 0 ∨ k + 2 ≤ i.val}` (size `n - k - 1`, sharing only
cut-vertex `0` with `wedgeCliqueA k n`). -/
def wedgeCliqueB (k n : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun i : Fin n => i.val = 0 ∨ k + 2 ≤ i.val)

/-- Extremal sharpness graph `K_{k+2} ∧ K_{n-k-1}` wedged at cut-vertex `0`. -/
def wedgeGraph (k n : ℕ) : SimpleGraph (Fin n) where
  Adj i j :=
    i ≠ j ∧
      ((i ∈ wedgeCliqueA k n ∧ j ∈ wedgeCliqueA k n) ∨
       (i ∈ wedgeCliqueB k n ∧ j ∈ wedgeCliqueB k n))
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.elim (fun ⟨h1, h2⟩ => Or.inl ⟨h2, h1⟩)
    (fun ⟨h1, h2⟩ => Or.inr ⟨h2, h1⟩)⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (k n : ℕ) : DecidableRel (wedgeGraph k n).Adj :=
  fun i j => by unfold wedgeGraph; infer_instance

theorem card_wedgeCliqueA {k n : ℕ} (hn : 2 * k + 3 ≤ n) :
    (wedgeCliqueA k n).card = k + 2 := by
  let f : Fin (k + 2) → Fin n := fun i => ⟨i.val, by omega⟩
  have hf_inj : Function.Injective f := fun i j h => by
    have hv : (f i).val = (f j).val := congrArg Fin.val h
    exact Fin.ext hv
  have heq : wedgeCliqueA k n = Finset.univ.image f := by
    ext x
    simp only [wedgeCliqueA, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hx
      exact ⟨⟨x.val, by omega⟩, rfl⟩
    · rintro ⟨i, rfl⟩
      dsimp [f]; omega
  rw [heq, Finset.card_image_of_injective _ hf_inj, Finset.card_fin]

theorem card_wedgeCliqueB {k n : ℕ} (hn : 2 * k + 3 ≤ n) :
    (wedgeCliqueB k n).card = n - k - 1 := by
  let v₀ : Fin n := ⟨0, by omega⟩
  let tail : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => k + 2 ≤ i.val)
  have hv₀_not : v₀ ∉ tail := by simp [tail, v₀]
  have hins : wedgeCliqueB k n = insert v₀ tail := by
    ext x
    simp only [wedgeCliqueB, tail, v₀, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Fin.ext_iff]
  have hdisj : Disjoint (wedgeCliqueA k n) tail := by
    rw [Finset.disjoint_left]
    intro x hxA hxT
    simp only [wedgeCliqueA, tail, Finset.mem_filter] at hxA hxT
    omega
  have hunion : wedgeCliqueA k n ∪ tail = Finset.univ := by
    ext x
    simp only [wedgeCliqueA, tail, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, iff_true]
    omega
  have hsum : (wedgeCliqueA k n).card + tail.card = n := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_fin]
  have hA := card_wedgeCliqueA hn
  rw [hins, Finset.card_insert_of_notMem hv₀_not]
  omega

private theorem card_edgeFinset_of_eq_top {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (htop : H = ⊤) :
    H.edgeFinset.card = (Fintype.card W).choose 2 := by
  subst htop
  convert card_edgeFinset_top_eq_card_choose_two (V := W)

/--
**Proof of `Erdos1012.erdos_1012.variants.sharpness`:**
`wedgeGraph k n` has `(n - k - 1).choose 2 + (k + 2).choose 2` edges and no cycle of length `n - k`.
-/
theorem erdos_1012_sharpness (k n : ℕ) (hn : 2 * k + 3 ≤ n) :
    ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      G.edgeFinset.card = (n - k - 1).choose 2 + (k + 2).choose 2 ∧
      n - k ∉ cycleLengths G := by
  let v₀ : Fin n := ⟨0, by omega⟩
  have hv₀_val : v₀.val = 0 := rfl
  let A' : Finset (Fin n) := (wedgeCliqueA k n).erase v₀
  let B' : Finset (Fin n) := (wedgeCliqueB k n).erase v₀
  have hv₀A : v₀ ∈ wedgeCliqueA k n := by simp [wedgeCliqueA, v₀]
  have hv₀B : v₀ ∈ wedgeCliqueB k n := by simp [wedgeCliqueB, v₀]
  have hinsA : insert v₀ A' = wedgeCliqueA k n := Finset.insert_erase hv₀A
  have hinsB : insert v₀ B' = wedgeCliqueB k n := Finset.insert_erase hv₀B
  have hdisj : Disjoint A' B' := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    have h1 := Finset.mem_erase.1 hxA
    have h2 := Finset.mem_erase.1 hxB
    have hne0 : x.val ≠ 0 := fun h => h1.1 (Fin.ext (h.trans hv₀_val.symm))
    have hxA' := (Finset.mem_filter.1 h1.2).2
    have hxB' := (Finset.mem_filter.1 h2.2).2
    omega
  have huniv : A' ∪ B' = Finset.univ.erase v₀ := by
    ext x
    simp only [A', B', wedgeCliqueA, wedgeCliqueB, Finset.mem_union, Finset.mem_erase,
      Finset.mem_filter, Finset.mem_univ, true_and, and_true]
    constructor
    · rintro (⟨hne, _⟩ | ⟨hne, _⟩) <;> exact hne
    · intro hne
      by_cases hle : x.val ≤ k + 1
      · exact Or.inl ⟨hne, hle⟩
      · exact Or.inr ⟨hne, Or.inr (by omega)⟩
  have hcross : ∀ a ∈ A', ∀ b ∈ B', ¬ (wedgeGraph k n).Adj a b := by
    intro a ha b hb hadj
    have ha1 := Finset.mem_erase.1 ha
    have hb1 := Finset.mem_erase.1 hb
    have hane0 : a.val ≠ 0 := fun h => ha1.1 (Fin.ext (h.trans hv₀_val.symm))
    have hbne0 : b.val ≠ 0 := fun h => hb1.1 (Fin.ext (h.trans hv₀_val.symm))
    have ha_le : a.val ≤ k + 1 := (Finset.mem_filter.1 ha1.2).2
    have hb_ge : k + 2 ≤ b.val := ((Finset.mem_filter.1 hb1.2).2).resolve_left hbne0
    rcases hadj.2 with ⟨_, hbA⟩ | ⟨haB, _⟩
    · have := (Finset.mem_filter.1 hbA).2; omega
    · have := ((Finset.mem_filter.1 haB).2).resolve_left hane0; omega
  refine ⟨wedgeGraph k n, inferInstance, ?_, ?_⟩
  · have hsplit := card_edgeFinset_of_cutVertex (wedgeGraph k n) v₀ A' B'
      (Finset.notMem_erase v₀ _) (Finset.notMem_erase v₀ _) hdisj huniv hcross
    rw [hinsA, hinsB] at hsplit
    have htopA : (wedgeGraph k n).induce (↑(wedgeCliqueA k n) : Set (Fin n)) = ⊤ := by
      ext ⟨x, hx⟩ ⟨y, hy⟩
      simp only [comap_adj, Function.Embedding.coe_subtype, top_adj]
      exact ⟨fun h hxy => h.1 (congrArg Subtype.val hxy),
        fun hne => ⟨fun hxy => hne (Subtype.ext hxy), Or.inl ⟨hx, hy⟩⟩⟩
    have htopB : (wedgeGraph k n).induce (↑(wedgeCliqueB k n) : Set (Fin n)) = ⊤ := by
      ext ⟨x, hx⟩ ⟨y, hy⟩
      simp only [comap_adj, Function.Embedding.coe_subtype, top_adj]
      exact ⟨fun h hxy => h.1 (congrArg Subtype.val hxy),
        fun hne => ⟨fun hxy => hne (Subtype.ext hxy), Or.inr ⟨hx, hy⟩⟩⟩
    have hcardA : ((wedgeGraph k n).induce (↑(wedgeCliqueA k n) : Set (Fin n))).edgeFinset.card =
        (k + 2).choose 2 := by
      rw [card_edgeFinset_of_eq_top _ htopA]
      simp [card_wedgeCliqueA hn]
    have hcardB : ((wedgeGraph k n).induce (↑(wedgeCliqueB k n) : Set (Fin n))).edgeFinset.card =
        (n - k - 1).choose 2 := by
      rw [card_edgeFinset_of_eq_top _ htopB]
      simp [card_wedgeCliqueB hn]
    rw [hsplit, hcardA, hcardB, Nat.add_comm]
  · intro hmem
    rcases (mem_cycleLengths_iff_exists_simpleCycle _ _).1 hmem with ⟨cyc, hcyc, hlen⟩
    have hsub := simpleCycle_subset_of_cutVertex (wedgeGraph k n) v₀ A' B' hdisj huniv hcross hcyc
    rw [hinsA, hinsB] at hsub
    rcases hsub with hsubA | hsubB
    · have hle : cyc.length ≤ (wedgeCliqueA k n).card := by
        rw [← List.toFinset_card_of_nodup hcyc.nodup]
        exact Finset.card_le_card (fun x hx => hsubA x (List.mem_toFinset.1 hx))
      rw [card_wedgeCliqueA hn, hlen] at hle
      omega
    · have hle : cyc.length ≤ (wedgeCliqueB k n).card := by
        rw [← List.toFinset_card_of_nodup hcyc.nodup]
        exact Finset.card_le_card (fun x hx => hsubB x (List.mem_toFinset.1 hx))
      rw [card_wedgeCliqueB hn, hlen] at hle
      omega

end WedgeSharpness

end Erdos1012Proofs
