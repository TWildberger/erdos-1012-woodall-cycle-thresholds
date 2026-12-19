/-
Copyright 2026 Tyler Wildberger.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# Erdős Problem 1012 (`JSP-000842`): Edge Thresholds Forcing Long Cycles and Pancyclic Ranges

*References:*
- [erdosproblems.com/1012](https://www.erdosproblems.com/1012)
- [Or61] Ore, Oystein, *Arc coverings of graphs*. Ann. Mat. Pura Appl. (4) 55 (1961), 315–321.
- [Er62e] Erdős, Paul, *Remarks on a paper of Pósa*. Magyar Tud. Akad. Mat. Kutató Int. Közl. 7
  (1962), 227–229.
- [Bo71b] Bondy, J. A., *Large cycles in graphs*. Discrete Math. 1 (1971/72), 121–132.
- [Wo72] Woodall, D. R., *Sufficient conditions for circuits in graphs*. Proc. London Math. Soc.
  (3) 24 (1972), 739–755.
-/

@[expose] public section

namespace SimpleGraph

/-- `G.cycleLengths` is the set of lengths of the cycles in `G` (matching
`FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Circumference.lean` verbatim). -/
def cycleLengths {α : Type*} (G : SimpleGraph α) : Set ℕ :=
  {m | ∃ (a : α) (w : G.Walk a a), w.IsCycle ∧ w.length = m}

end SimpleGraph

namespace Erdos1012

/-- The Erdős–Ore–Bondy–Woodall extremal edge threshold
`binom(n - k - 1, 2) + binom(k + 2, 2) + 1`. -/
def edgeThreshold (n k : ℕ) : ℕ :=
  (n - k - 1).choose 2 + (k + 2).choose 2 + 1

/--
**Woodall's Pancyclic-Range Theorem (1972) [Wo72]:**
For every `k ≥ 0`, every `n ≥ 2k + 3`, and every simple graph `G` on `n` vertices with at least
`binom(n - k - 1, 2) + binom(k + 2, 2) + 1` edges, `G` contains a cycle of length `l` for every
`3 ≤ l ≤ n - k`.
-/
theorem erdos_1012.variants.woodall_pancyclic :
    ∀ (k n : ℕ), 2 * k + 3 ≤ n →
      ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        edgeThreshold n k ≤ G.edgeFinset.card →
        ∀ l : ℕ, 3 ≤ l → l ≤ n - k → l ∈ G.cycleLengths := by
  sorry

/--
**Complete Resolution of Erdős Problem 1012 (`JSP-000842`, `f(k) = 1`):**
For every `k ≥ 0`, every `n ≥ 1`, and every simple graph `G` on `n` vertices with at least
`binom(n - k - 1, 2) + binom(k + 2, 2) + 1` edges, `G` contains a cycle on `n - k` vertices
(vacuously for `n ≤ k + 2` where the threshold exceeds `binom(n, 2)`, via the `k' = n - k - 3`
duality from Woodall's theorem for `k + 3 ≤ n ≤ 2k + 2`, and directly for `n ≥ 2k + 3`).
-/
theorem erdos_1012 :
    ∀ (k n : ℕ), 1 ≤ n →
      ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        edgeThreshold n k ≤ G.edgeFinset.card →
        n - k ∈ G.cycleLengths := by
  sorry

/-- **Ore's Theorem (1961) [Or61] (`k = 0`, `f(0) = 1`):** Every `n`-vertex simple graph (`n ≥ 1`)
with at least `binom(n - 1, 2) + 2` edges contains a Hamiltonian cycle of length `n`. -/
theorem erdos_1012.variants.ore :
    ∀ (n : ℕ), 1 ≤ n →
      ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        (n - 1).choose 2 + 2 ≤ G.edgeFinset.card →
        n ∈ G.cycleLengths := by
  sorry

/-- **Bondy's Theorem (1971) [Bo71b] (`k = 1`, `f(1) = 1`):** Every `n`-vertex simple graph
(`n ≥ 1`) with at least `binom(n - 2, 2) + 4` edges contains a cycle of length `n - 1`. -/
theorem erdos_1012.variants.bondy :
    ∀ (n : ℕ), 1 ≤ n →
      ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        (n - 2).choose 2 + 4 ≤ G.edgeFinset.card →
        n - 1 ∈ G.cycleLengths := by
  sorry

/--
**Extremal Sharpness (`K_{n-k-1}` and `K_{k+2}` sharing one cut-vertex):**
For every `k ≥ 0` and `n ≥ 2k + 3`, there exists a simple graph `G` on `n` vertices with
`(n - k - 1).choose 2 + (k + 2).choose 2 = edgeThreshold n k - 1` edges that contains no cycle
of length `n - k`.
-/
theorem erdos_1012.variants.sharpness :
    ∀ (k n : ℕ), 2 * k + 3 ≤ n →
      ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
        G.edgeFinset.card = (n - k - 1).choose 2 + (k + 2).choose 2 ∧
        n - k ∉ G.cycleLengths := by
  sorry

end Erdos1012
