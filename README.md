# Erdős Problem #1012 (`JSP-000842`): Edge Thresholds Forcing Long Cycles and Pancyclic Ranges — Lean 4.36.0 Formalization

Standalone, zero-`sorry`, zero-`native_decide` **Lean `v4.36.0`** (stock Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, Palomar `v0.4`) formalization for **Erdős Problem #1012** (`JSP-000842`, *Edge Thresholds Forcing Long Cycles and Pancyclic Ranges* — Ore 1961, Erdős 1962, Bondy 1971, Woodall 1972).

---

## 1. Main Machine-Checked Theorems (`Solution.lean`)

All public definitions (`SimpleGraph.cycleLengths` and `Erdos1012.edgeThreshold`) and theorem signatures match `Challenge.lean` byte-for-byte:

| Theorem in `Solution.lean` | Mathematical Result | Status & Axiom Footprint |
| :--- | :--- | :--- |
| `Erdos1012.erdos_1012.variants.woodall_pancyclic` | **Woodall's Pancyclic-Range Theorem (1972):** $\forall k \ge 0,\; \forall n \ge 2k + 3,\; e(G) \ge \binom{n-k-1}{2} + \binom{k+2}{2} + 1 \implies [3, n-k] \subseteq \mathrm{cycleLengths}(G)$. | **Proved** (`0` `sorry`, `[propext, Classical.choice, Quot.sound]`) |
| `Erdos1012.erdos_1012` | **Erdős Problem #1012 (`f(k) = 1`, Erdős 1962 / Woodall 1972):** $\forall k \ge 0,\; \forall n \ge 1,\; e(G) \ge \binom{n-k-1}{2} + \binom{k+2}{2} + 1 \implies n - k \in \mathrm{cycleLengths}(G)$. | **Proved** (`0` `sorry`, `[propext, Classical.choice, Quot.sound]`) |
| `Erdos1012.erdos_1012.variants.ore` | **Ore's Theorem (1961, $k = 0$):** $\forall n \ge 1,\; e(G) \ge \binom{n-1}{2} + 2 \implies n \in \mathrm{cycleLengths}(G)$. | **Proved** (`0` `sorry`, `[propext, Classical.choice, Quot.sound]`) |
| `Erdos1012.erdos_1012.variants.bondy` | **Bondy's Theorem (1971, $k = 1$):** $\forall n \ge 1,\; e(G) \ge \binom{n-2}{2} + 4 \implies n - 1 \in \mathrm{cycleLengths}(G)$. | **Proved** (`0` `sorry`, `[propext, Classical.choice, Quot.sound]`) |
| `Erdos1012.erdos_1012.variants.sharpness` | **Cut-Vertex Wedge Sharpness ($K_{n-k-1} \wedge K_{k+2}$):** $\forall k \ge 0,\; \forall n \ge 2k + 3,\; \exists G,\; e(G) = \binom{n-k-1}{2} + \binom{k+2}{2} \land n - k \notin \mathrm{cycleLengths}(G)$. | **Proved** (`0` `sorry`, `[propext, Classical.choice, Quot.sound]`) |

---

## 2. Package Architecture

- `Challenge.lean`: Frozen specification defining `SimpleGraph.cycleLengths`, `Erdos1012.edgeThreshold`, and the five target theorems.
- `Erdos1012Proofs/WalkCycles.lean`: List-backed `SimplePath` and `SimpleCycle` equivalence with `SimpleGraph.Walk.IsCycle`, cyclic rotations, clique cycle embeddings, vertex-deletion edge accounting, and cut-vertex / disjoint-cut cycle confinement lemmas.
- `Erdos1012Proofs/TwoConnectedStepping.lean`: Discrete `2`-path spine-stepping Menger bridge engine (`exists_clean_bridge`, `simplePath_slice`, `exists_two_disjoint_paths_along_spine`) constructing two vertex-disjoint bridges from a protected left set $S$ across a spine segment $[a, b]$ without invoking a general max-flow/min-cut library.
- `Erdos1012Proofs/ArithmeticAndSharpness.lean`: Exact binomial quadratic identities (`four_mul_edgeThreshold_gt_bondy`, `kopylov_empty_core_le`, `kopylov_clique_core_le`, `choose_two_convex_wedge`, `choose_two_sub_split`, `edgeThreshold_duality`) and the explicit cut-vertex wedge construction (`wedgeGraph`, `erdos_1012_sharpness`).
- `Erdos1012Proofs/KopylovCircumference.lean`: Four-piece cycle assembly (`assemble_four_piece_cycle`), cut-vertex block decomposition (`not_isTwoConnected_decomp`), maximal $C_{\ge m}$-free saturation (`exists_maximal_no_long_cycle`), the unified Kopylov path-cycle contradiction (`unified_kopylov_path_contradiction`), the Erdős–Gallai circumference theorem (`erdos_gallai_circumference`), and the all-$n \ge 2k + 3$ Kopylov–Woodall circumference bound (`circumference_ge_sub`).
- `Erdos1012Proofs/BondyPancyclic.lean`: Bondy's Hamiltonian pancyclicity theorem (`pancyclic_of_consecutive_degree_sum`, `hamiltonian_pancyclic`) via a $(c - 4)$-element chord bijection, Bondy's outside-cycle edge bound relative to a maximum-length cycle (`outside_cycle_edges_le`), and the main synthesis theorems (`woodall_pancyclic_main`, `erdos_1012_main`, `erdos_1012_ore`, `erdos_1012_bondy`).
- `Solution.lean`: Discharges all five `Challenge.lean` theorems against the verbatim public definitions.
- `Audit.lean`: Compile-time metaprogram verifying standard axioms (`⊆ [propext, Classical.choice, Quot.sound]`) and verbatim definition-prefix equality between `Challenge.lean` and `Solution.lean`.
- `PUBLIC_EXPOSITION_AND_SPECIFICATION_AUDIT.md`: Self-contained mathematical exposition and specification audit.
- `comparator.json` & `formalization.yaml`: Palomar `v0.4` comparator manifest and metadata.

---

## 3. Build & Independent Kernel Verification

```bash
LEAN_NUM_THREADS=2 lake build Challenge Solution Audit
LEAN_NUM_THREADS=2 lake env leanchecker --fresh Solution
python3 scripts/check-lean-sources.py .
ruby scripts/validate-formalization.rb formalization.yaml
```
