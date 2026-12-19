# Edge Thresholds Forcing Long Cycles and Pancyclic Ranges (`JSP-000842` / Erdős Problem #1012): Public Mathematical Exposition and Machine-Checked Lean 4 Specification Audit

**Author:** Tyler Wildberger (Independent Researcher, ORCID: `0009-0004-8896-0539`, `https://twildberger.ai`)  
**Mathematical Credit:** Oystein Ore (1961), Paul Erdős (1962), J. A. Bondy (1971), D. R. Woodall (1972), and G. N. Kopylov (1977)  
**Target Specification:** `Challenge.lean` (`SimpleGraph.cycleLengths`, `Erdos1012.edgeThreshold`) · `JSP-000842` (Erdős Problem #1012)

---

## 1. Mathematical Overview of Erdős Problem #1012

For integers $k \ge 0$ and $n \ge 1$, define the extremal edge threshold
$$E(n, k) := \binom{n - k - 1}{2} + \binom{k + 2}{2} + 1.$$
When $n \ge 2k + 3$, joining a clique $K_{n-k-1}$ and a clique $K_{k+2}$ at a single shared cut-vertex produces an $n$-vertex simple graph $W_{n,k} = K_{n-k-1} \wedge K_{k+2}$ with $E(n, k) - 1$ edges whose circumference is $\max(n - k - 1, k + 2) = n - k - 1 < n - k$ (because every simple cycle is $2$-connected and therefore confined entirely to one lobe of the cut-vertex).

In 1961, Ore proved that $E(n, 0) = \binom{n-1}{2} + 2$ edges force a Hamiltonian cycle ($k = 0$). In 1962, Erdős (`[Er62e]`) asked for the smallest threshold $n(k)$ (defining $f(k)$ via $n \ge 2k + 2 + f(k)$) above which $E(n, k)$ edges guarantee a cycle of length $n - k$, proving $f(k)$ exists for all $k$ via minimum-degree reduction for sufficiently large $n$. Bondy (`[Bo71b]`, 1971) established $k = 1$ ($E(n, 1) = \binom{n-2}{2} + 4$), and Woodall (`[Wo72]`, 1972) proved the complete pancyclic-range theorem:

1. **Woodall's Pancyclic-Range Theorem (`Erdos1012.erdos_1012.variants.woodall_pancyclic`):** For every $k \ge 0$, every $n \ge 2k + 3$, and every $n$-vertex simple graph $G$ with $e(G) \ge E(n, k)$, $G$ contains cycles of **every** length $l \in [3, n - k]$.
2. **All-$n$ Resolution of Erdős #1012 (`Erdos1012.erdos_1012`, $f(k) = 1$):** For *every* $n \ge 1$ and $k \ge 0$, $e(G) \ge E(n, k)$ implies $n - k \in \mathrm{cycleLengths}(G)$:
   - For $1 \le n \le k + 2$, $\binom{n}{2} \le \binom{k+2}{2} < E(n, k)$, so the edge hypothesis is vacuous (`edgeThreshold_gt_choose_two_of_le`).
   - For $k + 3 \le n \le 2k + 2$, the parameter reflection $k' := n - k - 3$ satisfies $2k' + 3 \le n$, $E(n, k') = E(n, k)$ (since $n - k' - 1 = k + 2$ and $k' + 2 = n - k - 1$), and $3 \le n - k \le n - k'$, so applying Woodall's pancyclic-range theorem at $(k', n)$ yields $n - k \in \mathrm{cycleLengths}(G)$ (`edgeThreshold_duality`).
   - For $n \ge 2k + 3$, Woodall's theorem at $l = n - k \ge k + 3 \ge 3$ directly gives $n - k \in \mathrm{cycleLengths}(G)$.

---

## 2. Clean-Room Proof Architecture in Lean `v4.36.0`

Rather than formalizing case-heavy ear decompositions or importing an external Menger/max-flow framework, we decouple the proof into two clean, self-contained extremal engines: **(A) Kopylov's $\alpha$-core circumference disintegration** (`circumference_ge_sub` and `erdos_gallai_circumference`) and **(B) Bondy's maximum-cycle weak pancyclicity theorem** (`hamiltonian_pancyclic` and `outside_cycle_edges_le`), connected by the exact algebraic discriminant identity
$$4 E(n, k) - c(2n - c) = \bigl(n - (2k + 3)\bigr)^2 + (n - c)^2 + 3 \ge 3 > 0 \qquad (\forall\, n \ge 2k + 3,\; c \le n).$$

### 2.1 Two-Path Spine Stepping Without General Menger (`Erdos1012Proofs/TwoConnectedStepping.lean`)

Both Kopylov's $2$-connected path-cycle lemma and Bondy's outside-cycle fan lemma need two vertex-disjoint paths from a left set $S$ (containing spine vertex $P[a]$ and disjoint from $P[(a, L)$) to two spine vertices $P[b]$ and $P[\beta]$ ($\beta > b$) when no single spine vertex $P[q]$ ($a \le q \le b$) separates $S \setminus \{P[q]\}$ from $P[(q, L)$.

In `exists_two_disjoint_paths_along_spine`, we maintain an invariant `SpinePair P S a p q` ($p \le b < q$) consisting of two completely vertex-disjoint paths $R_{\mathrm{lo}}$ ($s_1 \to P[p]$) and $R_{\mathrm{hi}}$ ($s_2 \to P[q]$) meeting $S$ only at their distinct heads $\{s_1, s_2\} = \{P[a], u\}$ and meeting $P[[p, L)$ only at their endpoints. Whenever $p < b$, applying the single-vertex non-separation hypothesis at $P[p]$ and extracting a minimal clean bridge (`exists_clean_bridge`) from $(S \cup R_{\mathrm{lo}} \cup R_{\mathrm{hi}}) \setminus \{P[p]\}$ to $P[(p, L) \setminus \{P[q]\}$ strictly advances $p$ in one of three clean cases (hitting $S \setminus \{P[a], u\}$, hitting $R_{\mathrm{lo}} \setminus \{P[p]\}$, or hitting $R_{\mathrm{hi}} \setminus \{P[q]\}$ and extending $R_{\mathrm{lo}}$ along $P[p..q]$).

### 2.2 Unified Kopylov Disintegration & Erdős–Gallai Circumference (`Erdos1012Proofs/KopylovCircumference.lean`)

- **Unified Path-Cycle Contradiction (`unified_kopylov_path_contradiction`):** In a $2$-connected $C_{\ge m}$-free graph $H$ ($m \ge 4$), no simple path $P$ of length $\ge m$ can have endpoint internal neighbor sets $A_{\mathrm{idx}}, B_{\mathrm{idx}} \subseteq [1, |P| - 2]$ with $|A_{\mathrm{idx}}| \ge 2$, $|B_{\mathrm{idx}}| \ge 2$, and $|A_{\mathrm{idx}}| + |B_{\mathrm{idx}}| \ge m$:
  - If $b = \min B_{\mathrm{idx}} < a = \max A_{\mathrm{idx}}$, let $b^* = \max(B_{\mathrm{idx}} \cap [1, a))$. Every crossing pair $i < j$ ($i \in B_{\mathrm{idx}}, j \in A_{\mathrm{idx}}$) must satisfy $j - i \ge |P| + 2 - m$, so $A_{\mathrm{idx}}$, $((B_1 \setminus \{b^*\}) + 1)$, and $[b^* + 1, b^* + |P| + 1 - m]$ are three pairwise-disjoint subsets of $[1, a]$, forcing $|A_{\mathrm{idx}}| + |B_{\mathrm{idx}}| \le m - 1$.
  - If $a \le b$, `exists_two_disjoint_paths_along_spine` and `assemble_four_piece_cycle` splice a left internal path in $P[0..a]$ of length $\ge |A_{\mathrm{idx}}| + 1$ with a right internal path in $P[b..|P|-1]$ of length $\ge |B_{\mathrm{idx}}| + 1$ into a cycle of length $\ge m + 1$.
- **All-$n$ Kopylov–Woodall Circumference (`circumference_ge_sub`):** By strong induction on $n \ge 2k + 3$ ($m = n - k$):
  - Non-$2$-connected graphs split at a cut-vertex $v$ into lobes of sizes $|A| + 1$ and $|B| + 1$ summing to $n + 1$, bounded via `choose_two_sub_split` (if one lobe has $\ge m$ vertices) or `choose_two_convex_wedge` (if both have $\le m - 1$ vertices).
  - $2$-connected $C_{\ge m}$-free graphs extend to a maximal $C_{\ge m}$-free supergraph $H$ (every non-edge joined by a path of length $\ge m$) and peel to an $(\alpha + 1)$-core $F$ ($\alpha = \lfloor (m - 1)/2 \rfloor$). If $F = \emptyset$, `kopylov_empty_core_le` bounds $e(H) \le \binom{\alpha+1}{2} + \alpha(n - \alpha - 1) \le E(n, k) - 1$. Otherwise `unified_kopylov_path_contradiction` forces $F$ to be a clique of size $s \in [\alpha + 2, m - 1]$, and peeling $V \setminus F$ into $F$ at threshold $r = m - s$ yields $e(H) \le \binom{s}{2} + (m - s)(n - s) \le E(n, k) - 1$ (`kopylov_clique_core_le`).
- **Erdős–Gallai Circumference Theorem (`erdos_gallai_circumference`):** The exact same cut-vertex split and `unified_kopylov_path_contradiction` at $m = c + 1$ immediately prove $2 e(G) \le c(n - 1)$ for every $n \ge 1$ and $c \ge 2$.

### 2.3 Bondy's Chord Bijection & Maximum-Cycle Pancyclicity (`Erdos1012Proofs/BondyPancyclic.lean`)

Let $C$ be a **maximum-length** simple cycle in $G$, of length $c = c(G) \ge n - k$.
1. **Outside-Cycle Edge Bound (`outside_cycle_edges_le`):** We prove $2 e(G) \le 2 e(G[C]) + c(n - c)$ by induction on $n - c$:
   - Any vertex $v \notin C$ of degree $\le c/2$ peels directly.
   - Any nonempty subset $B \subseteq V \setminus C$ with $\le 1$ external neighbor separates from $G$ either across an empty cut or a single cut-vertex $w$, and `erdos_gallai_circumference` bounds the peeled piece by $2 e(G[B \cup \{w\}]) \le c|B|$.
   - Otherwise every $x \notin C$ has $2\deg(x) \ge c + 1$ and every nonempty $B \subseteq V \setminus C$ has $\ge 2$ external neighbors. Taking a longest path $Q = (y_0, y_1, \dots, y_s)$ starting at $y_0 \in C$ with $y_1, \dots, y_s \notin C$, forbidden cycle extensions force $N_C(y_s) \subseteq \{y_0\}$ and $|N_{V \setminus C}(y_s)| \ge \max(1, \lfloor c/2 \rfloor)$ inside $Q[1..s-1]$. Stepping two disjoint bridges from $C$ to $i_0 = \min B_Q$ along $Q$ and splicing the longer arc of $C$ ($\ge \lfloor(c+1)/2\rfloor + 1$ vertices) with the $y_s$-fan in $Q[i_0..s]$ ($\ge \lfloor c/2 \rfloor + 1$ vertices) produces a cycle of length $\ge c + 2 > c$, contradiction!
2. **Hamiltonian Pancyclicity (`pancyclic_of_consecutive_degree_sum`, `hamiltonian_pancyclic`):** Combining $2 e(G) \le 2 e(G[C]) + c(n - c)$ with $4 e(G) \ge 4 E(n, k) > c(2n - c)$ gives $4 e(G[C]) > c^2$, so some two consecutive vertices $(v_0, v_1)$ along $C = (v_0, v_1, \dots, v_{c-1})$ satisfy $\deg_{G[C]}(v_0) + \deg_{G[C]}(v_1) \ge c + 1$. If $G[C]$ missed a cycle length $l \in [3, c - 1]$, then $A = \{k \in [2, c - 2] : v_0 \sim v_k\} \subseteq [2, c - 2] \setminus \{l - 1\}$ and $B = \{b \in [3, c - 1] : v_1 \sim v_b\} \subseteq [3, c - 1] \setminus \{c - l + 2\}$, and the cyclic shift bijection
   $$f(k) := \begin{cases} k + c + 1 - l & (2 \le k < l - 1), \\ k - l + 3 & (l \le k \le c - 2) \end{cases}$$
   maps $[2, c - 2] \setminus \{l - 1\}$ injectively onto $[3, c - 1] \setminus \{c - l + 2\}$ ($c - 4$ elements) with $f(A) \cap B = \emptyset$ (every collision $b = f(k) \in f(A) \cap B$ explicitly constructs an $l$-cycle in $G[C]$), forcing $\deg(v_0) + \deg(v_1) = 4 + |A| + |B| \le c$, contradiction!

---

## 3. Specification & Non-Vacuity Audit (`Challenge.lean` vs. `Solution.lean`)

| Specification Check | Formal Mechanism Audited | Machine-Checked Status |
| :--- | :--- | :--- |
| **Cycle Definition Fidelity** | `SimpleGraph.cycleLengths G = {m \| ∃ (a : α) (w : G.Walk a a), w.IsCycle ∧ w.length = m}` matches `FormalConjecturesForMathlib` verbatim. | Byte-for-byte prefix check enforced at compile time in `Audit.lean`. |
| **Threshold Formula & `ℕ`-Subtraction Regimes** | `Erdos1012.edgeThreshold n k = (n - k - 1).choose 2 + (k + 2).choose 2 + 1` tested across $n \le k + 2$, $k + 3 \le n \le 2k + 2$, and $n \ge 2k + 3$. | All three regimes explicitly covered in `erdos_1012_main`; $k = 0$ and $k = 1$ verified against Ore (`(n-1).choose 2 + 2`) and Bondy (`(n-2).choose 2 + 4`). |
| **Sharpness Non-Vacuity Witness** | `Erdos1012.erdos_1012.variants.sharpness` constructs an explicit `DecidableRel` graph `wedgeGraph k n` on `Fin n` with `edgeThreshold n k - 1` edges and `n - k ∉ G.cycleLengths`. | Certifies that `edgeThreshold n k` cannot be lowered by $1$ for any $k \ge 0$ and $n \ge 2k + 3$. |
| **Axiom & Kernel Hygiene** | Compile-time `Audit.lean` (`collectAxioms`) + external `leanchecker --fresh Solution`. | Strictly `[propext, Classical.choice, Quot.sound]`; `0` `sorryAx`, `0` `Lean.ofReduceBool` / `native_decide`. |
