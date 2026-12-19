/-
Copyright 2026 Tyler Wildberger.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Data.Nat.Choose.Basic

/-!
# List-Based Simple Paths, Simple Cycles, and Induced Subgraph Edge Partitioning

Provides a clean, dependent-cast-free representation of simple paths (`SimplePath`) and simple
cycles (`SimpleCycle`) as `Nodup` vertex lists, proves equivalence with `cycleLengths`, and
establishes vertex-deletion, disjoint-cut, and cut-vertex wedge-partition identities.
-/

@[expose] public section

open Finset SimpleGraph

namespace Erdos1012Proofs

/-- `cycleLengths G` is the set of lengths of cycles in `G` (definitionally identical to
`SimpleGraph.cycleLengths` in `Challenge.lean` and `Solution.lean`). -/
def cycleLengths {α : Type*} (G : SimpleGraph α) : Set ℕ :=
  {m | ∃ (a : α) (w : G.Walk a a), w.IsCycle ∧ w.length = m}

/-- Extremal edge threshold `(n - k - 1).choose 2 + (k + 2).choose 2 + 1` (definitionally identical
to `Erdos1012.edgeThreshold` in `Challenge.lean` and `Solution.lean`). -/
def edgeThreshold (n k : ℕ) : ℕ :=
  (n - k - 1).choose 2 + (k + 2).choose 2 + 1

section AdjChain

variable {V : Type*} (G : SimpleGraph V)

/-- Consecutive vertices in `l` are adjacent in `G`. -/
def AdjChain : List V → Prop
  | [] => True
  | [_] => True
  | u :: v :: rest => G.Adj u v ∧ AdjChain (v :: rest)

@[simp]
theorem adjChain_nil : AdjChain G [] := trivial

@[simp]
theorem adjChain_singleton (u : V) : AdjChain G [u] := trivial

@[simp]
theorem adjChain_cons_cons (u v : V) (rest : List V) :
    AdjChain G (u :: v :: rest) ↔ G.Adj u v ∧ AdjChain G (v :: rest) := Iff.rfl

theorem AdjChain.tail {G : SimpleGraph V} : ∀ {l : List V}, AdjChain G l → AdjChain G l.tail
  | [], _ => trivial
  | [_], _ => trivial
  | _ :: _ :: _, h => h.2

theorem adjChain_cons_iff {u : V} {l : List V} :
    AdjChain G (u :: l) ↔ AdjChain G l ∧ ∀ (hl : l ≠ []), G.Adj u (l.head hl) := by
  cases l with
  | nil => simp
  | cons v rest =>
    simp only [adjChain_cons_cons, ne_eq, reduceCtorEq, not_false_eq_true, List.head_cons,
      forall_true_left, and_comm]

theorem adjChain_append {l₁ l₂ : List V} :
    AdjChain G (l₁ ++ l₂) ↔
      AdjChain G l₁ ∧ AdjChain G l₂ ∧
        ∀ (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ []), G.Adj (l₁.getLast h₁) (l₂.head h₂) := by
  induction l₁ with
  | nil => simp
  | cons u rest ih =>
    cases rest with
    | nil =>
      simp only [List.singleton_append, adjChain_singleton, true_and, ne_eq, reduceCtorEq,
        not_false_eq_true, List.getLast_singleton, forall_true_left]
      exact adjChain_cons_iff G
    | cons v rest' =>
      change (G.Adj u v ∧ AdjChain G ((v :: rest') ++ l₂)) ↔ _
      rw [ih]
      constructor
      · rintro ⟨huv, hr₁, hr₂, hlast⟩
        refine ⟨⟨huv, hr₁⟩, hr₂, fun _ h₂ => ?_⟩
        simpa [List.getLast_cons_cons] using hlast (List.cons_ne_nil v rest') h₂
      · rintro ⟨⟨huv, hr₁⟩, hr₂, hlast⟩
        refine ⟨huv, hr₁, hr₂, fun _ h₂ => ?_⟩
        simpa [List.getLast_cons_cons] using hlast (List.cons_ne_nil u (v :: rest')) h₂

theorem AdjChain.append_overlap {G : SimpleGraph V} {l₁ l₂ : List V}
    (h₁ : AdjChain G l₁) (h₂ : AdjChain G l₂)
    (hne₁ : l₁ ≠ []) (hne₂ : l₂ ≠ []) (heq : l₁.getLast hne₁ = l₂.head hne₂) :
    AdjChain G (l₁.dropLast ++ l₂) := by
  cases l₁ with
  | nil => contradiction
  | cons u rest =>
    induction rest generalizing u with
    | nil =>
      simpa using h₂
    | cons v rest' ih =>
      rw [List.dropLast_cons_of_ne_nil (List.cons_ne_nil v rest'), List.cons_append]
      have ⟨huv, hrest⟩ := h₁
      have htail : AdjChain G ((v :: rest').dropLast ++ l₂) :=
        ih (u := v) hrest (List.cons_ne_nil v rest') (by simp at heq; exact heq)
      rw [adjChain_cons_iff]
      refine ⟨htail, fun _ => ?_⟩
      cases rest' with
      | nil =>
        have hv : v = l₂.head hne₂ := by simp at heq; exact heq
        simpa [← hv] using huv
      | cons w rest'' =>
        simpa using huv

theorem AdjChain.reverse {G : SimpleGraph V} : ∀ {l : List V}, AdjChain G l → AdjChain G l.reverse
  | [], _ => trivial
  | [u], _ => by simp
  | u :: v :: rest, ⟨huv, hrest⟩ => by
    rw [List.reverse_cons, adjChain_append]
    refine ⟨hrest.reverse, adjChain_singleton G u, fun h₁ _ => ?_⟩
    have hlast : (v :: rest).reverse.getLast h₁ = v := by simp
    rw [hlast, List.head_singleton]
    exact huv.symm

theorem AdjChain.take {G : SimpleGraph V} :
    ∀ (k : ℕ) {l : List V}, AdjChain G l → AdjChain G (l.take k)
  | 0, _, _ => trivial
  | _ + 1, [], _ => trivial
  | _ + 1, [_], _ => by simp
  | 0 + 1, _ :: _ :: _, _ => trivial
  | k + 1 + 1, _ :: _ :: _, ⟨huv, hrest⟩ => ⟨huv, AdjChain.take (k + 1) hrest⟩

theorem AdjChain.drop {G : SimpleGraph V} :
    ∀ (k : ℕ) {l : List V}, AdjChain G l → AdjChain G (l.drop k)
  | 0, _, h => h
  | _ + 1, [], _ => trivial
  | k + 1, _ :: _, h => AdjChain.drop k h.tail

theorem AdjChain.dropLast {G : SimpleGraph V} {l : List V} (h : AdjChain G l) :
    AdjChain G l.dropLast := by
  rw [List.dropLast_eq_take]
  exact h.take _

theorem AdjChain.mono {G H : SimpleGraph V} (hle : G ≤ H) :
    ∀ {l : List V}, AdjChain G l → AdjChain H l
  | [], _ => trivial
  | [_], _ => trivial
  | _ :: _ :: _, ⟨huv, hrest⟩ => ⟨hle huv, hrest.mono hle⟩

theorem AdjChain.map {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (f : V → W)
    (hf : ∀ {x y}, G.Adj x y → H.Adj (f x) (f y)) :
    ∀ {l : List V}, AdjChain G l → AdjChain H (l.map f)
  | [], _ => trivial
  | [_], _ => trivial
  | _ :: _ :: _, ⟨huv, hrest⟩ => ⟨hf huv, hrest.map f hf⟩

theorem AdjChain.getElem_adj {G : SimpleGraph V} :
    ∀ {l : List V}, AdjChain G l → ∀ (i : ℕ) (hi : i + 1 < l.length),
      G.Adj (l[i]'(Nat.lt_of_succ_lt hi)) (l[i + 1]'hi)
  | [], _, _, hi => by simp at hi
  | [_], _, _, hi => by simp at hi
  | _ :: _ :: _, ⟨huv, _⟩, 0, _ => huv
  | _ :: _ :: _, ⟨_, hrest⟩, i + 1, hi =>
    hrest.getElem_adj i (by simpa using hi)

theorem adjChain_of_getElem {G : SimpleGraph V} :
    ∀ (l : List V),
      (∀ (i : ℕ) (hi : i + 1 < l.length), G.Adj (l[i]'(Nat.lt_of_succ_lt hi)) (l[i + 1]'hi)) →
      AdjChain G l
  | [], _ => trivial
  | [_], _ => trivial
  | _ :: v :: rest, h =>
    ⟨h 0 (by simp), adjChain_of_getElem (v :: rest) (fun i hi => h (i + 1) (by simpa using hi))⟩

end AdjChain

section SimplePathAndCycle

variable {V : Type*}

/-- A nonempty simple vertex path in `G`. -/
structure SimplePath (G : SimpleGraph V) (l : List V) : Prop where
  nonempty : l ≠ []
  nodup : l.Nodup
  chain : AdjChain G l

/-- A simple cycle of length `≥ 3` represented as its `Nodup` list of vertices in cyclic order. -/
structure SimpleCycle (G : SimpleGraph V) (c : List V) : Prop where
  three_le : 3 ≤ c.length
  nodup : c.Nodup
  chain : AdjChain G c
  close : ∀ (h : c ≠ []), G.Adj (c.getLast h) (c.head h)

theorem SimpleCycle.nonempty {G : SimpleGraph V} {c : List V} (hc : SimpleCycle G c) : c ≠ [] := by
  intro h
  have := hc.three_le
  simp [h] at this

theorem SimplePath.singleton (G : SimpleGraph V) (u : V) : SimplePath G [u] :=
  ⟨List.cons_ne_nil u [], List.nodup_singleton u, trivial⟩

theorem SimplePath.reverse {G : SimpleGraph V} {l : List V} (hl : SimplePath G l) :
    SimplePath G l.reverse :=
  ⟨by simpa using hl.nonempty, List.nodup_reverse.2 hl.nodup, hl.chain.reverse⟩

theorem SimplePath.mono {G H : SimpleGraph V} (hle : G ≤ H) {l : List V} (hl : SimplePath G l) :
    SimplePath H l :=
  ⟨hl.nonempty, hl.nodup, hl.chain.mono hle⟩

theorem SimpleCycle.mono {G H : SimpleGraph V} (hle : G ≤ H) {c : List V} (hc : SimpleCycle G c) :
    SimpleCycle H c :=
  ⟨hc.three_le, hc.nodup, hc.chain.mono hle, fun h => hle (hc.close h)⟩

theorem SimplePath.map_injective {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : V → W) (hinj : Function.Injective f) (hf : ∀ {x y}, G.Adj x y → H.Adj (f x) (f y))
    {l : List V} (hl : SimplePath G l) : SimplePath H (l.map f) :=
  ⟨by simpa using hl.nonempty, hl.nodup.map hinj, hl.chain.map f hf⟩

theorem SimpleCycle.map_injective {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : V → W) (hinj : Function.Injective f) (hf : ∀ {x y}, G.Adj x y → H.Adj (f x) (f y))
    {c : List V} (hc : SimpleCycle G c) : SimpleCycle H (c.map f) := by
  refine ⟨by simpa using hc.three_le, hc.nodup.map hinj, hc.chain.map f hf, fun h => ?_⟩
  have hne : c ≠ [] := hc.nonempty
  rw [List.getLast_map h, List.head_map h]
  exact hf (hc.close hne)

theorem SimplePath.take {G : SimpleGraph V} {l : List V} (hl : SimplePath G l)
    {k : ℕ} (hk : 1 ≤ k) : SimplePath G (l.take k) := by
  refine ⟨?_, hl.nodup.sublist (List.take_sublist k l), hl.chain.take k⟩
  cases l with
  | nil => exact absurd rfl hl.nonempty
  | cons u rest =>
    cases k with
    | zero => omega
    | succ k' => simp

theorem SimplePath.drop {G : SimpleGraph V} {l : List V} (hl : SimplePath G l)
    {k : ℕ} (hk : k < l.length) : SimplePath G (l.drop k) := by
  refine ⟨?_, hl.nodup.sublist (List.drop_sublist k l), hl.chain.drop k⟩
  intro h
  have := congrArg List.length h
  simp only [List.length_drop, List.length_nil] at this
  omega

theorem SimplePath.append_adj {G : SimpleGraph V} {l₁ l₂ : List V}
    (h₁ : SimplePath G l₁) (h₂ : SimplePath G l₂)
    (hdisj : l₁.Disjoint l₂) (hadj : G.Adj (l₁.getLast h₁.nonempty) (l₂.head h₂.nonempty)) :
    SimplePath G (l₁ ++ l₂) := by
  refine ⟨by simp [h₁.nonempty], List.nodup_append'.2 ⟨h₁.nodup, h₂.nodup, hdisj⟩, ?_⟩
  exact (adjChain_append G).2 ⟨h₁.chain, h₂.chain, fun _ _ => hadj⟩

theorem SimplePath.splice {G : SimpleGraph V} {l₁ l₂ : List V}
    (h₁ : SimplePath G l₁) (h₂ : SimplePath G l₂)
    (heq : l₁.getLast h₁.nonempty = l₂.head h₂.nonempty)
    (hdisj : l₁.dropLast.Disjoint l₂) :
    SimplePath G (l₁.dropLast ++ l₂) := by
  refine ⟨by simp [h₂.nonempty], ?_, AdjChain.append_overlap h₁.chain h₂.chain h₁.nonempty h₂.nonempty heq⟩
  exact List.nodup_append'.2 ⟨h₁.nodup.sublist (List.dropLast_sublist l₁), h₂.nodup, hdisj⟩

/-- Build a `G.Walk` from a nonempty `AdjChain` list, with exact `support` equality. -/
def adjChainToWalk {G : SimpleGraph V} :
    ∀ (l : List V) (hne : l ≠ []), AdjChain G l → G.Walk (l.head hne) (l.getLast hne)
  | [], hne, _ => absurd rfl hne
  | [_], _, _ => Walk.nil
  | _ :: v :: rest, _, ⟨huv, hrest⟩ =>
    Walk.cons huv (adjChainToWalk (v :: rest) (List.cons_ne_nil v rest) hrest)

@[simp]
theorem support_adjChainToWalk {G : SimpleGraph V} :
    ∀ (l : List V) (hne : l ≠ []) (hc : AdjChain G l),
      (adjChainToWalk l hne hc).support = l
  | [], hne, _ => absurd rfl hne
  | [_], _, _ => rfl
  | u :: v :: rest, _, ⟨_, hrest⟩ =>
    congrArg (u :: ·) (support_adjChainToWalk (v :: rest) (List.cons_ne_nil v rest) hrest)

@[simp]
theorem length_adjChainToWalk {G : SimpleGraph V} (l : List V) (hne : l ≠ []) (hc : AdjChain G l) :
    (adjChainToWalk l hne hc).length = l.length - 1 := by
  have h := congrArg List.length (support_adjChainToWalk l hne hc)
  rw [Walk.length_support] at h
  omega

theorem walk_support_adjChain {G : SimpleGraph V} {u v : V} (w : G.Walk u v) :
    AdjChain G w.support := by
  induction w with
  | nil => trivial
  | cons h p ih =>
    rw [Walk.support_cons]
    exact (adjChain_cons_iff G).2 ⟨ih, fun hne => by rwa [Walk.head_support]⟩

/-- Prepending an edge `u ~ v` to a path `p : G.Walk v u` of length `≥ 2` yields a simple cycle. -/
theorem cons_isCycle_of_isPath_of_two_le {G : SimpleGraph V} {u v : V}
    (p : G.Walk v u) (h : G.Adj u v) (hp : p.IsPath) (hlen : 2 ≤ p.length) :
    (Walk.cons h p).IsCycle := by
  rw [Walk.cons_isCycle_iff]
  refine ⟨hp, fun hmem => ?_⟩
  cases p with
  | nil => simp at hlen
  | cons h₁ q =>
    simp only [Walk.edges_cons, List.mem_cons] at hmem
    have hnodup := hp.support_nodup
    rw [Walk.support_cons, List.nodup_cons] at hnodup
    rcases hmem with heq | hqmem
    · rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h1, _⟩ | ⟨huw, _⟩
      · exact h.ne h1
      · subst huw
        have hqnil : q.Nil := Walk.isPath_iff_nil.1 hp.of_cons
        cases hqnil
        simp at hlen
    · have hvu : s(v, u) ∈ q.edges := Sym2.eq_swap ▸ hqmem
      exact hnodup.1 (Walk.fst_mem_support_of_mem_edges q hvu)

theorem SimpleCycle.mem_cycleLengths {G : SimpleGraph V} {c : List V} (hc : SimpleCycle G c) :
    c.length ∈ cycleLengths G := by
  match c, hc with
  | [], hc => exact absurd rfl hc.nonempty
  | [_], hc =>
    have := hc.three_le
    simp at this
  | [_, _], hc =>
    have := hc.three_le
    simp at this
  | u :: v :: w :: rest, hc =>
    have ⟨huv, htail_chain⟩ := hc.chain
    have hclose : G.Adj ((v :: w :: rest).getLast (List.cons_ne_nil v _)) u := by
      simpa using hc.close (List.cons_ne_nil u _)
    let pList : List V := (v :: w :: rest) ++ [u]
    have hp_ne : pList ≠ [] := by simp [pList]
    have hp_chain : AdjChain G pList :=
      (adjChain_append G).2 ⟨htail_chain, trivial, fun _ _ => by simpa using hclose⟩
    have hp_nodup : pList.Nodup := by
      have hcn := hc.nodup
      rw [List.nodup_cons] at hcn
      exact List.nodup_append.2 ⟨hcn.2, List.nodup_singleton u, fun x hx y hy hxy => by
        simp only [List.mem_singleton] at hy
        subst hy hxy
        exact hcn.1 hx⟩
    let pw := adjChainToWalk pList hp_ne hp_chain
    have hhead : pList.head hp_ne = v := rfl
    have hlast : pList.getLast hp_ne = u := by simp [pList]
    let pw' : G.Walk v u := pw.copy hhead hlast
    have hpw_path : pw'.IsPath := by
      rw [Walk.isPath_copy]
      exact Walk.IsPath.mk' (by simpa [pw] using hp_nodup)
    have hpw_len : pw'.length = rest.length + 2 := by
      rw [Walk.length_copy, length_adjChainToWalk]
      simp [pList]
    have h2 : 2 ≤ pw'.length := by omega
    have hcyc : (Walk.cons huv pw').IsCycle :=
      cons_isCycle_of_isPath_of_two_le pw' huv hpw_path h2
    refine ⟨u, Walk.cons huv pw', hcyc, ?_⟩
    simp [Walk.length_cons, hpw_len]

theorem exists_simpleCycle_of_mem_cycleLengths {G : SimpleGraph V} {m : ℕ}
    (hm : m ∈ cycleLengths G) : ∃ c : List V, SimpleCycle G c ∧ c.length = m := by
  rcases hm with ⟨a, w, hw, rfl⟩
  let c := w.support.dropLast
  have hlen : c.length = w.length := by simp [c]
  have h3 : 3 ≤ c.length := hlen ▸ hw.three_le_length
  have hnodup : c.Nodup := hw.nodup_dropLast_support
  have hsupp_chain : AdjChain G w.support := walk_support_adjChain w
  have hc_chain : AdjChain G c := hsupp_chain.dropLast
  refine ⟨c, ⟨h3, hnodup, hc_chain, fun hcne => ?_⟩, hlen⟩
  have hsupp_eq : w.support = c ++ [a] := by
    have hlast : w.support.getLast (Walk.support_ne_nil w) = a := Walk.getLast_support w
    have hdl := List.dropLast_append_getLast (Walk.support_ne_nil w)
    rw [hlast] at hdl
    exact hdl.symm
  rw [hsupp_eq, adjChain_append] at hsupp_chain
  have hadj_last : G.Adj (c.getLast hcne) a := by
    simpa using hsupp_chain.2.2 hcne (List.cons_ne_nil a [])
  have hhead_c : c.head hcne = a := by
    have hhead_w : w.support.head (Walk.support_ne_nil w) = a := Walk.head_support w
    have hhead_app : (c ++ [a]).head (by simp [hcne]) = c.head hcne := List.head_append_of_ne_nil _
    simpa [hsupp_eq, hhead_app] using hhead_w
  rwa [hhead_c]

theorem mem_cycleLengths_iff_exists_simpleCycle (G : SimpleGraph V) (m : ℕ) :
    m ∈ cycleLengths G ↔ ∃ c : List V, SimpleCycle G c ∧ c.length = m :=
  ⟨exists_simpleCycle_of_mem_cycleLengths, fun ⟨_, hc, hlen⟩ => hlen ▸ hc.mem_cycleLengths⟩

theorem cycleLengths_subset_of_injective {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : V → W) (hinj : Function.Injective f) (hf : ∀ {x y}, G.Adj x y → H.Adj (f x) (f y)) :
    cycleLengths G ⊆ cycleLengths H := by
  intro m hm
  rcases (mem_cycleLengths_iff_exists_simpleCycle G m).1 hm with ⟨c, hc, rfl⟩
  exact (mem_cycleLengths_iff_exists_simpleCycle H _).2
    ⟨c.map f, hc.map_injective f hinj hf, List.length_map f⟩

theorem cycleLengths_mono {G H : SimpleGraph V} (hle : G ≤ H) :
    cycleLengths G ⊆ cycleLengths H :=
  cycleLengths_subset_of_injective id Function.injective_id (fun h => hle h)

/-- Rotate a simple cycle `c` by `k` steps (`c.drop k ++ c.take k`). -/
theorem SimpleCycle.rotate {G : SimpleGraph V} {c : List V} (hc : SimpleCycle G c) (k : ℕ) :
    SimpleCycle G (c.drop k ++ c.take k) := by
  by_cases hk0 : k = 0
  · subst hk0; simpa using hc
  by_cases hkl : c.length ≤ k
  · have hd : c.drop k = [] := List.drop_eq_nil_of_le hkl
    have ht : c.take k = c := List.take_of_length_le hkl
    simpa [hd, ht] using hc
  have hlt : k < c.length := Nat.lt_of_not_ge hkl
  have hperm : (c.drop k ++ c.take k).Perm c := by
    simpa [List.take_append_drop] using List.perm_append_comm (l₁ := c.drop k) (l₂ := c.take k)
  have hlen : (c.drop k ++ c.take k).length = c.length := hperm.length_eq
  have hd_ne : c.drop k ≠ [] := by
    intro h
    have := congrArg List.length h
    simp at this
    omega
  have ht_ne : c.take k ≠ [] := by
    intro h
    have := congrArg List.length h
    simp only [List.length_take, List.length_nil] at this
    omega
  refine ⟨hlen ▸ hc.three_le, hperm.nodup_iff.2 hc.nodup, ?_, fun hne => ?_⟩
  · rw [adjChain_append]
    refine ⟨hc.chain.drop k, hc.chain.take k, fun _ _ => ?_⟩
    have hlast_d : (c.drop k).getLast hd_ne = c.getLast hc.nonempty :=
      List.getLast_drop hd_ne
    have hhead_t : (c.take k).head ht_ne = c.head hc.nonempty :=
      List.head_take ht_ne
    rw [hlast_d, hhead_t]
    exact hc.close hc.nonempty
  · have hsplit : c = c.take k ++ c.drop k := (List.take_append_drop k c).symm
    have hchain_split := hc.chain
    rw [hsplit, adjChain_append] at hchain_split
    have hadj_mid : G.Adj ((c.take k).getLast ht_ne) ((c.drop k).head hd_ne) :=
      hchain_split.2.2 ht_ne hd_ne
    have hlast_rot : (c.drop k ++ c.take k).getLast hne = (c.take k).getLast ht_ne :=
      List.getLast_append_of_ne_nil _ ht_ne
    have hhead_rot : (c.drop k ++ c.take k).head hne = (c.drop k).head hd_ne :=
      List.head_append_of_ne_nil _
    rw [hlast_rot, hhead_rot]
    exact hadj_mid

/-- Every clique of size `≥ l` (`l ≥ 3`) in `G` produces a cycle of length `l` in `G`. -/
theorem mem_cycleLengths_of_cliqueFinset {G : SimpleGraph V} [DecidableEq V]
    {S : Finset V} (hclq : G.IsClique (S : Set V)) {l : ℕ} (hl3 : 3 ≤ l) (hls : l ≤ S.card) :
    l ∈ cycleLengths G := by
  obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq hls
  have hTclq : G.IsClique (T : Set V) := hclq.subset (Finset.coe_subset.2 hTS)
  let cl := T.toList
  have hclen : cl.length = l := by simp [cl, hTcard]
  have hcnodup : cl.Nodup := Finset.nodup_toList T
  have hcyc : SimpleCycle G cl := by
    refine ⟨hclen ▸ hl3, hcnodup, adjChain_of_getElem cl fun i hi => ?_, fun hne => ?_⟩
    · have hi0 : cl[i]'(Nat.lt_of_succ_lt hi) ∈ T := Finset.mem_toList.1 (List.getElem_mem _)
      have hi1 : cl[i + 1]'hi ∈ T := Finset.mem_toList.1 (List.getElem_mem _)
      have hne_elem : cl[i]'(Nat.lt_of_succ_lt hi) ≠ cl[i + 1]'hi :=
        (List.Nodup.getElem_inj_iff hcnodup).not.2 (by omega)
      exact hTclq hi0 hi1 hne_elem
    · have hlast_mem : cl.getLast hne ∈ T := Finset.mem_toList.1 (List.getLast_mem hne)
      have hhead_mem : cl.head hne ∈ T := Finset.mem_toList.1 (List.head_mem hne)
      have hne_ends : cl.getLast hne ≠ cl.head hne := by
        rw [List.getLast_eq_getElem, List.head_eq_getElem]
        exact (List.Nodup.getElem_inj_iff hcnodup).not.2 (by omega)
      exact hTclq hlast_mem hhead_mem hne_ends
  rw [← hclen]
  exact hcyc.mem_cycleLengths

end SimplePathAndCycle

section InducedAndEdgePartitions

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Deleting vertex `v` from `G` via `G.induce {x | x ≠ v}` removes exactly `G.degree v` edges. -/
theorem card_edgeFinset_induce_compl_singleton (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (G.induce {x : V | x ≠ v}).edgeFinset.card + G.degree v = G.edgeFinset.card := by
  classical
  let H := G.induce {x : V | x ≠ v}
  let f : Sym2 {x : V | x ≠ v} → Sym2 V := Sym2.map Subtype.val
  have hf_inj : Function.Injective f := Sym2.map.injective Subtype.coe_injective
  have hdisj : Disjoint (H.edgeFinset.image f) (G.incidenceFinset v) := by
    rw [Finset.disjoint_left]
    intro e he_im he_inc
    rcases Finset.mem_image.1 he_im with ⟨e', _, rfl⟩
    induction e' using Sym2.ind with
    | _ a b =>
      have hv_inc : s(a.val, b.val) ∈ G.incidenceSet v := by
        simpa [f, mem_incidenceFinset] using he_inc
      have hv_mem : v ∈ (s(a.val, b.val) : Sym2 V) := hv_inc.2
      rw [Sym2.mem_iff] at hv_mem
      rcases hv_mem with h1 | h2
      · exact a.prop h1.symm
      · exact b.prop h2.symm
  have hunion : H.edgeFinset.image f ∪ G.incidenceFinset v = G.edgeFinset := by
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      simp only [Finset.mem_union, Finset.mem_image, mem_incidenceFinset, mem_edgeFinset]
      constructor
      · rintro (⟨e', he', heq⟩ | hinc)
        · induction e' using Sym2.ind with
          | _ x y =>
            have hxy : G.Adj x.val y.val := by simpa [H] using he'
            have hs : s(x.val, y.val) = s(a, b) := by simpa [f] using heq
            rw [← hs]
            exact hxy
        · exact hinc.1
      · intro hab
        by_cases hv : v ∈ s(a, b)
        · right
          exact ⟨hab, hv⟩
        · left
          rw [Sym2.mem_iff, not_or] at hv
          exact ⟨s(⟨a, Ne.symm hv.1⟩, ⟨b, Ne.symm hv.2⟩), hab, rfl⟩
  rw [← G.card_incidenceFinset_eq_degree v, ← Finset.card_image_of_injective _ hf_inj,
    ← Finset.card_union_of_disjoint hdisj, hunion]

/-- Embedding `Fin n` into `Fin (n + 1)` by skipping `v` gives an isomorphic induced subgraph. -/
def deleteVertexFin {n : ℕ} (G : SimpleGraph (Fin (n + 1))) (v : Fin (n + 1)) :
    SimpleGraph (Fin n) :=
  G.comap v.succAbove

instance {n : ℕ} (G : SimpleGraph (Fin (n + 1))) [DecidableRel G.Adj] (v : Fin (n + 1)) :
    DecidableRel (deleteVertexFin G v).Adj :=
  fun i j => inferInstanceAs (Decidable (G.Adj (v.succAbove i) (v.succAbove j)))

theorem card_edgeFinset_deleteVertexFin {n : ℕ} (G : SimpleGraph (Fin (n + 1)))
    [DecidableRel G.Adj] (v : Fin (n + 1)) :
    (deleteVertexFin G v).edgeFinset.card + G.degree v = G.edgeFinset.card := by
  classical
  let g : Fin n → {x : Fin (n + 1) | x ≠ v} := fun i => ⟨v.succAbove i, Fin.succAbove_ne v i⟩
  have hg_inj : Function.Injective g := fun i j hij =>
    Fin.succAbove_right_injective (congrArg Subtype.val hij)
  have hcard_eq : Fintype.card (Fin n) = Fintype.card {x : Fin (n + 1) | x ≠ v} := by
    have heqv : {x : Fin (n + 1) | x ≠ v} ≃ ↑(Finset.univ.erase v) :=
      Equiv.subtypeEquivRight (fun x => by simp)
    rw [Fintype.card_congr heqv, Fintype.card_coe]
    simp
  have hg_bij : Function.Bijective g :=
    (Fintype.bijective_iff_injective_and_card g).2 ⟨hg_inj, hcard_eq⟩
  let iso : deleteVertexFin G v ≃g G.induce {x : Fin (n + 1) | x ≠ v} :=
    { toEquiv := Equiv.ofBijective g hg_bij
      map_rel_iff' := Iff.rfl }
  have hcard : (deleteVertexFin G v).edgeFinset.card =
      (G.induce {x : Fin (n + 1) | x ≠ v}).edgeFinset.card := by
    rw [edgeFinset_card, edgeFinset_card]
    exact Fintype.card_congr iso.mapEdgeSet
  rw [hcard]
  exact card_edgeFinset_induce_compl_singleton G v

theorem deleteVertexFin_cycleLengths_subset {n : ℕ} (G : SimpleGraph (Fin (n + 1)))
    (v : Fin (n + 1)) :
    cycleLengths (deleteVertexFin G v) ⊆ cycleLengths G :=
  cycleLengths_subset_of_injective v.succAbove Fin.succAbove_right_injective (fun h => h)

/-- Disjoint union decomposition (`V = A ⊔ B` with no cross edges): edges add. -/
theorem card_edgeFinset_of_disjoint_cut (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V) (hdisj : Disjoint A B) (huniv : A ∪ B = Finset.univ)
    (hcross : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) :
    G.edgeFinset.card =
      (G.induce (A : Set V)).edgeFinset.card + (G.induce (B : Set V)).edgeFinset.card := by
  classical
  let fA : Sym2 (A : Set V) → Sym2 V := Sym2.map Subtype.val
  let fB : Sym2 (B : Set V) → Sym2 V := Sym2.map Subtype.val
  have hfA : Function.Injective fA := Sym2.map.injective Subtype.coe_injective
  have hfB : Function.Injective fB := Sym2.map.injective Subtype.coe_injective
  let EA := (G.induce (A : Set V)).edgeFinset.image fA
  let EB := (G.induce (B : Set V)).edgeFinset.image fB
  have hEd : Disjoint EA EB := by
    rw [Finset.disjoint_left]
    intro e heA heB
    rcases Finset.mem_image.1 heA with ⟨eA, _, rfl⟩
    rcases Finset.mem_image.1 heB with ⟨eB, _, heq⟩
    induction eA using Sym2.ind with
    | _ a₁ a₂ =>
      induction eB using Sym2.ind with
      | _ b₁ b₂ =>
        have hs : s(b₁.val, b₂.val) = s(a₁.val, a₂.val) := by simpa [fA, fB] using heq
        have ha_in : a₁.val ∈ s(b₁.val, b₂.val) := hs.symm ▸ Sym2.mem_mk_left a₁.val a₂.val
        rw [Sym2.mem_iff] at ha_in
        rcases ha_in with h1 | h2
        · exact Finset.disjoint_left.1 hdisj a₁.prop (h1 ▸ b₁.prop)
        · exact Finset.disjoint_left.1 hdisj a₁.prop (h2 ▸ b₂.prop)
  have hEu : EA ∪ EB = G.edgeFinset := by
    ext e
    induction e using Sym2.ind with
    | _ x y =>
      simp only [EA, EB, Finset.mem_union, Finset.mem_image, mem_edgeFinset]
      constructor
      · rintro (⟨eA, hadj, heq⟩ | ⟨eB, hadj, heq⟩)
        · induction eA using Sym2.ind with
          | _ a₁ a₂ =>
            have hs : s(a₁.val, a₂.val) = s(x, y) := by simpa [fA] using heq
            rw [← hs]; exact hadj
        · induction eB using Sym2.ind with
          | _ b₁ b₂ =>
            have hs : s(b₁.val, b₂.val) = s(x, y) := by simpa [fB] using heq
            rw [← hs]; exact hadj
      · intro hxy
        have hx : x ∈ A ∪ B := huniv ▸ Finset.mem_univ x
        have hy : y ∈ A ∪ B := huniv ▸ Finset.mem_univ y
        rw [Finset.mem_union] at hx hy
        rcases hx with hxA | hxB <;> rcases hy with hyA | hyB
        · left; exact ⟨s(⟨x, hxA⟩, ⟨y, hyA⟩), hxy, rfl⟩
        · exact absurd hxy (hcross x hxA y hyB)
        · exact absurd hxy.symm (hcross y hyA x hxB)
        · right; exact ⟨s(⟨x, hxB⟩, ⟨y, hyB⟩), hxy, rfl⟩
  rw [← hEu, Finset.card_union_of_disjoint hEd,
    Finset.card_image_of_injective _ hfA, Finset.card_image_of_injective _ hfB]

/-- Cut-vertex wedge decomposition (`V \ {v} = A ⊔ B` with no edges between `A` and `B`):
edges equal `e(G[A ∪ {v}]) + e(G[B ∪ {v}])`. -/
theorem card_edgeFinset_of_cutVertex (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) (A B : Finset V) (hvA : v ∉ A) (hvB : v ∉ B) (hdisj : Disjoint A B)
    (huniv : A ∪ B = Finset.univ.erase v) (hcross : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) :
    G.edgeFinset.card =
      (G.induce (↑(insert v A) : Set V)).edgeFinset.card +
      (G.induce (↑(insert v B) : Set V)).edgeFinset.card := by
  classical
  let _ := hvA
  let _ := hvB
  let fA : Sym2 (↑(insert v A) : Set V) → Sym2 V := Sym2.map Subtype.val
  let fB : Sym2 (↑(insert v B) : Set V) → Sym2 V := Sym2.map Subtype.val
  have hfA : Function.Injective fA := Sym2.map.injective Subtype.coe_injective
  have hfB : Function.Injective fB := Sym2.map.injective Subtype.coe_injective
  let EA := (G.induce (↑(insert v A) : Set V)).edgeFinset.image fA
  let EB := (G.induce (↑(insert v B) : Set V)).edgeFinset.image fB
  have hAB_inter : insert v A ∩ insert v B = {v} := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨h1 | hxA, h2 | hxB⟩
      · exact h1
      · exact h1
      · exact h2
      · exact absurd hxB (Finset.disjoint_left.1 hdisj hxA)
    · intro hxv
      exact ⟨Or.inl hxv, Or.inl hxv⟩
  have hEd : Disjoint EA EB := by
    rw [Finset.disjoint_left]
    intro e heA heB
    rcases Finset.mem_image.1 heA with ⟨eA, hadjA, rfl⟩
    rcases Finset.mem_image.1 heB with ⟨eB, _, heq⟩
    induction eA using Sym2.ind with
    | _ a₁ a₂ =>
      induction eB using Sym2.ind with
      | _ b₁ b₂ =>
        have hadj_val : G.Adj a₁.val a₂.val := by simpa using hadjA
        have hs : s(b₁.val, b₂.val) = s(a₁.val, a₂.val) := by simpa [fA, fB] using heq
        have ha₁_B : a₁.val ∈ insert v B := by
          have : a₁.val ∈ s(b₁.val, b₂.val) := hs.symm ▸ Sym2.mem_mk_left a₁.val a₂.val
          rw [Sym2.mem_iff] at this
          rcases this with h1 | h2
          · exact h1 ▸ b₁.prop
          · exact h2 ▸ b₂.prop
        have ha₂_B : a₂.val ∈ insert v B := by
          have : a₂.val ∈ s(b₁.val, b₂.val) := hs.symm ▸ Sym2.mem_mk_right a₁.val a₂.val
          rw [Sym2.mem_iff] at this
          rcases this with h1 | h2
          · exact h1 ▸ b₁.prop
          · exact h2 ▸ b₂.prop
        have h₁ : a₁.val = v := Finset.mem_singleton.1 (hAB_inter ▸ Finset.mem_inter.2 ⟨a₁.prop, ha₁_B⟩)
        have h₂ : a₂.val = v := Finset.mem_singleton.1 (hAB_inter ▸ Finset.mem_inter.2 ⟨a₂.prop, ha₂_B⟩)
        exact hadj_val.ne (h₁.trans h₂.symm)
  have hEu : EA ∪ EB = G.edgeFinset := by
    ext e
    induction e using Sym2.ind with
    | _ x y =>
      simp only [EA, EB, Finset.mem_union, Finset.mem_image, mem_edgeFinset]
      constructor
      · rintro (⟨eA, hadj, heq⟩ | ⟨eB, hadj, heq⟩)
        · induction eA using Sym2.ind with
          | _ a₁ a₂ =>
            have hs : s(a₁.val, a₂.val) = s(x, y) := by simpa [fA] using heq
            rw [← hs]; exact hadj
        · induction eB using Sym2.ind with
          | _ b₁ b₂ =>
            have hs : s(b₁.val, b₂.val) = s(x, y) := by simpa [fB] using heq
            rw [← hs]; exact hadj
      · intro hxy
        have classify : ∀ z : V, z = v ∨ z ∈ A ∨ z ∈ B := fun z => by
          by_cases hzv : z = v
          · exact Or.inl hzv
          · have : z ∈ A ∪ B := huniv ▸ Finset.mem_erase.2 ⟨hzv, Finset.mem_univ z⟩
            exact Or.inr (Finset.mem_union.1 this)
        rcases classify x with hx_v | hxA | hxB <;> rcases classify y with hy_v | hyA | hyB
        · exact absurd (hx_v.trans hy_v.symm) hxy.ne
        · left; exact ⟨s(⟨x, hx_v ▸ Finset.mem_insert_self v A⟩, ⟨y, Finset.mem_insert_of_mem hyA⟩), hxy, rfl⟩
        · right; exact ⟨s(⟨x, hx_v ▸ Finset.mem_insert_self v B⟩, ⟨y, Finset.mem_insert_of_mem hyB⟩), hxy, rfl⟩
        · left; exact ⟨s(⟨x, Finset.mem_insert_of_mem hxA⟩, ⟨y, hy_v ▸ Finset.mem_insert_self v A⟩), hxy, rfl⟩
        · left; exact ⟨s(⟨x, Finset.mem_insert_of_mem hxA⟩, ⟨y, Finset.mem_insert_of_mem hyA⟩), hxy, rfl⟩
        · exact absurd hxy (hcross x hxA y hyB)
        · right; exact ⟨s(⟨x, Finset.mem_insert_of_mem hxB⟩, ⟨y, hy_v ▸ Finset.mem_insert_self v B⟩), hxy, rfl⟩
        · exact absurd hxy.symm (hcross y hyA x hxB)
        · right; exact ⟨s(⟨x, Finset.mem_insert_of_mem hxB⟩, ⟨y, Finset.mem_insert_of_mem hyB⟩), hxy, rfl⟩
  rw [← hEu, Finset.card_union_of_disjoint hEd,
    Finset.card_image_of_injective _ hfA, Finset.card_image_of_injective _ hfB]

/-- Every simple cycle in a cut-vertex separation (`V \ {v} = A ⊔ B` with no `A`-`B` edges) lies
entirely inside `insert v A` or entirely inside `insert v B`. -/
theorem simpleCycle_subset_of_cutVertex (G : SimpleGraph V)
    (v : V) (A B : Finset V) (hdisj : Disjoint A B)
    (huniv : A ∪ B = Finset.univ.erase v) (hcross : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b)
    {cyc : List V} (hc : SimpleCycle G cyc) :
    (∀ x ∈ cyc, x ∈ insert v A) ∨ (∀ x ∈ cyc, x ∈ insert v B) := by
  have classify : ∀ z : V, z = v ∨ z ∈ A ∨ z ∈ B := fun z => by
    by_cases hzv : z = v
    · exact Or.inl hzv
    · have : z ∈ A ∪ B := huniv ▸ Finset.mem_erase.2 ⟨hzv, Finset.mem_univ z⟩
      exact Or.inr (Finset.mem_union.1 this)
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨⟨b₀, hb₀_mem, hb₀_notA⟩, ⟨a₀, ha₀_mem, ha₀_notB⟩⟩
  have hb₀B : b₀ ∈ B := by
    rcases classify b₀ with rfl | hA | hB
    · exact absurd (Finset.mem_insert_self b₀ A) hb₀_notA
    · exact absurd (Finset.mem_insert_of_mem hA) hb₀_notA
    · exact hB
  have ha₀A : a₀ ∈ A := by
    rcases classify a₀ with rfl | hA | hB
    · exact absurd (Finset.mem_insert_self a₀ B) ha₀_notB
    · exact hA
    · exact absurd (Finset.mem_insert_of_mem hB) ha₀_notB
  let idx := cyc.idxOf a₀
  have hidx_lt : idx < cyc.length := List.idxOf_lt_length_iff.2 ha₀_mem
  let rot := cyc.drop idx ++ cyc.take idx
  have hrot : SimpleCycle G rot := hc.rotate idx
  have hperm : rot.Perm cyc := by
    simpa [rot, List.take_append_drop] using List.perm_append_comm (l₁ := cyc.drop idx) (l₂ := cyc.take idx)
  have hrot_len : rot.length = cyc.length := hperm.length_eq
  have hhead_rot : rot[0]'(by have := hrot.three_le; omega) = a₀ := by
    have hd_ne : cyc.drop idx ≠ [] := by
      intro h; have := congrArg List.length h; simp only [List.length_drop, List.length_nil] at this; omega
    have h1 : rot.head hrot.nonempty = (cyc.drop idx).head hd_ne := List.head_append_of_ne_nil _
    rw [← List.head_eq_getElem hrot.nonempty, h1, List.head_eq_getElem hd_ne]
    have hget : (cyc.drop idx)[0]'(by simp; omega) = cyc[idx]'hidx_lt := by simp
    rw [hget, List.getElem_idxOf hidx_lt]
  have hb₀_rot : b₀ ∈ rot := hperm.mem_iff.2 hb₀_mem
  let j := rot.idxOf b₀
  have hj_lt : j < rot.length := List.idxOf_lt_length_iff.2 hb₀_rot
  have hj_eq_b₀ : rot[j]'hj_lt = b₀ := List.getElem_idxOf hj_lt
  have hj_pos : 0 < j := by
    by_contra hj0
    have hj_zero : j = 0 := by omega
    have : b₀ = a₀ := by
      have h1 := hj_eq_b₀.symm
      simpa [hj_zero, hhead_rot] using h1
    subst this
    exact Finset.disjoint_left.1 hdisj ha₀A hb₀B
  have no_direct_AB : ∀ (p q : ℕ) (hp : p < rot.length) (hq : q < rot.length),
      G.Adj (rot[p]'hp) (rot[q]'hq) →
      ¬ (rot[p]'hp ∈ A ∧ rot[q]'hq ∈ B) ∧ ¬ (rot[p]'hp ∈ B ∧ rot[q]'hq ∈ A) := by
    intro p q hp hq hadj
    exact ⟨fun ⟨h1, h2⟩ => hcross _ h1 _ h2 hadj, fun ⟨h1, h2⟩ => hcross _ h2 _ h1 hadj.symm⟩
  have exists_v_prefix : ∃ r : ℕ, ∃ hr : r < rot.length, 0 < r ∧ r < j ∧ rot[r]'hr = v := by
    by_contra hnov
    push Not at hnov
    have stayA : ∀ r : ℕ, (hr : r ≤ j) → rot[r]'(Nat.lt_of_le_of_lt hr hj_lt) ∈ A := by
      intro r hr
      induction r with
      | zero => simpa [hhead_rot] using ha₀A
      | succ r' ih =>
        have hr'_lt : r' + 1 < rot.length := Nat.lt_of_le_of_lt hr hj_lt
        have hadj := hrot.chain.getElem_adj r' hr'_lt
        have hprevA : rot[r']'(Nat.lt_of_succ_lt hr'_lt) ∈ A := ih (by omega)
        rcases classify (rot[r' + 1]'hr'_lt) with hv_eq | hA | hB
        · exfalso
          by_cases heqj : r' + 1 = j
          · have : b₀ = v := by
              have hsub : rot[r' + 1]'hr'_lt = b₀ := by simpa [heqj] using hj_eq_b₀
              exact hsub.symm.trans hv_eq
            subst this
            exact hb₀_notA (Finset.mem_insert_self _ A)
          · exact hnov (r' + 1) hr'_lt (by omega) (by omega) hv_eq
        · exact hA
        · exact absurd ⟨hprevA, hB⟩ (no_direct_AB r' (r' + 1) _ hr'_lt hadj).1
    have hbA : b₀ ∈ A := by
      have := stayA j (le_refl j)
      rwa [hj_eq_b₀] at this
    exact Finset.disjoint_left.1 hdisj hbA hb₀B
  have exists_v_suffix : ∃ s : ℕ, ∃ hs : s < rot.length, j < s ∧ rot[s]'hs = v := by
    by_contra hnov
    push Not at hnov
    have stayB : ∀ d : ℕ, (hd : j + d < rot.length) → rot[j + d]'hd ∈ B := by
      intro d hd
      induction d with
      | zero => simpa [hj_eq_b₀] using hb₀B
      | succ d' ih =>
        have hprevB : rot[j + d']'(by omega) ∈ B := ih (by omega)
        have hd' : (j + d') + 1 < rot.length := by omega
        have hadj := hrot.chain.getElem_adj (j + d') hd'
        rcases classify (rot[j + (d' + 1)]'hd) with hv_eq | hA | hB
        · exact absurd hv_eq (hnov (j + (d' + 1)) hd (by omega))
        · have hadj' : G.Adj (rot[j + d']'(by omega)) (rot[j + (d' + 1)]'hd) := by
            convert hadj using 2
          exact absurd ⟨hprevB, hA⟩ (no_direct_AB (j + d') (j + (d' + 1)) _ hd hadj').2
        · exact hB
    have hlast_lt : rot.length - 1 < rot.length := by have := hrot.three_le; omega
    have hlastB : rot[rot.length - 1]'hlast_lt ∈ B := by
      have := stayB (rot.length - 1 - j) (by omega)
      convert this using 2
      omega
    have hadj_close : G.Adj (rot[rot.length - 1]'hlast_lt)
        (rot[0]'(by have := hrot.three_le; omega)) := by
      have := hrot.close hrot.nonempty
      rwa [List.getLast_eq_getElem, List.head_eq_getElem] at this
    rw [hhead_rot] at hadj_close
    exact hcross a₀ ha₀A _ hlastB hadj_close.symm
  rcases exists_v_prefix with ⟨r, hr_lt, _, hrj, hrv⟩
  rcases exists_v_suffix with ⟨s, hs_lt, hjs, hsv⟩
  have hrs_eq : r = s :=
    (List.Nodup.getElem_inj_iff hrot.nodup (i := r) (j := s)
      (hi := hr_lt) (hj := hs_lt)).1 (hrv.trans hsv.symm)
  omega

theorem simpleCycle_subset_of_disjoint_cut (G : SimpleGraph V)
    (A B : Finset V) (hdisj : Disjoint A B) (huniv : A ∪ B = Finset.univ)
    (hcross : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b)
    {cyc : List V} (hc : SimpleCycle G cyc) :
    (∀ x ∈ cyc, x ∈ A) ∨ (∀ x ∈ cyc, x ∈ B) := by
  have hne : cyc ≠ [] := hc.nonempty
  let x₀ := cyc.head hne
  have hx₀ : x₀ ∈ A ∪ B := huniv ▸ Finset.mem_univ x₀
  rw [Finset.mem_union] at hx₀
  have step_mem : ∀ S T : Finset V, Disjoint S T → S ∪ T = Finset.univ →
      (∀ s ∈ S, ∀ t ∈ T, ¬ G.Adj s t) → x₀ ∈ S → ∀ x ∈ cyc, x ∈ S := by
    intro S T _ huST hcr hx₀S
    have hidx : ∀ i : ℕ, (hi : i < cyc.length) → cyc[i]'hi ∈ S := by
      intro i hi
      induction i with
      | zero => simpa [x₀, List.head_eq_getElem] using hx₀S
      | succ i' ih =>
        have hprev : cyc[i']'(Nat.lt_of_succ_lt hi) ∈ S := ih (Nat.lt_of_succ_lt hi)
        have hadj := hc.chain.getElem_adj i' hi
        have hmem : cyc[i' + 1]'hi ∈ S ∪ T := huST ▸ Finset.mem_univ _
        rw [Finset.mem_union] at hmem
        rcases hmem with hS | hT
        · exact hS
        · exact absurd hadj (hcr _ hprev _ hT)
    intro x hx
    rcases List.mem_iff_getElem.1 hx with ⟨i, hi, rfl⟩
    exact hidx i hi
  rcases hx₀ with hx₀A | hx₀B
  · exact Or.inl (step_mem A B hdisj huniv hcross hx₀A)
  · exact Or.inr (step_mem B A hdisj.symm (Finset.union_comm A B ▸ huniv)
      (fun b hb a ha h => hcross a ha b hb h.symm) hx₀B)

end InducedAndEdgePartitions

end Erdos1012Proofs
