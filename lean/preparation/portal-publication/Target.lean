import Mathlib

/-- The genuine elements are ordered partitions of `Fin n` with block sizes congruent
to one modulo `d`. `none` represents the freshly adjoined bottom. -/
abbrev SaganSundaram66Poset (d n : ℕ) :=
  Option {blocks : List (Finset (Fin n)) //
    (∀ block ∈ blocks, block.Nonempty ∧ block.card % d = 1 % d) ∧
      ∀ x : Fin n, ∃! i : Fin blocks.length, x ∈ blocks.get i}

/-- The union of the first `i` blocks. A proper prefix union records a cut. -/
def saganSundaram66Prefix {n : ℕ} (blocks : List (Finset (Fin n))) (i : ℕ) :
    Finset (Fin n) :=
  (blocks.take i).foldr (fun block rest => block ∪ rest) ∅

/-- Finer partitions are below coarser partitions. Each cut of the coarser
partition must be a cut of the finer partition. -/
def saganSundaram66Refines {d n : ℕ} :
    SaganSundaram66Poset d n → SaganSundaram66Poset d n → Prop
  | none, _ => True
  | some _, none => False
  | some fine, some coarse =>
    ∀ i : ℕ, 0 < i → i < coarse.val.length →
      ∃ j : ℕ, 0 < j ∧ j < fine.val.length ∧
        saganSundaram66Prefix fine.val j = saganSundaram66Prefix coarse.val i

/-- For `n = d * m + 1`, the proper part omits bottom and the one-block top. -/
def saganSundaram66Proper {d n : ℕ} : SaganSundaram66Poset d n → Prop
  | none => False
  | some partition => 1 < partition.val.length

/-- A face of the order complex is a chain in the proper part. -/
def saganSundaram66Face {d n : ℕ} (face : Finset (SaganSundaram66Poset d n)) : Prop :=
  (∀ x ∈ face, saganSundaram66Proper x) ∧
    ∀ x ∈ face, ∀ y ∈ face, saganSundaram66Refines x y ∨ saganSundaram66Refines y x

/-- A facet is a face maximal under inclusion. -/
def saganSundaram66Facet {d n : ℕ} (face : Finset (SaganSundaram66Poset d n)) : Prop :=
  saganSundaram66Face face ∧
    ∀ larger : Finset (SaganSundaram66Poset d n),
      saganSundaram66Face larger → face ⊆ larger → larger ⊆ face

/-- The facet criterion for a shelling. For each earlier facet `i` and later
facet `j`, some earlier facet `k` meets `j` in a ridge containing `i ∩ j`. -/
def saganSundaram66Shellable (d n : ℕ) : Prop :=
  ∃ facets : List (Finset (SaganSundaram66Poset d n)),
    facets.Nodup ∧ (∀ face, face ∈ facets ↔ saganSundaram66Facet face) ∧
      ∀ i j : Fin facets.length, i < j →
        ∃ k : Fin facets.length, k < j ∧
          ∃ v : SaganSundaram66Poset d n,
            v ∉ facets.get i ∧ facets.get j \ facets.get k = {v}

/-- Sagan and Sundaram, arXiv:2506.23355v3, Question 6.6 on printed page 40. -/
def wishpool_target_prop : Prop :=
  ∀ d m : ℕ, 0 < d → saganSundaram66Shellable d (d * m + 1)
