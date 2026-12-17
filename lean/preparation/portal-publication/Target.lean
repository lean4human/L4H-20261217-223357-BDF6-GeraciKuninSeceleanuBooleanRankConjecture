import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Logic.Relation

abbrev GeraciBinaryMatrix (m n : ℕ) := Matrix (Fin m) (Fin n) Bool

variable {m n p r : ℕ}

/-- Entrywise OR of the ANDs over the inner index, including the empty OR. -/
def geraciBoolMul (V : GeraciBinaryMatrix m r) (H : GeraciBinaryMatrix r n) : GeraciBinaryMatrix m n :=
  fun i j => decide (∃ a, V i a = true ∧ H a j = true)

private theorem geraciBoolMul_apply_eq_true (V : GeraciBinaryMatrix m r) (H : GeraciBinaryMatrix r n)
    (i : Fin m) (j : Fin n) :
    geraciBoolMul V H i j = true ↔ ∃ a, V i a = true ∧ H a j = true :=
  by simp [geraciBoolMul]

def GeraciHasFactorization (C : GeraciBinaryMatrix m n) (r : ℕ) : Prop :=
  ∃ V : GeraciBinaryMatrix m r, ∃ H : GeraciBinaryMatrix r n, geraciBoolMul V H = C

def geraciProject (C : GeraciBinaryMatrix m n) (f : Fin p → Fin n) : GeraciBinaryMatrix m p :=
  fun i j => C i (f j)

private theorem geraciFactorizationIdentity (C : GeraciBinaryMatrix m n) : GeraciHasFactorization C m := by
  let identity : GeraciBinaryMatrix m m := fun i a => decide (i = a)
  refine ⟨identity, C, ?_⟩
  ext i j
  apply Bool.eq_iff_iff.mpr
  exact (geraciBoolMul_apply_eq_true identity C i j).trans (by simp [identity])

/-- The least inner dimension of an exact Boolean factorization (§6). -/
noncomputable def geraciBooleanRank (C : GeraciBinaryMatrix m n) : ℕ := by
  classical
  exact Nat.find ⟨m, geraciFactorizationIdentity C⟩

/-- Definition 2.3 and Lemma 2.5, with the empty product equal to one. -/
def GeraciRedundantTo (C : GeraciBinaryMatrix m n) (j : Fin n) (J : Finset (Fin n)) : Prop :=
  j ∉ J ∧ ∀ i, C i j = true ↔ ∀ k ∈ J, C i k = true

private instance (C : GeraciBinaryMatrix m n) (j : Fin n) (J : Finset (Fin n)) :
    Decidable (GeraciRedundantTo C j J) := by
  unfold GeraciRedundantTo
  letI (i : Fin m) : Decidable (∀ k ∈ J, C i k = true) := Finset.decidableDforallFinset
  letI (i : Fin m) : Decidable (C i j = true ↔ ∀ k ∈ J, C i k = true) :=
    decidable_of_iff
      ((C i j = true → ∀ k ∈ J, C i k = true) ∧ ((∀ k ∈ J, C i k = true) → C i j = true))
      ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.mp, h.mpr⟩⟩
  infer_instance

def GeraciRedundantOn (C : GeraciBinaryMatrix m n) (active : Finset (Fin n)) (j : Fin n) : Prop :=
  ∃ J ⊆ active, GeraciRedundantTo C j J

private instance (C : GeraciBinaryMatrix m n) (active : Finset (Fin n)) (j : Fin n) :
    Decidable (GeraciRedundantOn C active j) := by
  unfold GeraciRedundantOn
  infer_instance

def GeraciSimplyRedundant (C : GeraciBinaryMatrix m n) (j : Fin n) : Prop :=
  ∃ J : Finset (Fin n), J.card ≤ 1 ∧ GeraciRedundantTo C j J

private instance (C : GeraciBinaryMatrix m n) (j : Fin n) : Decidable (GeraciSimplyRedundant C j) := by
  unfold GeraciSimplyRedundant
  infer_instance

def geraciRedundantIndices (C : GeraciBinaryMatrix m n) : Finset (Fin n) :=
  Finset.univ.filter (GeraciRedundantOn C Finset.univ)

def geraciNonSimpleIndices (C : GeraciBinaryMatrix m n) : Finset (Fin n) :=
  (geraciRedundantIndices C).filter (fun j => ¬ GeraciSimplyRedundant C j)

def GeraciTrivial (C : GeraciBinaryMatrix m n) (j : Fin n) : Prop :=
  ∀ i, C i j = false

private instance (C : GeraciBinaryMatrix m n) (j : Fin n) : Decidable (GeraciTrivial C j) := by
  unfold GeraciTrivial
  infer_instance

def geraciNontrivialIndices (C : GeraciBinaryMatrix m n) : Finset (Fin n) :=
  Finset.univ.filter (fun j => ¬ GeraciTrivial C j)

def GeraciReducedOn (C : GeraciBinaryMatrix m n) (active : Finset (Fin n)) : Prop :=
  ∀ j ∈ active, ¬ GeraciTrivial C j ∧ ¬ GeraciRedundantOn C active j

/-- One deletion, testing redundancy against the current set of columns. -/
def GeraciDeleteRedundant (C : GeraciBinaryMatrix m n) (active next : Finset (Fin n)) : Prop :=
  ∃ j ∈ active, GeraciRedundantOn C active j ∧ next = active.erase j

/-- Remark 2.6's deletion procedure, followed by an enumeration of its survivors. -/
def GeraciIsReduction (C : GeraciBinaryMatrix m n) (f : Fin p ↪ Fin n) : Prop :=
  Relation.ReflTransGen (GeraciDeleteRedundant C) (geraciNontrivialIndices C) (Finset.univ.map f) ∧
    GeraciReducedOn C (Finset.univ.map f)

/-- The displayed equality with the original-column count and a terminal reduction. -/
def wishpool_target_prop : Prop :=
  ∀ (m n p : ℕ) (C : GeraciBinaryMatrix m n) (f : Fin p ↪ Fin n),
    GeraciIsReduction C f →
      geraciBooleanRank C = geraciBooleanRank (geraciProject C f) + (geraciNonSimpleIndices C).card
