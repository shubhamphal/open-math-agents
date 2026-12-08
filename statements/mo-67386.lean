import Mathlib.ModelTheory.Fraisse
import Mathlib.SetTheory.Cardinal.Basic

/-!
# Uncountable Homogeneous Models of Scott Sentences of Countable Homogeneous Structures

Source: https://mathoverflow.net/questions/67386

Let `M` be a countable structure in a countable first-order language `L` that is homogeneous,
meaning that every isomorphism between finitely generated substructures of `M` extends to an
automorphism of `M` (`L.IsUltrahomogeneous M`), and let `φ` be the Scott sentence of `M` in the
infinitary logic `L_{ω₁, ω}`.

This file formalizes both questions posed in the source:
1. If `φ` has an uncountable model, must `φ` have an uncountable homogeneous model?
2. Given an uncountable model `N` of `φ`, must `φ` have a homogeneous model of the same
   cardinality as `N`?
-/

namespace OMA.S_mo_67386

/-- Bounded formulas of the infinitary logic `L_{ω₁, ω}` over a first-order language `L`, closing
atomic formulas under negation/implication, universal quantification over a single variable, and
countable conjunctions (over a fixed finite context of free and bound variables). -/
inductive InfBoundedFormula (L : FirstOrder.Language.{0, 0}) (α : Type) : ℕ → Type
  | falsum {n : ℕ} : InfBoundedFormula L α n
  | equal {n : ℕ} (t₁ t₂ : L.Term (α ⊕ Fin n)) : InfBoundedFormula L α n
  | rel {n l : ℕ} (R : L.Relations l) (ts : Fin l → L.Term (α ⊕ Fin n)) :
      InfBoundedFormula L α n
  | imp {n : ℕ} (φ₁ φ₂ : InfBoundedFormula L α n) : InfBoundedFormula L α n
  | all {n : ℕ} (φ : InfBoundedFormula L α (n + 1)) : InfBoundedFormula L α n
  | iInf {n : ℕ} (φ : ℕ → InfBoundedFormula L α n) : InfBoundedFormula L α n

/-- Sentences of the infinitary logic `L_{ω₁, ω}` (formulas with no free or bound variables). -/
abbrev InfSentence (L : FirstOrder.Language.{0, 0}) : Type :=
  InfBoundedFormula L Empty 0

/-- Tarski satisfaction relation for `L_{ω₁, ω}` bounded formulas in an `L`-structure `M`. -/
def InfBoundedFormula.Realizes {L : FirstOrder.Language.{0, 0}} {M : Type} [L.Structure M]
    {α : Type} : ∀ {n : ℕ}, InfBoundedFormula L α n → (α → M) → (Fin n → M) → Prop
  | _, .falsum, _, _ => False
  | _, .equal t₁ t₂, v, xs =>
      FirstOrder.Language.Term.realize (Sum.elim v xs) t₁ =
        FirstOrder.Language.Term.realize (Sum.elim v xs) t₂
  | _, .rel R ts, v, xs =>
      FirstOrder.Language.Structure.RelMap R
        (fun i => FirstOrder.Language.Term.realize (Sum.elim v xs) (ts i))
  | _, .imp φ₁ φ₂, v, xs => φ₁.Realizes v xs → φ₂.Realizes v xs
  | _, .all φ, v, xs => ∀ x : M, φ.Realizes v (Fin.snoc xs x)
  | _, .iInf φ, v, xs => ∀ i : ℕ, (φ i).Realizes v xs

/-- Satisfaction of an `L_{ω₁, ω}` sentence `φ` in an `L`-structure `M` (`M ⊨ φ`). -/
def InfSentence.Realizes {L : FirstOrder.Language.{0, 0}} (M : Type) [L.Structure M]
    (φ : InfSentence L) : Prop :=
  InfBoundedFormula.Realizes (M := M) φ Empty.elim Fin.elim0

/-- An `L_{ω₁, ω}` sentence `φ` is a Scott sentence of a countable `L`-structure `M` if its
countable models are precisely the countable `L`-structures isomorphic to `M`. -/
def IsScottSentence (L : FirstOrder.Language.{0, 0}) (M : Type) [L.Structure M]
    (φ : InfSentence L) : Prop :=
  ∀ (N : Type) [L.Structure N] [Countable N],
    φ.Realizes N ↔ Nonempty (L.Equiv N M)

/-- Question 1: if the Scott sentence of a countable homogeneous structure has an uncountable
model, must it have an uncountable homogeneous model? -/
def ExistsUncountableHomogeneousModel : Prop :=
  ∀ (L : FirstOrder.Language.{0, 0}) [Countable L.Symbols]
    (M : Type) [L.Structure M] [Nonempty M] [Countable M],
    L.IsUltrahomogeneous M →
    ∀ (φ : InfSentence L), IsScottSentence L M φ →
    (∃ (N : Type) (_ : L.Structure N), ¬ Countable N ∧ φ.Realizes N) →
    ∃ (H : Type) (_ : L.Structure H),
      ¬ Countable H ∧ φ.Realizes H ∧ L.IsUltrahomogeneous H

/-- Question 2: if the Scott sentence of a countable homogeneous structure has an uncountable
model `N`, must it have a homogeneous model of the same cardinality as `N`? -/
def ExistsEquinumerousHomogeneousModel : Prop :=
  ∀ (L : FirstOrder.Language.{0, 0}) [Countable L.Symbols]
    (M : Type) [L.Structure M] [Nonempty M] [Countable M],
    L.IsUltrahomogeneous M →
    ∀ (φ : InfSentence L), IsScottSentence L M φ →
    ∀ (N : Type) [L.Structure N], ¬ Countable N → φ.Realizes N →
    ∃ (H : Type) (_ : L.Structure H),
      φ.Realizes H ∧ L.IsUltrahomogeneous H ∧ Cardinal.mk H = Cardinal.mk N

/-- Combined positive claim for both questions of MathOverflow 67386. -/
theorem main :
    ExistsUncountableHomogeneousModel ∧ ExistsEquinumerousHomogeneousModel := by
  sorry

end OMA.S_mo_67386
