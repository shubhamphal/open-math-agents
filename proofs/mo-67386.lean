import OMAStatements.S_mo_67386
import Mathlib.SetTheory.Cardinal.Continuum

/-!
# Disproof of MathOverflow 67386 (Question 2)

We construct in ZFC a countable purely relational language `cexLang` (with one unary predicate
`P`, one bipartite binary relation `R`, and countably many nested binary equivalence relations
`E_n`), a countable nonempty ultrahomogeneous `cexLang`-structure `CountM`, its explicit
`L_{ω₁, ω}` Scott sentence `scottPhi`, and an uncountable model `LargeN` of `scottPhi` of
cardinality `2 ^ (2 ^ ℵ₀)`, while proving that every ultrahomogeneous model `H` of `scottPhi`
satisfies `#H ≤ 2 ^ ℵ₀ < 2 ^ (2 ^ ℵ₀) = #LargeN`.
-/

namespace MO67386Proof

open Cardinal FirstOrder FirstOrder.Language OMA.S_mo_67386

/-! ## Section 1: Classical Boolean helper and countable relational signature -/

private noncomputable def propBool (P : Prop) : Bool :=
  @ite Bool P (Classical.propDecidable P) true false

private lemma propBool_eq_true (P : Prop) : propBool P = true ↔ P := by
  unfold propBool
  by_cases h : P <;> simp [h]

private def CexRel : ℕ → Type
  | 1 => PUnit
  | 2 => Option ℕ
  | _ => Empty

private def cexLang : Language.{0, 0} where
  Functions := fun _ => Empty
  Relations := CexRel

private instance instCountableCexRel (l : ℕ) : Countable (cexLang.Relations l) := by
  cases l with
  | zero => change Countable Empty; infer_instance
  | succ l =>
    cases l with
    | zero => change Countable PUnit; infer_instance
    | succ l =>
      cases l with
      | zero => change Countable (Option ℕ); infer_instance
      | succ l => change Countable Empty; infer_instance

private instance instCountableCexFunc (l : ℕ) : Countable (cexLang.Functions l) := by
  change Countable Empty
  infer_instance

private instance instCountableCexSymbols : Countable cexLang.Symbols := by
  unfold Language.Symbols
  infer_instance

private def pSym : cexLang.Relations 1 := PUnit.unit
private def rSym : cexLang.Relations 2 := none
private def eSym (n : ℕ) : cexLang.Relations 2 := some n

private def isP {H : Type} [cexLang.Structure H] (x : H) : Prop :=
  Structure.RelMap (L := cexLang) (n := 1) pSym ![x]

private def isQ {H : Type} [cexLang.Structure H] (x : H) : Prop :=
  ¬ isP x

private def relR {H : Type} [cexLang.Structure H] (x u : H) : Prop :=
  Structure.RelMap (L := cexLang) (n := 2) rSym ![x, u]

private def relE {H : Type} [cexLang.Structure H] (n : ℕ) (u v : H) : Prop :=
  Structure.RelMap (L := cexLang) (n := 2) (eSym n) ![u, v]

private lemma rel1_iff {H : Type} [cexLang.Structure H] (r : cexLang.Relations 1)
    (ts : Fin 1 → H) :
    Structure.RelMap (L := cexLang) r ts ↔ isP (ts 0) := by
  cases r
  have hts : ts = ![ts 0] := by
    ext i
    rw [Fin.eq_zero i]; rfl
  rw [hts]
  rfl

private lemma rel2_none_iff {H : Type} [cexLang.Structure H] (ts : Fin 2 → H) :
    Structure.RelMap (L := cexLang) (n := 2) rSym ts ↔ relR (ts 0) (ts 1) := by
  have hts : ts = ![ts 0, ts 1] := by
    ext i
    rcases i with ⟨_ | _ | i, hi⟩ <;> first | rfl | omega
  rw [hts]
  rfl

private lemma rel2_some_iff {H : Type} [cexLang.Structure H] (n : ℕ) (ts : Fin 2 → H) :
    Structure.RelMap (L := cexLang) (n := 2) (eSym n) ts ↔ relE n (ts 0) (ts 1) := by
  have hts : ts = ![ts 0, ts 1] := by
    ext i
    rcases i with ⟨_ | _ | i, hi⟩ <;> first | rfl | omega
  rw [hts]
  rfl

/-! ## Section 2: Axiomatization of models and explicit Scott sentence -/

private structure GoodModel (H : Type) [cexLang.Structure H] : Prop where
  p_nonempty : ∃ x : H, isP x
  q_nonempty : ∃ u : H, isQ u
  r_dom : ∀ x u : H, relR x u → isP x ∧ isQ u
  e_dom : ∀ (n : ℕ) (u v : H), relE n u v → isQ u ∧ isQ v
  e_refl : ∀ (n : ℕ) (u : H), isQ u → relE n u u
  e_symm : ∀ (n : ℕ) (u v : H), relE n u v → relE n v u
  e_trans : ∀ (n : ℕ) (u v w : H), relE n u v → relE n v w → relE n u w
  e_zero : ∀ u v : H, isQ u → isQ v → relE 0 u v
  e_mono : ∀ (n : ℕ) (u v : H), relE (n + 1) u v → relE n u v
  e_sep : ∀ u v : H, isQ u → isQ v → (∀ n : ℕ, relE n u v) → u = v
  e_split : ∀ (n : ℕ) (u : H), isQ u → ∃ v : H, isQ v ∧ relE n u v ∧ ¬ relE (n + 1) u v
  e_atMostTwo : ∀ (n : ℕ) (u v w : H), relE n u v → relE n u w →
      relE (n + 1) u v ∨ relE (n + 1) u w ∨ relE (n + 1) v w
  p_ext : ∀ (k m l : ℕ) (uPos : Fin k → H) (uNeg : Fin m → H) (xAvoid : Fin l → H),
      (∀ i, isQ (uPos i)) → (∀ j, isQ (uNeg j)) → (∀ i j, uPos i ≠ uNeg j) →
      ∃ x : H, isP x ∧ (∀ i, relR x (uPos i)) ∧ (∀ j, ¬ relR x (uNeg j)) ∧
        (∀ t, x ≠ xAvoid t)
  q_ext : ∀ (n k m l : ℕ) (u₀ : H) (xPos : Fin k → H) (xNeg : Fin m → H)
      (uAvoid : Fin l → H),
      isQ u₀ → (∀ i, isP (xPos i)) → (∀ j, isP (xNeg j)) → (∀ i j, xPos i ≠ xNeg j) →
      ∃ u : H, isQ u ∧ relE n u u₀ ∧ (∀ i, relR (xPos i) u) ∧
        (∀ j, ¬ relR (xNeg j) u) ∧ (∀ t, u ≠ uAvoid t)

private lemma GoodModel.e_mono_le {H : Type} [cexLang.Structure H] (hH : GoodModel H)
    {k m : ℕ} (hkm : k ≤ m) {u v : H} (h : relE m u v) : relE k u v := by
  induction hkm with
  | refl => exact h
  | @step m' _ ih => exact ih (hH.e_mono m' u v h)

private lemma GoodModel.p_ext_finset {H : Type} [cexLang.Structure H] (hH : GoodModel H)
    (uPos uNeg xAvoid : Finset H)
    (hPos : ∀ u ∈ uPos, isQ u) (hNeg : ∀ u ∈ uNeg, isQ u) (hDisj : Disjoint uPos uNeg) :
    ∃ x : H, isP x ∧ (∀ u ∈ uPos, relR x u) ∧ (∀ u ∈ uNeg, ¬ relR x u) ∧
      x ∉ xAvoid := by
  classical
  let ePos := uPos.equivFin.symm
  let eNeg := uNeg.equivFin.symm
  let eAv := xAvoid.equivFin.symm
  obtain ⟨x, hxP, hxPos, hxNeg, hxAv⟩ := hH.p_ext uPos.card uNeg.card xAvoid.card
    (fun i => (ePos i).1) (fun j => (eNeg j).1) (fun t => (eAv t).1)
    (fun i => hPos _ (ePos i).2) (fun j => hNeg _ (eNeg j).2)
    (fun i j hij => Finset.disjoint_left.mp hDisj (ePos i).2 (hij ▸ (eNeg j).2))
  refine ⟨x, hxP, ?_, ?_, ?_⟩
  · intro u hu
    have h := hxPos (uPos.equivFin ⟨u, hu⟩)
    simpa [ePos] using h
  · intro u hu
    have h := hxNeg (uNeg.equivFin ⟨u, hu⟩)
    simpa [eNeg] using h
  · intro hx
    have h := hxAv (xAvoid.equivFin ⟨x, hx⟩)
    simp [eAv] at h

private lemma GoodModel.q_ext_finset {H : Type} [cexLang.Structure H] (hH : GoodModel H)
    (n : ℕ) (u₀ : H) (xPos xNeg uAvoid : Finset H)
    (hu₀ : isQ u₀) (hPos : ∀ x ∈ xPos, isP x) (hNeg : ∀ x ∈ xNeg, isP x)
    (hDisj : Disjoint xPos xNeg) :
    ∃ u : H, isQ u ∧ relE n u u₀ ∧ (∀ x ∈ xPos, relR x u) ∧
      (∀ x ∈ xNeg, ¬ relR x u) ∧ u ∉ uAvoid := by
  classical
  let ePos := xPos.equivFin.symm
  let eNeg := xNeg.equivFin.symm
  let eAv := uAvoid.equivFin.symm
  obtain ⟨u, huQ, huE, huPos, huNeg, huAv⟩ := hH.q_ext n xPos.card xNeg.card uAvoid.card u₀
    (fun i => (ePos i).1) (fun j => (eNeg j).1) (fun t => (eAv t).1)
    hu₀ (fun i => hPos _ (ePos i).2) (fun j => hNeg _ (eNeg j).2)
    (fun i j hij => Finset.disjoint_left.mp hDisj (ePos i).2 (hij ▸ (eNeg j).2))
  refine ⟨u, huQ, huE, ?_, ?_, ?_⟩
  · intro x hx
    have h := huPos (xPos.equivFin ⟨x, hx⟩)
    simpa [ePos] using h
  · intro x hx
    have h := huNeg (xNeg.equivFin ⟨x, hx⟩)
    simpa [eNeg] using h
  · intro hu
    have h := huAv (uAvoid.equivFin ⟨u, hu⟩)
    simp [eAv] at h

private abbrev BForm (n : ℕ) : Type := InfBoundedFormula cexLang Empty n

private def bNot {n : ℕ} (φ : BForm n) : BForm n := .imp φ .falsum
private def bTop {n : ℕ} : BForm n := .imp .falsum .falsum
private def bAnd {n : ℕ} (φ ψ : BForm n) : BForm n := bNot (.imp φ (bNot ψ))
private def bOr {n : ℕ} (φ ψ : BForm n) : BForm n := .imp (bNot φ) ψ
private def bEx {n : ℕ} (φ : BForm (n + 1)) : BForm n := bNot (.all (bNot φ))
private def bVar {n : ℕ} (i : Fin n) : cexLang.Term (Empty ⊕ Fin n) := .var (Sum.inr i)
private def bEq {n : ℕ} (i j : Fin n) : BForm n := .equal (bVar i) (bVar j)
private def bP {n : ℕ} (i : Fin n) : BForm n :=
  .rel (l := 1) pSym ![bVar i]
private def bQ {n : ℕ} (i : Fin n) : BForm n := bNot (bP i)
private def bR {n : ℕ} (i j : Fin n) : BForm n :=
  .rel (l := 2) rSym ![bVar i, bVar j]
private def bE {n : ℕ} (m : ℕ) (i j : Fin n) : BForm n :=
  .rel (l := 2) (eSym m) ![bVar i, bVar j]

private def bFinConj {n : ℕ} : ∀ {k : ℕ}, (Fin k → BForm n) → BForm n
  | 0, _ => bTop
  | _ + 1, fs => bAnd (fs 0) (bFinConj (fun i => fs i.succ))

private def bListConj {n : ℕ} : List (BForm n) → BForm n
  | [] => bTop
  | φ :: φs => bAnd φ (bListConj φs)

private lemma rel_bNot {H : Type} [cexLang.Structure H] {n : ℕ} (φ : BForm n) (xs : Fin n → H) :
    (bNot φ).Realizes Empty.elim xs ↔ ¬ φ.Realizes Empty.elim xs := Iff.rfl

private lemma rel_bTop {H : Type} [cexLang.Structure H] {n : ℕ} (xs : Fin n → H) :
    (bTop : BForm n).Realizes Empty.elim xs ↔ True :=
  ⟨fun _ => trivial, fun _ h => h⟩

private lemma rel_bAnd {H : Type} [cexLang.Structure H] {n : ℕ} (φ ψ : BForm n) (xs : Fin n → H) :
    (bAnd φ ψ).Realizes Empty.elim xs ↔
      φ.Realizes Empty.elim xs ∧ ψ.Realizes Empty.elim xs := by
  change ((φ.Realizes Empty.elim xs → ψ.Realizes Empty.elim xs → False) → False) ↔ _
  exact ⟨fun h => Classical.byContradiction fun hn => h (fun hp hq => hn ⟨hp, hq⟩),
    fun ⟨hp, hq⟩ h => h hp hq⟩

private lemma rel_bOr {H : Type} [cexLang.Structure H] {n : ℕ} (φ ψ : BForm n) (xs : Fin n → H) :
    (bOr φ ψ).Realizes Empty.elim xs ↔
      φ.Realizes Empty.elim xs ∨ ψ.Realizes Empty.elim xs := by
  change ((φ.Realizes Empty.elim xs → False) → ψ.Realizes Empty.elim xs) ↔ _
  exact ⟨fun h => (Classical.em _).elim Or.inl (fun hnp => Or.inr (h hnp)),
    fun h hnp => h.elim (fun hp => (hnp hp).elim) id⟩

private lemma rel_bEx {H : Type} [cexLang.Structure H] {n : ℕ} (φ : BForm (n + 1))
    (xs : Fin n → H) :
    (bEx φ).Realizes Empty.elim xs ↔ ∃ x : H, φ.Realizes Empty.elim (Fin.snoc xs x) := by
  change ((∀ x : H, φ.Realizes Empty.elim (Fin.snoc xs x) → False) → False) ↔ _
  exact ⟨fun h => Classical.byContradiction fun hn => h (fun x hx => hn ⟨x, hx⟩),
    fun ⟨x, hx⟩ h => h x hx⟩

private lemma rel_bEq {H : Type} [cexLang.Structure H] {n : ℕ} (i j : Fin n) (xs : Fin n → H) :
    (bEq i j).Realizes Empty.elim xs ↔ xs i = xs j := Iff.rfl

private lemma rel_bP {H : Type} [cexLang.Structure H] {n : ℕ} (i : Fin n) (xs : Fin n → H) :
    (bP i).Realizes Empty.elim xs ↔ isP (xs i) := by
  simp only [bP, bVar, InfBoundedFormula.Realizes, isP]
  exact Iff.of_eq (congrArg (Structure.RelMap (L := cexLang) (n := 1) pSym)
    (funext fun k => by rw [Fin.eq_zero k]; rfl))

private lemma rel_bQ {H : Type} [cexLang.Structure H] {n : ℕ} (i : Fin n) (xs : Fin n → H) :
    (bQ i).Realizes Empty.elim xs ↔ isQ (xs i) := by
  simp only [bQ, rel_bNot, rel_bP, isQ]

private lemma rel_bR {H : Type} [cexLang.Structure H] {n : ℕ} (i j : Fin n) (xs : Fin n → H) :
    (bR i j).Realizes Empty.elim xs ↔ relR (xs i) (xs j) := by
  simp only [bR, bVar, InfBoundedFormula.Realizes, relR]
  refine Iff.of_eq (congrArg (Structure.RelMap (L := cexLang) (n := 2) rSym) (funext fun k => ?_))
  rcases k with ⟨_ | _ | k, hk⟩
  · rfl
  · rfl
  · omega

private lemma rel_bE {H : Type} [cexLang.Structure H] {n : ℕ} (m : ℕ) (i j : Fin n)
    (xs : Fin n → H) :
    (bE m i j).Realizes Empty.elim xs ↔ relE m (xs i) (xs j) := by
  simp only [bE, bVar, InfBoundedFormula.Realizes, relE]
  refine Iff.of_eq (congrArg (Structure.RelMap (L := cexLang) (n := 2) (eSym m))
    (funext fun k => ?_))
  rcases k with ⟨_ | _ | k, hk⟩
  · rfl
  · rfl
  · omega

private lemma rel_bFinConj {H : Type} [cexLang.Structure H] {n : ℕ} :
    ∀ {k : ℕ} (fs : Fin k → BForm n) (xs : Fin n → H),
      (bFinConj fs).Realizes Empty.elim xs ↔
        ∀ i : Fin k, (fs i).Realizes Empty.elim xs
  | 0, _, _ => by
    simp only [bFinConj, rel_bTop]
    exact ⟨fun _ i => i.elim0, fun _ => trivial⟩
  | _ + 1, fs, xs => by
    simp only [bFinConj, rel_bAnd, rel_bFinConj]
    exact ⟨fun ⟨h0, hs⟩ i => Fin.cases h0 hs i, fun h => ⟨h 0, fun i => h i.succ⟩⟩

private lemma rel_bListConj {H : Type} [cexLang.Structure H] {n : ℕ} :
    ∀ (φs : List (BForm n)) (xs : Fin n → H),
      (bListConj φs).Realizes Empty.elim xs ↔
        ∀ φ ∈ φs, φ.Realizes Empty.elim xs
  | [], _ => by simp [bListConj, rel_bTop]
  | φ :: φs, xs => by
    simp only [bListConj, rel_bAnd, rel_bListConj, List.mem_cons, forall_eq_or_imp]

private def bAll0 : ∀ (k : ℕ), BForm k → InfSentence cexLang
  | 0, φ => φ
  | k + 1, φ => bAll0 k (.all φ)

private lemma rel_bAll0 {H : Type} [cexLang.Structure H] :
    ∀ (k : ℕ) (φ : BForm k),
      (bAll0 k φ).Realizes H ↔ ∀ ys : Fin k → H, φ.Realizes Empty.elim ys
  | 0, φ => by
    simp only [InfSentence.Realizes, bAll0]
    refine ⟨fun h ys => ?_, fun h => h Fin.elim0⟩
    have heq : ys = Fin.elim0 := by ext i; exact i.elim0
    rwa [heq]
  | k + 1, φ => by
    simp only [bAll0, rel_bAll0 k, InfBoundedFormula.Realizes]
    constructor
    · intro h ys
      have heq : Fin.snoc (Fin.init ys) (ys (Fin.last k)) = ys := Fin.snoc_init_self ys
      simpa only [heq] using h (Fin.init ys) (ys (Fin.last k))
    · intro h zs x
      exact h (Fin.snoc zs x)

private def sentPExtOne (k m l : ℕ) : InfSentence cexLang :=
  let N := k + m + l
  let iPos (i : Fin k) : Fin N := ⟨i.1, by omega⟩
  let iNeg (j : Fin m) : Fin N := ⟨k + j.1, by omega⟩
  let iAv (t : Fin l) : Fin N := ⟨k + m + t.1, by omega⟩
  let iX : Fin (N + 1) := Fin.last N
  let hypPos : BForm N := bFinConj (fun i => bQ (iPos i))
  let hypNeg : BForm N := bFinConj (fun j => bQ (iNeg j))
  let hypDisj : BForm N :=
    bFinConj (fun i => bFinConj (fun j => bNot (bEq (iPos i) (iNeg j))))
  let concl : BForm N :=
    bEx (bAnd (bP iX)
      (bAnd (bFinConj (fun i => bR iX (iPos i).castSucc))
        (bAnd (bFinConj (fun j => bNot (bR iX (iNeg j).castSucc)))
          (bFinConj (fun t => bNot (bEq iX (iAv t).castSucc))))))
  bAll0 N (.imp hypPos (.imp hypNeg (.imp hypDisj concl)))

private lemma rel_sentPExtOne {H : Type} [cexLang.Structure H] (k m l : ℕ) :
    (sentPExtOne k m l).Realizes H ↔
      ∀ (uPos : Fin k → H) (uNeg : Fin m → H) (xAvoid : Fin l → H),
        (∀ i, isQ (uPos i)) → (∀ j, isQ (uNeg j)) → (∀ i j, uPos i ≠ uNeg j) →
        ∃ x : H, isP x ∧ (∀ i, relR x (uPos i)) ∧ (∀ j, ¬ relR x (uNeg j)) ∧
          (∀ t, x ≠ xAvoid t) := by
  simp only [sentPExtOne, rel_bAll0, InfBoundedFormula.Realizes,
    rel_bFinConj, rel_bQ, rel_bNot, rel_bEq, rel_bEx, rel_bAnd, rel_bP, rel_bR,
    Fin.snoc_last, Fin.snoc_castSucc]
  constructor
  · intro h uPos uNeg xAvoid hPos hNeg hDisj
    let ys : Fin (k + m + l) → H := fun idx =>
      if h1 : idx.1 < k then uPos ⟨idx.1, h1⟩
      else if h2 : idx.1 < k + m then uNeg ⟨idx.1 - k, by omega⟩
      else xAvoid ⟨idx.1 - (k + m), by omega⟩
    have hP' : ∀ i : Fin k, ys ⟨i.1, by omega⟩ = uPos i := by
      intro i; simp [ys, i.2]
    have hN' : ∀ j : Fin m, ys ⟨k + j.1, by omega⟩ = uNeg j := by
      intro j
      have h1 : ¬ k + j.1 < k := by omega
      have h2 : k + j.1 < k + m := by omega
      simp [ys, h1, h2]
    have hA' : ∀ t : Fin l, ys ⟨k + m + t.1, by omega⟩ = xAvoid t := by
      intro t
      have h1 : ¬ k + m + t.1 < k := by omega
      have h2 : ¬ k + m + t.1 < k + m := by omega
      simp [ys, h1, h2]
    have res := h ys (fun i => (hP' i).symm ▸ hPos i) (fun j => (hN' j).symm ▸ hNeg j)
      (fun i j => by rw [hP' i, hN' j]; exact hDisj i j)
    simpa only [hP', hN', hA'] using res
  · intro h ys hPos hNeg hDisj
    exact h (fun i => ys ⟨i.1, by omega⟩) (fun j => ys ⟨k + j.1, by omega⟩)
      (fun t => ys ⟨k + m + t.1, by omega⟩) hPos hNeg hDisj

private def sentQExtOne (n k m l : ℕ) : InfSentence cexLang :=
  let N := 1 + k + m + l
  let iU0 : Fin N := ⟨0, by omega⟩
  let iPos (i : Fin k) : Fin N := ⟨1 + i.1, by omega⟩
  let iNeg (j : Fin m) : Fin N := ⟨1 + k + j.1, by omega⟩
  let iAv (t : Fin l) : Fin N := ⟨1 + k + m + t.1, by omega⟩
  let iU : Fin (N + 1) := Fin.last N
  let hypPos : BForm N := bFinConj (fun i => bP (iPos i))
  let hypNeg : BForm N := bFinConj (fun j => bP (iNeg j))
  let hypDisj : BForm N :=
    bFinConj (fun i => bFinConj (fun j => bNot (bEq (iPos i) (iNeg j))))
  let concl : BForm N :=
    bEx (bAnd (bQ iU)
      (bAnd (bE n iU iU0.castSucc)
        (bAnd (bFinConj (fun i => bR (iPos i).castSucc iU))
          (bAnd (bFinConj (fun j => bNot (bR (iNeg j).castSucc iU)))
            (bFinConj (fun t => bNot (bEq iU (iAv t).castSucc)))))))
  bAll0 N (.imp (bQ iU0) (.imp hypPos (.imp hypNeg (.imp hypDisj concl))))

private lemma rel_sentQExtOne {H : Type} [cexLang.Structure H] (n k m l : ℕ) :
    (sentQExtOne n k m l).Realizes H ↔
      ∀ (u₀ : H) (xPos : Fin k → H) (xNeg : Fin m → H) (uAvoid : Fin l → H),
        isQ u₀ → (∀ i, isP (xPos i)) → (∀ j, isP (xNeg j)) → (∀ i j, xPos i ≠ xNeg j) →
        ∃ u : H, isQ u ∧ relE n u u₀ ∧ (∀ i, relR (xPos i) u) ∧
          (∀ j, ¬ relR (xNeg j) u) ∧ (∀ t, u ≠ uAvoid t) := by
  simp only [sentQExtOne, rel_bAll0, InfBoundedFormula.Realizes,
    rel_bFinConj, rel_bP, rel_bQ, rel_bNot, rel_bEq, rel_bEx, rel_bAnd, rel_bR, rel_bE,
    Fin.snoc_last, Fin.snoc_castSucc]
  constructor
  · intro h u₀ xPos xNeg uAvoid hu₀ hPos hNeg hDisj
    let ys : Fin (1 + k + m + l) → H := fun idx =>
      if h0 : idx.1 = 0 then u₀
      else if h1 : idx.1 < 1 + k then xPos ⟨idx.1 - 1, by omega⟩
      else if h2 : idx.1 < 1 + k + m then xNeg ⟨idx.1 - (1 + k), by omega⟩
      else uAvoid ⟨idx.1 - (1 + k + m), by omega⟩
    have h0' : ys ⟨0, by omega⟩ = u₀ := by simp [ys]
    have hP' : ∀ i : Fin k, ys ⟨1 + i.1, by omega⟩ = xPos i := by
      intro i
      have h1 : 1 + i.1 < 1 + k := by omega
      simp [ys, h1]
    have hN' : ∀ j : Fin m, ys ⟨1 + k + j.1, by omega⟩ = xNeg j := by
      intro j
      have h1 : ¬ 1 + k + j.1 < 1 + k := by omega
      have h2 : 1 + k + j.1 < 1 + k + m := by omega
      simp [ys, h1, h2]
    have hA' : ∀ t : Fin l, ys ⟨1 + k + m + t.1, by omega⟩ = uAvoid t := by
      intro t
      have h1 : ¬ 1 + k + m + t.1 < 1 + k := by omega
      have h2 : ¬ 1 + k + m + t.1 < 1 + k + m := by omega
      simp [ys, h1, h2]
    have res := h ys (h0'.symm ▸ hu₀) (fun i => (hP' i).symm ▸ hPos i)
      (fun j => (hN' j).symm ▸ hNeg j)
      (fun i j => by rw [hP' i, hN' j]; exact hDisj i j)
    simpa only [h0', hP', hN', hA'] using res
  · intro h ys hu₀ hPos hNeg hDisj
    exact h (ys ⟨0, by omega⟩) (fun i => ys ⟨1 + i.1, by omega⟩)
      (fun j => ys ⟨1 + k + j.1, by omega⟩) (fun t => ys ⟨1 + k + m + t.1, by omega⟩)
      hu₀ hPos hNeg hDisj

private def dec3 (c : ℕ) : ℕ × ℕ × ℕ :=
  (c.unpair.1, c.unpair.2.unpair.1, c.unpair.2.unpair.2)

private def scottPhi : InfSentence cexLang :=
  bListConj
    [ bEx (bP 0)
    , bEx (bQ 0)
    , .all (.all (.imp (bR 0 1) (bAnd (bP 0) (bQ 1))))
    , .iInf (fun n => .all (.all (.imp (bE n 0 1) (bAnd (bQ 0) (bQ 1)))))
    , .iInf (fun n => .all (.imp (bQ 0) (bE n 0 0)))
    , .iInf (fun n => .all (.all (.imp (bE n 0 1) (bE n 1 0))))
    , .iInf (fun n => .all (.all (.all (.imp (bE n 0 1) (.imp (bE n 1 2) (bE n 0 2))))))
    , .all (.all (.imp (bQ 0) (.imp (bQ 1) (bE 0 0 1))))
    , .iInf (fun n => .all (.all (.imp (bE (n + 1) 0 1) (bE n 0 1))))
    , .all (.all (.imp (bQ 0) (.imp (bQ 1)
        (.imp (.iInf (fun n => bE n 0 1)) (bEq 0 1)))))
    , .iInf (fun n => .all (.imp (bQ 0)
        (bEx (bAnd (bQ 1) (bAnd (bE n 0 1) (bNot (bE (n + 1) 0 1)))))))
    , .iInf (fun n => .all (.all (.all (.imp (bE n 0 1) (.imp (bE n 0 2)
        (bOr (bE (n + 1) 0 1) (bOr (bE (n + 1) 0 2) (bE (n + 1) 1 2))))))))
    , .iInf (fun k => .iInf (fun m => .iInf (fun l => sentPExtOne k m l)))
    , .iInf (fun n => .iInf (fun k => .iInf (fun m => .iInf (fun l =>
        sentQExtOne n k m l)))) ]

private lemma realizes_scottPhi (H : Type) [cexLang.Structure H] :
    scottPhi.Realizes H ↔ GoodModel H := by
  simp only [scottPhi, InfSentence.Realizes, rel_bListConj, List.forall_mem_cons,
    List.not_mem_nil, false_implies]
  have s1 : ∀ x : H, (Fin.snoc (Fin.elim0 : Fin 0 → H) x : Fin 1 → H) 0 = x := by
    intro x; simp [Fin.snoc]
  have s20 : ∀ x y : H,
      (Fin.snoc (Fin.snoc (Fin.elim0 : Fin 0 → H) x : Fin 1 → H) y : Fin 2 → H) 0 = x := by
    intro x y; simp [Fin.snoc]
  have s21 : ∀ x y : H,
      (Fin.snoc (Fin.snoc (Fin.elim0 : Fin 0 → H) x : Fin 1 → H) y : Fin 2 → H) 1 = y := by
    intro x y; simp [Fin.snoc]
  have s30 : ∀ x y z : H,
      (Fin.snoc (Fin.snoc (Fin.snoc (Fin.elim0 : Fin 0 → H) x : Fin 1 → H) y : Fin 2 → H) z :
        Fin 3 → H) 0 = x := by
    intro x y z; simp [Fin.snoc]
  have s31 : ∀ x y z : H,
      (Fin.snoc (Fin.snoc (Fin.snoc (Fin.elim0 : Fin 0 → H) x : Fin 1 → H) y : Fin 2 → H) z :
        Fin 3 → H) 1 = y := by
    intro x y z; simp [Fin.snoc]
  have s32 : ∀ x y z : H,
      (Fin.snoc (Fin.snoc (Fin.snoc (Fin.elim0 : Fin 0 → H) x : Fin 1 → H) y : Fin 2 → H) z :
        Fin 3 → H) 2 = z := by
    intro x y z; simp [Fin.snoc]
  have hpext : ∀ k m l : ℕ,
      InfBoundedFormula.Realizes (M := H) (sentPExtOne k m l) Empty.elim Fin.elim0 ↔
        ∀ (uPos : Fin k → H) (uNeg : Fin m → H) (xAvoid : Fin l → H),
          (∀ i, isQ (uPos i)) → (∀ j, isQ (uNeg j)) → (∀ i j, uPos i ≠ uNeg j) →
          ∃ x : H, isP x ∧ (∀ i, relR x (uPos i)) ∧ (∀ j, ¬ relR x (uNeg j)) ∧
            (∀ t, x ≠ xAvoid t) := rel_sentPExtOne (H := H)
  have hqext : ∀ n k m l : ℕ,
      InfBoundedFormula.Realizes (M := H) (sentQExtOne n k m l) Empty.elim Fin.elim0 ↔
        ∀ (u₀ : H) (xPos : Fin k → H) (xNeg : Fin m → H) (uAvoid : Fin l → H),
          isQ u₀ → (∀ i, isP (xPos i)) → (∀ j, isP (xNeg j)) → (∀ i j, xPos i ≠ xNeg j) →
          ∃ u : H, isQ u ∧ relE n u u₀ ∧ (∀ i, relR (xPos i) u) ∧
            (∀ j, ¬ relR (xNeg j) u) ∧ (∀ t, u ≠ uAvoid t) := rel_sentQExtOne (H := H)
  simp only [InfBoundedFormula.Realizes, hpext, hqext, rel_bEx, rel_bP, rel_bQ, rel_bR, rel_bE,
    rel_bAnd, rel_bOr, rel_bNot, rel_bEq, s1, s20, s21, s30, s31, s32]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, _⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩
  · intro h
    exact ⟨h.p_nonempty, h.q_nonempty, h.r_dom, h.e_dom, h.e_refl, h.e_symm, h.e_trans,
      h.e_zero, h.e_mono, h.e_sep, h.e_split, h.e_atMostTwo, h.p_ext, h.q_ext, fun _ => trivial⟩

private lemma realizes_of_equiv {H₁ H₂ : Type} [cexLang.Structure H₁] [cexLang.Structure H₂]
    (e : H₁ ≃[cexLang] H₂) :
    ∀ {n : ℕ} (φ : BForm n) (xs : Fin n → H₁),
      φ.Realizes Empty.elim xs ↔ φ.Realizes Empty.elim (e ∘ xs)
  | _, .falsum, _ => Iff.rfl
  | _, .equal t₁ t₂, xs => by
    cases t₁ with
    | var v =>
      rcases v with v | i
      · exact v.elim
      · cases t₂ with
        | var w =>
          rcases w with w | j
          · exact w.elim
          · exact e.injective.eq_iff.symm
        | func f _ => exact f.elim
    | func f _ => exact f.elim
  | _, .rel (l := l) R ts, xs => by
    have hts : ∀ a : Fin l, ∃ i : Fin _, ts a = .var (Sum.inr i) := by
      intro a
      cases h : ts a with
      | var v =>
        rcases v with v | i
        · exact v.elim
        · exact ⟨i, rfl⟩
      | func f _ => exact f.elim
    have hcomp : (fun a => Term.realize (Sum.elim Empty.elim (e ∘ xs)) (ts a)) =
        e ∘ (fun a => Term.realize (L := cexLang) (Sum.elim Empty.elim xs) (ts a)) := by
      ext a
      obtain ⟨i, hi⟩ := hts a
      simp [hi]
    simp only [InfBoundedFormula.Realizes, hcomp, e.map_rel]
  | _, .imp φ₁ φ₂, xs =>
    imp_congr (realizes_of_equiv e φ₁ xs) (realizes_of_equiv e φ₂ xs)
  | _, .all φ, xs => by
    simp only [InfBoundedFormula.Realizes]
    constructor
    · intro h y
      have hsnoc : e ∘ Fin.snoc xs (e.symm y) = Fin.snoc (e ∘ xs) y := by
        ext i
        refine Fin.lastCases ?_ ?_ i
        · simp
        · intro j; simp
      simpa [hsnoc] using (realizes_of_equiv e φ (Fin.snoc xs (e.symm y))).mp (h (e.symm y))
    · intro h x
      have hsnoc : e ∘ Fin.snoc xs x = Fin.snoc (e ∘ xs) (e x) := by
        ext i
        refine Fin.lastCases ?_ ?_ i
        · simp
        · intro j; simp
      exact (realizes_of_equiv e φ (Fin.snoc xs x)).mpr (hsnoc.symm ▸ h (e x))
  | _, .iInf φ, xs =>
    forall_congr' (fun i => realizes_of_equiv e (φ i) xs)

/-! ## Section 3: Cantor back-and-forth for countable models of `GoodModel` -/

private structure FinPartIso (H₁ H₂ : Type) [cexLang.Structure H₁]
    [cexLang.Structure H₂] where
  dom : Finset H₁
  toFun : H₁ → H₂
  injOn : Set.InjOn toFun (dom : Set H₁)
  map_p : ∀ a ∈ dom, isP (toFun a) ↔ isP a
  map_r : ∀ a ∈ dom, ∀ b ∈ dom, relR (toFun a) (toFun b) ↔ relR a b
  map_e : ∀ (n : ℕ), ∀ a ∈ dom, ∀ b ∈ dom, relE n (toFun a) (toFun b) ↔ relE n a b

private lemma FinPartIso.map_q {H₁ H₂ : Type} [cexLang.Structure H₁] [cexLang.Structure H₂]
    (p : FinPartIso H₁ H₂) {a : H₁} (ha : a ∈ p.dom) : isQ (p.toFun a) ↔ isQ a :=
  not_congr (p.map_p a ha)

private lemma FinPartIso.exists_forth {H₁ H₂ : Type} [cexLang.Structure H₁]
    [cexLang.Structure H₂] (h₁ : GoodModel H₁) (h₂ : GoodModel H₂)
    (p : FinPartIso H₁ H₂) (a₀ : H₁) :
    ∃ q : FinPartIso H₁ H₂, p.dom ⊆ q.dom ∧ a₀ ∈ q.dom ∧
      ∀ a ∈ p.dom, q.toFun a = p.toFun a := by
  classical
  by_cases hmem : a₀ ∈ p.dom
  · exact ⟨p, Finset.Subset.refl _, hmem, fun _ _ => rfl⟩
  · by_cases haP : isP a₀
    · let qDom := p.dom.filter (fun u => isQ u)
      let uPos := (qDom.filter (fun u => relR a₀ u)).image p.toFun
      let uNeg := (qDom.filter (fun u => ¬ relR a₀ u)).image p.toFun
      let xAv := p.dom.image p.toFun
      have hPosQ : ∀ v ∈ uPos, isQ v := by
        intro v hv
        rcases Finset.mem_image.mp hv with ⟨u, hu, rfl⟩
        have hu' := (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1)
        exact (p.map_q hu'.1).mpr hu'.2
      have hNegQ : ∀ v ∈ uNeg, isQ v := by
        intro v hv
        rcases Finset.mem_image.mp hv with ⟨u, hu, rfl⟩
        have hu' := (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1)
        exact (p.map_q hu'.1).mpr hu'.2
      have hDisj : Disjoint uPos uNeg := by
        rw [Finset.disjoint_left]
        intro v hv1 hv2
        rcases Finset.mem_image.mp hv1 with ⟨u₁, hu₁, rfl⟩
        rcases Finset.mem_image.mp hv2 with ⟨u₂, hu₂, heq⟩
        have h1 := Finset.mem_filter.mp hu₁
        have h2 := Finset.mem_filter.mp hu₂
        have hd1 : u₁ ∈ p.dom := (Finset.mem_filter.mp h1.1).1
        have hd2 : u₂ ∈ p.dom := (Finset.mem_filter.mp h2.1).1
        have hu12 : u₁ = u₂ := p.injOn hd1 hd2 heq.symm
        exact h2.2 (hu12 ▸ h1.2)
      have hex := h₂.p_ext_finset uPos uNeg xAv hPosQ hNegQ hDisj
      let b₀ : H₂ := Classical.choose hex
      have hb₀ := Classical.choose_spec hex
      rcases hb₀ with ⟨hbP, hbPos, hbNeg, hbAv⟩
      let f' : H₁ → H₂ := Function.update p.toFun a₀ b₀
      have hf_old : ∀ a ∈ p.dom, f' a = p.toFun a := by
        intro a ha
        exact Function.update_of_ne (fun h : _ = a₀ => hmem (h ▸ ha)) b₀ p.toFun
      have hf_new : f' a₀ = b₀ := Function.update_self a₀ b₀ p.toFun
      refine ⟨{
        dom := insert a₀ p.dom
        toFun := f'
        injOn := by
          intro x hx y hy hxy
          rcases Finset.mem_insert.mp hx with rfl | hx' <;>
            rcases Finset.mem_insert.mp hy with rfl | hy'
          · rfl
          · rw [hf_new, hf_old y hy'] at hxy
            exact (hbAv (Finset.mem_image.mpr ⟨y, hy', hxy.symm⟩)).elim
          · rw [hf_old x hx', hf_new] at hxy
            exact (hbAv (Finset.mem_image.mpr ⟨x, hx', hxy⟩)).elim
          · rw [hf_old x hx', hf_old y hy'] at hxy
            exact p.injOn hx' hy' hxy
        map_p := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · rw [hf_new]; exact ⟨fun _ => haP, fun _ => hbP⟩
          · rw [hf_old x hx']; exact p.map_p x hx'
        map_r := by
          intro x hx y hy
          rcases Finset.mem_insert.mp hx with rfl | hx' <;>
            rcases Finset.mem_insert.mp hy with rfl | hy'
          · rw [hf_new]
            exact ⟨fun h => ((h₂.r_dom _ _ h).2 hbP).elim,
              fun h => ((h₁.r_dom _ _ h).2 haP).elim⟩
          · rw [hf_new, hf_old y hy']
            by_cases hyP : isP y
            · have hfyP : isP (p.toFun y) := (p.map_p y hy').mpr hyP
              exact ⟨fun h => ((h₂.r_dom _ _ h).2 hfyP).elim,
                fun h => ((h₁.r_dom _ _ h).2 hyP).elim⟩
            · have hyQ : y ∈ qDom := Finset.mem_filter.mpr ⟨hy', hyP⟩
              by_cases hR : relR x y
              · have hmemPos : p.toFun y ∈ uPos :=
                  Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨hyQ, hR⟩, rfl⟩
                exact ⟨fun _ => hR, fun _ => hbPos _ hmemPos⟩
              · have hmemNeg : p.toFun y ∈ uNeg :=
                  Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨hyQ, hR⟩, rfl⟩
                exact ⟨fun h => (hbNeg _ hmemNeg h).elim, fun h => (hR h).elim⟩
          · rw [hf_old x hx', hf_new]
            exact ⟨fun h => ((h₂.r_dom _ _ h).2 hbP).elim,
              fun h => ((h₁.r_dom _ _ h).2 haP).elim⟩
          · rw [hf_old x hx', hf_old y hy']; exact p.map_r x hx' y hy'
        map_e := by
          intro n x hx y hy
          rcases Finset.mem_insert.mp hx with rfl | hx' <;>
            rcases Finset.mem_insert.mp hy with rfl | hy'
          · rw [hf_new]
            exact ⟨fun h => ((h₂.e_dom n _ _ h).1 hbP).elim,
              fun h => ((h₁.e_dom n _ _ h).1 haP).elim⟩
          · rw [hf_new, hf_old y hy']
            exact ⟨fun h => ((h₂.e_dom n _ _ h).1 hbP).elim,
              fun h => ((h₁.e_dom n _ _ h).1 haP).elim⟩
          · rw [hf_old x hx', hf_new]
            exact ⟨fun h => ((h₂.e_dom n _ _ h).2 hbP).elim,
              fun h => ((h₁.e_dom n _ _ h).2 haP).elim⟩
          · rw [hf_old x hx', hf_old y hy']; exact p.map_e n x hx' y hy'
      }, Finset.subset_insert a₀ p.dom, Finset.mem_insert_self a₀ p.dom, hf_old⟩
    · have haQ : isQ a₀ := haP
      let pDom := p.dom.filter (fun x => isP x)
      let qDom := p.dom.filter (fun u => isQ u)
      let xPos := (pDom.filter (fun x => relR x a₀)).image p.toFun
      let xNeg := (pDom.filter (fun x => ¬ relR x a₀)).image p.toFun
      let uAv := p.dom.image p.toFun
      have hPosP : ∀ w ∈ xPos, isP w := by
        intro w hw
        rcases Finset.mem_image.mp hw with ⟨x, hx, rfl⟩
        have hx' := Finset.mem_filter.mp (Finset.mem_filter.mp hx).1
        exact (p.map_p x hx'.1).mpr hx'.2
      have hNegP : ∀ w ∈ xNeg, isP w := by
        intro w hw
        rcases Finset.mem_image.mp hw with ⟨x, hx, rfl⟩
        have hx' := Finset.mem_filter.mp (Finset.mem_filter.mp hx).1
        exact (p.map_p x hx'.1).mpr hx'.2
      have hDisj : Disjoint xPos xNeg := by
        rw [Finset.disjoint_left]
        intro w hw1 hw2
        rcases Finset.mem_image.mp hw1 with ⟨x₁, hx₁, rfl⟩
        rcases Finset.mem_image.mp hw2 with ⟨x₂, hx₂, heq⟩
        have h1 := Finset.mem_filter.mp hx₁
        have h2 := Finset.mem_filter.mp hx₂
        have hd1 : x₁ ∈ p.dom := (Finset.mem_filter.mp h1.1).1
        have hd2 : x₂ ∈ p.dom := (Finset.mem_filter.mp h2.1).1
        exact h2.2 ((p.injOn hd1 hd2 heq.symm) ▸ h1.2)
      have hexB : ∃ b₀ : H₂, isQ b₀ ∧ (∀ x ∈ xPos, relR x b₀) ∧
          (∀ x ∈ xNeg, ¬ relR x b₀) ∧ b₀ ∉ uAv ∧
          (∀ n : ℕ, ∀ u ∈ qDom, relE n b₀ (p.toFun u) ↔ relE n a₀ u) := by
        by_cases hqEmpty : qDom = ∅
        · obtain ⟨v₀, hv₀⟩ := h₂.q_nonempty
          obtain ⟨b₀, hbQ, _, hbPos, hbNeg, hbAv⟩ :=
            h₂.q_ext_finset 0 v₀ xPos xNeg uAv hv₀ hPosP hNegP hDisj
          exact ⟨b₀, hbQ, hbPos, hbNeg, hbAv, fun _ _ hu => by simp [hqEmpty] at hu⟩
        · have hqNe : qDom.Nonempty := Finset.nonempty_iff_ne_empty.mpr hqEmpty
          have hDiff : ∀ u : qDom, ∃ m : ℕ, ¬ relE m a₀ u.1 := by
            intro ⟨u, hu⟩
            have hu' := Finset.mem_filter.mp hu
            by_contra hall
            simp only [not_exists, not_not] at hall
            exact hmem (h₁.e_sep a₀ u haQ hu'.2 hall ▸ hu'.1)
          let lvl : qDom → ℕ := fun u => Nat.find (hDiff u) - 1
          have hlvl_hold : ∀ u : qDom, relE (lvl u) a₀ u.1 := by
            intro u
            have h0 : relE 0 a₀ u.1 := h₁.e_zero a₀ u.1 haQ (Finset.mem_filter.mp u.2).2
            have hpos : 0 < Nat.find (hDiff u) :=
              Nat.pos_of_ne_zero (fun hz => Nat.find_spec (hDiff u) (hz ▸ h0))
            have hlt : lvl u < Nat.find (hDiff u) := by dsimp [lvl]; omega
            by_contra hnot
            exact Nat.find_min (hDiff u) hlt hnot
          have hlvl_fail : ∀ u : qDom, ¬ relE (lvl u + 1) a₀ u.1 := by
            intro u
            have h0 : relE 0 a₀ u.1 := h₁.e_zero a₀ u.1 haQ (Finset.mem_filter.mp u.2).2
            have hpos : 0 < Nat.find (hDiff u) :=
              Nat.pos_of_ne_zero (fun hz => Nat.find_spec (hDiff u) (hz ▸ h0))
            have heq : lvl u + 1 = Nat.find (hDiff u) := by dsimp [lvl]; omega
            rw [heq]
            exact Nat.find_spec (hDiff u)
          have hSubNe : (Finset.univ : Finset qDom).Nonempty := by
            rcases hqNe with ⟨u, hu⟩
            exact ⟨⟨u, hu⟩, Finset.mem_univ _⟩
          obtain ⟨u₁, _, hu₁_max⟩ := Finset.exists_max_image Finset.univ lvl hSubNe
          let n₀ : ℕ := lvl u₁
          have hu₁Dom : u₁.1 ∈ p.dom := (Finset.mem_filter.mp u₁.2).1
          have hu₁Q : isQ u₁.1 := (Finset.mem_filter.mp u₁.2).2
          have hfu₁Q : isQ (p.toFun u₁.1) := (p.map_q hu₁Dom).mpr hu₁Q
          obtain ⟨v₁, hv₁Q, hv₁E, hv₁NotE⟩ := h₂.e_split n₀ (p.toFun u₁.1) hfu₁Q
          obtain ⟨b₀, hbQ, hbEv₁, hbPos, hbNeg, hbAv⟩ :=
            h₂.q_ext_finset (n₀ + 1) v₁ xPos xNeg uAv hv₁Q hPosP hNegP hDisj
          have hbEn₀ : relE n₀ b₀ (p.toFun u₁.1) :=
            h₂.e_trans n₀ _ _ _ (h₂.e_mono n₀ _ _ hbEv₁) (h₂.e_symm n₀ _ _ hv₁E)
          have hbNotEn₁ : ¬ relE (n₀ + 1) b₀ (p.toFun u₁.1) := fun hc =>
            hv₁NotE (h₂.e_trans (n₀ + 1) _ _ _ (h₂.e_symm (n₀ + 1) _ _ hc) hbEv₁)
          refine ⟨b₀, hbQ, hbPos, hbNeg, hbAv, ?_⟩
          intro k u hu
          have huDom : u ∈ p.dom := (Finset.mem_filter.mp hu).1
          by_cases hkn : k ≤ n₀
          · have hbk : relE k b₀ (p.toFun u₁.1) := h₂.e_mono_le hkn hbEn₀
            have hak : relE k a₀ u₁.1 := h₁.e_mono_le hkn (hlvl_hold u₁)
            constructor
            · intro h
              exact h₁.e_trans k _ _ _ hak
                ((p.map_e k u₁.1 hu₁Dom u huDom).mp
                  (h₂.e_trans k _ _ _ (h₂.e_symm k _ _ hbk) h))
            · intro h
              exact h₂.e_trans k _ _ _ hbk
                ((p.map_e k u₁.1 hu₁Dom u huDom).mpr
                  (h₁.e_trans k _ _ _ (h₁.e_symm k _ _ hak) h))
          · have hlt : lvl ⟨u, hu⟩ + 1 ≤ k := by
              have hm := hu₁_max ⟨u, hu⟩ (Finset.mem_univ _)
              change lvl ⟨u, hu⟩ ≤ n₀ at hm
              omega
            have hnotR : ¬ relE k a₀ u := fun hc =>
              hlvl_fail ⟨u, hu⟩ (h₁.e_mono_le hlt hc)
            have hnotL : ¬ relE k b₀ (p.toFun u) := by
              intro hc
              have hc1 : relE (n₀ + 1) b₀ (p.toFun u) := h₂.e_mono_le (by omega) hc
              have hc0 : relE n₀ b₀ (p.toFun u) := h₂.e_mono n₀ _ _ hc1
              have hf0 : relE n₀ (p.toFun u₁.1) (p.toFun u) :=
                h₂.e_trans n₀ _ _ _ (h₂.e_symm n₀ _ _ hbEn₀) hc0
              have hu0 : relE n₀ u₁.1 u := (p.map_e n₀ u₁.1 hu₁Dom u huDom).mp hf0
              have hau0 : relE n₀ a₀ u := h₁.e_trans n₀ _ _ _ (hlvl_hold u₁) hu0
              have hnot_au1 : ¬ relE (n₀ + 1) a₀ u := fun h' =>
                hlvl_fail ⟨u, hu⟩ (h₁.e_mono_le (by
                  have hm := hu₁_max ⟨u, hu⟩ (Finset.mem_univ _)
                  change lvl ⟨u, hu⟩ ≤ n₀ at hm
                  omega) h')
              rcases h₁.e_atMostTwo n₀ a₀ u₁.1 u (hlvl_hold u₁) hau0 with h' | h' | h'
              · exact hlvl_fail u₁ h'
              · exact hnot_au1 h'
              · have hf1 : relE (n₀ + 1) (p.toFun u₁.1) (p.toFun u) :=
                  (p.map_e (n₀ + 1) u₁.1 hu₁Dom u huDom).mpr h'
                exact hbNotEn₁
                  (h₂.e_trans (n₀ + 1) _ _ _ hc1 (h₂.e_symm (n₀ + 1) _ _ hf1))
            exact ⟨fun h => (hnotL h).elim, fun h => (hnotR h).elim⟩
      let b₀ : H₂ := Classical.choose hexB
      rcases Classical.choose_spec hexB with ⟨hbQ, hbPos, hbNeg, hbAv, hbE⟩
      let f' : H₁ → H₂ := Function.update p.toFun a₀ b₀
      have hf_old : ∀ a ∈ p.dom, f' a = p.toFun a := fun a ha =>
        Function.update_of_ne (fun h : _ = a₀ => hmem (h ▸ ha)) b₀ p.toFun
      have hf_new : f' a₀ = b₀ := Function.update_self a₀ b₀ p.toFun
      refine ⟨{
        dom := insert a₀ p.dom
        toFun := f'
        injOn := by
          intro x hx y hy hxy
          rcases Finset.mem_insert.mp hx with rfl | hx' <;>
            rcases Finset.mem_insert.mp hy with rfl | hy'
          · rfl
          · rw [hf_new, hf_old y hy'] at hxy
            exact (hbAv (Finset.mem_image.mpr ⟨y, hy', hxy.symm⟩)).elim
          · rw [hf_old x hx', hf_new] at hxy
            exact (hbAv (Finset.mem_image.mpr ⟨x, hx', hxy⟩)).elim
          · rw [hf_old x hx', hf_old y hy'] at hxy
            exact p.injOn hx' hy' hxy
        map_p := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · rw [hf_new]; exact ⟨fun h => (hbQ h).elim, fun h => (haQ h).elim⟩
          · rw [hf_old x hx']; exact p.map_p x hx'
        map_r := by
          intro x hx y hy
          rcases Finset.mem_insert.mp hx with rfl | hx' <;>
            rcases Finset.mem_insert.mp hy with rfl | hy'
          · rw [hf_new]
            exact ⟨fun h => (hbQ (h₂.r_dom _ _ h).1).elim,
              fun h => (haQ (h₁.r_dom _ _ h).1).elim⟩
          · rw [hf_new, hf_old y hy']
            exact ⟨fun h => (hbQ (h₂.r_dom _ _ h).1).elim,
              fun h => (haQ (h₁.r_dom _ _ h).1).elim⟩
          · rw [hf_old x hx', hf_new]
            by_cases hxP : isP x
            · have hxDom : x ∈ pDom := Finset.mem_filter.mpr ⟨hx', hxP⟩
              by_cases hR : relR x y
              · exact ⟨fun _ => hR, fun _ =>
                  hbPos _ (Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hxDom, hR⟩, rfl⟩)⟩
              · exact ⟨fun h => (hbNeg _
                  (Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hxDom, hR⟩, rfl⟩) h).elim,
                  fun h => (hR h).elim⟩
            · have hfxQ : isQ (p.toFun x) := (p.map_q hx').mpr hxP
              exact ⟨fun h => (hfxQ (h₂.r_dom _ _ h).1).elim,
                fun h => (hxP (h₁.r_dom _ _ h).1).elim⟩
          · rw [hf_old x hx', hf_old y hy']; exact p.map_r x hx' y hy'
        map_e := by
          intro n x hx y hy
          rcases Finset.mem_insert.mp hx with rfl | hx' <;>
            rcases Finset.mem_insert.mp hy with rfl | hy'
          · rw [hf_new]
            exact ⟨fun _ => h₁.e_refl n _ haQ, fun _ => h₂.e_refl n b₀ hbQ⟩
          · rw [hf_new, hf_old y hy']
            by_cases hyP : isP y
            · have hfyP : isP (p.toFun y) := (p.map_p y hy').mpr hyP
              exact ⟨fun h => ((h₂.e_dom n _ _ h).2 hfyP).elim,
                fun h => ((h₁.e_dom n _ _ h).2 hyP).elim⟩
            · exact hbE n y (Finset.mem_filter.mpr ⟨hy', hyP⟩)
          · rw [hf_old x hx', hf_new]
            by_cases hxP : isP x
            · have hfxP : isP (p.toFun x) := (p.map_p x hx').mpr hxP
              exact ⟨fun h => ((h₂.e_dom n _ _ h).1 hfxP).elim,
                fun h => ((h₁.e_dom n _ _ h).1 hxP).elim⟩
            · have hiff := hbE n x (Finset.mem_filter.mpr ⟨hx', hxP⟩)
              exact ⟨fun h => h₁.e_symm n _ _ (hiff.mp (h₂.e_symm n _ _ h)),
                fun h => h₂.e_symm n _ _ (hiff.mpr (h₁.e_symm n _ _ h))⟩
          · rw [hf_old x hx', hf_old y hy']; exact p.map_e n x hx' y hy'
      }, Finset.subset_insert a₀ p.dom, Finset.mem_insert_self a₀ p.dom, hf_old⟩

private noncomputable def FinPartIso.symm {H₁ H₂ : Type} [cexLang.Structure H₁]
    [cexLang.Structure H₂] [Nonempty H₁] (p : FinPartIso H₁ H₂) : FinPartIso H₂ H₁ := by
  classical
  let d₂ : Finset H₂ := p.dom.image p.toFun
  let g : H₂ → H₁ := fun b =>
    if hb : b ∈ d₂ then Classical.choose (Finset.mem_image.mp hb)
    else Classical.arbitrary H₁
  have hg : ∀ b (hb : b ∈ d₂), g b ∈ p.dom ∧ p.toFun (g b) = b := by
    intro b hb
    have hs := Classical.choose_spec (Finset.mem_image.mp hb)
    simpa [g, hb] using hs
  exact
    { dom := d₂
      toFun := g
      injOn := by
        intro b₁ hb₁ b₂ hb₂ heq
        have h1 := (hg b₁ hb₁).2
        have h2 := (hg b₂ hb₂).2
        rw [← h1, ← h2, heq]
      map_p := fun b hb => by
        obtain ⟨hmem, heq⟩ := hg b hb
        simpa [heq] using (p.map_p (g b) hmem).symm
      map_r := fun b₁ hb₁ b₂ hb₂ => by
        obtain ⟨hm1, he1⟩ := hg b₁ hb₁
        obtain ⟨hm2, he2⟩ := hg b₂ hb₂
        simpa [he1, he2] using (p.map_r (g b₁) hm1 (g b₂) hm2).symm
      map_e := fun n b₁ hb₁ b₂ hb₂ => by
        obtain ⟨hm1, he1⟩ := hg b₁ hb₁
        obtain ⟨hm2, he2⟩ := hg b₂ hb₂
        simpa [he1, he2] using (p.map_e n (g b₁) hm1 (g b₂) hm2).symm }

private lemma FinPartIso.exists_back {H₁ H₂ : Type} [cexLang.Structure H₁]
    [cexLang.Structure H₂] (h₁ : GoodModel H₁) (h₂ : GoodModel H₂)
    (p : FinPartIso H₁ H₂) (b₀ : H₂) :
    ∃ q : FinPartIso H₁ H₂, p.dom ⊆ q.dom ∧ (∃ a ∈ q.dom, q.toFun a = b₀) ∧
      ∀ a ∈ p.dom, q.toFun a = p.toFun a := by
  classical
  have hne₁ : Nonempty H₁ := let ⟨x, _⟩ := h₁.p_nonempty; ⟨x⟩
  have hne₂ : Nonempty H₂ := let ⟨x, _⟩ := h₂.p_nonempty; ⟨x⟩
  let ps : FinPartIso H₂ H₁ := @FinPartIso.symm H₁ H₂ _ _ hne₁ p
  obtain ⟨qs, hsub, hb₀, hagree⟩ := ps.exists_forth h₂ h₁ b₀
  let q : FinPartIso H₁ H₂ := @FinPartIso.symm H₂ H₁ _ _ hne₂ qs
  have hps_inv : ∀ a ∈ p.dom, ps.toFun (p.toFun a) = a := by
    intro a ha
    have hmem : p.toFun a ∈ p.dom.image p.toFun := Finset.mem_image.mpr ⟨a, ha, rfl⟩
    have hs := Classical.choose_spec (Finset.mem_image.mp hmem)
    have hval : ps.toFun (p.toFun a) = Classical.choose (Finset.mem_image.mp hmem) :=
      dif_pos hmem
    rw [hval]
    exact p.injOn hs.1 ha hs.2
  have hqs_inv : ∀ a ∈ p.dom, p.toFun a ∈ qs.dom ∧ qs.toFun (p.toFun a) = a := by
    intro a ha
    have hmem : p.toFun a ∈ ps.dom := Finset.mem_image.mpr ⟨a, ha, rfl⟩
    exact ⟨hsub hmem, (hagree _ hmem).trans (hps_inv a ha)⟩
  have hdom_sub : p.dom ⊆ q.dom := by
    intro a ha
    obtain ⟨hm, he⟩ := hqs_inv a ha
    exact Finset.mem_image.mpr ⟨p.toFun a, hm, he⟩
  have hq_val : ∀ b ∈ qs.dom, qs.toFun b ∈ q.dom ∧ q.toFun (qs.toFun b) = b := by
    intro b hb
    have hmem : qs.toFun b ∈ qs.dom.image qs.toFun := Finset.mem_image.mpr ⟨b, hb, rfl⟩
    have hs := Classical.choose_spec (Finset.mem_image.mp hmem)
    have hval : q.toFun (qs.toFun b) = Classical.choose (Finset.mem_image.mp hmem) :=
      dif_pos hmem
    exact ⟨hmem, hval.trans (qs.injOn hs.1 hb hs.2)⟩
  refine ⟨q, hdom_sub, ⟨qs.toFun b₀, (hq_val b₀ hb₀).1, (hq_val b₀ hb₀).2⟩, ?_⟩
  intro a ha
  obtain ⟨hm, he⟩ := hqs_inv a ha
  have hv := (hq_val (p.toFun a) hm).2
  rwa [he] at hv

private noncomputable def goodModel_extend_iso {H₁ H₂ : Type} [cexLang.Structure H₁]
    [cexLang.Structure H₂] [Countable H₁] [Countable H₂]
    (h₁ : GoodModel H₁) (h₂ : GoodModel H₂) (p₀ : FinPartIso H₁ H₂) :
    { g : H₁ ≃[cexLang] H₂ // ∀ a ∈ p₀.dom, g a = p₀.toFun a } := by
  have hne₁ : Nonempty H₁ := let ⟨x, _⟩ := h₁.p_nonempty; ⟨x⟩
  have hne₂ : Nonempty H₂ := let ⟨x, _⟩ := h₂.p_nonempty; ⟨x⟩
  have hex₁ : ∃ f : ℕ → H₁, Function.Surjective f :=
    @exists_surjective_nat H₁ hne₁ _
  have hex₂ : ∃ f : ℕ → H₂, Function.Surjective f :=
    @exists_surjective_nat H₂ hne₂ _
  let enum₁ : ℕ → H₁ := Classical.choose hex₁
  have henum₁ : Function.Surjective enum₁ := Classical.choose_spec hex₁
  let enum₂ : ℕ → H₂ := Classical.choose hex₂
  have henum₂ : Function.Surjective enum₂ := Classical.choose_spec hex₂
  have hstep_ex : ∀ (k : ℕ) (p : FinPartIso H₁ H₂),
      ∃ q : FinPartIso H₁ H₂, p.dom ⊆ q.dom ∧ enum₁ k ∈ q.dom ∧
        (∃ a ∈ q.dom, q.toFun a = enum₂ k) ∧ ∀ a ∈ p.dom, q.toFun a = p.toFun a := by
    intro k p
    obtain ⟨pf, hs1, hm1, he1⟩ := p.exists_forth h₁ h₂ (enum₁ k)
    obtain ⟨pb, hs2, hsurj, he2⟩ := pf.exists_back h₁ h₂ (enum₂ k)
    exact ⟨pb, hs1.trans hs2, hs2 hm1, hsurj, fun a ha => (he2 a (hs1 ha)).trans (he1 a ha)⟩
  let step : ℕ → FinPartIso H₁ H₂ → FinPartIso H₁ H₂ :=
    fun k p => Classical.choose (hstep_ex k p)
  let chain : ℕ → FinPartIso H₁ H₂ := fun k => Nat.rec p₀ step k
  have hstep_sub : ∀ k, (chain k).dom ⊆ (chain (k + 1)).dom :=
    fun k => (Classical.choose_spec (hstep_ex k (chain k))).1
  have hstep_mem : ∀ k, enum₁ k ∈ (chain (k + 1)).dom :=
    fun k => (Classical.choose_spec (hstep_ex k (chain k))).2.1
  have hstep_surj : ∀ k, ∃ a ∈ (chain (k + 1)).dom, (chain (k + 1)).toFun a = enum₂ k :=
    fun k => (Classical.choose_spec (hstep_ex k (chain k))).2.2.1
  have hstep_eq : ∀ k, ∀ a ∈ (chain k).dom, (chain (k + 1)).toFun a = (chain k).toFun a :=
    fun k => (Classical.choose_spec (hstep_ex k (chain k))).2.2.2
  have hchain_le : ∀ {k m : ℕ}, k ≤ m → ∀ a ∈ (chain k).dom,
      a ∈ (chain m).dom ∧ (chain m).toFun a = (chain k).toFun a := by
    intro k m hkm
    induction hkm with
    | refl => exact fun a ha => ⟨ha, rfl⟩
    | @step m' _ ih =>
      intro a ha
      obtain ⟨hm', heq⟩ := ih a ha
      exact ⟨hstep_sub m' hm', (hstep_eq m' a hm').trans heq⟩
  let idx₁ : H₁ → ℕ := fun a => Classical.choose (henum₁ a)
  have hidx₁ : ∀ a, a ∈ (chain (idx₁ a + 1)).dom := by
    intro a
    have h := hstep_mem (idx₁ a)
    rwa [Classical.choose_spec (henum₁ a)] at h
  let gFun : H₁ → H₂ := fun a => (chain (idx₁ a + 1)).toFun a
  have hg_at : ∀ k, ∀ a ∈ (chain k).dom, gFun a = (chain k).toFun a := by
    intro k a ha
    let M := max k (idx₁ a + 1)
    have h1 := (hchain_le (Nat.le_max_left k (idx₁ a + 1)) a ha).2
    have h2 := (hchain_le (Nat.le_max_right k (idx₁ a + 1)) a (hidx₁ a)).2
    exact h2.symm.trans h1
  have hInj : Function.Injective gFun := by
    intro a b hab
    let M := max (idx₁ a + 1) (idx₁ b + 1)
    have haM := (hchain_le (Nat.le_max_left (idx₁ a + 1) (idx₁ b + 1)) a (hidx₁ a)).1
    have hbM := (hchain_le (Nat.le_max_right (idx₁ a + 1) (idx₁ b + 1)) b (hidx₁ b)).1
    rw [hg_at M a haM, hg_at M b hbM] at hab
    exact (chain M).injOn haM hbM hab
  have hSurj : Function.Surjective gFun := by
    intro b
    obtain ⟨k, rfl⟩ := henum₂ b
    obtain ⟨a, ha, heq⟩ := hstep_surj k
    exact ⟨a, (hg_at (k + 1) a ha).trans heq⟩
  refine ⟨{
    toEquiv := Equiv.ofBijective gFun ⟨hInj, hSurj⟩
    map_fun' := fun {l} f _ => f.elim
    map_rel' := by
      intro l r ts
      cases l with
      | zero => exact r.elim
      | succ l =>
        cases l with
        | zero =>
          change Structure.RelMap r (gFun ∘ ts) ↔ Structure.RelMap r ts
          rw [rel1_iff, rel1_iff]
          exact (chain (idx₁ (ts 0) + 1)).map_p (ts 0) (hidx₁ (ts 0))
        | succ l =>
          cases l with
          | zero =>
            let M := max (idx₁ (ts 0) + 1) (idx₁ (ts 1) + 1)
            have h0M := (hchain_le
              (Nat.le_max_left (idx₁ (ts 0) + 1) (idx₁ (ts 1) + 1)) (ts 0) (hidx₁ (ts 0))).1
            have h1M := (hchain_le
              (Nat.le_max_right (idx₁ (ts 0) + 1) (idx₁ (ts 1) + 1)) (ts 1) (hidx₁ (ts 1))).1
            change Structure.RelMap r (gFun ∘ ts) ↔ Structure.RelMap r ts
            cases r with
            | none =>
              change Structure.RelMap (L := cexLang) (n := 2) rSym (gFun ∘ ts) ↔
                Structure.RelMap (L := cexLang) (n := 2) rSym ts
              rw [rel2_none_iff, rel2_none_iff]
              simp only [Function.comp_apply, hg_at M (ts 0) h0M, hg_at M (ts 1) h1M]
              exact (chain M).map_r (ts 0) h0M (ts 1) h1M
            | some n =>
              change Structure.RelMap (L := cexLang) (n := 2) (eSym n) (gFun ∘ ts) ↔
                Structure.RelMap (L := cexLang) (n := 2) (eSym n) ts
              rw [rel2_some_iff, rel2_some_iff]
              simp only [Function.comp_apply, hg_at M (ts 0) h0M, hg_at M (ts 1) h1M]
              exact (chain M).map_e n (ts 0) h0M (ts 1) h1M
          | succ l => exact r.elim
  }, fun a ha => hg_at 0 a ha⟩

private lemma isScottSentence_of_goodModel {M : Type} [cexLang.Structure M] [Countable M]
    (hM : GoodModel M) : IsScottSentence cexLang M scottPhi := by
  intro N _ _
  constructor
  · intro hN
    have hGN : GoodModel N := (realizes_scottPhi N).mp hN
    let emptyIso : FinPartIso N M :=
      { dom := ∅
        toFun := fun _ => Classical.choose hM.p_nonempty
        injOn := by simp
        map_p := by simp
        map_r := by simp
        map_e := by simp }
    exact ⟨(goodModel_extend_iso hGN hM emptyIso).1⟩
  · rintro ⟨e⟩
    have hRM : scottPhi.Realizes M := (realizes_scottPhi M).mpr hM
    have hiff := realizes_of_equiv e scottPhi Fin.elim0
    have heq : e ∘ (Fin.elim0 : Fin 0 → N) = Fin.elim0 := by ext i; exact i.elim0
    rw [heq] at hiff
    exact hiff.mpr hRM

private def setSubstructure {H : Type} [cexLang.Structure H] (s : Set H) :
    cexLang.Substructure H where
  carrier := s
  fun_mem := fun {_} f => f.elim

private lemma fg_carrier_finite {H : Type} [cexLang.Structure H]
    {S : cexLang.Substructure H} (hS : S.FG) : (S : Set H).Finite := by
  rcases hS with ⟨s, hs⟩
  have hsub : S ≤ setSubstructure (s : Set H) := by
    rw [← hs, Substructure.closure_le]
    exact Set.Subset.refl _
  exact s.finite_toSet.subset hsub

private lemma isUltrahomogeneous_of_goodModel {M : Type} [cexLang.Structure M] [Countable M]
    (hM : GoodModel M) : cexLang.IsUltrahomogeneous M := by
  classical
  intro S hS f
  have hfin : (S : Set M).Finite := fg_carrier_finite hS
  let dom : Finset M := hfin.toFinset
  have hmem_dom : ∀ a : M, a ∈ dom ↔ a ∈ S := fun a => Set.Finite.mem_toFinset hfin
  let fFun : M → M := fun a => if ha : a ∈ S then f ⟨a, ha⟩ else a
  have hf_eq : ∀ (a : M) (ha : a ∈ S), fFun a = f ⟨a, ha⟩ := fun a ha => dif_pos ha
  let p : FinPartIso M M :=
    { dom := dom
      toFun := fFun
      injOn := by
        intro a ha b hb hab
        have haS := (hmem_dom a).mp ha
        have hbS := (hmem_dom b).mp hb
        rw [hf_eq a haS, hf_eq b hbS] at hab
        exact congrArg Subtype.val (f.injective hab)
      map_p := by
        intro a ha
        have haS := (hmem_dom a).mp ha
        rw [hf_eq a haS]
        have h := f.map_rel (n := 1) pSym ![⟨a, haS⟩]
        have h1 : (f ∘ ![⟨a, haS⟩]) = ![f ⟨a, haS⟩] := by ext i; rw [Fin.eq_zero i]; rfl
        have h2 : (S.subtype ∘ ![⟨a, haS⟩]) = ![a] := by ext i; rw [Fin.eq_zero i]; rfl
        rw [h1] at h
        exact h.trans (by
          change Structure.RelMap (L := cexLang) (n := 1) pSym (S.subtype ∘ ![⟨a, haS⟩]) ↔ _
          rw [h2]; rfl)
      map_r := by
        intro a ha b hb
        have haS := (hmem_dom a).mp ha
        have hbS := (hmem_dom b).mp hb
        rw [hf_eq a haS, hf_eq b hbS]
        have h := f.map_rel (n := 2) rSym ![⟨a, haS⟩, ⟨b, hbS⟩]
        have h1 : (f ∘ ![⟨a, haS⟩, ⟨b, hbS⟩]) = ![f ⟨a, haS⟩, f ⟨b, hbS⟩] := by
          ext i; rcases i with ⟨_ | _ | i, hi⟩ <;> first | rfl | omega
        have h2 : (S.subtype ∘ ![⟨a, haS⟩, ⟨b, hbS⟩]) = ![a, b] := by
          ext i; rcases i with ⟨_ | _ | i, hi⟩ <;> first | rfl | omega
        rw [h1] at h
        exact h.trans (by
          change Structure.RelMap (L := cexLang) (n := 2) rSym
            (S.subtype ∘ ![⟨a, haS⟩, ⟨b, hbS⟩]) ↔ _
          rw [h2]; rfl)
      map_e := by
        intro n a ha b hb
        have haS := (hmem_dom a).mp ha
        have hbS := (hmem_dom b).mp hb
        rw [hf_eq a haS, hf_eq b hbS]
        have h := f.map_rel (n := 2) (eSym n) ![⟨a, haS⟩, ⟨b, hbS⟩]
        have h1 : (f ∘ ![⟨a, haS⟩, ⟨b, hbS⟩]) = ![f ⟨a, haS⟩, f ⟨b, hbS⟩] := by
          ext i; rcases i with ⟨_ | _ | i, hi⟩ <;> first | rfl | omega
        have h2 : (S.subtype ∘ ![⟨a, haS⟩, ⟨b, hbS⟩]) = ![a, b] := by
          ext i; rcases i with ⟨_ | _ | i, hi⟩ <;> first | rfl | omega
        rw [h1] at h
        exact h.trans (by
          change Structure.RelMap (L := cexLang) (n := 2) (eSym n)
            (S.subtype ∘ ![⟨a, haS⟩, ⟨b, hbS⟩]) ↔ _
          rw [h2]; rfl) }
  obtain ⟨g, hg⟩ := goodModel_extend_iso hM hM p
  refine ⟨g, ?_⟩
  ext ⟨a, haS⟩
  have h : g a = fFun a := hg a ((hmem_dom a).mpr haS)
  rw [hf_eq a haS] at h
  exact h.symm

/-! ## Section 4: Explicit countable ultrahomogeneous structure `CountM` -/

private abbrev PCount : Type := Finset (Finset ℕ) × ℕ
private abbrev CountM : Type := PCount ⊕ Finset ℕ

private def fsetTop (u : Finset ℕ) : ℕ := u.sup (fun i => i + 1)

private def pLevel (p : PCount) : ℕ :=
  max (p.1.sup fsetTop) p.2

private lemma encQ_exists : ∃ f : Finset PCount × ℕ → ℕ, Function.Injective f :=
  Countable.exists_injective_nat (Finset PCount × ℕ)

private noncomputable def encQ : Finset PCount × ℕ → ℕ :=
  Classical.choose encQ_exists

private lemma encQ_injective : Function.Injective encQ :=
  Classical.choose_spec encQ_exists

private def relRCount (p : PCount) (u : Finset ℕ) : Prop :=
  if pLevel p < fsetTop u then
    ∃ (X : Finset PCount) (k : ℕ), encQ (X, k) = fsetTop u - 1 ∧ p ∈ X
  else
    u ∈ p.1

private instance instStructCountM : cexLang.Structure CountM where
  funMap := fun {_} f => f.elim
  RelMap := fun {l} r ts =>
    match l, r with
    | 1, PUnit.unit => Sum.isLeft (ts 0) = true
    | 2, none =>
        match ts 0, ts 1 with
        | Sum.inl p, Sum.inr u => relRCount p u
        | _, _ => False
    | 2, some n =>
        match ts 0, ts 1 with
        | Sum.inr u, Sum.inr v => ∀ i < n, (i ∈ u ↔ i ∈ v)
        | _, _ => False
    | 0, r => r.elim
    | _ + 3, r => r.elim

private lemma countM_isP_inl (p : PCount) : isP (Sum.inl p : CountM) := rfl
private lemma countM_isQ_inr (u : Finset ℕ) : isQ (Sum.inr u : CountM) := by
  simp [isQ, isP, pSym, Structure.RelMap]

private lemma countM_isP_iff (x : CountM) : isP x ↔ ∃ p, x = Sum.inl p := by
  cases x <;> simp [isP, pSym, Structure.RelMap]

private lemma countM_isQ_iff (x : CountM) : isQ x ↔ ∃ u, x = Sum.inr u := by
  cases x <;> simp [isQ, isP, pSym, Structure.RelMap]

private lemma goodModel_countM : GoodModel CountM where
  p_nonempty := ⟨Sum.inl (∅, 0), countM_isP_inl _⟩
  q_nonempty := ⟨Sum.inr ∅, countM_isQ_inr _⟩
  r_dom := by
    intro x u h
    cases x <;> cases u
    · exact h.elim
    · exact ⟨countM_isP_inl _, countM_isQ_inr _⟩
    · exact h.elim
    · exact h.elim
  e_dom := by
    intro n u v h
    cases u <;> cases v
    · exact h.elim
    · exact h.elim
    · exact h.elim
    · exact ⟨countM_isQ_inr _, countM_isQ_inr _⟩
  e_refl := by
    intro n u hu
    obtain ⟨u, rfl⟩ := (countM_isQ_iff u).mp hu
    exact fun _ _ => Iff.rfl
  e_symm := by
    intro n u v h
    cases u <;> cases v
    · exact h.elim
    · exact h.elim
    · exact h.elim
    · exact fun i hi => (h i hi).symm
  e_trans := by
    intro n u v w h1 h2
    cases u <;> cases v <;> cases w <;>
      first | exact h1.elim | exact h2.elim | exact fun i hi => (h1 i hi).trans (h2 i hi)
  e_zero := by
    intro u v hu hv
    obtain ⟨u, rfl⟩ := (countM_isQ_iff u).mp hu
    obtain ⟨v, rfl⟩ := (countM_isQ_iff v).mp hv
    intro i hi
    omega
  e_mono := by
    intro n u v h
    cases u <;> cases v
    · exact h.elim
    · exact h.elim
    · exact h.elim
    · exact fun i hi => h i (Nat.lt_succ_of_lt hi)
  e_sep := by
    intro u v hu hv h
    obtain ⟨u, rfl⟩ := (countM_isQ_iff u).mp hu
    obtain ⟨v, rfl⟩ := (countM_isQ_iff v).mp hv
    congr 1
    ext i
    exact h (i + 1) i (Nat.lt_succ_self i)
  e_split := by
    intro n u hu
    obtain ⟨u, rfl⟩ := (countM_isQ_iff u).mp hu
    let v : Finset ℕ := if n ∈ u then u.erase n else insert n u
    refine ⟨Sum.inr v, countM_isQ_inr v, ?_, ?_⟩
    · intro i hi
      have hne : i ≠ n := by omega
      by_cases hnu : n ∈ u <;> simp [v, hnu, hne]
    · intro h
      have hn : n ∈ u ↔ n ∈ v := h n (Nat.lt_succ_self n)
      by_cases hnu : n ∈ u <;> simp [v, hnu] at hn
  e_atMostTwo := by
    intro n u v w huv huw
    cases u with
    | inl _ => exact huv.elim
    | inr u =>
      cases v with
      | inl _ => exact huv.elim
      | inr v =>
        cases w with
        | inl _ => exact huw.elim
        | inr w =>
          have step_eq : ∀ {a b : Finset ℕ}, (∀ i < n, i ∈ a ↔ i ∈ b) →
              (n ∈ a ↔ n ∈ b) → ∀ i < n + 1, i ∈ a ↔ i ∈ b := by
            intro a b hlt heq i hi
            rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h' | rfl
            · exact hlt i h'
            · exact heq
          have hvw : ∀ i < n, i ∈ v ↔ i ∈ w :=
            fun i hi => (huv i hi).symm.trans (huw i hi)
          by_cases hnu : n ∈ u <;> by_cases hnv : n ∈ v <;> by_cases hnw : n ∈ w
          · exact Or.inl (step_eq huv (by simp [hnu, hnv]))
          · exact Or.inl (step_eq huv (by simp [hnu, hnv]))
          · exact Or.inr (Or.inl (step_eq huw (by simp [hnu, hnw])))
          · exact Or.inr (Or.inr (step_eq hvw (by simp [hnv, hnw])))
          · exact Or.inr (Or.inr (step_eq hvw (by simp [hnv, hnw])))
          · exact Or.inr (Or.inl (step_eq huw (by simp [hnu, hnw])))
          · exact Or.inl (step_eq huv (by simp [hnu, hnv]))
          · exact Or.inl (step_eq huv (by simp [hnu, hnv]))
  p_ext := by
    intro k m l uPos uNeg xAvoid hPos hNeg hDisj
    have hPos' : ∀ i, ∃ u, uPos i = Sum.inr u := fun i => (countM_isQ_iff _).mp (hPos i)
    have hNeg' : ∀ j, ∃ u, uNeg j = Sum.inr u := fun j => (countM_isQ_iff _).mp (hNeg j)
    let fPos : Fin k → Finset ℕ := fun i => Classical.choose (hPos' i)
    let fNeg : Fin m → Finset ℕ := fun j => Classical.choose (hNeg' j)
    have hfPos : ∀ i, uPos i = Sum.inr (fPos i) := fun i => Classical.choose_spec (hPos' i)
    have hfNeg : ∀ j, uNeg j = Sum.inr (fNeg j) := fun j => Classical.choose_spec (hNeg' j)
    let Upos : Finset (Finset ℕ) := Finset.univ.image fPos
    let Uneg : Finset (Finset ℕ) := Finset.univ.image fNeg
    let avSalt : ℕ := Finset.univ.sup (fun t : Fin l =>
      match xAvoid t with
      | Sum.inl p => p.2 + 1
      | Sum.inr _ => 0)
    let salt : ℕ := max ((Upos ∪ Uneg).sup fsetTop) avSalt
    let p : PCount := (Upos, salt)
    refine ⟨Sum.inl p, countM_isP_inl p, ?_, ?_, ?_⟩
    · intro i
      rw [hfPos i]
      have hle : fsetTop (fPos i) ≤ pLevel p := by
        refine le_trans ?_ (le_max_right _ _)
        refine le_trans ?_ (le_max_left _ _)
        exact Finset.le_sup (Finset.mem_union_left _ (Finset.mem_image_of_mem fPos
          (Finset.mem_univ i)))
      change relRCount p (fPos i)
      simp only [relRCount, not_lt.mpr hle, ↓reduceIte]
      exact Finset.mem_image_of_mem fPos (Finset.mem_univ i)
    · intro j
      rw [hfNeg j]
      have hle : fsetTop (fNeg j) ≤ pLevel p := by
        refine le_trans ?_ (le_max_right _ _)
        refine le_trans ?_ (le_max_left _ _)
        exact Finset.le_sup (Finset.mem_union_right _ (Finset.mem_image_of_mem fNeg
          (Finset.mem_univ j)))
      change ¬ relRCount p (fNeg j)
      simp only [relRCount, not_lt.mpr hle, ↓reduceIte]
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨i, _, hij⟩
      exact hDisj i j (by rw [hfPos i, hfNeg j, hij])
    · intro t heq
      cases hxt : xAvoid t with
      | inr _ => rw [hxt] at heq; cases heq
      | inl pt =>
        rw [hxt] at heq
        have hp_eq : p = pt := Sum.inl.inj heq
        have hlt : pt.2 + 1 ≤ avSalt := by
          let fn : Fin l → ℕ := fun s =>
            match xAvoid s with | Sum.inl q => q.2 + 1 | Sum.inr _ => 0
          have h : fn t ≤ avSalt := Finset.le_sup (f := fn) (Finset.mem_univ t)
          simpa [fn, hxt] using h
        have hle : avSalt ≤ pt.2 := hp_eq ▸ le_max_right _ _
        omega
  q_ext := by
    intro n k m l u₀ xPos xNeg uAvoid hu₀ hPos hNeg hDisj
    obtain ⟨w₀, rfl⟩ := (countM_isQ_iff u₀).mp hu₀
    have hPos' : ∀ i, ∃ p, xPos i = Sum.inl p := fun i => (countM_isP_iff _).mp (hPos i)
    have hNeg' : ∀ j, ∃ p, xNeg j = Sum.inl p := fun j => (countM_isP_iff _).mp (hNeg j)
    let fPos : Fin k → PCount := fun i => Classical.choose (hPos' i)
    let fNeg : Fin m → PCount := fun j => Classical.choose (hNeg' j)
    have hfPos : ∀ i, xPos i = Sum.inl (fPos i) := fun i => Classical.choose_spec (hPos' i)
    have hfNeg : ∀ j, xNeg j = Sum.inl (fNeg j) := fun j => Classical.choose_spec (hNeg' j)
    let Xpos : Finset PCount := Finset.univ.image fPos
    let Xneg : Finset PCount := Finset.univ.image fNeg
    let avTop : ℕ := Finset.univ.sup (fun t : Fin l =>
      match uAvoid t with
      | Sum.inr u => fsetTop u
      | Sum.inl _ => 0)
    let thr : ℕ := max n (max avTop ((Xpos ∪ Xneg).sup pLevel))
    have hex_s : ∃ s : ℕ, thr ≤ encQ (Xpos, s) := by
      have hinj : Function.Injective (fun s : ℕ => encQ (Xpos, s)) :=
        fun s₁ s₂ h => (Prod.mk.inj (encQ_injective h)).2
      by_contra hno
      simp only [not_exists, not_le] at hno
      let g : Fin (thr + 1) → Fin thr := fun s => ⟨encQ (Xpos, s.1), hno s.1⟩
      have hg : Function.Injective g := fun a b h =>
        Fin.ext (hinj (congrArg Fin.val h))
      have hcard := Fintype.card_le_of_injective g hg
      simp at hcard
    obtain ⟨s, hs⟩ := hex_s
    let b : ℕ := encQ (Xpos, s)
    let u : Finset ℕ := insert b (w₀.filter (fun i => i < n))
    have htop : fsetTop u = b + 1 := by
      apply le_antisymm
      · refine Finset.sup_le ?_
        intro i hi
        rcases Finset.mem_insert.mp hi with rfl | hi'
        · exact le_rfl
        · have hlt : i < n := (Finset.mem_filter.mp hi').2
          have hnb : n ≤ b := le_trans (le_max_left _ _) hs
          omega
      · exact Finset.le_sup (f := fun i => i + 1) (Finset.mem_insert_self b _)
    refine ⟨Sum.inr u, countM_isQ_inr u, ?_, ?_, ?_, ?_⟩
    · intro i hi
      have hnb : n ≤ b := le_trans (le_max_left _ _) hs
      have hne : i ≠ b := by omega
      simp [u, hne, hi]
    · intro i
      rw [hfPos i]
      have hlt : pLevel (fPos i) < fsetTop u := by
        rw [htop]
        have h1 : pLevel (fPos i) ≤ (Xpos ∪ Xneg).sup pLevel :=
          Finset.le_sup (Finset.mem_union_left _ (Finset.mem_image_of_mem fPos
            (Finset.mem_univ i)))
        have h2 : (Xpos ∪ Xneg).sup pLevel ≤ b :=
          le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hs
        omega
      change relRCount (fPos i) u
      unfold relRCount
      rw [if_pos hlt, htop, Nat.add_sub_cancel]
      exact ⟨Xpos, s, rfl, Finset.mem_image_of_mem fPos (Finset.mem_univ i)⟩
    · intro j
      rw [hfNeg j]
      have hlt : pLevel (fNeg j) < fsetTop u := by
        rw [htop]
        have h1 : pLevel (fNeg j) ≤ (Xpos ∪ Xneg).sup pLevel :=
          Finset.le_sup (Finset.mem_union_right _ (Finset.mem_image_of_mem fNeg
            (Finset.mem_univ j)))
        have h2 : (Xpos ∪ Xneg).sup pLevel ≤ b :=
          le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hs
        omega
      change ¬ relRCount (fNeg j) u
      unfold relRCount
      rw [if_pos hlt, htop, Nat.add_sub_cancel]
      rintro ⟨X', s', heq, hmem⟩
      have hX : X' = Xpos := (Prod.mk.inj (encQ_injective heq)).1
      rw [hX] at hmem
      rcases Finset.mem_image.mp hmem with ⟨i, _, hij⟩
      exact hDisj i j (by rw [hfPos i, hfNeg j, hij])
    · intro t heq
      cases hut : uAvoid t with
      | inl _ => rw [hut] at heq; cases heq
      | inr ut =>
        rw [hut] at heq
        have hu_eq : u = ut := Sum.inr.inj heq
        have h1 : fsetTop ut ≤ avTop := by
          let fn : Fin l → ℕ := fun r =>
            match uAvoid r with | Sum.inr w => fsetTop w | Sum.inl _ => 0
          have h : fn t ≤ avTop := Finset.le_sup (f := fn) (Finset.mem_univ t)
          simpa [fn, hut] using h
        have h2 : avTop ≤ b := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hs
        have h3 : fsetTop ut = b + 1 := hu_eq ▸ htop
        omega

/-! ## Section 5: Explicit model `LargeN` of cardinality `2 ^ (2 ^ ℵ₀)` -/

private abbrev Seq : Type := ℕ → Bool

private lemma card_seq : #Seq = 𝔠 := by
  simp [Cardinal.two_power_aleph0]

private lemma card_finset_seq : #(Finset Seq) = 𝔠 := by
  rw [Cardinal.mk_finset_of_infinite, card_seq]

private abbrev FKTask : Type :=
  Σ (F : Finset Seq), Set (Finset F)

private lemma exists_inj_fkTask : ∃ f : FKTask → Seq, Function.Injective f := by
  have hle : #FKTask ≤ #Seq := by
    rw [card_seq, Cardinal.mk_sigma]
    have hsum : (Cardinal.sum fun F : Finset Seq => #(Set (Finset F))) ≤
        Cardinal.sum fun _ : Finset Seq => 𝔠 := by
      refine Cardinal.sum_le_sum _ _ (fun F => ?_)
      exact le_trans (le_of_lt (Cardinal.lt_aleph0_of_finite (Set (Finset F))))
        (le_of_lt Cardinal.aleph0_lt_continuum)
    refine le_trans hsum ?_
    simp [Cardinal.mul_eq_self (le_of_lt Cardinal.aleph0_lt_continuum)]
  rcases hle with ⟨f⟩; exact ⟨f, f.injective⟩

private noncomputable def encFK : FKTask → Seq :=
  Classical.choose exists_inj_fkTask

private lemma encFK_injective : Function.Injective encFK :=
  Classical.choose_spec exists_inj_fkTask

private abbrev Cyl : Type := Σ n : ℕ, Fin n → Bool

private lemma exists_inj_cyl : ∃ f : Cyl → ℕ, Function.Injective f :=
  Countable.exists_injective_nat Cyl

private noncomputable def encCyl : Cyl → ℕ :=
  Classical.choose exists_inj_cyl

private lemma encCyl_injective : Function.Injective encCyl :=
  Classical.choose_spec exists_inj_cyl

private noncomputable def embedCyl (w : Cyl) (s : Seq) : Seq :=
  let c := encCyl w
  fun i =>
    if h : i < w.1 then w.2 ⟨i, h⟩
    else if i % 2 = 0 then s (i / 2 - w.1)
    else propBool ((i / 2) % (2 ^ (c + 1)) = 2 ^ c)

private lemma pow_two_mod_eq_iff (a b : ℕ) :
    (2 ^ a) % (2 ^ (b + 1)) = 2 ^ b ↔ a = b := by
  constructor
  · intro h
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · have ha : 2 ^ a < 2 ^ (b + 1) :=
        Nat.pow_lt_pow_right (by norm_num) (by omega)
      rw [Nat.mod_eq_of_lt ha] at h
      have hlt' : 2 ^ a < 2 ^ b := Nat.pow_lt_pow_right (by norm_num) hlt
      omega
    · rfl
    · have hdvd : 2 ^ (b + 1) ∣ 2 ^ a := Nat.pow_dvd_pow 2 (by omega)
      rw [Nat.mod_eq_zero_of_dvd hdvd] at h
      have hpos : 0 < 2 ^ b := Nat.two_pow_pos b
      omega
  · rintro rfl
    exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self a))

private lemma embedCyl_injective {w₁ w₂ : Cyl} {s₁ s₂ : Seq}
    (h : embedCyl w₁ s₁ = embedCyl w₂ s₂) : w₁ = w₂ ∧ s₁ = s₂ := by
  let c₁ := encCyl w₁
  let c₂ := encCyl w₂
  have hc : c₁ = c₂ := by
    let P := 2 ^ (c₁ + 1) * 2 ^ (c₂ + 1)
    let m := (w₁.1 + w₂.1 + 1) * P + 2 ^ c₁
    let i := 2 * m + 1
    have hPpos : 1 ≤ P := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have hge : w₁.1 + w₂.1 + 1 ≤ m := by
      have hmul : (w₁.1 + w₂.1 + 1) * 1 ≤ (w₁.1 + w₂.1 + 1) * P :=
        Nat.mul_le_mul_left _ hPpos
      rw [Nat.mul_one] at hmul
      exact Nat.le_trans hmul (Nat.le_add_right _ _)
    have hi1 : ¬ i < w₁.1 := by omega
    have hi2 : ¬ i < w₂.1 := by omega
    have hodd : ¬ i % 2 = 0 := by omega
    have hdiv : i / 2 = m := by omega
    have hi := congrFun h i
    simp only [embedCyl, hi1, hi2, hodd, hdiv, ↓reduceDIte, ↓reduceIte] at hi
    have hm1 : m % (2 ^ (c₁ + 1)) = 2 ^ c₁ := by
      have hd : 2 ^ (c₁ + 1) ∣ (w₁.1 + w₂.1 + 1) * P :=
        dvd_mul_of_dvd_right (dvd_mul_right _ _) _
      rcases hd with ⟨q, hq⟩
      change ((w₁.1 + w₂.1 + 1) * P + 2 ^ c₁) % (2 ^ (c₁ + 1)) = 2 ^ c₁
      rw [hq, Nat.mul_add_mod, (pow_two_mod_eq_iff c₁ c₁).mpr rfl]
    have htrue : propBool (m % (2 ^ (c₁ + 1)) = 2 ^ c₁) = true :=
      (propBool_eq_true _).mpr hm1
    change propBool (m % (2 ^ (c₁ + 1)) = 2 ^ c₁) =
        propBool (m % (2 ^ (c₂ + 1)) = 2 ^ c₂) at hi
    rw [htrue] at hi
    have hm2 : m % (2 ^ (c₂ + 1)) = 2 ^ c₂ := (propBool_eq_true _).mp hi.symm
    have hd2 : 2 ^ (c₂ + 1) ∣ (w₁.1 + w₂.1 + 1) * P :=
      dvd_mul_of_dvd_right (dvd_mul_left _ _) _
    rcases hd2 with ⟨q₂, hq₂⟩
    change ((w₁.1 + w₂.1 + 1) * P + 2 ^ c₁) % (2 ^ (c₂ + 1)) = 2 ^ c₂ at hm2
    rw [hq₂, Nat.mul_add_mod] at hm2
    exact (pow_two_mod_eq_iff c₁ c₂).mp hm2
  have hw : w₁ = w₂ := encCyl_injective hc
  subst hw
  refine ⟨rfl, ?_⟩
  ext k
  let i := 2 * (w₁.1 + k)
  have hi1 : ¬ i < w₁.1 := by omega
  have hev : i % 2 = 0 := by omega
  have hdiv : i / 2 - w₁.1 = k := by omega
  have hi := congrFun h i
  simpa only [embedCyl, hi1, hev, hdiv, ↓reduceDIte, ↓reduceIte] using hi

private noncomputable def subTrace (F : Finset Seq) (X : Set Seq) : Finset F :=
  Finset.univ.filter (fun b : F => propBool (b.1 ∈ X) = true)

private lemma mem_subTrace (F : Finset Seq) (X : Set Seq) (b : F) :
    b ∈ subTrace F X ↔ b.1 ∈ X := by
  simp [subTrace, propBool_eq_true]

private def r0Large (X : Set Seq) (u : Seq) : Prop :=
  ∃ (w : Cyl) (t : FKTask), embedCyl w (encFK t) = u ∧ subTrace t.1 X ∈ t.2

private lemma r0Large_sep (n : ℕ) (u₀ : Seq) (xPos xNeg : Finset (Set Seq))
    (uAvoid : Finset Seq) (hDisj : Disjoint xPos xNeg) :
    ∃ u : Seq, u ∉ uAvoid ∧ (∀ i < n, u i = u₀ i) ∧
      (∀ X ∈ xPos, r0Large X u) ∧ (∀ Y ∈ xNeg, ¬ r0Large Y u) := by
  classical
  let pairs : Finset (Set Seq × Set Seq) := xPos ×ˢ xNeg
  have hsep : ∀ p : pairs, ∃ b : Seq, ¬ (b ∈ p.1.1 ↔ b ∈ p.1.2) := by
    intro ⟨⟨X, Y⟩, hp⟩
    rcases Finset.mem_product.mp hp with ⟨hX, hY⟩
    have hne : X ≠ Y := fun heq => Finset.disjoint_left.mp hDisj hX (heq ▸ hY)
    by_contra hall
    simp only [not_exists, not_not] at hall
    exact hne (Set.ext hall)
  let F₀ : Finset Seq := Finset.univ.image (fun p : pairs => Classical.choose (hsep p))
  let constSeq : ℕ → Seq := fun d i => propBool (i = d)
  have hconst_inj : Function.Injective constSeq := by
    intro d₁ d₂ h
    have hd : propBool (d₁ = d₁) = propBool (d₁ = d₂) := congrFun h d₁
    have h1 : propBool (d₁ = d₁) = true := (propBool_eq_true _).mpr rfl
    rw [h1] at hd
    exact (propBool_eq_true _).mp hd.symm
  let w : Cyl := ⟨n, fun i => u₀ i.1⟩
  let mkF : ℕ → Finset Seq := fun d => insert (constSeq d) F₀
  let mkTask : ℕ → FKTask := fun d =>
    ⟨mkF d, { G | ∃ X ∈ xPos, subTrace (mkF d) X = G }⟩
  let cand : ℕ → Seq := fun d => embedCyl w (encFK (mkTask d))
  have hex_d : ∃ d : ℕ, constSeq d ∉ F₀ ∧ cand d ∉ uAvoid := by
    let bad : Set ℕ := { d | constSeq d ∈ F₀ } ∪ { d | cand d ∈ uAvoid }
    have hbad1 : { d : ℕ | constSeq d ∈ F₀ }.Finite :=
      F₀.finite_toSet.preimage hconst_inj.injOn
    have hbad2 : ({ d : ℕ | constSeq d ∉ F₀ ∧ cand d ∈ uAvoid }).Finite := by
      let S₂ := { d : ℕ | constSeq d ∉ F₀ ∧ cand d ∈ uAvoid }
      have hinj2 : Set.InjOn cand S₂ := by
        intro d₁ hd₁ d₂ _ heq
        have ht : mkTask d₁ = mkTask d₂ := encFK_injective (embedCyl_injective heq).2
        have hF : insert (constSeq d₁) F₀ = insert (constSeq d₂) F₀ := congrArg Sigma.fst ht
        have hmem : constSeq d₁ ∈ insert (constSeq d₂) F₀ :=
          hF ▸ Finset.mem_insert_self _ _
        rcases Finset.mem_insert.mp hmem with hcd | hf0
        · exact hconst_inj hcd
        · exact (hd₁.1 hf0).elim
      exact Set.Finite.of_finite_image (uAvoid.finite_toSet.subset
        (by rintro _ ⟨d, hd, rfl⟩; exact hd.2)) hinj2
    have htot : ({ d : ℕ | constSeq d ∈ F₀ ∨ cand d ∈ uAvoid }).Finite := by
      refine (hbad1.union hbad2).subset ?_
      intro d hd
      by_cases h1 : constSeq d ∈ F₀
      · exact Or.inl h1
      · rcases hd with h1' | h2'
        · exact Or.inl h1'
        · exact Or.inr ⟨h1, h2'⟩
    obtain ⟨d, hd⟩ := htot.exists_notMem
    exact ⟨d, fun h1 => hd (Or.inl h1), fun h2 => hd (Or.inr h2)⟩
  obtain ⟨d, _, hdAv⟩ := hex_d
  refine ⟨cand d, hdAv, ?_, ?_, ?_⟩
  · intro i hi
    simp [cand, embedCyl, w, hi]
  · intro X hX
    exact ⟨w, mkTask d, rfl, ⟨X, hX, rfl⟩⟩
  · intro Y hY ⟨w', t', heq, hmem⟩
    obtain ⟨_, hs⟩ := embedCyl_injective heq
    have ht : t' = mkTask d := encFK_injective hs
    subst ht
    rcases hmem with ⟨X, hX, htr⟩
    have hp : (X, Y) ∈ pairs := Finset.mem_product.mpr ⟨hX, hY⟩
    let b : Seq := Classical.choose (hsep ⟨(X, Y), hp⟩)
    have hb_spec : ¬ (b ∈ X ↔ b ∈ Y) := Classical.choose_spec (hsep ⟨(X, Y), hp⟩)
    have hb_mem : b ∈ mkF d :=
      Finset.mem_insert_of_mem (Finset.mem_image_of_mem
        (fun p : pairs => Classical.choose (hsep p))
        (Finset.mem_univ (⟨(X, Y), hp⟩ : pairs)))
    have hiff : (⟨b, hb_mem⟩ : mkF d) ∈ subTrace (mkF d) X ↔
        (⟨b, hb_mem⟩ : mkF d) ∈ subTrace (mkF d) Y := by rw [htr]
    rw [mem_subTrace, mem_subTrace] at hiff
    exact hb_spec hiff

private abbrev PReq : Type := Finset Seq × Finset Seq × ℕ

private lemma card_set_seq : #(Set Seq) = 2 ^ 𝔠 := by
  rw [Cardinal.mk_set, card_seq]

private lemma exists_inj_pReq : ∃ f : PReq → Set Seq, Function.Injective f := by
  have hle : #PReq ≤ #(Set Seq) := by
    simp only [card_set_seq, Cardinal.mk_prod, card_finset_seq, Cardinal.mk_nat, Cardinal.lift_id]
    have hc : ℵ₀ ≤ 𝔠 := le_of_lt Cardinal.aleph0_lt_continuum
    have h1 : 𝔠 * ℵ₀ = 𝔠 := Cardinal.mul_eq_left hc hc Cardinal.aleph0_ne_zero
    have h2 : 𝔠 * 𝔠 = 𝔠 := Cardinal.mul_eq_self hc
    rw [h1, h2]
    exact le_of_lt (Cardinal.cantor 𝔠)
  rcases hle with ⟨f⟩; exact ⟨f, f.injective⟩

private noncomputable def encReq : PReq → Set Seq :=
  Classical.choose exists_inj_pReq

private lemma encReq_injective : Function.Injective encReq :=
  Classical.choose_spec exists_inj_pReq

private def relRLarge (X : Set Seq) (u : Seq) : Prop :=
  (∃ req : PReq, encReq req = X ∧ (u ∈ req.1 ∨ (u ∉ req.2.1 ∧ r0Large X u))) ∨
    ((¬ ∃ req : PReq, encReq req = X) ∧ r0Large X u)

private lemma relRLarge_req (req : PReq) (u : Seq) :
    relRLarge (encReq req) u ↔ u ∈ req.1 ∨ (u ∉ req.2.1 ∧ r0Large (encReq req) u) := by
  constructor
  · rintro (⟨r, hr, h⟩ | ⟨hno, _⟩)
    · rwa [encReq_injective hr] at h
    · exact (hno ⟨req, rfl⟩).elim
  · intro h
    exact Or.inl ⟨req, rfl, h⟩

private noncomputable def badSeqs (X : Set Seq) : Finset Seq := by
  classical
  exact if h : ∃ req : PReq, encReq req = X then
    (Classical.choose h).1 ∪ (Classical.choose h).2.1
  else ∅

private lemma relRLarge_eq_r0 (X : Set Seq) (u : Seq) (hu : u ∉ badSeqs X) :
    relRLarge X u ↔ r0Large X u := by
  classical
  by_cases h : ∃ req : PReq, encReq req = X
  · let req := Classical.choose h
    have hreq : encReq req = X := Classical.choose_spec h
    have hbad : badSeqs X = req.1 ∪ req.2.1 := by unfold badSeqs; exact dif_pos h
    rw [hbad] at hu
    have h1 : u ∉ req.1 := fun hm => hu (Finset.mem_union_left _ hm)
    have h2 : u ∉ req.2.1 := fun hm => hu (Finset.mem_union_right _ hm)
    rw [← hreq, relRLarge_req]
    simp [h1, h2]
  · unfold relRLarge
    exact ⟨fun hr => hr.elim (fun ⟨req, he, _⟩ => (h ⟨req, he⟩).elim) And.right,
      fun hr => Or.inr ⟨h, hr⟩⟩

private abbrev LargeN : Type := Set Seq ⊕ Seq

private instance instStructLargeN : cexLang.Structure LargeN where
  funMap := fun {_} f => f.elim
  RelMap := fun {l} r ts =>
    match l, r with
    | 1, PUnit.unit => Sum.isLeft (ts 0) = true
    | 2, none =>
        match ts 0, ts 1 with
        | Sum.inl X, Sum.inr u => relRLarge X u
        | _, _ => False
    | 2, some n =>
        match ts 0, ts 1 with
        | Sum.inr u, Sum.inr v => ∀ i < n, u i = v i
        | _, _ => False
    | 0, r => r.elim
    | _ + 3, r => r.elim

private lemma largeN_isP_inl (X : Set Seq) : isP (Sum.inl X : LargeN) := rfl
private lemma largeN_isQ_inr (u : Seq) : isQ (Sum.inr u : LargeN) := by
  simp [isQ, isP, pSym, Structure.RelMap]

private lemma largeN_isP_iff (x : LargeN) : isP x ↔ ∃ X, x = Sum.inl X := by
  cases x <;> simp [isP, pSym, Structure.RelMap]

private lemma largeN_isQ_iff (x : LargeN) : isQ x ↔ ∃ u, x = Sum.inr u := by
  cases x <;> simp [isQ, isP, pSym, Structure.RelMap]

private lemma goodModel_largeN : GoodModel LargeN where
  p_nonempty := ⟨Sum.inl ∅, largeN_isP_inl _⟩
  q_nonempty := ⟨Sum.inr (fun _ => false), largeN_isQ_inr _⟩
  r_dom := by
    intro x u h
    cases x <;> cases u <;>
      first | exact h.elim | exact ⟨largeN_isP_inl _, largeN_isQ_inr _⟩
  e_dom := by
    intro n u v h
    cases u <;> cases v <;>
      first | exact h.elim | exact ⟨largeN_isQ_inr _, largeN_isQ_inr _⟩
  e_refl := by
    intro n u hu
    obtain ⟨u, rfl⟩ := (largeN_isQ_iff u).mp hu
    exact fun _ _ => rfl
  e_symm := by
    intro n u v h
    cases u <;> cases v <;> first | exact h.elim | exact fun i hi => (h i hi).symm
  e_trans := by
    intro n u v w h1 h2
    cases u <;> cases v <;> cases w <;>
      first | exact h1.elim | exact h2.elim | exact fun i hi => (h1 i hi).trans (h2 i hi)
  e_zero := by
    intro u v hu hv
    obtain ⟨u, rfl⟩ := (largeN_isQ_iff u).mp hu
    obtain ⟨v, rfl⟩ := (largeN_isQ_iff v).mp hv
    intro i hi; omega
  e_mono := by
    intro n u v h
    cases u <;> cases v <;>
      first | exact h.elim | exact fun i hi => h i (Nat.lt_succ_of_lt hi)
  e_sep := by
    intro u v hu hv h
    obtain ⟨u, rfl⟩ := (largeN_isQ_iff u).mp hu
    obtain ⟨v, rfl⟩ := (largeN_isQ_iff v).mp hv
    congr 1; ext i; exact h (i + 1) i (Nat.lt_succ_self i)
  e_split := by
    intro n u hu
    obtain ⟨u, rfl⟩ := (largeN_isQ_iff u).mp hu
    let v : Seq := Function.update u n (!u n)
    refine ⟨Sum.inr v, largeN_isQ_inr v, ?_, ?_⟩
    · intro i hi
      exact (Function.update_of_ne (Nat.ne_of_lt hi) (!u n) u).symm
    · intro h
      have hn := h n (Nat.lt_succ_self n)
      simp [v] at hn
  e_atMostTwo := by
    intro n u v w huv huw
    cases u with
    | inl _ => exact huv.elim
    | inr u =>
      cases v with
      | inl _ => exact huv.elim
      | inr v =>
        cases w with
        | inl _ => exact huw.elim
        | inr w =>
          have ext1 : ∀ {a b : Seq}, (∀ i < n, a i = b i) → a n = b n →
              ∀ i < n + 1, a i = b i := by
            intro a b hlt heq i hi
            rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h' | rfl
            · exact hlt i h'
            · exact heq
          have hvw : ∀ i < n, v i = w i := fun i hi => (huv i hi).symm.trans (huw i hi)
          cases hun : u n <;> cases hvn : v n <;> cases hwn : w n
          · exact Or.inl (ext1 huv (hun.trans hvn.symm))
          · exact Or.inl (ext1 huv (hun.trans hvn.symm))
          · exact Or.inr (Or.inl (ext1 huw (hun.trans hwn.symm)))
          · exact Or.inr (Or.inr (ext1 hvw (hvn.trans hwn.symm)))
          · exact Or.inr (Or.inr (ext1 hvw (hvn.trans hwn.symm)))
          · exact Or.inr (Or.inl (ext1 huw (hun.trans hwn.symm)))
          · exact Or.inl (ext1 huv (hun.trans hvn.symm))
          · exact Or.inl (ext1 huv (hun.trans hvn.symm))
  p_ext := by
    classical
    intro k m l uPos uNeg xAvoid hPos hNeg hDisj
    have hPos' : ∀ i, ∃ u, uPos i = Sum.inr u := fun i => (largeN_isQ_iff _).mp (hPos i)
    have hNeg' : ∀ j, ∃ u, uNeg j = Sum.inr u := fun j => (largeN_isQ_iff _).mp (hNeg j)
    let fPos : Fin k → Seq := fun i => Classical.choose (hPos' i)
    let fNeg : Fin m → Seq := fun j => Classical.choose (hNeg' j)
    have hfPos : ∀ i, uPos i = Sum.inr (fPos i) := fun i => Classical.choose_spec (hPos' i)
    have hfNeg : ∀ j, uNeg j = Sum.inr (fNeg j) := fun j => Classical.choose_spec (hNeg' j)
    let Upos : Finset Seq := Finset.univ.image fPos
    let Uneg : Finset Seq := Finset.univ.image fNeg
    let avSet : Set (Set Seq) := { X | ∃ t : Fin l, xAvoid t = Sum.inl X }
    have havFin : avSet.Finite := by
      refine (Set.finite_range xAvoid).preimage ?_
      intro X _ Y _ h
      exact Sum.inl.inj h
    have hinj : Function.Injective (fun s : ℕ => encReq (Upos, Uneg, s)) :=
      fun s₁ s₂ h => (Prod.mk.inj (Prod.mk.inj (encReq_injective h)).2).2
    obtain ⟨s, hs⟩ := (havFin.preimage hinj.injOn).exists_notMem
    let X : Set Seq := encReq (Upos, Uneg, s)
    refine ⟨Sum.inl X, largeN_isP_inl X, ?_, ?_, ?_⟩
    · intro i
      rw [hfPos i]
      change relRLarge X (fPos i)
      rw [relRLarge_req]
      exact Or.inl (Finset.mem_image_of_mem fPos (Finset.mem_univ i))
    · intro j
      rw [hfNeg j]
      change ¬ relRLarge X (fNeg j)
      rw [relRLarge_req]
      rintro (h1 | ⟨h2, _⟩)
      · rcases Finset.mem_image.mp h1 with ⟨i, _, hij⟩
        exact hDisj i j (by rw [hfPos i, hfNeg j, hij])
      · exact h2 (Finset.mem_image_of_mem fNeg (Finset.mem_univ j))
    · intro t heq
      exact hs ⟨t, heq.symm⟩
  q_ext := by
    classical
    intro n k m l u₀ xPos xNeg uAvoid hu₀ hPos hNeg hDisj
    obtain ⟨w₀, rfl⟩ := (largeN_isQ_iff u₀).mp hu₀
    have hPos' : ∀ i, ∃ X, xPos i = Sum.inl X := fun i => (largeN_isP_iff _).mp (hPos i)
    have hNeg' : ∀ j, ∃ X, xNeg j = Sum.inl X := fun j => (largeN_isP_iff _).mp (hNeg j)
    let fPos : Fin k → Set Seq := fun i => Classical.choose (hPos' i)
    let fNeg : Fin m → Set Seq := fun j => Classical.choose (hNeg' j)
    have hfPos : ∀ i, xPos i = Sum.inl (fPos i) := fun i => Classical.choose_spec (hPos' i)
    have hfNeg : ∀ j, xNeg j = Sum.inl (fNeg j) := fun j => Classical.choose_spec (hNeg' j)
    let Xpos : Finset (Set Seq) := Finset.univ.image fPos
    let Xneg : Finset (Set Seq) := Finset.univ.image fNeg
    have hXDisj : Disjoint Xpos Xneg := by
      rw [Finset.disjoint_left]
      intro X h1 h2
      rcases Finset.mem_image.mp h1 with ⟨i, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨j, _, hij⟩
      exact hDisj i j (by rw [hfPos i, hfNeg j, hij])
    let directAv : Finset Seq := Finset.univ.biUnion (fun t : Fin l =>
      match uAvoid t with
      | Sum.inr u => {u}
      | Sum.inl _ => ∅)
    let allAv : Finset Seq := directAv ∪ (Xpos ∪ Xneg).biUnion badSeqs
    obtain ⟨u, huAv, huE, huPos, huNeg⟩ := r0Large_sep n w₀ Xpos Xneg allAv hXDisj
    refine ⟨Sum.inr u, largeN_isQ_inr u, huE, ?_, ?_, ?_⟩
    · intro i
      rw [hfPos i]
      have hnotBad : u ∉ badSeqs (fPos i) := fun hb =>
        huAv (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨fPos i, Finset.mem_union_left _ (Finset.mem_image_of_mem fPos
            (Finset.mem_univ i)), hb⟩))
      change relRLarge (fPos i) u
      rw [relRLarge_eq_r0 _ _ hnotBad]
      exact huPos _ (Finset.mem_image_of_mem fPos (Finset.mem_univ i))
    · intro j
      rw [hfNeg j]
      have hnotBad : u ∉ badSeqs (fNeg j) := fun hb =>
        huAv (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨fNeg j, Finset.mem_union_right _ (Finset.mem_image_of_mem fNeg
            (Finset.mem_univ j)), hb⟩))
      change ¬ relRLarge (fNeg j) u
      rw [relRLarge_eq_r0 _ _ hnotBad]
      exact huNeg _ (Finset.mem_image_of_mem fNeg (Finset.mem_univ j))
    · intro t heq
      refine huAv (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ t, ?_⟩))
      rw [← heq]
      exact Finset.mem_singleton_self u

private lemma card_largeN : #LargeN = 2 ^ 𝔠 := by
  rw [Cardinal.mk_sum, card_set_seq, card_seq, Cardinal.lift_id, Cardinal.lift_id]
  refine Cardinal.add_eq_left ?_ (le_of_lt (Cardinal.cantor 𝔠))
  exact le_trans (le_of_lt Cardinal.aleph0_lt_continuum) (le_of_lt (Cardinal.cantor 𝔠))

private lemma not_countable_largeN : ¬ Countable LargeN := by
  intro hc
  have hle : #LargeN ≤ ℵ₀ := Cardinal.mk_le_aleph0_iff.mpr hc
  rw [card_largeN] at hle
  have hlt : ℵ₀ < 2 ^ 𝔠 :=
    lt_trans Cardinal.aleph0_lt_continuum (Cardinal.cantor 𝔠)
  exact not_lt_of_ge hle hlt

/-! ## Section 6: Every ultrahomogeneous model of `scottPhi` has cardinality at most `2 ^ ℵ₀` -/

private def eSetoid {H : Type} [cexLang.Structure H] (hH : GoodModel H) (n : ℕ) :
    Setoid { u : H // isQ u } where
  r := fun u v => relE n u.1 v.1
  iseqv :=
    { refl := fun u => hH.e_refl n u.1 u.2
      symm := fun h => hH.e_symm n _ _ h
      trans := fun h1 h2 => hH.e_trans n _ _ _ h1 h2 }

private lemma card_q_le_continuum {H : Type} [cexLang.Structure H] (hH : GoodModel H) :
    #{ u : H // isQ u } ≤ 𝔠 := by
  let Q := { u : H // isQ u }
  let code : Q → Seq := fun u n =>
    let r : Q := Quotient.out (@Quotient.mk Q (eSetoid hH n) u)
    propBool (relE (n + 1) u.1 r.1)
  have hinj : Function.Injective code := by
    intro u v huv
    have hall : ∀ n : ℕ, relE n u.1 v.1 := by
      intro n
      induction n with
      | zero => exact hH.e_zero u.1 v.1 u.2 v.2
      | succ n ih =>
        have hq : @Quotient.mk Q (eSetoid hH n) u = @Quotient.mk Q (eSetoid hH n) v :=
          @Quotient.sound Q (eSetoid hH n) u v ih
        let r : Q := Quotient.out (@Quotient.mk Q (eSetoid hH n) u)
        have hru : relE n r.1 u.1 := @Quotient.mk_out Q (eSetoid hH n) u
        have hrv : relE n r.1 v.1 := hH.e_trans n _ _ _ hru ih
        have hcn : propBool (relE (n + 1) u.1 r.1) = propBool (relE (n + 1) v.1 r.1) := by
          have hv : code u n = code v n := congrFun huv n
          dsimp only [code] at hv
          rwa [← hq] at hv
        by_cases hur : relE (n + 1) u.1 r.1
        · have ht : propBool (relE (n + 1) u.1 r.1) = true := (propBool_eq_true _).mpr hur
          rw [ht] at hcn
          have hvr : relE (n + 1) v.1 r.1 := (propBool_eq_true _).mp hcn.symm
          exact hH.e_trans (n + 1) _ _ _ hur (hH.e_symm (n + 1) _ _ hvr)
        · have hvr : ¬ relE (n + 1) v.1 r.1 := fun h' =>
            hur ((propBool_eq_true _).mp (hcn.trans ((propBool_eq_true _).mpr h')))
          rcases hH.e_atMostTwo n r.1 u.1 v.1 hru hrv with h' | h' | h'
          · exact (hur (hH.e_symm (n + 1) _ _ h')).elim
          · exact (hvr (hH.e_symm (n + 1) _ _ h')).elim
          · exact h'
    exact Subtype.ext (hH.e_sep u.1 v.1 u.2 v.2 hall)
  rw [← card_seq]
  exact Cardinal.mk_le_of_injective hinj

private lemma finite_eQuot {H : Type} [cexLang.Structure H] (hH : GoodModel H) :
    ∀ n : ℕ, Finite (Quotient (eSetoid hH n))
  | 0 => by
    have hsub : Subsingleton (Quotient (eSetoid hH 0)) :=
      ⟨fun a b => Quotient.inductionOn₂ a b
        (fun u v => Quotient.sound (hH.e_zero u.1 v.1 u.2 v.2))⟩
    exact @Finite.of_subsingleton _ hsub
  | n + 1 => by
    have hfn : Finite (Quotient (eSetoid hH n)) := finite_eQuot hH n
    let Q := { u : H // isQ u }
    let proj : Quotient (eSetoid hH (n + 1)) → Quotient (eSetoid hH n) :=
      Quotient.lift (fun u => @Quotient.mk Q (eSetoid hH n) u)
        (fun _ _ h => @Quotient.sound Q (eSetoid hH n) _ _ (hH.e_mono n _ _ h))
    let tag : Quotient (eSetoid hH (n + 1)) → Quotient (eSetoid hH n) × Bool := fun c =>
      let u : Q := c.out
      let r : Q := (proj c).out
      (proj c, propBool (relE (n + 1) u.1 r.1))
    have hinj : Function.Injective tag := by
      intro c₁ c₂ h
      obtain ⟨hp, hb⟩ := Prod.mk.inj h
      let u₁ : Q := c₁.out
      let u₂ : Q := c₂.out
      let r : Q := (proj c₁).out
      have hpr1 : proj c₁ = @Quotient.mk Q (eSetoid hH n) u₁ := by
        have hc1 : @Quotient.mk Q (eSetoid hH (n + 1)) u₁ = c₁ := Quotient.out_eq c₁
        rw [← hc1]; rfl
      have hpr2 : proj c₂ = @Quotient.mk Q (eSetoid hH n) u₂ := by
        have hc2 : @Quotient.mk Q (eSetoid hH (n + 1)) u₂ = c₂ := Quotient.out_eq c₂
        rw [← hc2]; rfl
      have hru1 : relE n r.1 u₁.1 := by
        have hm : @Quotient.mk Q (eSetoid hH n) r = @Quotient.mk Q (eSetoid hH n) u₁ :=
          (Quotient.out_eq (proj c₁)).trans hpr1
        exact @Quotient.exact Q (eSetoid hH n) _ _ hm
      have hru2 : relE n r.1 u₂.1 := by
        have hm : @Quotient.mk Q (eSetoid hH n) r = @Quotient.mk Q (eSetoid hH n) u₂ :=
          (Quotient.out_eq (proj c₁)).trans (hp.trans hpr2)
        exact @Quotient.exact Q (eSetoid hH n) _ _ hm
      change propBool (relE (n + 1) u₁.1 r.1) =
          propBool (relE (n + 1) u₂.1 (proj c₂).out.1) at hb
      rw [← hp] at hb
      have hu12 : relE (n + 1) u₁.1 u₂.1 := by
        by_cases h1 : relE (n + 1) u₁.1 r.1
        · have ht : propBool (relE (n + 1) u₁.1 r.1) = true := (propBool_eq_true _).mpr h1
          rw [ht] at hb
          have h2 : relE (n + 1) u₂.1 r.1 := (propBool_eq_true _).mp hb.symm
          exact hH.e_trans (n + 1) _ _ _ h1 (hH.e_symm (n + 1) _ _ h2)
        · have h2 : ¬ relE (n + 1) u₂.1 r.1 := fun h' =>
            h1 ((propBool_eq_true _).mp (hb.trans ((propBool_eq_true _).mpr h')))
          rcases hH.e_atMostTwo n r.1 u₁.1 u₂.1 hru1 hru2 with h' | h' | h'
          · exact (h1 (hH.e_symm (n + 1) _ _ h')).elim
          · exact (h2 (hH.e_symm (n + 1) _ _ h')).elim
          · exact h'
      rw [← Quotient.out_eq c₁, ← Quotient.out_eq c₂]
      exact @Quotient.sound Q (eSetoid hH (n + 1)) u₁ u₂ hu12
    have hprod : Finite (Quotient (eSetoid hH n) × Bool) := @Finite.instProd _ _ hfn inferInstance
    exact @Finite.of_injective _ _ hprod tag hinj

private lemma exists_aut_p {H : Type} [cexLang.Structure H] (hH : GoodModel H)
    (hHom : cexLang.IsUltrahomogeneous H) {x y : H} (hx : isP x) (hy : isP y) :
    ∃ g : H ≃[cexLang] H, g x = y := by
  let S : cexLang.Substructure H := setSubstructure {x}
  have hFG : S.FG := by
    refine ⟨{x}, le_antisymm ?_ ?_⟩
    · rw [Substructure.closure_le]
      intro z hz
      change z ∈ ({x} : Set H)
      simpa only [Finset.coe_singleton] using hz
    · intro z hz
      have hz' : z ∈ ({x} : Set H) := hz
      apply Substructure.subset_closure
      simpa only [Finset.coe_singleton] using hz'
  let f : S ↪[cexLang] H :=
    { toFun := fun _ => y
      inj' := by
        intro ⟨a, ha⟩ ⟨b, hb⟩ _
        apply Subtype.ext
        exact (Set.mem_singleton_iff.mp ha).trans (Set.mem_singleton_iff.mp hb).symm
      map_fun' := fun {_} fn => fn.elim
      map_rel' := by
        intro l r ts
        cases l with
        | zero => exact r.elim
        | succ l =>
          cases l with
          | zero =>
            have ht0 : (ts 0).1 = x := Set.mem_singleton_iff.mp (ts 0).2
            change Structure.RelMap r (fun _ => y) ↔ Structure.RelMap r (S.subtype ∘ ts)
            rw [rel1_iff, rel1_iff]
            simp only [Function.comp_apply, Substructure.coe_subtype, ht0]
            exact ⟨fun _ => hx, fun _ => hy⟩
          | succ l =>
            cases l with
            | zero =>
              have ht0 : (ts 0).1 = x := Set.mem_singleton_iff.mp (ts 0).2
              have ht1 : (ts 1).1 = x := Set.mem_singleton_iff.mp (ts 1).2
              change Structure.RelMap r (fun _ => y) ↔ Structure.RelMap r (S.subtype ∘ ts)
              cases r with
              | none =>
                change Structure.RelMap (L := cexLang) (n := 2) rSym (fun _ => y) ↔
                  Structure.RelMap (L := cexLang) (n := 2) rSym (S.subtype ∘ ts)
                rw [rel2_none_iff, rel2_none_iff]
                simp only [Function.comp_apply, Substructure.coe_subtype, ht0, ht1]
                exact ⟨fun h => ((hH.r_dom _ _ h).2 hy).elim,
                  fun h => ((hH.r_dom _ _ h).2 hx).elim⟩
              | some n =>
                change Structure.RelMap (L := cexLang) (n := 2) (eSym n) (fun _ => y) ↔
                  Structure.RelMap (L := cexLang) (n := 2) (eSym n) (S.subtype ∘ ts)
                rw [rel2_some_iff, rel2_some_iff]
                simp only [Function.comp_apply, Substructure.coe_subtype, ht0, ht1]
                exact ⟨fun h => ((hH.e_dom n _ _ h).1 hy).elim,
                  fun h => ((hH.e_dom n _ _ h).1 hx).elim⟩
            | succ l => exact r.elim }
  obtain ⟨g, hg⟩ := hHom S hFG f
  have hxS : x ∈ S := Set.mem_singleton x
  have heval := congrArg (fun e : S ↪[cexLang] H => e ⟨x, hxS⟩) hg
  exact ⟨g, heval.symm⟩

private lemma aut_map_q {H : Type} [cexLang.Structure H] (g : H ≃[cexLang] H)
    {u : H} (hu : isQ u) : isQ (g u) := by
  intro hp
  apply hu
  have h := (g.map_rel (n := 1) pSym ![u]).mp
  have hc : (g ∘ ![u]) = ![g u] := by ext i; rw [Fin.eq_zero i]; rfl
  exact h (hc.symm ▸ hp)

private lemma aut_map_r {H : Type} [cexLang.Structure H] (g : H ≃[cexLang] H) (x u : H) :
    relR (g x) (g u) ↔ relR x u := by
  have h := g.map_rel (n := 2) rSym ![x, u]
  have hc : (g ∘ ![x, u]) = ![g x, g u] := by
    ext i; rcases i with ⟨_ | _ | i, hi⟩ <;> first | rfl | omega
  rwa [hc] at h

private lemma aut_map_e {H : Type} [cexLang.Structure H] (g : H ≃[cexLang] H)
    (n : ℕ) (u v : H) : relE n (g u) (g v) ↔ relE n u v := by
  have h := g.map_rel (n := 2) (eSym n) ![u, v]
  have hc : (g ∘ ![u, v]) = ![g u, g v] := by
    ext i; rcases i with ⟨_ | _ | i, hi⟩ <;> first | rfl | omega
  rwa [hc] at h

private lemma card_p_le_continuum {H : Type} [cexLang.Structure H] (hH : GoodModel H)
    (hHom : cexLang.IsUltrahomogeneous H) : #{ x : H // isP x } ≤ 𝔠 := by
  let P := { x : H // isP x }
  let Q := { u : H // isQ u }
  obtain ⟨x₀, hx₀⟩ := hH.p_nonempty
  let aut : P → (H ≃[cexLang] H) := fun y =>
    Classical.choose (exists_aut_p hH hHom hx₀ y.2)
  have haut : ∀ y : P, aut y x₀ = y.1 := fun y =>
    Classical.choose_spec (exists_aut_p hH hHom hx₀ y.2)
  let D : Type := Σ n : ℕ, Quotient (eSetoid hH n)
  have hD_cnt : Countable D :=
    @instCountableSigma ℕ (fun n => Quotient (eSetoid hH n)) _
      (fun n => @Finite.to_countable _ (finite_eQuot hH n))
  let dPt : D → Q := fun d => d.2.out
  let fp : P → (D → Q) := fun y d => ⟨aut y (dPt d).1, aut_map_q (aut y) (dPt d).2⟩
  have hfp_inj : Function.Injective fp := by
    intro y₁ y₂ heq
    have hagree : ∀ u : Q, aut y₁ u.1 = aut y₂ u.1 := by
      intro u
      refine hH.e_sep _ _ (aut_map_q (aut y₁) u.2) (aut_map_q (aut y₂) u.2) (fun n => ?_)
      let d : D := ⟨n, @Quotient.mk Q (eSetoid hH n) u⟩
      have hud : relE n u.1 (dPt d).1 := hH.e_symm n _ _ (@Quotient.mk_out Q (eSetoid hH n) u)
      have h1 : relE n (aut y₁ u.1) (aut y₁ (dPt d).1) := (aut_map_e (aut y₁) n _ _).mpr hud
      have h2 : relE n (aut y₂ u.1) (aut y₂ (dPt d).1) := (aut_map_e (aut y₂) n _ _).mpr hud
      have hd : aut y₁ (dPt d).1 = aut y₂ (dPt d).1 := congrArg Subtype.val (congrFun heq d)
      rw [hd] at h1
      exact hH.e_trans n _ _ _ h1 (hH.e_symm n _ _ h2)
    have hsameR : ∀ v : Q, relR y₁.1 v.1 ↔ relR y₂.1 v.1 := by
      intro v
      let u : Q := ⟨(aut y₁).symm v.1, aut_map_q (aut y₁).symm v.2⟩
      have h1u : aut y₁ u.1 = v.1 := (aut y₁).apply_symm_apply v.1
      have h2u : aut y₂ u.1 = v.1 := (hagree u).symm.trans h1u
      calc
        relR y₁.1 v.1 ↔ relR (aut y₁ x₀) (aut y₁ u.1) := by rw [haut y₁, h1u]
        _ ↔ relR x₀ u.1 := aut_map_r (aut y₁) x₀ u.1
        _ ↔ relR (aut y₂ x₀) (aut y₂ u.1) := (aut_map_r (aut y₂) x₀ u.1).symm
        _ ↔ relR y₂.1 v.1 := by rw [haut y₂, h2u]
    by_contra hne
    have hval : y₁.1 ≠ y₂.1 := fun h => hne (Subtype.ext h)
    obtain ⟨u₀, hu₀⟩ := hH.q_nonempty
    obtain ⟨v, hvQ, _, hvPos, hvNeg, _⟩ :=
      hH.q_ext 0 1 1 0 u₀ ![y₁.1] ![y₂.1] Fin.elim0 hu₀
        (fun i => by rw [Fin.eq_zero i]; exact y₁.2)
        (fun j => by rw [Fin.eq_zero j]; exact y₂.2)
        (fun i j => by rw [Fin.eq_zero i, Fin.eq_zero j]; exact hval)
    exact hvNeg 0 ((hsameR ⟨v, hvQ⟩).mp (hvPos 0))
  calc
    #P ≤ #(D → Q) := Cardinal.mk_le_of_injective hfp_inj
    _ = (#Q) ^ (#D) := by simp only [Cardinal.mk_arrow, Cardinal.lift_id]
    _ ≤ 𝔠 ^ (#D) := Cardinal.power_le_power_right (card_q_le_continuum hH)
    _ ≤ 𝔠 ^ ℵ₀ := Cardinal.power_le_power_left
        (ne_of_gt (lt_trans Cardinal.aleph0_pos Cardinal.aleph0_lt_continuum))
        (@Cardinal.mk_le_aleph0 D hD_cnt)
    _ = 𝔠 := Cardinal.continuum_power_aleph0

private lemma card_le_continuum_of_homog {H : Type} [cexLang.Structure H]
    (hH : GoodModel H) (hHom : cexLang.IsUltrahomogeneous H) : #H ≤ 𝔠 := by
  have heq : #H = #{ x : H // isP x } + #{ u : H // isQ u } := by
    have e : { x : H // isP x } ⊕ { u : H // ¬ isP u } ≃ H :=
      @Equiv.sumCompl H isP (Classical.decPred isP)
    rw [← Cardinal.mk_congr e, Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    rfl
  rw [heq]
  exact Cardinal.add_le_of_le (le_of_lt Cardinal.aleph0_lt_continuum)
    (card_p_le_continuum hH hHom) (card_q_le_continuum hH)

end MO67386Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_67386.main) := by
  rintro ⟨_, hQ2⟩
  have hne : Nonempty MO67386Proof.CountM := ⟨Sum.inl (∅, 0)⟩
  have hHomM : MO67386Proof.cexLang.IsUltrahomogeneous MO67386Proof.CountM :=
    MO67386Proof.isUltrahomogeneous_of_goodModel MO67386Proof.goodModel_countM
  have hScottM : OMA.S_mo_67386.IsScottSentence MO67386Proof.cexLang
      MO67386Proof.CountM MO67386Proof.scottPhi :=
    MO67386Proof.isScottSentence_of_goodModel MO67386Proof.goodModel_countM
  have hRealN : MO67386Proof.scottPhi.Realizes MO67386Proof.LargeN :=
    (MO67386Proof.realizes_scottPhi MO67386Proof.LargeN).mpr MO67386Proof.goodModel_largeN
  obtain ⟨H, instH, hRealH, hHomH, hCardH⟩ :=
    @hQ2 MO67386Proof.cexLang MO67386Proof.instCountableCexSymbols
      MO67386Proof.CountM MO67386Proof.instStructCountM hne inferInstance
      hHomM MO67386Proof.scottPhi hScottM
      MO67386Proof.LargeN MO67386Proof.instStructLargeN
      MO67386Proof.not_countable_largeN hRealN
  have hGH : @MO67386Proof.GoodModel H instH :=
    (@MO67386Proof.realizes_scottPhi H instH).mp hRealH
  have hle : Cardinal.mk H ≤ Cardinal.continuum :=
    @MO67386Proof.card_le_continuum_of_homog H instH hGH hHomH
  rw [hCardH, MO67386Proof.card_largeN] at hle
  exact not_lt_of_ge hle (Cardinal.cantor Cardinal.continuum)
