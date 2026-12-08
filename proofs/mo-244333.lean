import OMAStatements.S_mo_244333
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.Gluing
import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.Smooth.StandardSmooth

open AlgebraicGeometry CategoryTheory Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped MonObj GrpObj ModObj TensorProduct

open OMA.S_mo_244333

namespace Mo244333

noncomputable abbrev baseC : Scheme.{0} := Spec (.of ℂ)

def IsConnectedLinearAlgGroup (G : Over baseC) [GrpObj G] : Prop :=
  IsAffine G.left ∧ IsReduced G.left ∧ ConnectedSpace G.left ∧ LocallyOfFiniteType G.hom

noncomputable def conjugateHom {G N : Over baseC} [GrpObj G] (j : N ⟶ G) : G ⊗ N ⟶ G :=
  lift (lift (fst G N) (snd G N ≫ j) ≫ μ[G]) (fst G N ≫ ι[G]) ≫ μ[G]

def IsConnectedSemisimpleAlgGroup (G : Over baseC) [GrpObj G] : Prop :=
  IsConnectedLinearAlgGroup G ∧
    ¬ IsIso G.hom ∧
    ∀ (N : Over baseC) [GrpObj N] [IsCommMonObj N] (j : N ⟶ G) [IsMonHom j],
      IsConnectedLinearAlgGroup N →
      IsClosedImmersion j.left →
      (∃ conj : G ⊗ N ⟶ N, conj ≫ j = conjugateHom j) →
      IsIso N.hom

/-! ### Part 1: The connected semisimple complex algebraic group `SL₂(ℂ)` -/

/-- Natural bijection `(X ⟶ Spec R) ≃ (R ⟶ Γ(X, ⊤))`. -/
noncomputable def toSpecEquiv (X : Scheme.{0}) (R : CommRingCat.{0}) :
    (X ⟶ Spec R) ≃ (R ⟶ Γ(X, ⊤)) where
  toFun f := (Scheme.ΓSpecIso R).inv ≫ f.appTop
  invFun φ := X.toSpecΓ ≫ Spec.map φ
  left_inv f := by
    change X.toSpecΓ ≫ Spec.map ((Scheme.ΓSpecIso R).inv ≫ f.appTop) = f
    rw [Spec.map_comp, ← Scheme.toSpecΓ_naturality_assoc]
    simp
  right_inv φ := by
    change (Scheme.ΓSpecIso R).inv ≫ (X.toSpecΓ ≫ Spec.map φ).appTop = φ
    rw [Scheme.Hom.comp_appTop, ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality,
      Category.assoc, Scheme.toSpecΓ_appTop, Iso.inv_hom_id, Category.comp_id]

lemma toSpecEquiv_comp_left {X Y : Scheme.{0}} (u : X ⟶ Y) {R : CommRingCat.{0}}
    (f : Y ⟶ Spec R) :
    toSpecEquiv X R (u ≫ f) = toSpecEquiv Y R f ≫ u.appTop := by
  simp [toSpecEquiv]

lemma toSpecEquiv_comp_right {X : Scheme.{0}} {R S : CommRingCat.{0}}
    (f : X ⟶ Spec R) (φ : S ⟶ R) :
    toSpecEquiv X S (f ≫ Spec.map φ) = φ ≫ toSpecEquiv X R f := by
  simp only [toSpecEquiv, Equiv.coe_fn_mk, Scheme.Hom.comp_appTop,
    ← Scheme.ΓSpecIso_inv_naturality_assoc]

noncomputable def sl2Rel : MvPolynomial (Fin 2 × Fin 2) ℂ :=
  MvPolynomial.X (0, 0) * MvPolynomial.X (1, 1) -
    MvPolynomial.X (0, 1) * MvPolynomial.X (1, 0) - 1

noncomputable def sl2Ideal : Ideal (MvPolynomial (Fin 2 × Fin 2) ℂ) :=
  Ideal.span {sl2Rel}

abbrev SL2Ring : Type := MvPolynomial (Fin 2 × Fin 2) ℂ ⧸ sl2Ideal

noncomputable def sl2Coord (ij : Fin 2 × Fin 2) : SL2Ring :=
  Ideal.Quotient.mk sl2Ideal (MvPolynomial.X ij)

lemma sl2Coord_det :
    sl2Coord (0, 0) * sl2Coord (1, 1) - sl2Coord (0, 1) * sl2Coord (1, 0) = 1 := by
  have h : Ideal.Quotient.mk sl2Ideal sl2Rel = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  rw [← sub_eq_zero]
  simpa only [sl2Rel, sl2Coord, map_sub, map_mul, map_one] using h

noncomputable def sl2AlgHomEquiv (A : Type) [CommRing A] [Algebra ℂ A] :
    (SL2Ring →ₐ[ℂ] A) ≃ Matrix.SpecialLinearGroup (Fin 2) A where
  toFun φ :=
    ⟨Matrix.of fun i j => φ (sl2Coord (i, j)), by
      rw [Matrix.det_fin_two]
      simp only [Matrix.of_apply, ← map_mul, ← map_sub, sl2Coord_det, map_one]⟩
  invFun M :=
    Ideal.Quotient.liftₐ sl2Ideal (MvPolynomial.aeval fun ij : Fin 2 × Fin 2 => M.1 ij.1 ij.2)
      (by
        intro p hp
        rcases Ideal.mem_span_singleton.mp hp with ⟨q, rfl⟩
        rw [map_mul]
        have hdet : (MvPolynomial.aeval fun ij : Fin 2 × Fin 2 => M.1 ij.1 ij.2) sl2Rel = 0 := by
          simp only [sl2Rel, map_sub, map_mul, map_one, MvPolynomial.aeval_X]
          have hm := M.2
          rw [Matrix.det_fin_two] at hm
          rw [hm, sub_self]
        rw [hdet, zero_mul])
  left_inv φ := by
    apply AlgHom.ext
    intro x
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    induction p using MvPolynomial.induction_on with
    | C a =>
      change (MvPolynomial.aeval _) (MvPolynomial.C a) = φ (algebraMap ℂ SL2Ring a)
      simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p ij hp =>
      simp only [map_mul, hp]
      congr 1
      change (MvPolynomial.aeval _) (MvPolynomial.X ij) = φ (sl2Coord ij)
      simp
  right_inv M := by
    ext i j
    change (MvPolynomial.aeval fun ij : Fin 2 × Fin 2 => M.1 ij.1 ij.2)
      (MvPolynomial.X (i, j)) = M.1 i j
    exact MvPolynomial.aeval_X _ (i, j)

lemma sl2AlgHomEquiv_symm_coord {A : Type} [CommRing A] [Algebra ℂ A]
    (M : Matrix.SpecialLinearGroup (Fin 2) A) (i j : Fin 2) :
    (sl2AlgHomEquiv A).symm M (sl2Coord (i, j)) = M.1 i j :=
  congrArg (fun N : Matrix.SpecialLinearGroup (Fin 2) A => N.1 i j)
    ((sl2AlgHomEquiv A).right_inv M)

/-- Helper transferring a ring equivalence to `SpecialLinearGroup (Fin 2)`. -/
def sl2MapRingEquiv {A B : Type} [CommRing A] [CommRing B] (e : A ≃+* B) :
    Matrix.SpecialLinearGroup (Fin 2) A ≃* Matrix.SpecialLinearGroup (Fin 2) B where
  toFun := Matrix.SpecialLinearGroup.map e.toRingHom
  invFun := Matrix.SpecialLinearGroup.map e.symm.toRingHom
  left_inv M := by ext i j; simp
  right_inv M := by ext i j; simp
  map_mul' := map_mul _

/-- The scheme `SL₂(ℂ)` over `Spec ℂ`. -/
noncomputable def sl2Over : Over baseC :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℂ SL2Ring)))

instance : IsAffine sl2Over.left := by
  dsimp [sl2Over]; infer_instance

instance : LocallyOfFiniteType sl2Over.hom := by
  dsimp [sl2Over]
  rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType), CommRingCat.hom_ofHom,
    RingHom.finiteType_algebraMap]
  exact Algebra.FiniteType.of_surjective
    (Ideal.Quotient.mkₐ ℂ sl2Ideal) Ideal.Quotient.mk_surjective

/-- Morphisms `T ⟶ sl2Over` in `Over baseC` correspond naturally to `SL₂(Γ(T.left, ⊤))`. -/
noncomputable def sl2HomEquiv (T : Over baseC) :
    (T ⟶ sl2Over) ≃ Matrix.SpecialLinearGroup (Fin 2) Γ(T.left, ⊤) where
  toFun f :=
    ⟨Matrix.of fun i j => (toSpecEquiv T.left (.of SL2Ring) f.left).hom (sl2Coord (i, j)), by
      rw [Matrix.det_fin_two]
      simp only [Matrix.of_apply, ← map_mul, ← map_sub, sl2Coord_det, map_one]⟩
  invFun M :=
    let baseHom : ℂ →+* Γ(T.left, ⊤) := (toSpecEquiv T.left (.of ℂ) T.hom).hom
    letI : Algebra ℂ Γ(T.left, ⊤) := baseHom.toAlgebra
    let φ : SL2Ring →ₐ[ℂ] Γ(T.left, ⊤) := (sl2AlgHomEquiv Γ(T.left, ⊤)).symm M
    Over.homMk ((toSpecEquiv T.left (.of SL2Ring)).symm (CommRingCat.ofHom φ.toRingHom))
      (by
        apply (toSpecEquiv T.left (.of ℂ)).injective
        dsimp [sl2Over]
        rw [toSpecEquiv_comp_right, Equiv.apply_symm_apply]
        ext c
        exact φ.commutes c)
  left_inv f := by
    ext1
    apply (toSpecEquiv T.left (.of SL2Ring)).injective
    let baseHom : ℂ →+* Γ(T.left, ⊤) := (toSpecEquiv T.left (.of ℂ) T.hom).hom
    let : Algebra ℂ Γ(T.left, ⊤) := baseHom.toAlgebra
    have hsub : (toSpecEquiv T.left (.of SL2Ring))
        ((toSpecEquiv T.left (.of SL2Ring)).symm
          (CommRingCat.ofHom ((sl2AlgHomEquiv Γ(T.left, ⊤)).symm
            ⟨Matrix.of fun i j =>
              (toSpecEquiv T.left (.of SL2Ring) f.left).hom (sl2Coord (i, j)), by
                rw [Matrix.det_fin_two]
                simp only [Matrix.of_apply, ← map_mul, ← map_sub, sl2Coord_det,
                  map_one]⟩).toRingHom)) =
        toSpecEquiv T.left (.of SL2Ring) f.left := by
      rw [Equiv.apply_symm_apply]
      let rf : SL2Ring →ₐ[ℂ] Γ(T.left, ⊤) :=
        { (toSpecEquiv T.left (.of SL2Ring) f.left).hom with
          commutes' := fun c => by
            have hw := congrArg (toSpecEquiv T.left (.of ℂ)) f.w
            dsimp [sl2Over] at hw
            rw [toSpecEquiv_comp_right] at hw
            exact congrArg (fun g : CommRingCat.of ℂ ⟶ Γ(T.left, ⊤) => g.hom c) hw }
      exact CommRingCat.hom_ext (RingHom.ext fun x => AlgHom.congr_fun ((sl2AlgHomEquiv Γ(T.left,
        ⊤)).left_inv rf) x)
    exact hsub
  right_inv M := by
    let baseHom : ℂ →+* Γ(T.left, ⊤) := (toSpecEquiv T.left (.of ℂ) T.hom).hom
    let : Algebra ℂ Γ(T.left, ⊤) := baseHom.toAlgebra
    ext i j
    change ((toSpecEquiv T.left (.of SL2Ring))
      ((toSpecEquiv T.left (.of SL2Ring)).symm
        (CommRingCat.ofHom ((sl2AlgHomEquiv Γ(T.left, ⊤)).symm M).toRingHom))).hom
      (sl2Coord (i, j)) = M.1 i j
    rw [Equiv.apply_symm_apply]
    exact sl2AlgHomEquiv_symm_coord M i j

lemma sl2HomEquiv_comp {T₁ T₂ : Over baseC} (u : T₁ ⟶ T₂) (f : T₂ ⟶ sl2Over) :
    sl2HomEquiv T₁ (u ≫ f) =
      Matrix.SpecialLinearGroup.map u.left.appTop.hom (sl2HomEquiv T₂ f) := by
  ext i j
  dsimp [sl2HomEquiv, Matrix.SpecialLinearGroup.map]
  exact congrArg (fun g : CommRingCat.of SL2Ring ⟶ Γ(T₁.left, ⊤) => g.hom (sl2Coord (i, j)))
    (toSpecEquiv_comp_left u.left f.left)

lemma sl2HomEquiv_symm_comp {T₁ T₂ : Over baseC} (u : T₁ ⟶ T₂)
    (M : Matrix.SpecialLinearGroup (Fin 2) Γ(T₂.left, ⊤)) :
    u ≫ (sl2HomEquiv T₂).symm M =
      (sl2HomEquiv T₁).symm (Matrix.SpecialLinearGroup.map u.left.appTop.hom M) := by
  apply (sl2HomEquiv T₁).injective
  rw [sl2HomEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

noncomputable def sl2One : 𝟙_ (Over baseC) ⟶ sl2Over :=
  (sl2HomEquiv (𝟙_ (Over baseC))).symm 1

noncomputable def sl2Mul : sl2Over ⊗ sl2Over ⟶ sl2Over :=
  (sl2HomEquiv (sl2Over ⊗ sl2Over)).symm
    (sl2HomEquiv _ (fst sl2Over sl2Over) * sl2HomEquiv _ (snd sl2Over sl2Over))

lemma sl2HomEquiv_sl2One {T : Over baseC} (u : T ⟶ 𝟙_ (Over baseC)) :
    sl2HomEquiv T (u ≫ sl2One) = 1 := by
  dsimp [sl2One]
  rw [sl2HomEquiv_symm_comp, map_one, Equiv.apply_symm_apply]

lemma sl2HomEquiv_comp_sl2Mul {T : Over baseC} (u : T ⟶ sl2Over ⊗ sl2Over) :
    sl2HomEquiv T (u ≫ sl2Mul) =
      sl2HomEquiv T (u ≫ fst sl2Over sl2Over) * sl2HomEquiv T (u ≫ snd sl2Over sl2Over) := by
  dsimp [sl2Mul]
  rw [sl2HomEquiv_symm_comp, Equiv.apply_symm_apply, map_mul, ← sl2HomEquiv_comp,
    ← sl2HomEquiv_comp]

noncomputable instance : MonObj sl2Over where
  one := sl2One
  mul := sl2Mul
  one_mul := by
    apply (sl2HomEquiv _).injective
    rw [sl2HomEquiv_comp_sl2Mul, whiskerRight_fst, sl2HomEquiv_sl2One, _root_.one_mul,
      whiskerRight_snd]
    rfl
  mul_one := by
    apply (sl2HomEquiv _).injective
    rw [sl2HomEquiv_comp_sl2Mul, whiskerLeft_snd, sl2HomEquiv_sl2One, _root_.mul_one,
      whiskerLeft_fst]
    rfl
  mul_assoc := by
    apply (sl2HomEquiv _).injective
    rw [sl2HomEquiv_comp_sl2Mul, whiskerRight_fst, whiskerRight_snd, sl2HomEquiv_comp_sl2Mul,
      _root_.mul_assoc, ← Category.assoc (α_ sl2Over sl2Over sl2Over).hom,
      sl2HomEquiv_comp_sl2Mul, Category.assoc, Category.assoc,
      whiskerLeft_fst, whiskerLeft_snd, associator_hom_fst,
        ← Category.assoc (α_ sl2Over sl2Over sl2Over).hom, sl2HomEquiv_comp_sl2Mul]
    congr 2
    · exact congrArg (sl2HomEquiv _) (by simp)
    · exact congrArg (sl2HomEquiv _) (by simp)

lemma sl2HomEquiv_one : sl2HomEquiv (𝟙_ (Over baseC)) η[sl2Over] = 1 :=
  (sl2HomEquiv _).apply_symm_apply 1

lemma sl2HomEquiv_mul {T : Over baseC} (f g : T ⟶ sl2Over) :
    sl2HomEquiv T (lift f g ≫ μ[sl2Over]) = sl2HomEquiv T f * sl2HomEquiv T g := by
  change sl2HomEquiv T (lift f g ≫ sl2Mul) = _
  rw [sl2HomEquiv_comp_sl2Mul, lift_fst, lift_snd]

noncomputable def sl2Inv : sl2Over ⟶ sl2Over :=
  (sl2HomEquiv sl2Over).symm (sl2HomEquiv sl2Over (𝟙 sl2Over))⁻¹

lemma sl2HomEquiv_inv' {T : Over baseC} (f : T ⟶ sl2Over) :
    sl2HomEquiv T (f ≫ sl2Inv) = (sl2HomEquiv T f)⁻¹ := by
  dsimp [sl2Inv]
  rw [sl2HomEquiv_symm_comp, Equiv.apply_symm_apply, map_inv, ← sl2HomEquiv_comp, Category.comp_id]

noncomputable instance : GrpObj sl2Over where
  inv := sl2Inv
  left_inv := by
    apply (sl2HomEquiv _).injective
    rw [sl2HomEquiv_mul, show sl2Inv = 𝟙 sl2Over ≫ sl2Inv from (Category.id_comp _).symm,
      sl2HomEquiv_inv', inv_mul_cancel]; exact (sl2HomEquiv_sl2One _).symm
  right_inv := by
    apply (sl2HomEquiv _).injective
    rw [sl2HomEquiv_mul, show sl2Inv = 𝟙 sl2Over ≫ sl2Inv from (Category.id_comp _).symm,
      sl2HomEquiv_inv', mul_inv_cancel]; exact (sl2HomEquiv_sl2One _).symm

lemma sl2HomEquiv_inv {T : Over baseC} (f : T ⟶ sl2Over) :
    sl2HomEquiv T (f ≫ ι[sl2Over]) = (sl2HomEquiv T f)⁻¹ :=
  sl2HomEquiv_inv' f

/-- Bijection between `ℂ`-points `𝟙_ (Over baseC) ⟶ sl2Over` and `SL₂(ℂ)`. -/
noncomputable def sl2CPointEquiv :
    (𝟙_ (Over baseC) ⟶ sl2Over) ≃ Matrix.SpecialLinearGroup (Fin 2) ℂ :=
  (sl2HomEquiv (𝟙_ (Over baseC))).trans
    (sl2MapRingEquiv (Scheme.ΓSpecIso (.of ℂ)).commRingCatIsoToRingEquiv).toEquiv

lemma sl2CPointEquiv_one : sl2CPointEquiv η[sl2Over] = 1 := by
  change sl2MapRingEquiv _ (sl2HomEquiv _ η[sl2Over]) = 1
  rw [sl2HomEquiv_one, map_one]

lemma sl2CPointEquiv_mul (f g : 𝟙_ (Over baseC) ⟶ sl2Over) :
    sl2CPointEquiv (lift f g ≫ μ[sl2Over]) = sl2CPointEquiv f * sl2CPointEquiv g := by
  change sl2MapRingEquiv _ (sl2HomEquiv _ (lift f g ≫ μ[sl2Over])) = _
  rw [sl2HomEquiv_mul, map_mul]; rfl

lemma sl2CPointEquiv_inv (f : 𝟙_ (Over baseC) ⟶ sl2Over) :
    sl2CPointEquiv (f ≫ ι[sl2Over]) = (sl2CPointEquiv f)⁻¹ := by
  change sl2MapRingEquiv _ (sl2HomEquiv _ (f ≫ ι[sl2Over])) = _
  rw [sl2HomEquiv_inv, map_inv]; rfl

/-- Auxiliary: lift a `ℂ`-algebra hom `A →ₐ[ℂ] B` sending `r` to a unit to `Localization.Away r`. -/
noncomputable def awayLiftAlg {A B : Type} [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]
    (r : A) (φ : A →ₐ[ℂ] B) (hr : IsUnit (φ r)) : Localization.Away r →ₐ[ℂ] B :=
  { IsLocalization.Away.lift (S := Localization.Away r) (g := φ.toRingHom) r hr with
    commutes' := fun c => by
      change IsLocalization.Away.lift (S := Localization.Away r) (g := φ.toRingHom) r hr
        (algebraMap A (Localization.Away r) (algebraMap ℂ A c)) = algebraMap ℂ B c
      rw [IsLocalization.Away.lift_eq]
      exact φ.commutes c }

lemma awayLiftAlg_map {A B : Type} [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]
    (r : A) (φ : A →ₐ[ℂ] B) (hr : IsUnit (φ r)) (a : A) :
    awayLiftAlg r φ hr (algebraMap A (Localization.Away r) a) = φ a :=
  IsLocalization.Away.lift_eq (S := Localization.Away r) (g := φ.toRingHom) (x := r) hr a

lemma away_algHom_ext {A B : Type} [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]
    (r : A) {f₁ f₂ : Localization.Away r →ₐ[ℂ] B}
    (h : ∀ a : A, f₁ (algebraMap A (Localization.Away r) a) =
      f₂ (algebraMap A (Localization.Away r) a)) : f₁ = f₂ := by
  apply AlgHom.coe_ringHom_injective
  exact IsLocalization.ringHom_ext (Submonoid.powers r) (RingHom.ext h)

/-- Localization of `SL2Ring` away from `x₀₀` is isomorphic to `ℂ[t₀, t₁, t₂][t₀⁻¹]`. -/
noncomputable def sl2Away00Equiv :
    Localization.Away (sl2Coord (0, 0)) ≃ₐ[ℂ]
      Localization.Away (MvPolynomial.X (0 : Fin 3) : MvPolynomial (Fin 3) ℂ) := by
  let P := MvPolynomial (Fin 3) ℂ
  let L := Localization.Away (MvPolynomial.X (0 : Fin 3) : P)
  let L' := Localization.Away (sl2Coord (0, 0))
  let hu0 : IsUnit (algebraMap P L (MvPolynomial.X 0)) :=
    IsLocalization.Away.algebraMap_isUnit (S := L) (MvPolynomial.X (0 : Fin 3))
  let inv0 : L := ↑hu0.unit⁻¹
  have hmul0 : algebraMap P L (MvPolynomial.X 0) * inv0 = 1 := hu0.unit.mul_inv
  let M : Matrix.SpecialLinearGroup (Fin 2) L :=
    ⟨!![algebraMap P L (MvPolynomial.X 0), algebraMap P L (MvPolynomial.X 1);
        algebraMap P L (MvPolynomial.X 2),
        (1 + algebraMap P L (MvPolynomial.X 1) * algebraMap P L (MvPolynomial.X 2)) * inv0], by
      rw [Matrix.det_fin_two]
      change algebraMap P L (MvPolynomial.X 0) *
          ((1 + algebraMap P L (MvPolynomial.X 1) * algebraMap P L (MvPolynomial.X 2)) * inv0) -
          algebraMap P L (MvPolynomial.X 1) * algebraMap P L (MvPolynomial.X 2) = 1
      linear_combination (1 + algebraMap P L (MvPolynomial.X 1) *
        algebraMap P L (MvPolynomial.X 2)) * hmul0⟩
  let φ0 : SL2Ring →ₐ[ℂ] L := (sl2AlgHomEquiv L).symm M
  have hφ0 : IsUnit (φ0 (sl2Coord (0, 0))) := by
    have : φ0 (sl2Coord (0, 0)) = algebraMap P L (MvPolynomial.X 0) :=
      sl2AlgHomEquiv_symm_coord M 0 0
    rwa [this]
  let φ : L' →ₐ[ℂ] L := awayLiftAlg (sl2Coord (0, 0)) φ0 hφ0
  let ψ0 : P →ₐ[ℂ] L' := MvPolynomial.aeval
    ![algebraMap SL2Ring L' (sl2Coord (0, 0)),
      algebraMap SL2Ring L' (sl2Coord (0, 1)),
      algebraMap SL2Ring L' (sl2Coord (1, 0))]
  have hψ0 : IsUnit (ψ0 (MvPolynomial.X 0)) := by
    have : ψ0 (MvPolynomial.X 0) = algebraMap SL2Ring L' (sl2Coord (0, 0)) :=
      MvPolynomial.aeval_X _ 0
    rw [this]; exact IsLocalization.Away.algebraMap_isUnit (sl2Coord (0, 0))
  let ψ : L →ₐ[ℂ] L' := awayLiftAlg (MvPolynomial.X (0 : Fin 3)) ψ0 hψ0
  refine AlgEquiv.ofAlgHom φ ψ ?_ ?_
  · apply away_algHom_ext (MvPolynomial.X (0 : Fin 3) : P)
    intro p
    suffices h : ((φ.comp ψ).comp (IsScalarTower.toAlgHom ℂ P L)) p =
        IsScalarTower.toAlgHom ℂ P L p from h
    congr 1
    apply MvPolynomial.algHom_ext
    intro i
    change φ (ψ (algebraMap P L (MvPolynomial.X i))) = algebraMap P L (MvPolynomial.X i)
    rw [awayLiftAlg_map]
    fin_cases i
    · change φ (ψ0 (MvPolynomial.X 0)) = _
      rw [show ψ0 (MvPolynomial.X 0) = algebraMap SL2Ring L' (sl2Coord (0, 0)) from
        MvPolynomial.aeval_X _ 0, awayLiftAlg_map]
      exact sl2AlgHomEquiv_symm_coord M 0 0
    · change φ (ψ0 (MvPolynomial.X 1)) = _
      rw [show ψ0 (MvPolynomial.X 1) = algebraMap SL2Ring L' (sl2Coord (0, 1)) from
        MvPolynomial.aeval_X _ 1, awayLiftAlg_map]
      exact sl2AlgHomEquiv_symm_coord M 0 1
    · change φ (ψ0 (MvPolynomial.X 2)) = _
      rw [show ψ0 (MvPolynomial.X 2) = algebraMap SL2Ring L' (sl2Coord (1, 0)) from
        MvPolynomial.aeval_X _ 2, awayLiftAlg_map]
      exact sl2AlgHomEquiv_symm_coord M 1 0
  · apply away_algHom_ext (sl2Coord (0, 0))
    intro r
    suffices h : ((ψ.comp φ).comp (IsScalarTower.toAlgHom ℂ SL2Ring L')) r =
        IsScalarTower.toAlgHom ℂ SL2Ring L' r from h
    congr 1
    apply (sl2AlgHomEquiv L').injective
    ext i j
    change ψ (φ (algebraMap SL2Ring L' (sl2Coord (i, j)))) =
      algebraMap SL2Ring L' (sl2Coord (i, j))
    rw [awayLiftAlg_map]
    simp only [φ0, sl2AlgHomEquiv_symm_coord]
    have hψ0' : ψ (algebraMap P L (MvPolynomial.X 0)) = algebraMap SL2Ring L' (sl2Coord (0, 0)) :=
      (awayLiftAlg_map _ ψ0 hψ0 _).trans (MvPolynomial.aeval_X _ 0)
    have hψ1' : ψ (algebraMap P L (MvPolynomial.X 1)) = algebraMap SL2Ring L' (sl2Coord (0, 1)) :=
      (awayLiftAlg_map _ ψ0 hψ0 _).trans (MvPolynomial.aeval_X _ 1)
    have hψ2' : ψ (algebraMap P L (MvPolynomial.X 2)) = algebraMap SL2Ring L' (sl2Coord (1, 0)) :=
      (awayLiftAlg_map _ ψ0 hψ0 _).trans (MvPolynomial.aeval_X _ 2)
    fin_cases i <;> fin_cases j
    · exact hψ0'
    · exact hψ1'
    · exact hψ2'
    · change ψ ((1 + algebraMap P L (MvPolynomial.X 1) *
          algebraMap P L (MvPolynomial.X 2)) * inv0) =
        algebraMap SL2Ring L' (sl2Coord (1, 1))
      rw [map_mul, map_add, map_one, map_mul, hψ1', hψ2']
      have hu' : algebraMap SL2Ring L' (sl2Coord (0, 0)) * ψ inv0 = 1 := by
        have h0 := congrArg ψ hmul0
        rwa [map_mul, map_one, hψ0'] at h0
      have hdet' := congrArg (algebraMap SL2Ring L') sl2Coord_det
      simp only [map_sub, map_mul, map_one] at hdet'
      linear_combination algebraMap SL2Ring L' (sl2Coord (1, 1)) * hu' - ψ inv0 * hdet'

/-- Column swap automorphism `(x₀₀, x₀₁; x₁₀, x₁₁) ↦ (x₀₁, -x₀₀; x₁₁, -x₁₀)` of `SL2Ring`. -/
noncomputable def sl2ColSwap : SL2Ring ≃ₐ[ℂ] SL2Ring := by
  let f : SL2Ring →ₐ[ℂ] SL2Ring := (sl2AlgHomEquiv SL2Ring).symm
    ⟨!![sl2Coord (0, 1), -sl2Coord (0, 0); sl2Coord (1, 1), -sl2Coord (1, 0)], by
      rw [Matrix.det_fin_two]
      change sl2Coord (0, 1) * (-sl2Coord (1, 0)) - (-sl2Coord (0, 0)) * sl2Coord (1, 1) = 1
      linear_combination sl2Coord_det⟩
  let g : SL2Ring →ₐ[ℂ] SL2Ring := (sl2AlgHomEquiv SL2Ring).symm
    ⟨!![-sl2Coord (0, 1), sl2Coord (0, 0); -sl2Coord (1, 1), sl2Coord (1, 0)], by
      rw [Matrix.det_fin_two]
      change (-sl2Coord (0, 1)) * sl2Coord (1, 0) - sl2Coord (0, 0) * (-sl2Coord (1, 1)) = 1
      linear_combination sl2Coord_det⟩
  have hf00 : f (sl2Coord (0, 0)) = sl2Coord (0, 1) := sl2AlgHomEquiv_symm_coord _ 0 0
  have hf01 : f (sl2Coord (0, 1)) = -sl2Coord (0, 0) := sl2AlgHomEquiv_symm_coord _ 0 1
  have hf10 : f (sl2Coord (1, 0)) = sl2Coord (1, 1) := sl2AlgHomEquiv_symm_coord _ 1 0
  have hf11 : f (sl2Coord (1, 1)) = -sl2Coord (1, 0) := sl2AlgHomEquiv_symm_coord _ 1 1
  have hg00 : g (sl2Coord (0, 0)) = -sl2Coord (0, 1) := sl2AlgHomEquiv_symm_coord _ 0 0
  have hg01 : g (sl2Coord (0, 1)) = sl2Coord (0, 0) := sl2AlgHomEquiv_symm_coord _ 0 1
  have hg10 : g (sl2Coord (1, 0)) = -sl2Coord (1, 1) := sl2AlgHomEquiv_symm_coord _ 1 0
  have hg11 : g (sl2Coord (1, 1)) = sl2Coord (1, 0) := sl2AlgHomEquiv_symm_coord _ 1 1
  refine AlgEquiv.ofAlgHom f g ?_ ?_
  · apply (sl2AlgHomEquiv SL2Ring).injective; ext i j
    change f (g (sl2Coord (i, j))) = sl2Coord (i, j)
    fin_cases i <;> fin_cases j <;>
      simp [Fin.zero_eta, Fin.mk_one, hf00, hf01, hf10, hf11, hg00, hg01, hg10, hg11]
  · apply (sl2AlgHomEquiv SL2Ring).injective; ext i j
    change g (f (sl2Coord (i, j))) = sl2Coord (i, j)
    fin_cases i <;> fin_cases j <;>
      simp [Fin.zero_eta, Fin.mk_one, hf00, hf01, hf10, hf11, hg00, hg01, hg10, hg11]

lemma away_map_eq_zero {A : Type} [CommRing A] (x r : A)
    (h : algebraMap A (Localization.Away x) r = 0) : ∃ k : ℕ, x ^ k * r = 0 := by
  obtain ⟨⟨_, k, rfl⟩, hk⟩ :=
    (IsLocalization.map_eq_zero_iff (Submonoid.powers x) (Localization.Away x) r).mp h
  exact ⟨k, hk⟩

/-- `SL2Ring` is an integral domain. -/
instance sl2Ring_isDomain : IsDomain SL2Ring := by
  let P := MvPolynomial (Fin 3) ℂ
  let L := Localization.Away (MvPolynomial.X (0 : Fin 3) : P)
  have hdomL : IsDomain L :=
    IsLocalization.isDomain_localization
      (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero (MvPolynomial.X_ne_zero (0 : Fin
        3))))
  have hdom00 : IsDomain (Localization.Away (sl2Coord (0, 0))) :=
    Function.Injective.isDomain sl2Away00Equiv.toRingHom sl2Away00Equiv.injective
  have hdom01 : IsDomain (Localization.Away (sl2Coord (0, 1))) := by
    let φ : Localization.Away (sl2Coord (0, 0)) →ₐ[ℂ] Localization.Away (sl2Coord (0, 1)) :=
      awayLiftAlg (sl2Coord (0, 0))
        ((IsScalarTower.toAlgHom ℂ SL2Ring _).comp sl2ColSwap.toAlgHom)
        (by
          have : sl2ColSwap (sl2Coord (0, 0)) = sl2Coord (0, 1) := sl2AlgHomEquiv_symm_coord _ 0 0
          simpa [this] using IsLocalization.Away.algebraMap_isUnit (sl2Coord (0, 1)))
    let ψ : Localization.Away (sl2Coord (0, 1)) →ₐ[ℂ] Localization.Away (sl2Coord (0, 0)) :=
      awayLiftAlg (sl2Coord (0, 1))
        ((IsScalarTower.toAlgHom ℂ SL2Ring _).comp sl2ColSwap.symm.toAlgHom)
        (by
          have : sl2ColSwap.symm (sl2Coord (0, 1)) = sl2Coord (0, 0) :=
            sl2AlgHomEquiv_symm_coord _ 0 1
          simpa [this] using IsLocalization.Away.algebraMap_isUnit (sl2Coord (0, 0)))
    let e : Localization.Away (sl2Coord (0, 0)) ≃ₐ[ℂ] Localization.Away (sl2Coord (0, 1)) :=
      AlgEquiv.ofAlgHom φ ψ
        (away_algHom_ext _ fun r => by simp [φ, ψ, awayLiftAlg_map])
        (away_algHom_ext _ fun r => by simp [φ, ψ, awayLiftAlg_map])
    exact Function.Injective.isDomain e.symm.toRingHom e.symm.injective
  -- Hence `Spec SL2Ring` is covered by the two overlapping integral opens `D(x₀₀)` and `D(x₀₁)`.
  let U0 := PrimeSpectrum.basicOpen (sl2Coord (0, 0))
  let U1 := PrimeSpectrum.basicOpen (sl2Coord (0, 1))
  have hcov : (U0 : Set (PrimeSpectrum SL2Ring)) ∪ U1 = Set.univ := by
    ext p
    simp only [U0, U1, Set.mem_union, SetLike.mem_coe, PrimeSpectrum.mem_basicOpen,
      Set.mem_univ, iff_true]
    by_contra h
    push Not at h
    have h1 : (1 : SL2Ring) ∈ p.asIdeal := by
      rw [← sl2Coord_det]
      exact p.asIdeal.sub_mem (p.asIdeal.mul_mem_right _ h.1) (p.asIdeal.mul_mem_right _ h.2)
    exact p.isPrime.ne_top (p.asIdeal.eq_top_of_isUnit_mem h1 isUnit_one)
  have hred : IsReduced SL2Ring := by
    refine ⟨fun r ⟨n, hrn⟩ => ?_⟩
    have h0 : algebraMap SL2Ring (Localization.Away (sl2Coord (0, 0))) r = 0 :=
      eq_zero_of_pow_eq_zero (by rw [← map_pow, hrn, map_zero])
    have h1 : algebraMap SL2Ring (Localization.Away (sl2Coord (0, 1))) r = 0 :=
      eq_zero_of_pow_eq_zero (by rw [← map_pow, hrn, map_zero])
    obtain ⟨k0, hk0⟩ := away_map_eq_zero (sl2Coord (0, 0)) _ h0
    obtain ⟨k1, hk1⟩ := away_map_eq_zero (sl2Coord (0, 1)) _ h1
    have htop : Ideal.span ({sl2Coord (0, 0), sl2Coord (0, 1)} : Set SL2Ring) = ⊤ := by
      rw [Ideal.eq_top_iff_one, ← sl2Coord_det]
      exact sub_mem
        (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert _ _)))
        (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))
    have hpow : (1 : SL2Ring) ∈
        Ideal.span ({sl2Coord (0, 0) ^ k0, sl2Coord (0, 1) ^ k1} : Set SL2Ring) := by
      have h1mem : (sl2Coord (0, 0) * sl2Coord (1, 1) -
          sl2Coord (0, 1) * sl2Coord (1, 0)) ^ (k0 + k1) = 1 := by
        rw [sl2Coord_det, one_pow]
      rw [← h1mem, sub_eq_add_neg, add_pow]
      refine Ideal.sum_mem _ fun m _ => ?_
      by_cases hm : k0 ≤ m
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
        have hdvd : sl2Coord (0, 0) ^ k0 ∣
            (sl2Coord (0, 0) * sl2Coord (1, 1)) ^ (k0 + d) *
              (-(sl2Coord (0, 1) * sl2Coord (1, 0))) ^ (k0 + k1 - (k0 + d)) *
              ↑((k0 + k1).choose (k0 + d)) :=
          ⟨sl2Coord (0, 0) ^ d * sl2Coord (1, 1) ^ (k0 + d) *
              (-(sl2Coord (0, 1) * sl2Coord (1, 0))) ^ (k0 + k1 - (k0 + d)) *
              ↑((k0 + k1).choose (k0 + d)), by rw [mul_pow, pow_add]; ring⟩
        rcases hdvd with ⟨q, hq⟩; rw [hq]
        exact Ideal.mul_mem_right q _ (Ideal.subset_span (Set.mem_insert _ _))
      · have hm' : k1 ≤ k0 + k1 - m := by omega
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hm'
        have hq : (sl2Coord (0, 0) * sl2Coord (1, 1)) ^ m *
              (-(sl2Coord (0, 1) * sl2Coord (1, 0))) ^ (k0 + k1 - m) *
              ↑((k0 + k1).choose m) =
            sl2Coord (0, 1) ^ k1 * ((sl2Coord (0, 0) * sl2Coord (1, 1)) ^ m *
              ((-1 : SL2Ring) ^ (k1 + d) * sl2Coord (0, 1) ^ d * sl2Coord (1, 0) ^ (k1 + d)) *
              ↑((k0 + k1).choose m)) := by
          rw [hd, show -(sl2Coord (0, 1) * sl2Coord (1, 0)) =
            (-1 : SL2Ring) * sl2Coord (0, 1) * sl2Coord (1, 0) by ring,
            mul_pow, mul_pow, pow_add]
          ring
        rw [hq]
        exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
    rw [Ideal.mem_span_pair] at hpow
    obtain ⟨u, v, huv⟩ := hpow
    calc
      r = r * 1 := (_root_.mul_one r).symm
      _ = u * (sl2Coord (0, 0) ^ k0 * r) + v * (sl2Coord (0, 1) ^ k1 * r) := by
        rw [← huv]; ring
      _ = 0 := by rw [hk0, hk1]; ring
  have hnt : Nontrivial SL2Ring := by
    let ev : SL2Ring →ₐ[ℂ] ℂ := (sl2AlgHomEquiv ℂ).symm 1
    exact RingHom.domain_nontrivial ev.toRingHom
  have : NoZeroDivisors SL2Ring := ⟨fun {a b} hab => by
  -- Check `a = 0` or `b = 0` using `D(x₀₀)`, `D(x₀₁)`, and the shared point `[[1, 1], [0, 1]]`!
  have h0 : algebraMap SL2Ring (Localization.Away (sl2Coord (0, 0))) a = 0 ∨
      algebraMap SL2Ring (Localization.Away (sl2Coord (0, 0))) b = 0 :=
    mul_eq_zero.mp (by rw [← map_mul, hab, map_zero])
  have h1 : algebraMap SL2Ring (Localization.Away (sl2Coord (0, 1))) a = 0 ∨
      algebraMap SL2Ring (Localization.Away (sl2Coord (0, 1))) b = 0 :=
    mul_eq_zero.mp (by rw [← map_mul, hab, map_zero])
  have hzero_of_both : ∀ r : SL2Ring,
      algebraMap SL2Ring (Localization.Away (sl2Coord (0, 0))) r = 0 →
      algebraMap SL2Ring (Localization.Away (sl2Coord (0, 1))) r = 0 → r = 0 := by
    intro r hr0 hr1
    -- Both `x₀₀^k0 * r = 0` and `x₀₁^k1 * r = 0` imply `(r * x)^N` — in fact `r = 0`!
    by_contra hne
    obtain ⟨p, hpr⟩ : ∃ p : PrimeSpectrum SL2Ring, r ∉ p.asIdeal := by
      by_contra hall
      push Not at hall
      have hnil : r ∈ nilradical SL2Ring := by
        rw [nilradical_eq_sInf]
        exact Ideal.mem_sInf.mpr fun I hIp => hall ⟨I, hIp⟩
      exact hne (IsReduced.eq_zero r hnil)
    have hmem : p ∈ (U0 : Set _) ∪ U1 := hcov.symm ▸ Set.mem_univ p
    rcases hmem with hp0 | hp1
    · obtain ⟨k, hk⟩ := away_map_eq_zero (sl2Coord (0, 0)) _ hr0
      exact hpr ((p.isPrime.mem_or_mem (hk ▸ p.asIdeal.zero_mem)).resolve_left
        (fun hpow => hp0 (p.isPrime.mem_of_pow_mem k hpow)))
    · obtain ⟨k, hk⟩ := away_map_eq_zero (sl2Coord (0, 1)) _ hr1
      exact hpr ((p.isPrime.mem_or_mem (hk ▸ p.asIdeal.zero_mem)).resolve_left
        (fun hpow => hp1 (p.isPrime.mem_of_pow_mem k hpow)))
  have h01_ne : algebraMap SL2Ring (Localization.Away (sl2Coord (0, 0))) (sl2Coord (0, 1)) ≠ 0 := by
    intro hbad
    obtain ⟨k, hk⟩ := away_map_eq_zero (sl2Coord (0, 0)) _ hbad
    let pt : SL2Ring →ₐ[ℂ] ℂ := (sl2AlgHomEquiv ℂ).symm
      ⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two]⟩
    have hpt := congrArg pt hk
    rw [map_mul, map_pow, map_zero,
      show pt (sl2Coord (0, 0)) = 1 from sl2AlgHomEquiv_symm_coord _ 0 0,
      show pt (sl2Coord (0, 1)) = 1 from sl2AlgHomEquiv_symm_coord _ 0 1,
      one_pow, _root_.mul_one] at hpt
    exact one_ne_zero hpt
  have h10_ne : algebraMap SL2Ring (Localization.Away (sl2Coord (0, 1))) (sl2Coord (0, 0)) ≠ 0 := by
    intro hbad
    obtain ⟨k, hk⟩ := away_map_eq_zero (sl2Coord (0, 1)) _ hbad
    let pt : SL2Ring →ₐ[ℂ] ℂ := (sl2AlgHomEquiv ℂ).symm
      ⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two]⟩
    have hpt := congrArg pt hk
    rw [map_mul, map_pow, map_zero,
      show pt (sl2Coord (0, 0)) = 1 from sl2AlgHomEquiv_symm_coord _ 0 0,
      show pt (sl2Coord (0, 1)) = 1 from sl2AlgHomEquiv_symm_coord _ 0 1,
      one_pow, _root_.mul_one] at hpt
    exact one_ne_zero hpt
  rcases h0 with ha0 | hb0
  · rcases h1 with ha1 | hb1
    · exact Or.inl (hzero_of_both a ha0 ha1)
    · obtain ⟨k, hk⟩ := away_map_eq_zero (sl2Coord (0, 1)) _ hb1
      have hmul := congrArg (algebraMap SL2Ring (Localization.Away (sl2Coord (0, 0)))) hk
      rw [map_mul, map_pow, map_zero] at hmul
      exact Or.inr (hzero_of_both b ((mul_eq_zero.mp hmul).resolve_left (pow_ne_zero k h01_ne)) hb1)
  · rcases h1 with ha1 | hb1
    · obtain ⟨k, hk⟩ := away_map_eq_zero (sl2Coord (0, 0)) _ hb0
      have hmul := congrArg (algebraMap SL2Ring (Localization.Away (sl2Coord (0, 1)))) hk
      rw [map_mul, map_pow, map_zero] at hmul
      exact Or.inr (hzero_of_both b hb0 ((mul_eq_zero.mp hmul).resolve_left (pow_ne_zero k h10_ne)))
    · exact Or.inr (hzero_of_both b hb0 hb1)⟩
  exact NoZeroDivisors.to_isDomain SL2Ring

instance : IsIntegral sl2Over.left := by
  dsimp [sl2Over]; infer_instance

instance : Smooth sl2Over.hom := by
  let P := MvPolynomial (Fin 3) ℂ
  let L := Localization.Away (MvPolynomial.X (0 : Fin 3) : P)
  have hL : Algebra.Smooth ℂ L := by
    have : Algebra.Smooth P L := Algebra.Smooth.of_isLocalization_Away (MvPolynomial.X (0 : Fin 3))
    exact ⟨Algebra.FormallySmooth.comp ℂ P L, Algebra.FinitePresentation.trans ℂ P L⟩
  have h00 : Algebra.Smooth ℂ (Localization.Away (sl2Coord (0, 0))) :=
    ⟨Algebra.FormallySmooth.of_equiv sl2Away00Equiv.symm,
      Algebra.FinitePresentation.equiv sl2Away00Equiv.symm⟩
  let φ : Localization.Away (sl2Coord (0, 0)) →ₐ[ℂ] Localization.Away (sl2Coord (0, 1)) :=
    awayLiftAlg (sl2Coord (0, 0))
      ((IsScalarTower.toAlgHom ℂ SL2Ring _).comp sl2ColSwap.toAlgHom)
      (by
        have : sl2ColSwap (sl2Coord (0, 0)) = sl2Coord (0, 1) := sl2AlgHomEquiv_symm_coord _ 0 0
        simpa [this] using IsLocalization.Away.algebraMap_isUnit (sl2Coord (0, 1)))
  let ψ : Localization.Away (sl2Coord (0, 1)) →ₐ[ℂ] Localization.Away (sl2Coord (0, 0)) :=
    awayLiftAlg (sl2Coord (0, 1))
      ((IsScalarTower.toAlgHom ℂ SL2Ring _).comp sl2ColSwap.symm.toAlgHom)
      (by
        have : sl2ColSwap.symm (sl2Coord (0, 1)) = sl2Coord (0, 0) :=
          sl2AlgHomEquiv_symm_coord _ 0 1
        simpa [this] using IsLocalization.Away.algebraMap_isUnit (sl2Coord (0, 0)))
  let e01 : Localization.Away (sl2Coord (0, 0)) ≃ₐ[ℂ] Localization.Away (sl2Coord (0, 1)) :=
    AlgEquiv.ofAlgHom φ ψ
      (away_algHom_ext _ fun r => by simp [φ, ψ, awayLiftAlg_map])
      (away_algHom_ext _ fun r => by simp [φ, ψ, awayLiftAlg_map])
  have h01 : Algebra.Smooth ℂ (Localization.Away (sl2Coord (0, 1))) :=
    ⟨Algebra.FormallySmooth.of_equiv e01, Algebra.FinitePresentation.equiv e01⟩
  have hspan : Ideal.span ({sl2Coord (0, 0), sl2Coord (0, 1)} : Set SL2Ring) = ⊤ := by
    rw [Ideal.eq_top_iff_one, ← sl2Coord_det]
    exact sub_mem
      (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert _ _)))
      (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))
  have hsm : RingHom.Smooth (algebraMap ℂ SL2Ring) :=
    RingHom.Smooth.ofLocalizationSpanTarget (algebraMap ℂ SL2Ring)
      ({sl2Coord (0, 0), sl2Coord (0, 1)} : Set SL2Ring) hspan (by
        rintro ⟨r, hr⟩
        rcases Set.mem_insert_iff.mp hr with rfl | hr'
        · exact RingHom.smooth_algebraMap.mpr h00
        · cases Set.mem_singleton_iff.mp hr'
          exact RingHom.smooth_algebraMap.mpr h01)
  dsimp [sl2Over]
  rw [HasRingHomProperty.Spec_iff (P := @Smooth), CommRingCat.hom_ofHom]
  exact hsm

instance : Flat sl2Over.hom := inferInstance
instance : QuasiCompact sl2Over.hom := by dsimp [sl2Over]; infer_instance

instance : Surjective sl2Over.hom :=
  ⟨fun x => ⟨η[sl2Over].left x, by
    have h := congrArg (fun f : baseC ⟶ baseC => f x) η[sl2Over].w
    exact h⟩⟩

lemma sl2_comm_conj_eq_pm_one (A : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (hcomm : ∀ g : Matrix.SpecialLinearGroup (Fin 2) ℂ,
      A * (g * A * g⁻¹) = (g * A * g⁻¹) * A) :
    A = 1 ∨ A = -1 := by
  have hdet : A.1 0 0 * A.1 1 1 - A.1 0 1 * A.1 1 0 = 1 := by
    have h := A.2; rwa [Matrix.det_fin_two] at h
  let uM : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j =>
    if i = 0 then (1 : ℂ) else if j = 0 then 0 else 1
  let uI : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j =>
    if i = 0 then (if j = 0 then (1 : ℂ) else -1) else (if j = 0 then 0 else 1)
  let u : Matrix.SpecialLinearGroup (Fin 2) ℂ := ⟨uM, by simp [uM, Matrix.det_fin_two]⟩
  have hu_inv : u⁻¹ = ⟨uI, by simp [uI, Matrix.det_fin_two]⟩ := by
    apply mul_left_cancel (a := u); rw [mul_inv_cancel]
    ext i j; change (1 : Matrix (Fin 2) (Fin 2) ℂ) i j = (uM * uI) i j
    fin_cases i <;> fin_cases j <;> simp [uM, uI, Matrix.mul_apply]
  have hc0 : A.1 1 0 = 0 := by
    have h1 : (A.1 * (uM * A.1 * uI)) 1 0 = ((uM * A.1 * uI) * A.1) 1 0 := by
      have := congrArg (fun M : Matrix.SpecialLinearGroup (Fin 2) ℂ => M.1 1 0) (hcomm u)
      rw [hu_inv] at this; exact this
    simp only [uM, uI, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply,
      one_ne_zero, ↓reduceIte] at h1
    have h2 : 2 * A.1 1 0 ^ 2 = 0 := by linear_combination h1
    exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h2).resolve_left two_ne_zero)
  have hb0 : A.1 0 1 = 0 := by
    let lM : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j =>
      if j = 0 then (1 : ℂ) else if i = 0 then 0 else 1
    let lI : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j =>
      if j = 0 then (if i = 0 then (1 : ℂ) else -1) else (if i = 0 then 0 else 1)
    let l : Matrix.SpecialLinearGroup (Fin 2) ℂ := ⟨lM, by simp [lM, Matrix.det_fin_two]⟩
    have hl_inv : l⁻¹ = ⟨lI, by simp [lI, Matrix.det_fin_two]⟩ := by
      apply mul_left_cancel (a := l); rw [mul_inv_cancel]
      ext i j; change (1 : Matrix (Fin 2) (Fin 2) ℂ) i j = (lM * lI) i j
      fin_cases i <;> fin_cases j <;> simp [lM, lI, Matrix.mul_apply]
    have h1 : (A.1 * (lM * A.1 * lI)) 0 1 = ((lM * A.1 * lI) * A.1) 0 1 := by
      have := congrArg (fun M : Matrix.SpecialLinearGroup (Fin 2) ℂ => M.1 0 1) (hcomm l)
      rw [hl_inv] at this; exact this
    simp only [lM, lI, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply,
      one_ne_zero, ↓reduceIte] at h1
    have h2 : 2 * A.1 0 1 ^ 2 = 0 := by linear_combination h1
    exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h2).resolve_left two_ne_zero)
  have had : A.1 0 0 = A.1 1 1 := by
    have h1 : (A.1 * (uM * A.1 * uI)) 0 1 = ((uM * A.1 * uI) * A.1) 0 1 := by
      have := congrArg (fun M : Matrix.SpecialLinearGroup (Fin 2) ℂ => M.1 0 1) (hcomm u)
      rw [hu_inv] at this; exact this
    simp only [uM, uI, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply,
      one_ne_zero, ↓reduceIte, hc0, hb0] at h1
    have h2 : (A.1 0 0 - A.1 1 1) ^ 2 = 0 := by linear_combination -h1
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero h2)
  have ha2 : A.1 0 0 ^ 2 = 1 := by rw [hb0, hc0, ← had] at hdet; linear_combination hdet
  rcases sq_eq_one_iff.mp ha2 with ha | ha
  · left; ext i j; fin_cases i <;> fin_cases j <;> simp [hb0, hc0, ← had, ha]
  · right; ext i j; fin_cases i <;> fin_cases j <;> simp [hb0, hc0, ← had, ha]

/-- `SL₂(ℂ)` is a connected semisimple complex algebraic group. -/
theorem isConnectedSemisimpleAlgGroup_sl2Over : IsConnectedSemisimpleAlgGroup sl2Over := by
  refine ⟨⟨inferInstance, inferInstance, inferInstance, inferInstance⟩, ?_, ?_⟩
  · intro hiso
    let p1 : 𝟙_ (Over baseC) ⟶ sl2Over := sl2CPointEquiv.symm 1
    let p2 : 𝟙_ (Over baseC) ⟶ sl2Over := sl2CPointEquiv.symm
      ⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two]⟩
    have heq : p1.left = p2.left := by
      rw [← cancel_mono sl2Over.hom, p1.w, p2.w]
    have hp12 : p1 = p2 := by ext1; exact heq
    have hM : sl2CPointEquiv p1 = sl2CPointEquiv p2 := congrArg sl2CPointEquiv hp12
    have hM1 : sl2CPointEquiv p1 = 1 := sl2CPointEquiv.apply_symm_apply 1
    have hM2 : (sl2CPointEquiv p2).1 0 1 = 1 := by
      have := sl2CPointEquiv.apply_symm_apply
        (⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two]⟩ : Matrix.SpecialLinearGroup (Fin 2) ℂ)
      exact congrArg (fun M : Matrix.SpecialLinearGroup (Fin 2) ℂ => M.1 0 1) this
    have h01 : (0 : ℂ) = 1 := by
      have := congrArg (fun M : Matrix.SpecialLinearGroup (Fin 2) ℂ => M.1 0 1) hM
      rw [hM1, hM2] at this; exact this
    exact zero_ne_one h01
  · intro N _ _ j _ hN hj ⟨conj, hconj⟩
    rcases hN with ⟨hNaff, hNred, hNconn, hNft⟩
    let pt0 : baseC := IsLocalRing.closedPoint ℂ
    -- Every `ℂ`-point `n : 𝟙_ ⟶ N` maps to `1` or `-1` in `SL₂(ℂ)`.
    have hpt_pm : ∀ n : 𝟙_ (Over baseC) ⟶ N,
        sl2CPointEquiv (n ≫ j) = 1 ∨ sl2CPointEquiv (n ≫ j) = -1 := by
      intro n
      apply sl2_comm_conj_eq_pm_one
      intro g
      let g' : 𝟙_ (Over baseC) ⟶ sl2Over := sl2CPointEquiv.symm g
      let m : 𝟙_ (Over baseC) ⟶ N := lift g' n ≫ conj
      have hm_j : m ≫ j = lift (lift g' (n ≫ j) ≫ μ[sl2Over]) (g' ≫ ι[sl2Over]) ≫ μ[sl2Over] := by
        dsimp [m]; rw [Category.assoc, hconj]; dsimp [conjugateHom]
        rw [comp_lift_assoc, comp_lift_assoc, lift_fst, lift_snd_assoc, lift_fst_assoc]
      have hcommN : lift n m ≫ μ[N] = lift m n ≫ μ[N] := by
        have hbr : lift n m ≫ (β_ N N).hom = lift m n := by ext <;> simp
        rw [← hbr, Category.assoc, IsCommMonObj.mul_comm]
      have hcommG : (lift n m ≫ μ[N]) ≫ j = (lift m n ≫ μ[N]) ≫ j := congrArg (· ≫ j) hcommN
      have hhom : ∀ a b : 𝟙_ (Over baseC) ⟶ N,
          (lift a b ≫ μ[N]) ≫ j = lift (a ≫ j) (b ≫ j) ≫ μ[sl2Over] := fun a b => by
        rw [Category.assoc, IsMonHom.mul_hom, ← Category.assoc]
        congr 1; ext <;> simp
      rw [hhom, hhom] at hcommG
      have hC := congrArg sl2CPointEquiv hcommG
      simp only [sl2CPointEquiv_mul, hm_j, sl2CPointEquiv_inv, g', Equiv.apply_symm_apply] at hC
      exact hC
    -- Pull back the coordinate functions `sl2Coord (i, j)` to `Γ(N.left, ⊤)`.
    let φ : SL2Ring →+* Γ(N.left, ⊤) := (toSpecEquiv N.left (.of SL2Ring) j.left).hom
    -- For every closed point `x` of `N.left`, `(φ (sl2Coord (0,0)) - 1)` or `(φ (sl2Coord (0,0)) +
    -- 1)`
    -- vanishes at `x`.
    have hjac : JacobsonSpace N.left := LocallyOfFiniteType.jacobsonSpace N.hom
    let a00 : Γ(N.left, ⊤) := φ (sl2Coord (0, 0))
    have hclosed_eval : ∀ (n : 𝟙_ (Over baseC) ⟶ N) (i k : Fin 2),
        (Scheme.ΓSpecIso (.of ℂ)).commRingCatIsoToRingEquiv (n.left.appTop.hom (φ (sl2Coord (i,
          k)))) =
          (sl2CPointEquiv (n ≫ j)).1 i k := by
      intro n i k
      dsimp [sl2CPointEquiv, sl2MapRingEquiv, sl2HomEquiv, φ]
      exact congrArg _ (congrArg (fun g : CommRingCat.of SL2Ring ⟶ Γ(baseC,
        ⊤) => g.hom (sl2Coord (i, k)))
        (toSpecEquiv_comp_left n.left j.left)).symm
    let Zpos : Set N.left := (N.left.basicOpen (a00 - 1) : Set N.left)ᶜ
    let Zneg : Set N.left := (N.left.basicOpen (a00 + 1) : Set N.left)ᶜ
    have hZpos_cl : IsClosed Zpos := (N.left.basicOpen (a00 - 1)).2.isClosed_compl
    have hZneg_cl : IsClosed Zneg := (N.left.basicOpen (a00 + 1)).2.isClosed_compl
    have hdisj : Disjoint Zpos Zneg := by
      rw [Set.disjoint_left]
      intro x hxp hxn
      simp only [Zpos, Zneg, Set.mem_compl_iff, SetLike.mem_coe,
        Scheme.mem_basicOpen_top] at hxp hxn
      -- `(a00 + 1) - (a00 - 1) = 2` is a unit in `Γ(N.left, ⊤)`.
      have h2eq : (a00 + 1) - (a00 - 1) =
          (toSpecEquiv N.left (.of ℂ) N.hom).hom (2 : ℂ) := by
        rw [map_ofNat]; ring
      have h2unit : IsUnit ((N.left.presheaf.germ ⊤ x trivial).hom ((a00 + 1) - (a00 - 1))) := by
        rw [h2eq]
        exact (IsUnit.mk0 (2 : ℂ) two_ne_zero).map
          ((toSpecEquiv N.left (.of ℂ) N.hom).hom) |>.map _
      have hnot : ¬ IsUnit ((N.left.presheaf.germ ⊤ x trivial).hom ((a00 + 1) - (a00 - 1))) := by
        rw [map_sub]
        intro hu
        have hm1 : (N.left.presheaf.germ ⊤ x trivial).hom (a00 + 1) ∈
            IsLocalRing.maximalIdeal _ := by
          by_contra hm; exact hxn (IsLocalRing.notMem_maximalIdeal.mp hm)
        have hm2 : (N.left.presheaf.germ ⊤ x trivial).hom (a00 - 1) ∈
            IsLocalRing.maximalIdeal _ := by
          by_contra hm; exact hxp (IsLocalRing.notMem_maximalIdeal.mp hm)
        exact IsLocalRing.notMem_maximalIdeal.mpr hu (Submodule.sub_mem _ hm1 hm2)
      exact hnot h2unit
    have hcovN : Zpos ∪ Zneg = Set.univ := by
      rw [← Set.compl_empty_iff, Set.compl_union, compl_compl, compl_compl]
      by_contra hne
      obtain ⟨x, hx, hxc⟩ := nonempty_inter_closedPoints (Set.nonempty_iff_ne_empty.mpr hne)
        ((N.left.basicOpen (a00 - 1)).2.inter (N.left.basicOpen (a00 + 1)).2).isLocallyClosed
      obtain ⟨⟨c, hc⟩, he⟩ := (pointEquivClosedPoint N.hom).surjective ⟨x, hxc⟩
      have hcx : c pt0 = x := congrArg Subtype.val he
      let n : 𝟙_ (Over baseC) ⟶ N := Over.homMk c hc
      have hev : ∀ r : Γ(N.left, ⊤),
          (Scheme.ΓSpecIso (.of ℂ)).commRingCatIsoToRingEquiv (n.left.appTop.hom r) = 0 →
            x ∉ N.left.basicOpen r := by
        intro r hr hxr
        have hru : IsUnit (n.left.appTop.hom r) := by
          have hpre : pt0 ∈ (n.left ⁻¹ᵁ N.left.basicOpen r) := by
            change c pt0 ∈ N.left.basicOpen r; rwa [hcx]
          rw [Scheme.preimage_basicOpen_top] at hpre
          have hru' : IsUnit ((Scheme.ΓSpecIso (.of ℂ)).commRingCatIsoToRingEquiv
              (n.left.appTop.hom r)) := by
            rw [hr]; exact False.elim (by
              have : ¬ IsUnit (n.left.appTop.hom r) := fun hu =>
                not_isUnit_zero (hr ▸ hu.map
                  (Scheme.ΓSpecIso (.of ℂ)).commRingCatIsoToRingEquiv.toRingHom)
              have hbg : pt0 ∈ baseC.basicOpen (n.left.appTop.hom r) := hpre
              have hiso := (Scheme.ΓSpecIso (.of ℂ)).commRingCatIsoToRingEquiv
              have h0r : n.left.appTop.hom r = 0 :=
                (Scheme.ΓSpecIso (.of ℂ)).commRingCatIsoToRingEquiv.injective (hr.trans (map_zero
                  _).symm)
              rw [h0r] at hbg; simp at hbg)
          exact False.elim (not_isUnit_zero (hr ▸ hru'))
        exact not_isUnit_zero (hr ▸ hru.map
          (Scheme.ΓSpecIso (.of ℂ)).commRingCatIsoToRingEquiv.toRingHom)
      rcases hpt_pm n with h1 | hm1
      · refine hev (a00 - 1) ?_ hx.1
        dsimp only [a00]; rw [map_sub, map_one, map_sub, map_one, hclosed_eval n 0 0, h1]; simp
      · refine hev (a00 + 1) ?_ hx.2
        dsimp only [a00]; rw [map_add, map_one, map_add, map_one, hclosed_eval n 0 0, hm1]; simp
    -- Since `N.left` is connected and `η[N](pt0) ∈ Zpos`, we have `Zneg = ∅`.
    have heta_pos : η[N].left pt0 ∈ Zpos := by
      have heta_j : η[N] ≫ j = η[sl2Over] := IsMonHom.one_hom j
      have hr : (Scheme.ΓSpecIso (.of ℂ)).commRingCatIsoToRingEquiv
          (η[N].left.appTop.hom (a00 - 1)) = 0 := by
        dsimp only [a00]; rw [map_sub, map_one, map_sub, map_one, hclosed_eval η[N] 0 0, heta_j,
          sl2CPointEquiv_one]; simp
      have h0r : η[N].left.appTop.hom (a00 - 1) = 0 :=
        (Scheme.ΓSpecIso (.of ℂ)).commRingCatIsoToRingEquiv.injective (hr.trans (map_zero _).symm)
      intro hmem
      have hpre : pt0 ∈ η[N].left ⁻¹ᵁ N.left.basicOpen (a00 - 1) := hmem
      rw [Scheme.preimage_basicOpen_top, h0r] at hpre; simp at hpre
    have hZpos_univ : Zpos = Set.univ := by
      have hclop : IsClopen Zpos :=
        ⟨hZpos_cl, by
          have : Zpos = Znegᶜ := by
            ext x; refine ⟨fun hx hxn => hdisj.le_bot ⟨hx, hxn⟩, fun hxn => ?_⟩
            exact (hcovN.symm ▸ Set.mem_univ x).resolve_right hxn
          rw [this]; exact hZneg_cl.isOpen_compl⟩
      exact (isClopen_iff.mp hclop).resolve_left (Set.nonempty_iff_ne_empty.mp ⟨_, heta_pos⟩)
    -- Therefore every `ℂ`-point `n` of `N` has `n ≫ j = η[sl2Over]`, so every `φ(x_ik) - δ_ik`
    -- vanishes on all of `N.left`, hence is `0` since `N.left` is reduced!
    have hvanish : ∀ (r : Γ(N.left, ⊤)),
        (∀ n : 𝟙_ (Over baseC) ⟶ N,
          (Scheme.ΓSpecIso (.of ℂ)).commRingCatIsoToRingEquiv (n.left.appTop.hom r) = 0) →
        r = 0 := by
      intro r hr
      have hbo : N.left.basicOpen r = ⊥ := by
        rw [← TopologicalSpace.Opens.coe_inj, TopologicalSpace.Opens.coe_bot]
        by_contra hne
        obtain ⟨x, hx, hxc⟩ := nonempty_inter_closedPoints (Set.nonempty_iff_ne_empty.mpr hne)
          (N.left.basicOpen r).2.isLocallyClosed
        obtain ⟨⟨c, hc⟩, he⟩ := (pointEquivClosedPoint N.hom).surjective ⟨x, hxc⟩
        let n : 𝟙_ (Over baseC) ⟶ N := Over.homMk c hc
        have h0r : n.left.appTop.hom r = 0 :=
          (Scheme.ΓSpecIso (.of ℂ)).commRingCatIsoToRingEquiv.injective ((hr n).trans (map_zero
            _).symm)
        have hcx : c pt0 = x := congrArg Subtype.val he
        have hpre : pt0 ∈ n.left ⁻¹ᵁ N.left.basicOpen r := by
          change c pt0 ∈ N.left.basicOpen r; rwa [hcx]
        rw [Scheme.preimage_basicOpen_top, h0r] at hpre; simp at hpre
      exact (AlgebraicGeometry.basicOpen_eq_bot_iff r).mp hbo
    have hpt_one : ∀ n : 𝟙_ (Over baseC) ⟶ N, sl2CPointEquiv (n ≫ j) = 1 := by
      intro n
      refine (hpt_pm n).resolve_right fun hm1 => ?_
      have hmem : n.left pt0 ∈ Zneg := by
        intro hb
        have hr : (Scheme.ΓSpecIso (.of ℂ)).commRingCatIsoToRingEquiv
            (n.left.appTop.hom (a00 + 1)) = 0 := by
          dsimp only [a00]; rw [map_add, map_one, map_add, map_one, hclosed_eval n 0 0, hm1]; simp
        have h0r : n.left.appTop.hom (a00 + 1) = 0 :=
          (Scheme.ΓSpecIso (.of ℂ)).commRingCatIsoToRingEquiv.injective (hr.trans (map_zero _).symm)
        have hpre : pt0 ∈ n.left ⁻¹ᵁ N.left.basicOpen (a00 + 1) := hb
        rw [Scheme.preimage_basicOpen_top, h0r] at hpre; simp at hpre
      exact hdisj.le_bot ⟨hZpos_univ.symm ▸ Set.mem_univ _, hmem⟩
    -- Since `j.left` is a closed immersion between affine schemes, `φ` is surjective!
    have hφ_surj : Function.Surjective φ := by
      have hsurj : Function.Surjective j.left.appTop :=
        ((isClosedImmersion_iff_isAffineHom (f :=
          j.left)).mp hj).2 ⊤ (isAffineOpen_top sl2Over.left)
      intro s
      obtain ⟨t, rfl⟩ := hsurj s
      refine ⟨(Scheme.ΓSpecIso (.of SL2Ring)).hom.hom t, ?_⟩
      change j.left.appTop ((Scheme.ΓSpecIso (.of SL2Ring)).inv
        ((Scheme.ΓSpecIso (.of SL2Ring)).hom t)) = j.left.appTop t
      have hhi : (Scheme.ΓSpecIso (.of SL2Ring)).inv
          ((Scheme.ΓSpecIso (.of SL2Ring)).hom t) = t :=
        congrArg (fun g : Γ(sl2Over.left, ⊤) ⟶ Γ(sl2Over.left, ⊤) => g t)
          (Scheme.ΓSpecIso (.of SL2Ring)).hom_inv_id
      rw [hhi]
    have hcoord_eq : ∀ i k : Fin 2,
        φ (sl2Coord (i,
          k)) = (toSpecEquiv N.left (.of ℂ) N.hom).hom ((1 : Matrix (Fin 2) (Fin 2) ℂ) i k) := by
      intro i k
      rw [← sub_eq_zero]
      apply hvanish
      intro n
      rw [map_sub, map_sub, hclosed_eval n i k, hpt_one n]
      have hw : (toSpecEquiv N.left (.of ℂ) N.hom) ≫ n.left.appTop =
          (Scheme.ΓSpecIso (.of ℂ)).inv := by
        rw [← toSpecEquiv_comp_left, show n.left ≫ N.hom = 𝟙 baseC from n.w]
        simp [toSpecEquiv]
      have hval : n.left.appTop.hom ((toSpecEquiv N.left (.of ℂ) N.hom).hom
          ((1 : Matrix (Fin 2) (Fin 2) ℂ) i k)) =
          (Scheme.ΓSpecIso (.of ℂ)).inv.hom ((1 : Matrix (Fin 2) (Fin 2) ℂ) i k) :=
        congrArg (fun g : CommRingCat.of ℂ ⟶ Γ(baseC, ⊤) => g.hom _) hw
      rw [hval]
      have hinv : (Scheme.ΓSpecIso (.of ℂ)).commRingCatIsoToRingEquiv
          ((Scheme.ΓSpecIso (.of ℂ)).inv.hom ((1 : Matrix (Fin 2) (Fin 2) ℂ) i k)) =
          (1 : Matrix (Fin 2) (Fin 2) ℂ) i k :=
        congrArg (fun g : CommRingCat.of ℂ ⟶ CommRingCat.of ℂ => g.hom _)
          (Scheme.ΓSpecIso (.of ℂ)).inv_hom_id
      rw [hinv]
      exact sub_self _
    -- Hence `baseHom : ℂ →+* Γ(N.left, ⊤)` is surjective; since `N.left` is nonempty (`η[N]`),
    -- it is also injective, so `N.hom` is an isomorphism!
    let baseHom := toSpecEquiv N.left (.of ℂ) N.hom
    have hbase_surj : Function.Surjective baseHom.hom := by
      intro s
      obtain ⟨r, rfl⟩ := hφ_surj s
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective r
      have hmem : ∀ q : MvPolynomial (Fin 2 × Fin 2) ℂ,
          ∃ c : ℂ, baseHom.hom c = φ (Ideal.Quotient.mk sl2Ideal q) := by
        intro q
        induction q using MvPolynomial.induction_on with
        | C c =>
          refine ⟨c, ?_⟩
          have hw := congrArg (toSpecEquiv N.left (.of ℂ)) j.w
          dsimp [sl2Over] at hw
          rw [toSpecEquiv_comp_right] at hw
          exact congrArg (fun g : CommRingCat.of ℂ ⟶ Γ(N.left, ⊤) => g.hom c) hw.symm
        | add q1 q2 h1 h2 =>
          obtain ⟨c1, hc1⟩ := h1; obtain ⟨c2, hc2⟩ := h2
          exact ⟨c1 + c2, by rw [map_add, map_add, map_add, hc1, hc2]⟩
        | mul_X q1 ik h1 =>
          obtain ⟨c1, hc1⟩ := h1
          refine ⟨c1 * (1 : Matrix (Fin 2) (Fin 2) ℂ) ik.1 ik.2, ?_⟩
          change baseHom.hom (c1 * (1 : Matrix (Fin 2) (Fin 2) ℂ) ik.1 ik.2) =
            φ (Ideal.Quotient.mk sl2Ideal q1 * sl2Coord (ik.1, ik.2))
          rw [map_mul, map_mul, hc1, hcoord_eq ik.1 ik.2]
      exact hmem p
    have hntN : Nontrivial Γ(N.left, ⊤) := by
      have : Nontrivial Γ((𝟙_ (Over baseC)).left, ⊤) :=
        (Scheme.ΓSpecIso (.of ℂ)).commRingCatIsoToRingEquiv.toEquiv.nontrivial
      exact RingHom.domain_nontrivial η[N].left.appTop.hom
    have hbase_bij : Function.Bijective baseHom.hom :=
      ⟨RingHom.injective baseHom.hom, hbase_surj⟩
    let eBase : ℂ ≃+* Γ(N.left, ⊤) := RingEquiv.ofBijective baseHom.hom hbase_bij
    have hbase_iso : IsIso baseHom :=
      ⟨CommRingCat.ofHom eBase.symm.toRingHom,
        CommRingCat.hom_ext (RingHom.ext eBase.left_inv),
        CommRingCat.hom_ext (RingHom.ext eBase.right_inv)⟩
    have hNhom : N.hom = N.left.toSpecΓ ≫ Spec.map baseHom :=
      ((toSpecEquiv N.left (.of ℂ)).left_inv N.hom).symm
    have : IsIso N.left.toSpecΓ := inferInstance
    rw [hNhom]
    exact ⟨Spec.map (inv baseHom) ≫ inv N.left.toSpecΓ,
      by rw [Category.assoc, ← Category.assoc (Spec.map baseHom), ← Spec.map_comp,
        IsIso.inv_hom_id, Spec.map_id, Category.id_comp, IsIso.hom_inv_id],
      by rw [Category.assoc, ← Category.assoc (inv N.left.toSpecΓ), IsIso.inv_hom_id,
        Category.id_comp, ← Spec.map_comp, IsIso.hom_inv_id, Spec.map_id]⟩

def IsComplexVariety (V : Over baseC) : Prop :=
  IsIntegral V.left ∧ V.left.IsSeparated ∧ CompactSpace V.left ∧ LocallyOfFiniteType V.hom

/-! ### Part 2A: Clean pattern-matched 2-chart gluing along an involution of `Spec R[f⁻¹]` -/

section AbstractInvGlue

variable {𝒞 : Type 1} [Category.{0} 𝒞] [HasPullbacks 𝒞]

private def abInvV (U W : 𝒞) : Bool × Bool → 𝒞
  | (false, false) => U
  | (false, true) => W
  | (true, false) => W
  | (true, true) => U

private def abInvF {U W : 𝒞} (j : W ⟶ U) : ∀ a b : Bool, abInvV U W (a, b) ⟶ U
  | false, false => 𝟙 U
  | false, true => j
  | true, false => j
  | true, true => 𝟙 U

omit [HasPullbacks 𝒞] in
private lemma abInvF_mono {U W : 𝒞} (j : W ⟶ U) [Mono j] (a b : Bool) :
    Mono (abInvF j a b) := by
  cases a <;> cases b <;> dsimp [abInvF, abInvV] <;> infer_instance

private def abInvT {U W : 𝒞} (t : W ⟶ W) :
    ∀ a b : Bool, abInvV U W (a, b) ⟶ abInvV U W (b, a)
  | false, false => 𝟙 U
  | false, true => t
  | true, false => t
  | true, true => 𝟙 U

omit [HasPullbacks 𝒞] in
private lemma abInvT_inv {U W : 𝒞} (t : W ⟶ W) (ht : t ≫ t = 𝟙 W) (a b : Bool) :
    abInvT (U := U) t a b ≫ abInvT (U := U) t b a = 𝟙 _ := by
  cases a <;> cases b
  · exact Category.id_comp _
  · exact ht
  · exact ht
  · exact Category.id_comp _

private noncomputable def abInvT' {U W : 𝒞} (j : W ⟶ U) (t : W ⟶ W) : ∀ a b c : Bool,
    pullback (abInvF j a b) (abInvF j a c) ⟶ pullback (abInvF j b c) (abInvF j b a)
  | false, false, false => (pullbackSymmetry _ _).hom
  | false, false, true => (pullbackSymmetry _ _).hom
  | false, true, false =>
      pullback.lift (pullback.fst _ _ ≫ t) (pullback.fst _ _ ≫ t) rfl
  | false, true, true =>
      pullback.lift (pullback.fst _ _ ≫ t ≫ j) (pullback.fst _ _ ≫ t)
        (by dsimp [abInvF, abInvV]; simp)
  | true, false, false =>
      pullback.lift (pullback.fst _ _ ≫ t ≫ j) (pullback.fst _ _ ≫ t)
        (by dsimp [abInvF, abInvV]; simp)
  | true, false, true =>
      pullback.lift (pullback.fst _ _ ≫ t) (pullback.fst _ _ ≫ t) rfl
  | true, true, false => (pullbackSymmetry _ _).hom
  | true, true, true => (pullbackSymmetry _ _).hom

private lemma abInvT'_fac {U W : 𝒞} (j : W ⟶ U) (t : W ⟶ W) (a b c : Bool) :
    abInvT' j t a b c ≫ pullback.snd (abInvF j b c) (abInvF j b a) =
      pullback.fst (abInvF j a b) (abInvF j a c) ≫ abInvT t a b := by
  cases a <;> cases b <;> cases c <;> dsimp only [abInvT', abInvT]
  · exact (pullbackSymmetry_hom_comp_snd _ _).trans (Category.comp_id _).symm
  · exact (pullbackSymmetry_hom_comp_snd _ _).trans (Category.comp_id _).symm
  · exact pullback.lift_snd _ _ _
  · exact pullback.lift_snd _ _ _
  · exact pullback.lift_snd _ _ _
  · exact pullback.lift_snd _ _ _
  · exact (pullbackSymmetry_hom_comp_snd _ _).trans (Category.comp_id _).symm
  · exact (pullbackSymmetry_hom_comp_snd _ _).trans (Category.comp_id _).symm

private lemma abInvT'_cocycle {U W : 𝒞} (j : W ⟶ U) [Mono j] (t : W ⟶ W) (ht : t ≫ t = 𝟙 W)
    (i b k : Bool) :
    abInvT' j t i b k ≫ abInvT' j t b k i ≫ abInvT' j t k i b = 𝟙 _ := by
  have htfst : ∀ p q r : Bool,
      abInvT' j t p q r ≫ pullback.fst (abInvF j q r) (abInvF j q p) ≫ abInvF j q r =
        pullback.fst (abInvF j p q) (abInvF j p r) ≫ abInvT t p q ≫ abInvF j q p :=
    fun p q r => by rw [pullback.condition, ← Category.assoc, abInvT'_fac, Category.assoc]
  have : Mono (abInvF j i b) := abInvF_mono j i b
  have : Mono (abInvF j k i) := abInvF_mono j k i
  have h2 : abInvT' j t i b k ≫ abInvT' j t b k i ≫
      pullback.fst (abInvF j k i) (abInvF j k b) =
      pullback.snd (abInvF j i b) (abInvF j i k) ≫ abInvT t i k := by
    rw [← cancel_mono (abInvF j k i), Category.assoc, Category.assoc, htfst b k i,
      ← Category.assoc (abInvT' j t i b k)]
    cases i <;> cases b <;> cases k <;> dsimp only [abInvT']
    · rw [pullbackSymmetry_hom_comp_fst]; exact (Category.assoc _ _ _).symm
    · rw [pullbackSymmetry_hom_comp_fst]; exact (Category.assoc _ _ _).symm
    · refine (congrArg (· ≫ t ≫ j) (pullback.lift_fst _ _ _)).trans ?_
      have h1 : (pullback.fst (abInvF j false true) (abInvF j false false) ≫ t) ≫ t ≫ j =
          pullback.fst (abInvF j false true) (abInvF j false false) ≫ j := by
        have htt : ∀ {X : 𝒞} (a : X ⟶ W), (a ≫ t) ≫ t ≫ j = a ≫ j := fun a => by
          rw [Category.assoc, ← Category.assoc t, ht, Category.id_comp]
        exact htt _
      exact h1.trans (pullback.condition.trans (Category.comp_id _).symm)
    · refine (congrArg (· ≫ 𝟙 U ≫ 𝟙 U) (pullback.lift_fst _ _ _)).trans ?_
      have hfeq : pullback.fst (abInvF j false true) (abInvF j false true) =
          pullback.snd (abInvF j false true) (abInvF j false true) :=
        (cancel_mono j).mp pullback.condition
      exact (congrArg _ (Category.comp_id (𝟙 U))).trans ((Category.comp_id _).trans
        ((congrArg (· ≫ t ≫ j) hfeq).trans (Category.assoc _ t j).symm))
    · refine (congrArg (· ≫ 𝟙 U ≫ 𝟙 U) (pullback.lift_fst _ _ _)).trans ?_
      have hfeq : pullback.fst (abInvF j true false) (abInvF j true false) =
          pullback.snd (abInvF j true false) (abInvF j true false) :=
        (cancel_mono j).mp pullback.condition
      exact (congrArg _ (Category.comp_id (𝟙 U))).trans ((Category.comp_id _).trans
        ((congrArg (· ≫ t ≫ j) hfeq).trans (Category.assoc _ t j).symm))
    · refine (congrArg (· ≫ t ≫ j) (pullback.lift_fst _ _ _)).trans ?_
      have h1 : (pullback.fst (abInvF j true false) (abInvF j true true) ≫ t) ≫ t ≫ j =
          pullback.fst (abInvF j true false) (abInvF j true true) ≫ j := by
        have htt : ∀ {X : 𝒞} (a : X ⟶ W), (a ≫ t) ≫ t ≫ j = a ≫ j := fun a => by
          rw [Category.assoc, ← Category.assoc t, ht, Category.id_comp]
        exact htt _
      exact h1.trans (pullback.condition.trans (Category.comp_id _).symm)
    · rw [pullbackSymmetry_hom_comp_fst]; exact (Category.assoc _ _ _).symm
    · rw [pullbackSymmetry_hom_comp_fst]; exact (Category.assoc _ _ _).symm
  apply pullback.hom_ext
  · rw [← cancel_mono (abInvF j i b), Category.assoc, Category.assoc, Category.assoc,
      htfst k i b, ← Category.assoc (abInvT' j t b k i),
      ← Category.assoc (abInvT' j t i b k), h2, Category.assoc,
      ← Category.assoc (abInvT t i k), abInvT_inv t ht i k, Category.id_comp,
      Category.id_comp, pullback.condition]
  · rw [Category.assoc, Category.assoc, abInvT'_fac j t k i b,
      ← Category.assoc (abInvT' j t b k i), ← Category.assoc (abInvT' j t i b k),
      h2, Category.assoc, abInvT_inv t ht i k, Category.comp_id, Category.id_comp]

end AbstractInvGlue

section InvGlue

variable (R : Type) [CommRing R] [Algebra ℂ R] (f : R)
variable (τ : Localization.Away f ≃ₐ[ℂ] Localization.Away f)

noncomputable abbrev invGlueV : Bool × Bool → Scheme.{0} :=
  abInvV (Spec (.of R)) (Spec (.of (Localization.Away f)))

noncomputable abbrev invGlueF : ∀ i j : Bool, invGlueV R f (i, j) ⟶ Spec (.of R) :=
  abInvF (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away f))))

omit [Algebra ℂ R] in
lemma invGlueF_open (i j : Bool) : IsOpenImmersion (invGlueF R f i j) := by
  cases i <;> cases j <;> dsimp [invGlueF, abInvF, invGlueV, abInvV]
  · infer_instance
  · exact IsOpenImmersion.of_isLocalization f
  · exact IsOpenImmersion.of_isLocalization f
  · infer_instance

omit [Algebra ℂ R] in
lemma invGlueF_id (i : Bool) : IsIso (invGlueF R f i i) := by
  cases i <;> dsimp [invGlueF, abInvF, invGlueV, abInvV] <;> infer_instance

omit [Algebra ℂ R] in
lemma invGlueF_mono (i j : Bool) : Mono (invGlueF R f i j) :=
  have : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away f)))) :=
    IsOpenImmersion.of_isLocalization f
  abInvF_mono _ i j

noncomputable abbrev invGlueT : ∀ i j : Bool, invGlueV R f (i, j) ⟶ invGlueV R f (j, i) :=
  abInvT (Spec.map (CommRingCat.ofHom τ.toRingHom))

/-- Symmetric 2-chart gluing of two copies of `Spec R` along `Spec R[f⁻¹]` via an involution `τ`. -/
noncomputable def invGlueData (hτ : ∀ z, τ (τ z) = z) : Scheme.GlueData.{0} where
  J := Bool
  U := fun _ => Spec (.of R)
  V := invGlueV R f
  f := invGlueF R f
  f_mono := invGlueF_mono R f
  f_id := invGlueF_id R f
  f_open := invGlueF_open R f
  t := invGlueT R f τ
  t_id i := by cases i <;> rfl
  t' := abInvT' (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away f))))
    (Spec.map (CommRingCat.ofHom τ.toRingHom))
  t_fac := abInvT'_fac _ _
  cocycle :=
    have : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away f)))) :=
      IsOpenImmersion.of_isLocalization f
    abInvT'_cocycle _ _ (by
      rw [← Spec.map_comp, ← Spec.map_id]
      exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext hτ)))

/-- Typed chart open immersion `Spec R ⟶ (invGlueData R f τ hτ).glued` for `b : Bool`. -/
noncomputable abbrev invGlueι {hτ : ∀ z, τ (τ z) = z} (b : Bool) :
    Spec (.of R) ⟶ (invGlueData R f τ hτ).glued :=
  (invGlueData R f τ hτ).ι b

instance invGlueι_isOpenImmersion {hτ : ∀ z, τ (τ z) = z} (b : Bool) :
    IsOpenImmersion (invGlueι R f τ (hτ := hτ) b) :=
  Scheme.GlueData.ι_isOpenImmersion (invGlueData R f τ hτ) b

lemma invGlue_condition (hτ : ∀ z, τ (τ z) = z) :
    Spec.map (CommRingCat.ofHom τ.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away f))) ≫
        invGlueι R f τ (hτ := hτ) true =
      Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away f))) ≫
        invGlueι R f τ (hτ := hτ) false := by
  exact (Category.assoc _ _ _).symm.trans ((invGlueData R f τ hτ).glue_condition false true)

/-- Glue a morphism `(invGlueData R f τ hτ).glued ⟶ Z` from two morphisms `g₀, g₁ : Spec R ⟶ Z`
compatible with `τ`. -/
noncomputable def invGlueDesc {hτ : ∀ z, τ (τ z) = z} {Z : Scheme.{0}}
    (g₀ g₁ : Spec (.of R) ⟶ Z)
    (hcompat : Spec.map (CommRingCat.ofHom τ.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away f))) ≫ g₁ =
      Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away f))) ≫ g₀) :
    (invGlueData R f τ hτ).glued ⟶ Z :=
  Multicoequalizer.desc (invGlueData R f τ hτ).diagram Z
    (fun b : Bool => if b then g₁ else g₀)
    (by
      rintro ⟨i, j⟩
      have hcompat' : Spec.map (CommRingCat.ofHom τ.toRingHom) ≫
          Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away f))) ≫ g₀ =
        Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away f))) ≫ g₁ := by
        rw [← hcompat, ← Category.assoc, ← Spec.map_comp,
          show CommRingCat.ofHom τ.toRingHom ≫ CommRingCat.ofHom τ.toRingHom = 𝟙 _ from
            CommRingCat.hom_ext (RingHom.ext hτ),
          Spec.map_id, Category.id_comp]
      cases i <;> cases j
      · change 𝟙 _ ≫ g₀ = (𝟙 _ ≫ 𝟙 _) ≫ g₀; simp
      · change Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away f))) ≫ g₀ =
          (Spec.map (CommRingCat.ofHom τ.toRingHom) ≫
            Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away f)))) ≫ g₁
        rw [Category.assoc]; exact hcompat.symm
      · change Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away f))) ≫ g₁ =
          (Spec.map (CommRingCat.ofHom τ.toRingHom) ≫
            Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away f)))) ≫ g₀
        rw [Category.assoc]; exact hcompat'.symm
      · change 𝟙 _ ≫ g₁ = (𝟙 _ ≫ 𝟙 _) ≫ g₁; simp)

lemma ι_invGlueDesc_false {hτ : ∀ z, τ (τ z) = z} {Z : Scheme.{0}}
    (g₀ g₁ : Spec (.of R) ⟶ Z) (hcompat) :
    (invGlueData R f τ hτ).ι false ≫ invGlueDesc R f τ g₀ g₁ hcompat = g₀ :=
  Multicoequalizer.π_desc (invGlueData R f τ hτ).diagram Z (fun b : Bool => if b then g₁ else g₀) _
    false

lemma ι_invGlueDesc_true {hτ : ∀ z, τ (τ z) = z} {Z : Scheme.{0}}
    (g₀ g₁ : Spec (.of R) ⟶ Z) (hcompat) :
    (invGlueData R f τ hτ).ι true ≫ invGlueDesc R f τ g₀ g₁ hcompat = g₁ :=
  Multicoequalizer.π_desc (invGlueData R f τ hτ).diagram Z (fun b : Bool => if b then g₁ else g₀) _
    true

/-- Structure morphism making `(invGlueData R f τ hτ).glued` an object of `Over baseC`. -/
noncomputable def invGluedOver (hτ : ∀ z, τ (τ z) = z) : Over baseC :=
  Over.mk <| invGlueDesc (hτ := hτ) R f τ
    (Spec.map (CommRingCat.ofHom (algebraMap ℂ R)))
    (Spec.map (CommRingCat.ofHom (algebraMap ℂ R)))
    (by
      simp only [← Spec.map_comp]
      exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun c => τ.commutes c)))

lemma invGlued_compact (hτ : ∀ z, τ (τ z) = z) :
    CompactSpace (invGlueData R f τ hτ).glued := by
  let D := invGlueData R f τ hτ
  rw [← isCompact_univ_iff]
  have huniv : (Set.univ : Set D.glued) =
      Set.range (D.ι false) ∪ Set.range (D.ι true) := by
    ext x
    simp only [Set.mem_univ, Set.mem_union, Set.mem_range, true_iff]
    obtain ⟨b, y, rfl⟩ := D.ι_jointly_surjective x
    cases b
    · exact Or.inl ⟨y, rfl⟩
    · exact Or.inr ⟨y, rfl⟩
  rw [huniv]
  have hc0 : CompactSpace (D.U false) := by change CompactSpace (Spec (.of R)); infer_instance
  have hc1 : CompactSpace (D.U true) := by change CompactSpace (Spec (.of R)); infer_instance
  exact (isCompact_range (D.ι false).continuous).union (isCompact_range (D.ι true).continuous)

lemma invGlued_locallyOfFiniteType (hτ : ∀ z, τ (τ z) = z) [Algebra.FiniteType ℂ R] :
    LocallyOfFiniteType (invGluedOver R f τ hτ).hom := by
  let D := invGlueData R f τ hτ
  have : IsZariskiLocalAtSource (@LocallyOfFiniteType.{0}) :=
    HasRingHomProperty.instIsZariskiLocalAtSource (P := @LocallyOfFiniteType.{0})
  refine (IsZariskiLocalAtSource.iff_of_openCover
    (P := @LocallyOfFiniteType.{0}) D.openCover).mpr fun (b : Bool) => ?_
  let pR : Spec (.of R) ⟶ baseC := Spec.map (CommRingCat.ofHom (algebraMap ℂ R))
  have hcomp : Spec.map (CommRingCat.ofHom τ.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away f))) ≫ pR =
      Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away f))) ≫ pR := by
    simp only [pR, ← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext τ.commutes))
  have hspec : LocallyOfFiniteType pR := by
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType), CommRingCat.hom_ofHom,
      RingHom.finiteType_algebraMap]
    infer_instance
  cases b
  · have he : D.openCover.f false ≫ (invGluedOver R f τ hτ).hom = pR :=
      ι_invGlueDesc_false R f τ pR pR hcomp
    rwa [he]
  · have he : D.openCover.f true ≫ (invGluedOver R f τ hτ).hom = pR :=
      ι_invGlueDesc_true R f τ pR pR hcomp
    rwa [he]

lemma invGlued_smooth (hτ : ∀ z, τ (τ z) = z)
    (hsm : Smooth (Spec.map (CommRingCat.ofHom (algebraMap ℂ R)))) :
    Smooth (invGluedOver R f τ hτ).hom := by
  let D := invGlueData R f τ hτ
  let pR : Spec (.of R) ⟶ baseC := Spec.map (CommRingCat.ofHom (algebraMap ℂ R))
  have hcomp : Spec.map (CommRingCat.ofHom τ.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away f))) ≫ pR =
      Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away f))) ≫ pR := by
    simp only [pR, ← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext τ.commutes))
  have : IsZariskiLocalAtSource (@Smooth.{0}) :=
    HasRingHomProperty.instIsZariskiLocalAtSource (P := @Smooth.{0})
  refine (IsZariskiLocalAtSource.iff_of_openCover
    (P := @Smooth.{0}) D.openCover).mpr fun (b : Bool) => ?_
  cases b
  · have he : D.openCover.f false ≫ (invGluedOver R f τ hτ).hom = pR :=
      ι_invGlueDesc_false R f τ pR pR hcomp
    rwa [he]
  · have he : D.openCover.f true ≫ (invGluedOver R f τ hτ).hom = pR :=
      ι_invGlueDesc_true R f τ pR pR hcomp
    rwa [he]

lemma invGlued_isIntegral (hτ : ∀ z, τ (τ z) = z) [IsDomain R] (hf : f ≠ 0) :
    IsIntegral (invGlueData R f τ hτ).glued := by
  let D := invGlueData R f τ hτ
  have : ∀ i : D.openCover.I₀, IsReduced (D.openCover.X i) := fun _ => by
    change IsReduced (Spec (.of R)); infer_instance
  have hred : IsReduced D.glued := IsReduced.of_openCover (X := D.glued) D.openCover
  have hntL : Nontrivial (Localization.Away f) := by
    refine (subsingleton_or_nontrivial (Localization.Away f)).resolve_left fun hss => ?_
    have h01 : (0 : Localization.Away f) = 1 := Subsingleton.elim 0 1
    have hmap : algebraMap R (Localization.Away f) 1 = 0 := by rw [map_one, h01]
    obtain ⟨⟨_, k, rfl⟩, hk⟩ :=
      (IsLocalization.map_eq_zero_iff (Submonoid.powers f) (Localization.Away f) 1).mp hmap
    rw [mul_one] at hk
    exact pow_ne_zero k hf hk
  have hneW : Nonempty (Spec (.of (Localization.Away f))) := inferInstance
  have hirrU : ∀ b : Bool, IsIrreducible (Set.range (D.ι b)) := fun b => by
    have : IrreducibleSpace (D.U b) := by
      change IrreducibleSpace (Spec (.of R)); infer_instance
    rw [← Set.image_univ]
    exact (IrreducibleSpace.isIrreducible_univ (X := D.U b)).image _
      (D.ι b).continuous.continuousOn
  have hinter : (Set.range (D.ι false) ∩ Set.range (D.ι true)).Nonempty := by
    obtain ⟨w⟩ := hneW
    have hgc : (D.t false true ≫ D.f true false ≫ D.ι true) w =
        (D.f false true ≫ D.ι false) w :=
      congrArg (fun g : D.V (false, true) ⟶ D.glued => g w) (D.glue_condition false true)
    exact ⟨(D.f false true ≫ D.ι false) w, ⟨D.f false true w, rfl⟩,
      ⟨(D.t false true ≫ D.f true false) w, hgc⟩⟩
  have huniv : (Set.univ : Set D.glued) = Set.range (D.ι false) ∪ Set.range (D.ι true) := by
    ext x; simp only [Set.mem_univ, Set.mem_union, Set.mem_range, true_iff]
    obtain ⟨b, y, rfl⟩ := D.ι_jointly_surjective x
    cases b
    · exact Or.inl ⟨y, rfl⟩
    · exact Or.inr ⟨y, rfl⟩
  have hpre : IsPreirreducible (Set.univ : Set D.glued) := by
    intro u v hu hv ⟨x, _, hxu⟩ ⟨y, _, hyv⟩
    have hmeet : ∀ {o : Set D.glued}, IsOpen o → ∀ b : Bool, (Set.range (D.ι b) ∩ o).Nonempty →
        (Set.range (D.ι b) ∩ Set.range (D.ι (!b)) ∩ o).Nonempty := by
      intro o ho b hbu
      have hsub := (hirrU b).isPreirreducible o (Set.range (D.ι (!b))) ho
        (invGlueι R f τ (hτ := hτ) (!b)).isOpenEmbedding.isOpen_range hbu
        (by
          obtain ⟨z, hzf, hzt⟩ := hinter
          cases b
          · exact ⟨z, hzf, hzt⟩
          · exact ⟨z, hzt, hzf⟩)
      obtain ⟨z, hzb, hzu, hzb'⟩ := hsub
      exact ⟨z, ⟨hzb, hzb'⟩, hzu⟩
    have hbu : ∃ b : Bool, (Set.range (D.ι b) ∩ u).Nonempty := by
      rcases (huniv ▸ Set.mem_univ x) with hxf | hxt
      · exact ⟨false, x, hxf, hxu⟩
      · exact ⟨true, x, hxt, hxu⟩
    have hbv : ∃ b : Bool, (Set.range (D.ι b) ∩ v).Nonempty := by
      rcases (huniv ▸ Set.mem_univ y) with hyf | hyt
      · exact ⟨false, y, hyf, hyv⟩
      · exact ⟨true, y, hyt, hyv⟩
    obtain ⟨bu, hbu'⟩ := hbu
    obtain ⟨bv, hbv'⟩ := hbv
    have hfu : (Set.range (D.ι false) ∩ u).Nonempty := by
      cases bu
      · exact hbu'
      · obtain ⟨z, ⟨_, hzf⟩, hzu⟩ := hmeet hu true hbu'; exact ⟨z, hzf, hzu⟩
    have hfv : (Set.range (D.ι false) ∩ v).Nonempty := by
      cases bv
      · exact hbv'
      · obtain ⟨z, ⟨_, hzf⟩, hzv⟩ := hmeet hv true hbv'; exact ⟨z, hzf, hzv⟩
    obtain ⟨z, _, hzu, hzv⟩ := (hirrU false).isPreirreducible u v hu hv hfu hfv
    exact ⟨z, trivial, hzu, hzv⟩
  have hirr : IrreducibleSpace D.glued :=
    { isPreirreducible_univ := hpre
      toNonempty := ⟨invGlueι R f τ (hτ := hτ) false (Classical.arbitrary (Spec (.of R)))⟩ }
  exact isIntegral_of_irreducibleSpace_of_isReduced D.glued

omit [Algebra ℂ R] in
lemma invGlue_loc_range :
    Set.range (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away f)))) =
      (PrimeSpectrum.basicOpen (f : CommRingCat.of R) : Set (PrimeSpectrum R)) :=
  PrimeSpectrum.localization_away_comap_range (Localization.Away f) f

lemma invGlued_inter_eq (hτ : ∀ z, τ (τ z) = z) (p₀ : Spec (.of R)) :
    invGlueι R f τ (hτ := hτ) false p₀ ∈ Set.range (invGlueι R f τ (hτ := hτ) true) ↔
      p₀ ∈ PrimeSpectrum.basicOpen (f : CommRingCat.of R) := by
  let D := invGlueData R f τ hτ
  have hrange : Set.range (D.f false true) =
    (PrimeSpectrum.basicOpen (f : CommRingCat.of R) : Set (PrimeSpectrum R)) :=
    invGlue_loc_range R f
  constructor
  · rintro ⟨p₁, hp₁⟩
    obtain ⟨w, hw0, _⟩ :=
      Scheme.Pullback.exists_preimage_pullback (f := D.ι false) (g := D.ι true) p₀ p₁ hp₁.symm
    let hc := D.vPullbackConeIsLimit false true
    let iso : pullback (D.ι false) (D.ι true) ≅ D.V (false, true) :=
      (limit.isLimit _).conePointUniqueUpToIso hc
    have hiso_fst : iso.hom ≫ D.f false true = pullback.fst (D.ι false) (D.ι true) :=
      (limit.isLimit _).conePointUniqueUpToIso_hom_comp hc WalkingCospan.left
    have hpw : D.f false true (iso.hom w) = p₀ := by
      have := congrArg (fun g : pullback (D.ι false) (D.ι true) ⟶ D.U false => g w) hiso_fst
      exact this.trans hw0
    have hmem : p₀ ∈ Set.range (D.f false true) := ⟨iso.hom w, hpw⟩
    rwa [hrange] at hmem
  · intro hp₀
    have hp₀' : p₀ ∈ Set.range (D.f false true) := by rwa [hrange]
    obtain ⟨w, rfl⟩ := hp₀'
    exact ⟨(D.t false true ≫ D.f true false) w,
      congrArg (fun g : D.V (false, true) ⟶ D.glued => g w) (D.glue_condition false true)⟩

lemma invGlued_inter_eq_true (hτ : ∀ z, τ (τ z) = z) (p₁ : Spec (.of R)) :
    invGlueι R f τ (hτ := hτ) true p₁ ∈ Set.range (invGlueι R f τ (hτ := hτ) false) ↔
      p₁ ∈ PrimeSpectrum.basicOpen (f : CommRingCat.of R) := by
  let D := invGlueData R f τ hτ
  have hrange : Set.range (D.f true false) =
    (PrimeSpectrum.basicOpen (f : CommRingCat.of R) : Set (PrimeSpectrum R)) :=
    invGlue_loc_range R f
  constructor
  · rintro ⟨p₀, hp₀⟩
    obtain ⟨w, hw1, _⟩ :=
      Scheme.Pullback.exists_preimage_pullback (f := D.ι true) (g := D.ι false) p₁ p₀ hp₀.symm
    let hc := D.vPullbackConeIsLimit true false
    let iso : pullback (D.ι true) (D.ι false) ≅ D.V (true, false) :=
      (limit.isLimit _).conePointUniqueUpToIso hc
    have hiso_fst : iso.hom ≫ D.f true false = pullback.fst (D.ι true) (D.ι false) :=
      (limit.isLimit _).conePointUniqueUpToIso_hom_comp hc WalkingCospan.left
    have hpw : D.f true false (iso.hom w) = p₁ := by
      have := congrArg (fun g : pullback (D.ι true) (D.ι false) ⟶ D.U true => g w) hiso_fst
      exact this.trans hw1
    have hmem : p₁ ∈ Set.range (D.f true false) := ⟨iso.hom w, hpw⟩
    rwa [hrange] at hmem
  · intro hp₁
    have hp₁' : p₁ ∈ Set.range (D.f true false) := by rwa [hrange]
    obtain ⟨w, rfl⟩ := hp₁'
    exact ⟨(D.t true false ≫ D.f false true) w,
      congrArg (fun g : D.V (true, false) ⟶ D.glued => g w) (D.glue_condition true false)⟩

/-- Glue a global function `D.glued ⟶ Spec ℂ[T]` (hence a global section in `Γ(D.glued, ⊤)`)
from `r₀, r₁ : R` satisfying `τ (algebraMap R R[f⁻¹] r₁) = algebraMap R R[f⁻¹] r₀`. -/
private lemma invGlueSection_compat_mor (r₀ r₁ : R)
    (hcompat : τ (algebraMap R (Localization.Away f) r₁) =
      algebraMap R (Localization.Away f) r₀) :
    Spec.map (CommRingCat.ofHom τ.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away f))) ≫
        Spec.map (CommRingCat.ofHom (Polynomial.aeval (R := ℂ) r₁).toRingHom) =
      Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away f))) ≫
        Spec.map (CommRingCat.ofHom (Polynomial.aeval (R := ℂ) r₀).toRingHom) := by
  simp only [← Spec.map_comp]
  refine congrArg Spec.map (CommRingCat.hom_ext (Polynomial.ringHom_ext' ?_ ?_))
  · ext c
    change τ (algebraMap R _ ((Polynomial.aeval r₁) (Polynomial.C c))) =
      algebraMap R _ ((Polynomial.aeval r₀) (Polynomial.C c))
    simp only [Polynomial.aeval_C]; exact τ.commutes c
  · change τ (algebraMap R _ ((Polynomial.aeval r₁) Polynomial.X)) =
      algebraMap R _ ((Polynomial.aeval r₀) Polynomial.X)
    simpa using hcompat

private lemma restrict_appTop_polyX {G : Scheme.{0}}
    (i0 : Spec (.of R) ⟶ G) (mor : G ⟶ Spec (.of (Polynomial ℂ))) (r : R)
    (h : i0 ≫ mor = Spec.map (CommRingCat.ofHom (Polynomial.aeval (R := ℂ) r).toRingHom)) :
    i0.appTop (mor.appTop ((Scheme.ΓSpecIso (.of (Polynomial ℂ))).inv Polynomial.X)) =
      (Scheme.ΓSpecIso (.of R)).inv r := by
  have h1 : i0.appTop (mor.appTop ((Scheme.ΓSpecIso (.of (Polynomial ℂ))).inv Polynomial.X)) =
      (i0 ≫ mor).appTop ((Scheme.ΓSpecIso (.of (Polynomial ℂ))).inv Polynomial.X) := by
    rw [Scheme.Hom.comp_appTop]; rfl
  rw [h1, h, ← CommRingCat.comp_apply, ← Scheme.ΓSpecIso_inv_naturality, CommRingCat.comp_apply]
  change (Scheme.ΓSpecIso (.of R)).inv ((Polynomial.aeval r) Polynomial.X) = _
  simp

noncomputable def invGlueSection (hτ : ∀ z, τ (τ z) = z) (r₀ r₁ : R)
    (hcompat : τ (algebraMap R (Localization.Away f) r₁) =
      algebraMap R (Localization.Away f) r₀) :
    Γ((invGlueData R f τ hτ).glued, ⊤) :=
  (invGlueDesc (hτ := hτ) R f τ
    (Spec.map (CommRingCat.ofHom (Polynomial.aeval (R := ℂ) r₀).toRingHom))
    (Spec.map (CommRingCat.ofHom (Polynomial.aeval (R := ℂ) r₁).toRingHom))
    (invGlueSection_compat_mor R f τ r₀ r₁ hcompat)).appTop
    ((Scheme.ΓSpecIso (.of (Polynomial ℂ))).inv Polynomial.X)

lemma invGlueSection_restrict_false (hτ : ∀ z, τ (τ z) = z) (r₀ r₁ : R) (hcompat) :
    (invGlueι R f τ (hτ := hτ) false).appTop (invGlueSection R f τ hτ r₀ r₁ hcompat) =
      (Scheme.ΓSpecIso (.of R)).inv r₀ :=
  restrict_appTop_polyX R _ _ r₀
    (ι_invGlueDesc_false (hτ := hτ) R f τ _ _ (invGlueSection_compat_mor R f τ r₀ r₁ hcompat))

lemma invGlueSection_restrict_true (hτ : ∀ z, τ (τ z) = z) (r₀ r₁ : R) (hcompat) :
    (invGlueι R f τ (hτ := hτ) true).appTop (invGlueSection R f τ hτ r₀ r₁ hcompat) =
      (Scheme.ΓSpecIso (.of R)).inv r₁ :=
  restrict_appTop_polyX R _ _ r₁
    (ι_invGlueDesc_true (hτ := hτ) R f τ _ _ (invGlueSection_compat_mor R f τ r₀ r₁ hcompat))

omit [Algebra ℂ R] in
lemma spec_basicOpen_inv (r : R) :
    (Spec (.of R)).basicOpen ((Scheme.ΓSpecIso (.of R)).inv r) = PrimeSpectrum.basicOpen r :=
  AlgebraicGeometry.basicOpen_eq_of_affine (R := .of R) r

omit [Algebra ℂ R] in
private lemma glued_basicOpen_isAffine_aux {G : Scheme.{0}}
    (ιa ιb : Spec (.of R) ⟶ G) [IsOpenImmersion ιa]
    (s : Γ(G, ⊤)) (ra rb' : R)
    (hsurj : ∀ x : G, (∃ p, ιa p = x) ∨ (∃ p, ιb p = x))
    (ha : ιa.appTop s = (Scheme.ΓSpecIso (.of R)).inv ra)
    (hb : ιb.appTop s = (Scheme.ΓSpecIso (.of R)).inv (f * rb'))
    (hint : ∀ p, p ∈ PrimeSpectrum.basicOpen f → ∃ q, ιa q = ιb p) :
    G.basicOpen s = ιa ''ᵁ PrimeSpectrum.basicOpen ra ∧ IsAffineOpen (G.basicOpen s) := by
  have hmem_a : ∀ p, ιa p ∈ G.basicOpen s ↔ p ∈ PrimeSpectrum.basicOpen ra := fun p => by
    change p ∈ ιa ⁻¹ᵁ G.basicOpen s ↔ _
    rw [Scheme.preimage_basicOpen_top, ha, spec_basicOpen_inv]; rfl
  have heq : G.basicOpen s = ιa ''ᵁ PrimeSpectrum.basicOpen ra := by
    ext x; constructor
    · intro hx
      rcases hsurj x with ⟨p, rfl⟩ | ⟨p, rfl⟩
      · exact ⟨p, (hmem_a p).mp hx, rfl⟩
      · have hpre : p ∈ ιb ⁻¹ᵁ G.basicOpen s := hx
        rw [Scheme.preimage_basicOpen_top, hb, spec_basicOpen_inv,
          PrimeSpectrum.basicOpen_mul] at hpre
        obtain ⟨q, hq⟩ := hint p hpre.1
        exact ⟨q, (hmem_a q).mp (by rwa [hq]), hq⟩
    · rintro ⟨p, hp, rfl⟩
      exact (hmem_a p).mpr hp
  refine ⟨heq, ?_⟩
  rw [heq]
  exact (IsAffineOpen.Spec_basicOpen (R := .of R) ra).image_of_isOpenImmersion ιa

lemma invGlueSection_basicOpen_false_isAffine (hτ : ∀ z, τ (τ z) = z) (r₀ r₁' : R)
    (hcompat : τ (algebraMap R (Localization.Away f) (f * r₁')) =
      algebraMap R (Localization.Away f) r₀) :
    let s := invGlueSection R f τ hτ r₀ (f * r₁') hcompat
    (invGlueData R f τ hτ).glued.basicOpen s =
        (invGlueι R f τ (hτ := hτ) false) ''ᵁ PrimeSpectrum.basicOpen r₀ ∧
      IsAffineOpen ((invGlueData R f τ hτ).glued.basicOpen s) := by
  intro s
  exact glued_basicOpen_isAffine_aux R f
    (invGlueι R f τ (hτ := hτ) false) (invGlueι R f τ (hτ := hτ) true) s r₀ r₁'
    (fun x => by
      obtain ⟨b, p, rfl⟩ := (invGlueData R f τ hτ).ι_jointly_surjective x
      cases b
      · exact Or.inl ⟨p, rfl⟩
      · exact Or.inr ⟨p, rfl⟩)
    (invGlueSection_restrict_false R f τ hτ r₀ (f * r₁') hcompat)
    (invGlueSection_restrict_true R f τ hτ r₀ (f * r₁') hcompat)
    (fun p hp => (invGlued_inter_eq_true R f τ hτ p).mpr hp)

lemma invGlueSection_basicOpen_true_isAffine (hτ : ∀ z, τ (τ z) = z) (r₀' r₁ : R)
    (hcompat : τ (algebraMap R (Localization.Away f) r₁) =
      algebraMap R (Localization.Away f) (f * r₀')) :
    let s := invGlueSection R f τ hτ (f * r₀') r₁ hcompat
    (invGlueData R f τ hτ).glued.basicOpen s =
        (invGlueι R f τ (hτ := hτ) true) ''ᵁ PrimeSpectrum.basicOpen r₁ ∧
      IsAffineOpen ((invGlueData R f τ hτ).glued.basicOpen s) := by
  intro s
  exact glued_basicOpen_isAffine_aux R f
    (invGlueι R f τ (hτ := hτ) true) (invGlueι R f τ (hτ := hτ) false) s r₁ r₀'
    (fun x => by
      obtain ⟨b, p, rfl⟩ := (invGlueData R f τ hτ).ι_jointly_surjective x
      cases b
      · exact Or.inr ⟨p, rfl⟩
      · exact Or.inl ⟨p, rfl⟩)
    (invGlueSection_restrict_true R f τ hτ (f * r₀') r₁ hcompat)
    (invGlueSection_restrict_false R f τ hτ (f * r₀') r₁ hcompat)
    (fun p hp => (invGlued_inter_eq R f τ hτ p).mpr hp)

end InvGlue

def IsFreeAction (G Y : Over baseC) [GrpObj G] [ModObj G Y] : Prop :=
  IsClosedImmersion (lift γ[G, Y] (snd G Y)).left

def IsGInvariantSection {G Y X : Over baseC} [GrpObj G] [ModObj G Y] {π : Y ⟶ X}
    (hinv : γ[G, Y] ≫ π = snd G Y ≫ π) (V : X.left.Opens)
    (s : Γ(Y.left, π.left ⁻¹ᵁ V)) : Prop :=
  γ[G, Y].left.appLE (π.left ⁻¹ᵁ V) ((snd G Y).left ⁻¹ᵁ (π.left ⁻¹ᵁ V))
      (fun _ hz => show (γ[G, Y] ≫ π).left _ ∈ V from hinv.symm ▸ hz) s =
    (snd G Y).left.app (π.left ⁻¹ᵁ V) s

def IsGeometricQuotient (G Y X : Over baseC) [GrpObj G] [ModObj G Y] (π : Y ⟶ X) : Prop :=
  ∃ hinv : γ[G, Y] ≫ π = snd G Y ≫ π,
    Function.Surjective π.left ∧
    (∀ S : Set X.left, IsOpen S ↔ IsOpen (π.left ⁻¹' S)) ∧
    (∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (h : Spec (.of Ω) ⟶ baseC)
        (y₁ y₂ : Over.mk h ⟶ Y),
      y₁ ≫ π = y₂ ≫ π → ∃ g : Over.mk h ⟶ G, lift g y₂ ≫ γ[G, Y] = y₁) ∧
    (∀ V : X.left.Opens,
      Function.Injective (π.left.app V) ∧
      ∀ s : Γ(Y.left, π.left ⁻¹ᵁ V),
        (∃ t : Γ(X.left, V), π.left.app V t = s) ↔ IsGInvariantSection hinv V s)

def IsGTorsor (G Y X : Over baseC) [GrpObj G] [ModObj G Y] (π : Y ⟶ X) : Prop :=
  Flat π.left ∧
    Surjective π.left ∧
    QuasiCompact π.left ∧
    ∃ hinv : γ[G, Y] ≫ π = snd G Y ≫ π,
      IsIso (pullback.lift γ[G, Y] (snd G Y) hinv)

/-! ### Part 3: General theorem for Zariski-locally trivial `G`-torsors -/

section LocalTorsor

variable (G : Over baseC) [GrpObj G]

lemma appLE_of_eq {A B : Scheme.{0}} {f g : A ⟶ B} (h : f = g)
    (U : B.Opens) (V : A.Opens) (e₁ : V ≤ f ⁻¹ᵁ U) (e₂ : V ≤ g ⁻¹ᵁ U) (s : Γ(B, U)) :
    f.appLE U V e₁ s = g.appLE U V e₂ s := by
  subst h; rfl

lemma openImm_appIso_hom {A B : Scheme.{0}} (f : A ⟶ B) [IsOpenImmersion f]
    (U : B.Opens) (hU : f ''ᵁ (f ⁻¹ᵁ U) = U) :
    (B.presheaf.mapIso (eqToIso hU).op ≪≫ f.appIso (f ⁻¹ᵁ U)).hom = f.app U := by
  simp only [Iso.trans_hom, Functor.mapIso_hom, Scheme.Hom.appIso_hom]
  have hnat := f.naturality (eqToHom hU).op
  have h1 : B.presheaf.map (eqToIso hU).op.hom = B.presheaf.map (eqToHom hU).op := rfl
  rw [h1, ← Category.assoc, hnat, Category.assoc, ← Functor.map_comp]
  have hid : ((TopologicalSpace.Opens.map f.base).map (eqToHom hU).op.unop).op ≫
      (eqToHom (Scheme.Hom.preimage_image_eq f (f ⁻¹ᵁ U)).symm).op =
      𝟙 (Opposite.op (f ⁻¹ᵁ U)) := Subsingleton.elim _ _
  rw [hid, CategoryTheory.Functor.map_id, Category.comp_id]

lemma hom_app_restrict {A B : Scheme.{0}} (f : A ⟶ B) {U₁ U₂ : B.Opens} (h : U₁ ≤ U₂)
    (t : Γ(B, U₂)) :
    f.app U₁ (B.presheaf.map (homOfLE h).op t) =
      A.presheaf.map (homOfLE (f.preimage_mono h)).op (f.app U₂ t) :=
  congrArg (fun g : Γ(B, U₂) ⟶ Γ(A, f ⁻¹ᵁ U₁) => g t) (f.naturality (homOfLE h).op)

lemma comp_appLE_apply {A B C : Scheme.{0}} (f : A ⟶ B) (g : B ⟶ C)
    (U : C.Opens) (V : B.Opens) (W : A.Opens)
    (e1 : V ≤ g ⁻¹ᵁ U) (e2 : W ≤ f ⁻¹ᵁ V) (s : Γ(C, U)) :
    f.appLE V W e2 (g.appLE U V e1 s) =
      (f ≫ g).appLE U W (e2.trans (f.preimage_mono e1)) s := by
  rw [← CommRingCat.comp_apply, Scheme.Hom.appLE_comp_appLE]

/-- Standard left `G`-action `(g, (v, h)) ↦ (v, h * g⁻¹)` on the trivial bundle `V ⊗ G`. -/
noncomputable def trivAct (V : Over baseC) : G ⊗ (V ⊗ G) ⟶ V ⊗ G :=
  lift (snd G (V ⊗ G) ≫ fst V G)
    (lift (snd G (V ⊗ G) ≫ snd V G) (fst G (V ⊗ G) ≫ ι[G]) ≫ μ[G])

lemma grpObj_mul_assoc {T : Over baseC} (u v w : T ⟶ G) :
    lift (lift u v ≫ μ[G]) w ≫ μ[G] = lift u (lift v w ≫ μ[G]) ≫ μ[G] := by
  have h1 : lift (lift u v ≫ μ[G]) w = lift (lift u v) w ≫ (μ[G] ▷ G) := by ext <;> simp
  have h2 : lift (lift u v) w ≫ (α_ G G G).hom ≫ (G ◁ μ[G]) = lift u (lift v w ≫ μ[G]) := by
    ext <;> simp
  calc
    lift (lift u v ≫ μ[G]) w ≫ μ[G] = lift (lift u v) w ≫ (μ[G] ▷ G) ≫ μ[G] := by
      rw [← Category.assoc, h1]
    _ = lift (lift u v) w ≫ (α_ G G G).hom ≫ (G ◁ μ[G]) ≫ μ[G] := by rw [MonObj.mul_assoc]
    _ = (lift (lift u v) w ≫ (α_ G G G).hom ≫ (G ◁ μ[G])) ≫ μ[G] := by simp only [Category.assoc]
    _ = lift u (lift v w ≫ μ[G]) ≫ μ[G] := by rw [h2]

lemma grpObj_mul_one {T : Over baseC} (u : T ⟶ G) :
    lift u (toUnit T ≫ η[G]) ≫ μ[G] = u := by
  have h1 : lift u (toUnit T ≫ η[G]) = lift u (toUnit T) ≫ (G ◁ (MonObj.one (X := G))) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  rw [h1, Category.assoc, MonObj.mul_one]; simp

lemma grpObj_one_mul {T : Over baseC} (u : T ⟶ G) :
    lift (toUnit T ≫ η[G]) u ≫ μ[G] = u := by
  have h1 : lift (toUnit T ≫ η[G]) u = lift (toUnit T) u ≫ ((MonObj.one (X := G)) ▷ G) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  rw [h1, Category.assoc, MonObj.one_mul]; simp

lemma grpObj_mul_right_inv {T : Over baseC} (u : T ⟶ G) :
    lift u (u ≫ ι[G]) ≫ μ[G] = toUnit T ≫ η[G] := by
  have h1 : lift u (u ≫ ι[G]) = u ≫ lift (𝟙 G) ι[G] := by ext <;> simp
  rw [h1, Category.assoc, GrpObj.right_inv, ← Category.assoc, toUnit_unique (u ≫ toUnit G)]

lemma grpObj_mul_left_inv {T : Over baseC} (u : T ⟶ G) :
    lift (u ≫ ι[G]) u ≫ μ[G] = toUnit T ≫ η[G] := by
  have h1 : lift (u ≫ ι[G]) u = u ≫ lift ι[G] (𝟙 G) := by ext <;> simp
  rw [h1, Category.assoc, GrpObj.left_inv, ← Category.assoc, toUnit_unique (u ≫ toUnit G)]

lemma grpObj_mul_inv {T : Over baseC} (a b : T ⟶ G) :
    (lift a b ≫ μ[G]) ≫ ι[G] = lift (b ≫ ι[G]) (a ≫ ι[G]) ≫ μ[G] := by
  have hprod : lift (lift a b ≫ μ[G]) (lift (b ≫ ι[G]) (a ≫ ι[G]) ≫ μ[G]) ≫ μ[G] =
      toUnit T ≫ η[G] := by
    rw [grpObj_mul_assoc G a b, ← grpObj_mul_assoc G b (b ≫ ι[G]) (a ≫ ι[G]),
      grpObj_mul_right_inv G b, grpObj_one_mul G, grpObj_mul_right_inv G a]
  calc
    (lift a b ≫ μ[G]) ≫ ι[G]
      = lift ((lift a b ≫ μ[G]) ≫ ι[G]) (toUnit T ≫ η[G]) ≫ μ[G] := (grpObj_mul_one G _).symm
    _ = lift ((lift a b ≫ μ[G]) ≫ ι[G])
          (lift (lift a b ≫ μ[G]) (lift (b ≫ ι[G]) (a ≫ ι[G]) ≫ μ[G]) ≫ μ[G]) ≫ μ[G] := by
        rw [hprod]
    _ = lift (lift ((lift a b ≫ μ[G]) ≫ ι[G]) (lift a b ≫ μ[G]) ≫ μ[G])
          (lift (b ≫ ι[G]) (a ≫ ι[G]) ≫ μ[G]) ≫ μ[G] := (grpObj_mul_assoc G _ _ _).symm
    _ = lift (b ≫ ι[G]) (a ≫ ι[G]) ≫ μ[G] := by rw [grpObj_mul_left_inv G, grpObj_one_mul G]

lemma grpObj_inv_inv {T : Over baseC} (a : T ⟶ G) : (a ≫ ι[G]) ≫ ι[G] = a := by
  calc
    (a ≫ ι[G]) ≫ ι[G]
      = lift ((a ≫ ι[G]) ≫ ι[G]) (toUnit T ≫ η[G]) ≫ μ[G] := (grpObj_mul_one G _).symm
    _ = lift ((a ≫ ι[G]) ≫ ι[G]) (lift (a ≫ ι[G]) a ≫ μ[G]) ≫ μ[G] := by
        rw [grpObj_mul_left_inv G]
    _ = lift (lift ((a ≫ ι[G]) ≫ ι[G]) (a ≫ ι[G]) ≫ μ[G]) a ≫ μ[G] :=
        (grpObj_mul_assoc G _ _ _).symm
    _ = a := by rw [grpObj_mul_left_inv G, grpObj_one_mul G]

/-- Unit section `v ↦ (v, 1)` of `fst V G : V ⊗ G ⟶ V`. -/
noncomputable def trivSec (V : Over baseC) : V ⟶ V ⊗ G :=
  lift (𝟙 V) (toUnit V ≫ η[G])

/-- Diagonal test morphism `(v, h) ↦ (h, (v, h)) : V ⊗ G ⟶ G ⊗ (V ⊗ G)`. -/
noncomputable def trivDiag (V : Over baseC) : V ⊗ G ⟶ G ⊗ (V ⊗ G) :=
  lift (snd V G) (𝟙 (V ⊗ G))

lemma trivDiag_comp_trivAct (V : Over baseC) :
    trivDiag G V ≫ trivAct G V = fst V G ≫ trivSec G V := by
  dsimp [trivDiag, trivAct, trivSec]
  apply CartesianMonoidalCategory.hom_ext
  · simp [lift_fst]
  · rw [Category.assoc, lift_snd, Category.assoc, lift_snd, comp_lift_assoc,
      lift_snd_assoc, Category.id_comp, lift_fst_assoc, grpObj_mul_right_inv G,
      ← Category.assoc (fst V G), toUnit_unique (fst V G ≫ toUnit V) (toUnit (V ⊗ G))]

/-- Data of a local equivariant trivialization of `π : Y ⟶ X` over an open `V ⊆ X.left`. -/
structure LocalTriv {Y X : Over baseC} [ModObj G Y] (π : Y ⟶ X) (V : X.left.Opens) where
  e : Over.mk ((π.left ⁻¹ᵁ V).ι ≫ Y.hom) ≅ Over.mk (V.ι ≫ X.hom) ⊗ G
  proj : e.hom ≫ fst (Over.mk (V.ι ≫ X.hom)) G =
    Over.homMk (π.left ∣_ V) (by simp [morphismRestrict_ι_assoc, π.w])
  equiv : (G ◁ e.inv) ≫
      (lift (fst G _) (snd G _ ≫ Over.homMk (π.left ⁻¹ᵁ V).ι rfl) ≫ γ[G, Y]) =
    trivAct G (Over.mk (V.ι ≫ X.hom)) ≫ e.inv ≫ Over.homMk (π.left ⁻¹ᵁ V).ι rfl

/-- Any morphism `π : Y ⟶ X` with `X.left.IsSeparated` that is Zariski-locally isomorphic (over an
open cover of `X.left`) to the trivial `G`-torsor `V ⊗ G ⟶ V` (for `G` flat, surjective,
quasi-compact over `Spec ℂ`) is simultaneously an fpqc `G`-torsor, a geometric quotient, and comes
from a scheme-theoretically free `G`-action. -/
theorem torsor_quotient_free_of_localTriv
    [Flat G.hom] [Surjective G.hom] [QuasiCompact G.hom]
    {Y X : Over baseC} [ModObj G Y] [X.left.IsSeparated]
    (π : Y ⟶ X) (hinv : γ[G, Y] ≫ π = snd G Y ≫ π)
    {Idx : Type} (V : Idx → X.left.Opens) (hcov : ⨆ i, V i = ⊤)
    (tr : ∀ i, LocalTriv G π (V i)) :
    IsGTorsor G Y X π ∧ IsGeometricQuotient G Y X π ∧ IsFreeAction G Y := by
  -- Helper: over each `V i`, `π.left ∣_ V i` is isomorphic in `Arrow` to `(fst V_i G).left`.
  have hfst_flat : ∀ W : Over baseC, Flat (fst W G).left := fun W => by
    change Flat (pullback.fst W.hom G.hom); infer_instance
  have hfst_surj : ∀ W : Over baseC, Surjective (fst W G).left := fun W => by
    change Surjective (pullback.fst W.hom G.hom); infer_instance
  have hfst_qc : ∀ W : Over baseC, QuasiCompact (fst W G).left := fun W => by
    change QuasiCompact (pullback.fst W.hom G.hom); infer_instance
  have hres_eq : ∀ i, π.left ∣_ V i =
      (tr i).e.hom.left ≫ (fst (Over.mk ((V i).ι ≫ X.hom)) G).left := fun i =>
    (congrArg Over.Hom.left (tr i).proj).symm
  have he_iso : ∀ i, IsIso (tr i).e.hom.left := fun i =>
    inferInstanceAs (IsIso ((Over.forget baseC).map (tr i).e.hom))
  have hflat : Flat π.left := by
    have : IsZariskiLocalAtTarget (@Flat.{0}) :=
      HasRingHomProperty.instIsZariskiLocalAtTarget (@Flat.{0})
    exact (IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := @Flat.{0}) V hcov).mpr fun i => by
      have := he_iso i; have := hfst_flat (Over.mk ((V i).ι ≫ X.hom))
      rw [hres_eq i]; infer_instance
  have hsurj : Surjective π.left :=
    (IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := @Surjective.{0}) V hcov).mpr fun i => by
      have := he_iso i; have := hfst_surj (Over.mk ((V i).ι ≫ X.hom))
      rw [hres_eq i]; infer_instance
  have hqc : QuasiCompact π.left := by
    rw [quasiCompact_iff_forall_isAffineOpen]
    intro U hU
    have hqci : ∀ i, QuasiCompact (π.left ∣_ V i) := fun i => by
      have := he_iso i; have := hfst_qc (Over.mk ((V i).ι ≫ X.hom))
      rw [hres_eq i]; infer_instance
    -- Cover the affine (hence compact) `U` by affine basic opens contained in some `V i`.
    have hcovU : ∀ x : X.left, x ∈ U →
        ∃ (i : Idx) (f : Γ(X.left, U)), x ∈ X.left.basicOpen f ∧ X.left.basicOpen f ≤ V i := by
      intro x hxU
      have hxV : x ∈ ⨆ i, V i := hcov.symm ▸ trivial
      rw [TopologicalSpace.Opens.mem_iSup] at hxV
      obtain ⟨i, hxi⟩ := hxV
      obtain ⟨f, hbf, hxf⟩ := hU.exists_basicOpen_le ⟨x, hxi⟩ hxU
      exact ⟨i, f, hxf, hbf⟩
    choose idx fn hxf hbf using fun x : U => hcovU x.1 x.2
    obtain ⟨s, hs⟩ := hU.isCompact.elim_finite_subcover
      (fun x : U => (X.left.basicOpen (fn x) : Set X.left))
      (fun x => (X.left.basicOpen (fn x)).2)
      (fun y hy => Set.mem_iUnion.mpr ⟨⟨y, hy⟩, hxf ⟨y, hy⟩⟩)
    have hpre_eq : (π.left ⁻¹ᵁ U : Set Y.left) =
        ⋃ x ∈ s, (π.left ⁻¹' (X.left.basicOpen (fn x) : Set X.left)) := by
      ext y; constructor
      · intro hy
        have := hs hy
        simp only [Set.mem_iUnion] at this ⊢
        obtain ⟨x, hxs, hyx⟩ := this
        exact ⟨x, hxs, hyx⟩
      · intro hy
        simp only [Set.mem_iUnion] at hy
        obtain ⟨x, _, hyx⟩ := hy
        exact X.left.basicOpen_le (fn x) hyx
    rw [hpre_eq]
    refine s.finite_toSet.isCompact_biUnion fun x _ => ?_
    have hbc : IsCompact (X.left.basicOpen (fn x) : Set X.left) :=
      (hU.basicOpen (fn x)).isCompact
    have hbv : IsCompact (((V (idx x)).ι ⁻¹ᵁ X.left.basicOpen (fn x)) : Set (V (idx x))) := by
      have himg : (V (idx x)).ι '' ((V (idx x)).ι ⁻¹' (X.left.basicOpen (fn x) : Set X.left)) =
          (X.left.basicOpen (fn x) : Set X.left) := by
        rw [Set.image_preimage_eq_iff, Scheme.Opens.range_ι]; exact hbf x
      exact (V (idx x)).ι.isOpenEmbedding.isInducing.isCompact_iff.mpr (himg ▸ hbc)
    have hcp := (hqci (idx x)).isCompact_preimage _
      ((V (idx x)).ι ⁻¹ᵁ X.left.basicOpen (fn x)).2 hbv
    have himg2 : (π.left ⁻¹ᵁ V (idx x)).ι ''
        ((π.left ∣_ V (idx x)) ⁻¹' ((V (idx x)).ι ⁻¹' (X.left.basicOpen (fn x) : Set X.left))) =
        π.left ⁻¹' (X.left.basicOpen (fn x) : Set X.left) := by
      ext y; constructor
      · rintro ⟨z, hz, rfl⟩
        change ((π.left ∣_ V (idx x)) ≫ (V (idx x)).ι) z ∈ X.left.basicOpen (fn x) at hz
        rwa [morphismRestrict_ι] at hz
      · intro hy
        refine ⟨⟨y, hbf x hy⟩, ?_, rfl⟩
        change ((π.left ∣_ V (idx x)) ≫ (V (idx x)).ι) ⟨y, hbf x hy⟩ ∈ X.left.basicOpen (fn x)
        rw [morphismRestrict_ι]; exact hy
    rw [← himg2]
    exact hcp.image (π.left ⁻¹ᵁ V (idx x)).ι.continuous
  -- Quotient topology directly from the local section `trivSec` on each `V i`!
  have hquot : ∀ S : Set X.left, IsOpen S ↔ IsOpen (π.left ⁻¹' S) := fun S => by
    refine ⟨fun hS => hS.preimage π.left.continuous, fun hpre => ?_⟩
    have hloc : ∀ i, IsOpen ((V i).ι ⁻¹' S) := fun i => by
      let Wi := Over.mk ((V i).ι ≫ X.hom)
      let sec : (V i : Scheme.{0}) ⟶ Y.left :=
        (trivSec G Wi).left ≫ (tr i).e.inv.left ≫ (π.left ⁻¹ᵁ V i).ι
      have hsec : sec ≫ π.left = (V i).ι := by
        dsimp [sec]
        rw [Category.assoc, Category.assoc, ← morphismRestrict_ι, hres_eq i]
        have hmid : (trivSec G Wi).left ≫ (tr i).e.inv.left ≫ (tr i).e.hom.left ≫
            (fst Wi G).left = 𝟙 _ := by
          simp only [← Over.comp_left, (tr i).e.inv_hom_id_assoc, trivSec, lift_fst]; rfl
        rw [← Category.assoc (tr i).e.inv.left, ← Category.assoc (trivSec G Wi).left,
          hmid, Category.id_comp]
      have hpre_eq : (V i).ι ⁻¹' S = sec ⁻¹' (π.left ⁻¹' S) := by
        rw [← Set.preimage_comp, ← TopCat.coe_comp, ← Scheme.Hom.comp_base, hsec]
      rw [hpre_eq]
      exact hpre.preimage sec.continuous
    rw [isOpen_iff_forall_mem_open]
    intro x hx
    obtain ⟨i, hxi⟩ : ∃ i, x ∈ V i := by
      have : x ∈ (⨆ i, V i : X.left.Opens) := hcov.symm ▸ trivial
      exact TopologicalSpace.Opens.mem_iSup.mp this
    refine ⟨(V i).ι '' ((V i).ι ⁻¹' S), Set.image_preimage_subset _ _,
      (V i).ι.isOpenEmbedding.isOpenMap _ (hloc i), ⟨⟨x, hxi⟩, hx, rfl⟩⟩
  -- Relative shear isomorphism `sh : G ⊗ Y ⟶ pullback π π` checked locally over `V i`!
  let sh : G ⊗ Y ⟶ pullback π π := pullback.lift γ[G, Y] (snd G Y) hinv
  have hsh_iso : IsIso sh := by
    -- Suffices `IsIso sh.left` since `Over.forget baseC` reflects isomorphisms.
    suffices hleft : IsIso sh.left by
      have : IsIso ((Over.forget baseC).map sh) := hleft
      exact isIso_of_reflects_iso sh (Over.forget baseC)
    -- Target `(pullback π π).left` is covered by `p2 ⁻¹ᵁ (π ⁻¹ᵁ V i)`.
    let P := pullback π π
    let p1 : P ⟶ Y := pullback.fst π π
    let p2 : P ⟶ Y := pullback.snd π π
    let W : Idx → P.left.Opens := fun i => p2.left ⁻¹ᵁ (π.left ⁻¹ᵁ V i)
    have hWcov : ⨆ i, W i = ⊤ := by
      rw [eq_top_iff]
      intro z _
      have : π.left (p2.left z) ∈ (⨆ i, V i : X.left.Opens) := hcov.symm ▸ trivial
      obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp this
      exact TopologicalSpace.Opens.mem_iSup.mpr ⟨i, hi⟩
    refine IsZariskiLocalAtTarget.of_iSup_eq_top (P :=
      MorphismProperty.isomorphisms Scheme) W hWcov fun i => ?_
    -- Over `V i`, explicitly build the inverse on `W i` using `(tr i)` and `trivAct_shear_isIso`!
    let Vi := Over.mk ((V i).ι ≫ X.hom)
    let Ui := Over.mk ((π.left ⁻¹ᵁ V i).ι ≫ Y.hom)
    let jUi : Ui ⟶ Y := Over.homMk (π.left ⁻¹ᵁ V i).ι rfl
    let jVi : Vi ⟶ X := Over.homMk (V i).ι rfl
    let πi : Ui ⟶ Vi := Over.homMk (π.left ∣_ V i)
      (by dsimp [Ui, Vi]; rw [morphismRestrict_ι_assoc, π.w])
    have hπi : πi ≫ jVi = jUi ≫ π := (by ext1; exact morphismRestrict_ι π.left (V i))
    -- Lift any morphism into `Y` landing in `π⁻¹(V i)` to `Ui`.
    let OWi := Over.mk ((W i).ι ≫ P.hom)
    let jWi : OWi ⟶ P := Over.homMk (W i).ι rfl
    have hrange2 : Set.range (jWi ≫ p2).left ⊆ Set.range (π.left ⁻¹ᵁ V i).ι := by
      rintro _ ⟨z, rfl⟩; rw [Scheme.Opens.range_ι]; exact z.2
    have hrange1 : Set.range (jWi ≫ p1).left ⊆ Set.range (π.left ⁻¹ᵁ V i).ι := by
      rintro _ ⟨z, rfl⟩; rw [Scheme.Opens.range_ι]
      have hz : π.left (p2.left z.1) ∈ V i := z.2
      have heq : π.left (p1.left z.1) = π.left (p2.left z.1) :=
        congrArg (fun f : P.left ⟶ X.left => f z.1) (congrArg Over.Hom.left pullback.condition)
      change π.left (p1.left z.1) ∈ V i; rwa [heq]
    let q1 : OWi ⟶ Ui := Over.homMk
      (IsOpenImmersion.lift (π.left ⁻¹ᵁ V i).ι (jWi ≫ p1).left hrange1)
      (by change _ ≫ (π.left ⁻¹ᵁ V i).ι ≫ Y.hom = _
          rw [IsOpenImmersion.lift_fac_assoc]; exact (jWi ≫ p1).w)
    let q2 : OWi ⟶ Ui := Over.homMk
      (IsOpenImmersion.lift (π.left ⁻¹ᵁ V i).ι (jWi ≫ p2).left hrange2)
      (by change _ ≫ (π.left ⁻¹ᵁ V i).ι ≫ Y.hom = _
          rw [IsOpenImmersion.lift_fac_assoc]; exact (jWi ≫ p2).w)
    have hq1 : q1 ≫ jUi = jWi ≫ p1 := by
      ext1; exact IsOpenImmersion.lift_fac (π.left ⁻¹ᵁ V i).ι (jWi ≫ p1).left hrange1
    have hq2 : q2 ≫ jUi = jWi ≫ p2 := by
      ext1; exact IsOpenImmersion.lift_fac (π.left ⁻¹ᵁ V i).ι (jWi ≫ p2).left hrange2
    have hq_eq : (q1 ≫ (tr i).e.hom) ≫ fst Vi G = (q2 ≫ (tr i).e.hom) ≫ fst Vi G := by
      have hmono : Mono jVi := ⟨fun a b hab => by
        ext1; exact (cancel_mono (V i).ι).mp (congrArg Over.Hom.left hab)⟩
      rw [← cancel_mono jVi]
      calc
        ((q1 ≫ (tr i).e.hom) ≫ fst Vi G) ≫ jVi
          = q1 ≫ ((tr i).e.hom ≫ fst Vi G) ≫ jVi := by simp only [Category.assoc]
        _ = q1 ≫ πi ≫ jVi := by rw [(tr i).proj]
        _ = (q1 ≫ jUi) ≫ π := by rw [hπi, Category.assoc]
        _ = jWi ≫ p1 ≫ π := by rw [hq1, Category.assoc]
        _ = jWi ≫ p2 ≫ π := by rw [pullback.condition]
        _ = (q2 ≫ jUi) ≫ π := by rw [← Category.assoc, hq2]
        _ = q2 ≫ πi ≫ jVi := by rw [Category.assoc, hπi]
        _ = q2 ≫ ((tr i).e.hom ≫ fst Vi G) ≫ jVi := by rw [(tr i).proj]
        _ = ((q2 ≫ (tr i).e.hom) ≫ fst Vi G) ≫ jVi := by simp only [Category.assoc]
    -- Also `sh ⁻¹ᵁ W i` maps to `G ⊗ Ui`!
    let SWi : (G ⊗ Y).left.Opens := sh.left ⁻¹ᵁ W i
    let OSWi := Over.mk (SWi.ι ≫ (G ⊗ Y).hom)
    let jSWi : OSWi ⟶ G ⊗ Y := Over.homMk SWi.ι rfl
    have hrangeS : Set.range (jSWi ≫ snd G Y).left ⊆ Set.range (π.left ⁻¹ᵁ V i).ι := by
      rintro _ ⟨z, rfl⟩; rw [Scheme.Opens.range_ι]
      have hz : p2.left (sh.left z.1) ∈ π.left ⁻¹ᵁ V i := z.2
      have hsp : sh.left ≫ p2.left = (snd G Y).left :=
        congrArg Over.Hom.left (pullback.lift_snd γ[G, Y] (snd G Y) hinv)
      rw [← Scheme.Hom.comp_apply, hsp] at hz; exact hz
    let sU : OSWi ⟶ Ui := Over.homMk
      (IsOpenImmersion.lift (π.left ⁻¹ᵁ V i).ι (jSWi ≫ snd G Y).left hrangeS)
      (by change _ ≫ (π.left ⁻¹ᵁ V i).ι ≫ Y.hom = _
          rw [IsOpenImmersion.lift_fac_assoc]; exact (jSWi ≫ snd G Y).w)
    have hsU : sU ≫ jUi = jSWi ≫ snd G Y := by
      ext1; exact IsOpenImmersion.lift_fac (π.left ⁻¹ᵁ V i).ι (jSWi ≫ snd G Y).left hrangeS
    let sG : OSWi ⟶ G := jSWi ≫ fst G Y
    -- Construct the inverse morphism `inv_i : OWi ⟶ OSWi`!
    let g_of_W : OWi ⟶ G :=
      lift ((q1 ≫ (tr i).e.hom ≫ snd Vi G) ≫ ι[G]) (q2 ≫ (tr i).e.hom ≫ snd Vi G) ≫ μ[G]
    let toGY : OWi ⟶ G ⊗ Y := lift g_of_W (q2 ≫ jUi)
    have htoGY_sh : toGY ≫ sh = jWi := by
      apply pullback.hom_ext
      · dsimp [sh]; rw [Category.assoc, pullback.lift_fst]
        have hact : toGY ≫ γ[G, Y] =
            lift g_of_W (q2 ≫ (tr i).e.hom) ≫ trivAct G Vi ≫ (tr i).e.inv ≫ jUi := by
          have he := (tr i).equiv
          have hpre : lift g_of_W (q2 ≫ (tr i).e.hom) ≫ (G ◁ (tr i).e.inv) ≫
              lift (fst G Ui) (snd G Ui ≫ jUi) = toGY := by
            apply CartesianMonoidalCategory.hom_ext
            · dsimp only [toGY]; simp; exact lift_fst _ _
            · dsimp only [toGY]; simp; rw [← Category.assoc, lift_snd]
          calc
            toGY ≫ γ[G, Y]
              = lift g_of_W (q2 ≫ (tr i).e.hom) ≫
                  ((G ◁ (tr i).e.inv) ≫ (lift (fst G Ui) (snd G Ui ≫ jUi) ≫ γ[G, Y])) := by
                  rw [← hpre]; simp only [Category.assoc]
            _ = lift g_of_W (q2 ≫ (tr i).e.hom) ≫ trivAct G Vi ≫ (tr i).e.inv ≫ jUi := by
                  rw [he]
        rw [hact]
        have htriv : lift g_of_W (q2 ≫ (tr i).e.hom) ≫ trivAct G Vi = q1 ≫ (tr i).e.hom := by
          apply CartesianMonoidalCategory.hom_ext
          · dsimp only [trivAct]; rw [Category.assoc, lift_fst, lift_snd_assoc]
            exact hq_eq.symm
          · dsimp only [trivAct]
            rw [Category.assoc, lift_snd, comp_lift_assoc, lift_snd_assoc, lift_fst_assoc]
            have hginv : g_of_W ≫ ι[G] =
                lift ((q2 ≫ (tr i).e.hom ≫ snd Vi G) ≫ ι[G])
                  (q1 ≫ (tr i).e.hom ≫ snd Vi G) ≫ μ[G] := by
              dsimp only [g_of_W]; rw [grpObj_mul_inv G, grpObj_inv_inv G]
            rw [hginv, ← grpObj_mul_assoc G]
            have hq2s : (q2 ≫ (tr i).e.hom) ≫ snd Vi G = q2 ≫ (tr i).e.hom ≫ snd Vi G :=
              Category.assoc _ _ _
            rw [hq2s, grpObj_mul_right_inv G, grpObj_one_mul G]
            simp only [Category.assoc]
        calc
          lift g_of_W (q2 ≫ (tr i).e.hom) ≫ trivAct G Vi ≫ (tr i).e.inv ≫ jUi
            = (lift g_of_W (q2 ≫ (tr i).e.hom) ≫ trivAct G Vi) ≫ (tr i).e.inv ≫ jUi := by
                simp only [Category.assoc]
          _ = q1 ≫ (tr i).e.hom ≫ (tr i).e.inv ≫ jUi := by rw [htriv, Category.assoc]
          _ = jWi ≫ p1 := by rw [Iso.hom_inv_id_assoc, hq1]
      · dsimp [sh, p2]; rw [Category.assoc, pullback.lift_snd]; simp [toGY, hq2, p2]
    have hrange_toGY : Set.range toGY.left ⊆ Set.range SWi.ι := by
      rintro _ ⟨z, rfl⟩
      rw [Scheme.Opens.range_ι]
      change sh.left (toGY.left z) ∈ W i
      have : sh.left (toGY.left z) = (W i).ι z :=
        congrArg (fun f : OWi.left ⟶ P.left => f z) (congrArg Over.Hom.left htoGY_sh)
      rw [this]
      exact z.2
    let inv_i : (W i : Scheme.{0}) ⟶ SWi :=
      IsOpenImmersion.lift SWi.ι toGY.left hrange_toGY
    have hres_inv : inv_i ≫ (sh.left ∣_ W i) = 𝟙 (W i : Scheme.{0}) := by
      rw [← cancel_mono (W i).ι, Category.assoc, morphismRestrict_ι sh.left (W i),
        IsOpenImmersion.lift_fac_assoc, Category.id_comp]
      exact congrArg Over.Hom.left htoGY_sh
    have hinv_res : (sh.left ∣_ W i) ≫ inv_i = 𝟙 (SWi : Scheme.{0}) := by
      rw [← cancel_mono SWi.ι, Category.assoc, IsOpenImmersion.lift_fac, Category.id_comp]
      have hrw : (sh.left ∣_ W i) ≫ (W i).ι ≫ P.hom = SWi.ι ≫ (G ⊗ Y).hom := by
        rw [morphismRestrict_ι_assoc, show sh.left ≫ P.hom = (G ⊗ Y).hom from sh.w]
      let rOver : OSWi ⟶ OWi := Over.homMk (sh.left ∣_ W i) hrw
      have hres_over : rOver ≫ jWi = jSWi ≫ sh := by
        apply Over.OverMorphism.ext
        exact morphismRestrict_ι sh.left (W i)
      suffices h : rOver ≫ toGY = jSWi from congrArg Over.Hom.left h
      have hrq2 : rOver ≫ q2 = sU := by
        have hmonoU : Mono jUi := ⟨fun a b hab => by
          ext1; exact (cancel_mono (π.left ⁻¹ᵁ V i).ι).mp (congrArg Over.Hom.left hab)⟩
        rw [← cancel_mono jUi, Category.assoc, hq2, ← Category.assoc, hres_over,
          Category.assoc, hsU]
        have : sh ≫ p2 = snd G Y := pullback.lift_snd _ _ _
        rw [this]
      have hrq1 : rOver ≫ q1 ≫ (tr i).e.hom =
          lift sG (sU ≫ (tr i).e.hom) ≫ trivAct G Vi := by
        have hmonoU : Mono jUi := ⟨fun a b hab => by
          ext1; exact (cancel_mono (π.left ⁻¹ᵁ V i).ι).mp (congrArg Over.Hom.left hab)⟩
        rw [← cancel_mono ((tr i).e.inv ≫ jUi)]
        simp only [Category.assoc, (tr i).e.hom_inv_id_assoc]
        rw [← (tr i).equiv, hq1, ← Category.assoc rOver, hres_over, Category.assoc]
        have hsh1 : sh ≫ p1 = γ[G, Y] := pullback.lift_fst _ _ _
        rw [hsh1]
        simp only [← Category.assoc]
        congr 1
        apply CartesianMonoidalCategory.hom_ext
        · simp [sG]
        · simp; exact hsU.symm
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, lift_fst]
        dsimp only [g_of_W]
        rw [comp_lift_assoc, ← Category.assoc rOver, ← Category.assoc rOver q2, hrq2]
        have hrq1s : rOver ≫ q1 ≫ (tr i).e.hom ≫ snd Vi G =
            lift (sU ≫ (tr i).e.hom ≫ snd Vi G) (sG ≫ ι[G]) ≫ μ[G] := by
          calc
            rOver ≫ q1 ≫ (tr i).e.hom ≫ snd Vi G
              = (rOver ≫ q1 ≫ (tr i).e.hom) ≫ snd Vi G := by simp only [Category.assoc]
            _ = (lift sG (sU ≫ (tr i).e.hom) ≫ trivAct G Vi) ≫ snd Vi G := by rw [hrq1]
            _ = lift (sU ≫ (tr i).e.hom ≫ snd Vi G) (sG ≫ ι[G]) ≫ μ[G] := by
                dsimp only [trivAct]
                rw [Category.assoc, lift_snd, comp_lift_assoc, lift_snd_assoc, lift_fst_assoc]
                simp only [Category.assoc]
        have hrq1s' : (rOver ≫ q1 ≫ (tr i).e.hom ≫ snd Vi G) ≫ ι[G] =
            lift sG ((sU ≫ (tr i).e.hom ≫ snd Vi G) ≫ ι[G]) ≫ μ[G] := by
          rw [hrq1s, grpObj_mul_inv G, grpObj_inv_inv G]
        rw [hrq1s', grpObj_mul_assoc G, grpObj_mul_left_inv G, grpObj_mul_one G]
      · rw [Category.assoc, show toGY ≫ snd G Y = q2 ≫ jUi from lift_snd _ _, ← Category.assoc,
          hrq2, hsU]
    exact ⟨⟨inv_i, hinv_res, hres_inv⟩⟩
  -- 1. `IsGTorsor`
  have htors : IsGTorsor G Y X π := ⟨hflat, hsurj, hqc, ⟨hinv, hsh_iso⟩⟩
  -- 2. `IsFreeAction`: `lift γ (snd G Y) = sh ≫ pullback_to_prod`, where `sh` is iso and
  -- `pullback_to_prod` is a closed immersion since `X.left.IsSeparated`!
  have hfree : IsFreeAction G Y := by
    let ιP : pullback π π ⟶ Y ⊗ Y := lift (pullback.fst π π) (pullback.snd π π)
    have hfac : lift γ[G, Y] (snd G Y) = sh ≫ ιP := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [lift_fst, Category.assoc, show ιP ≫ fst Y Y = pullback.fst π π from lift_fst _ _,
          pullback.lift_fst]
      · rw [lift_snd, Category.assoc, show ιP ≫ snd Y Y = pullback.snd π π from lift_snd _ _,
          pullback.lift_snd]
    change IsClosedImmersion (lift γ[G, Y] (snd G Y)).left
    rw [hfac, Over.comp_left]
    have hsh_left_iso : IsIso sh.left := inferInstanceAs (IsIso ((Over.forget baseC).map sh))
    -- Show `ιP.left` is the pullback of `diagonal X.hom` along `(π ⊗ₘ π).left`!
    have hιP_cl : IsClosedImmersion ιP.left := by
      have hpb : IsPullback ιP.left (pullback.fst π π ≫ π).left
          (π ⊗ₘ π).left (pullback.diagonal X.hom) := by
        refine ⟨⟨by
          have hf1 : (π ⊗ₘ π).left ≫ pullback.fst X.hom X.hom = (fst Y Y).left ≫ π.left :=
            congrArg Over.Hom.left (tensorHom_fst π π)
          have hf2 : (π ⊗ₘ π).left ≫ pullback.snd X.hom X.hom = (snd Y Y).left ≫ π.left :=
            congrArg Over.Hom.left (tensorHom_snd π π)
          apply pullback.hom_ext
          · rw [Category.assoc, hf1, Category.assoc, pullback.diagonal_fst, Category.comp_id]
            exact congrArg Over.Hom.left (show (ιP ≫ fst Y Y) ≫ π = pullback.fst π π ≫ π by
              rw [show ιP ≫ fst Y Y = pullback.fst π π from lift_fst _ _])
          · rw [Category.assoc, hf2, Category.assoc, pullback.diagonal_snd, Category.comp_id]
            exact congrArg Over.Hom.left (show (ιP ≫ snd Y Y) ≫ π = pullback.fst π π ≫ π by
              rw [show ιP ≫ snd Y Y = pullback.snd π π from lift_snd _ _, pullback.condition])⟩,
                ⟨PullbackCone.IsLimit.mk _
          (fun s => by
            let u1 : Over.mk (s.fst ≫ (Y ⊗ Y).hom) ⟶ Y :=
              Over.homMk (s.fst ≫ (fst Y Y).left) (by
                change (s.fst ≫ (fst Y Y).left) ≫ Y.hom = s.fst ≫ (Y ⊗ Y).hom
                rw [Category.assoc, Over.w (fst Y Y)])
            let u2 : Over.mk (s.fst ≫ (Y ⊗ Y).hom) ⟶ Y :=
              Over.homMk (s.fst ≫ (snd Y Y).left) (by
                change (s.fst ≫ (snd Y Y).left) ≫ Y.hom = s.fst ≫ (Y ⊗ Y).hom
                rw [Category.assoc, Over.w (snd Y Y)])
            have hu : u1 ≫ π = u2 ≫ π := by
              ext1
              have h1 := s.condition =≫ pullback.fst X.hom X.hom
              have h2 := s.condition =≫ pullback.snd X.hom X.hom
              simp only [Category.assoc, pullback.diagonal_fst, pullback.diagonal_snd,
                Category.comp_id] at h1 h2
              have hf1 : (π ⊗ₘ π).left ≫ pullback.fst X.hom X.hom =
                  (fst Y Y).left ≫ π.left :=
                congrArg Over.Hom.left (tensorHom_fst π π)
              have hf2 : (π ⊗ₘ π).left ≫ pullback.snd X.hom X.hom =
                  (snd Y Y).left ≫ π.left :=
                congrArg Over.Hom.left (tensorHom_snd π π)
              change s.fst ≫ (fst Y Y).left ≫ π.left = s.fst ≫ (snd Y Y).left ≫ π.left
              rw [← hf1, ← hf2, h1, h2]
            exact (pullback.lift u1 u2 hu).left)
          (fun s => by
            apply pullback.hom_ext
            · change ((pullback.lift _ _ _ ≫ ιP) ≫ fst Y Y).left = _
              rw [Category.assoc, show ιP ≫ fst Y Y = pullback.fst π π from lift_fst _ _,
                pullback.lift_fst]; rfl
            · change ((pullback.lift _ _ _ ≫ ιP) ≫ snd Y Y).left = _
              rw [Category.assoc, show ιP ≫ snd Y Y = pullback.snd π π from lift_snd _ _,
                pullback.lift_snd]; rfl)
          (fun s => by
            have hf1 : (π ⊗ₘ π).left ≫ pullback.fst X.hom X.hom = (fst Y Y).left ≫ π.left :=
              congrArg Over.Hom.left (tensorHom_fst π π)
            have hsnd : s.fst ≫ (fst Y Y).left ≫ π.left = s.snd := by
              rw [← hf1]
              simpa only [Category.assoc, pullback.diagonal_fst, Category.comp_id] using
                (s.condition =≫ pullback.fst X.hom X.hom)
            let w1 : (s.fst ≫ (fst Y Y).left) ≫ Y.hom = s.fst ≫ (Y ⊗ Y).hom := by
              rw [Category.assoc, Over.w (fst Y Y)]
            let u1 : Over.mk (s.fst ≫ (Y ⊗ Y).hom) ⟶ Y := Over.homMk (s.fst ≫ (fst Y Y).left) w1
            let w2 : (s.fst ≫ (snd Y Y).left) ≫ Y.hom = s.fst ≫ (Y ⊗ Y).hom := by
              rw [Category.assoc, Over.w (snd Y Y)]
            let u2 : Over.mk (s.fst ≫ (Y ⊗ Y).hom) ⟶ Y := Over.homMk (s.fst ≫ (snd Y Y).left) w2
            have hfst_eq : ∀ hu : u1 ≫ π = u2 ≫ π,
                (pullback.lift u1 u2 hu).left ≫ (pullback.fst π π ≫ π).left = s.snd := fun hu => by
              rw [Over.comp_left, ← Category.assoc, ← Over.comp_left, pullback.lift_fst]
              exact (Category.assoc s.fst (fst Y Y).left π.left).trans hsnd
            exact hfst_eq _)
          (fun s m hm1 _ => by
            have hm_w : m ≫ (pullback π π).hom = s.fst ≫ (Y ⊗ Y).hom := by
              rw [← Over.w ιP, ← Category.assoc, hm1]
            have hm_over : (Over.homMk m hm_w : Over.mk (s.fst ≫ (Y ⊗ Y).hom) ⟶ pullback π π) =
              pullback.lift
                (Over.homMk (s.fst ≫ (fst Y Y).left) (by
                  change (s.fst ≫ (fst Y Y).left) ≫ Y.hom = s.fst ≫ (Y ⊗ Y).hom
                  rw [Category.assoc, Over.w (fst Y Y)]))
                (Over.homMk (s.fst ≫ (snd Y Y).left) (by
                  change (s.fst ≫ (snd Y Y).left) ≫ Y.hom = s.fst ≫ (Y ⊗ Y).hom
                  rw [Category.assoc, Over.w (snd Y Y)]))
                (by
                  ext1
                  have h1 := s.condition =≫ pullback.fst X.hom X.hom
                  have h2 := s.condition =≫ pullback.snd X.hom X.hom
                  simp only [Category.assoc, pullback.diagonal_fst, pullback.diagonal_snd,
                    Category.comp_id] at h1 h2
                  have hf1 : (π ⊗ₘ π).left ≫ pullback.fst X.hom X.hom =
                      (fst Y Y).left ≫ π.left := congrArg Over.Hom.left (tensorHom_fst π π)
                  have hf2 : (π ⊗ₘ π).left ≫ pullback.snd X.hom X.hom =
                      (snd Y Y).left ≫ π.left := congrArg Over.Hom.left (tensorHom_snd π π)
                  change s.fst ≫ (fst Y Y).left ≫ π.left = s.fst ≫ (snd Y Y).left ≫ π.left
                  rw [← hf1, ← hf2, h1, h2]) := by
              apply pullback.hom_ext <;> ext1
              · rw [pullback.lift_fst]
                have h := congrArg (· ≫ (fst Y Y).left) hm1
                have hf : ιP.left ≫ (fst Y Y).left = (pullback.fst π π).left :=
                  congrArg Over.Hom.left (lift_fst _ _)
                rw [Category.assoc, hf] at h; exact h
              · rw [pullback.lift_snd]
                have h := congrArg (· ≫ (snd Y Y).left) hm1
                have hf : ιP.left ≫ (snd Y Y).left = (pullback.snd π π).left :=
                  congrArg Over.Hom.left (lift_snd _ _)
                rw [Category.assoc, hf] at h; exact h
            exact congrArg Over.Hom.left hm_over)⟩⟩
      exact MorphismProperty.of_isPullback (P := @IsClosedImmersion.{0}) hpb.flip inferInstance
    infer_instance
  -- 3. `IsGeometricQuotient`
  refine ⟨htors, ⟨hinv, hsurj.1, hquot, ?_, ?_⟩, hfree⟩
  · -- Geometric fibers are single `G`-orbits (immediately from `IsIso sh`!).
    intro Ω _ _ h y₁ y₂ hy
    let z : Over.mk h ⟶ G ⊗ Y := pullback.lift y₁ y₂ hy ≫ inv sh
    have h2 : z ≫ snd G Y = y₂ := by
      dsimp [z]; rw [Category.assoc, show inv sh ≫ snd G Y = pullback.snd π π by
        rw [IsIso.inv_comp_eq]; exact (pullback.lift_snd γ[G, Y] (snd G Y) hinv).symm,
        pullback.lift_snd]
    have h1 : z ≫ γ[G, Y] = y₁ := by
      dsimp [z]; rw [Category.assoc, show inv sh ≫ γ[G, Y] = pullback.fst π π by
        rw [IsIso.inv_comp_eq]; exact (pullback.lift_fst γ[G, Y] (snd G Y) hinv).symm,
        pullback.lift_fst]
    refine ⟨z ≫ fst G Y, ?_⟩
    have hlift : lift (z ≫ fst G Y) y₂ = z := by
      rw [← h2]; ext <;> simp
    rw [hlift, h1]
  · -- Structure sheaf: `Γ(X, W) ≅ Γ(Y, π⁻¹ W)^G` via local sections `trivSec` and `trivDiag`!
    intro W
    -- For each `i`, define `W_i = W ⊓ V i` and construct the section `sec_i : W_i ⟶ Y`
    -- plus retraction `r_i : Γ(Y, π⁻¹ W_i) → Γ(X, W_i)` via `trivSec`!
    let Wi : Idx → X.left.Opens := fun i => W ⊓ V i
    have hWi_cov : ⨆ i, Wi i = W := by
      rw [← inf_iSup_eq, hcov, inf_top_eq]
    have hlocal : ∀ i, ∃ (ret : Γ(Y.left, π.left ⁻¹ᵁ Wi i) → Γ(X.left, Wi i)),
        (∀ t, ret (π.left.app (Wi i) t) = t) ∧
        (∀ s, IsGInvariantSection hinv W s →
          π.left.app (Wi i) (ret (Y.left.presheaf.map
            (homOfLE (π.left.preimage_mono inf_le_left)).op s)) =
          Y.left.presheaf.map (homOfLE (π.left.preimage_mono inf_le_left)).op s) := by
      intro i
      let OVi := Over.mk ((V i).ι ≫ X.hom)
      let OUi := Over.mk ((π.left ⁻¹ᵁ V i).ι ≫ Y.hom)
      let jUi : OUi ⟶ Y := Over.homMk (π.left ⁻¹ᵁ V i).ι rfl
      -- Open `Wi' ⊆ V i` corresponding to `W ⊓ V i`.
      let Wi' : OVi.left.Opens := (V i).ι ⁻¹ᵁ Wi i
      have hWi'_map : (V i).ι ''ᵁ Wi' = Wi i := by
        ext x; simp only [Wi', Wi, Scheme.Hom.coe_image, Set.mem_image, SetLike.mem_coe,
          Scheme.Hom.mem_preimage, TopologicalSpace.Opens.mem_inf]
        exact ⟨by rintro ⟨z, hz, rfl⟩; exact hz, fun ⟨h1, h2⟩ => ⟨⟨x, h2⟩, ⟨h1, h2⟩, rfl⟩⟩
      -- Section `secV : V i ⟶ π⁻¹(V i)`.
      let secV : OVi ⟶ OUi := trivSec G OVi ≫ (tr i).e.inv
      have hsecV_π : secV.left ≫ (π.left ∣_ V i) = 𝟙 (V i : Scheme.{0}) := by
        have hover : secV ≫ (tr i).e.hom ≫ fst OVi G = 𝟙 OVi := by
          dsimp [secV, trivSec]; rw [Category.assoc, (tr i).e.inv_hom_id_assoc, lift_fst]
        rw [hres_eq i]; exact congrArg Over.Hom.left hover
      have hsec_comp : (secV.left ≫ (π.left ⁻¹ᵁ V i).ι) ≫ π.left = (V i).ι := by
        rw [Category.assoc, ← morphismRestrict_ι π.left (V i), ← Category.assoc, hsecV_π]
        exact Category.id_comp (V i).ι
      have hsec_le : Wi' ≤ secV.left ⁻¹ᵁ ((π.left ⁻¹ᵁ V i).ι ⁻¹ᵁ (π.left ⁻¹ᵁ Wi i)) := by
        intro z hz
        have := congrArg (fun f : (V i : Scheme.{0}) ⟶ X.left => f z) hsec_comp
        change ((secV.left ≫ (π.left ⁻¹ᵁ V i).ι) ≫ π.left) z ∈ Wi i
        rw [this]; exact hz
      let isoW : Γ(X.left, Wi i) ≅ Γ(OVi.left, Wi') :=
        X.left.presheaf.mapIso (eqToIso hWi'_map).op ≪≫ (V i).ι.appIso Wi'
      let ret : Γ(Y.left, π.left ⁻¹ᵁ Wi i) → Γ(X.left, Wi i) := fun s =>
        isoW.inv (secV.left.appLE _ Wi' hsec_le ((π.left ⁻¹ᵁ V i).ι.app (π.left ⁻¹ᵁ Wi i) s))
      refine ⟨ret, ?_, ?_⟩
      · intro t
        dsimp only [ret]
        suffices h : secV.left.appLE _ Wi' hsec_le
            ((π.left ⁻¹ᵁ V i).ι.app (π.left ⁻¹ᵁ Wi i) (π.left.app (Wi i) t)) = isoW.hom t by
          rw [h]; exact congrArg (fun g : Γ(X.left, Wi i) ⟶ Γ(X.left, Wi i) => g t) isoW.hom_inv_id
        have hsc : secV.left.appLE _ Wi' hsec_le
            ((π.left ⁻¹ᵁ V i).ι.app (π.left ⁻¹ᵁ Wi i) (π.left.app (Wi i) t)) =
            ((secV.left ≫ (π.left ⁻¹ᵁ V i).ι) ≫ π.left).appLE (Wi i) Wi'
              (fun z hz => by
                change ((secV.left ≫ (π.left ⁻¹ᵁ V i).ι) ≫ π.left) z ∈ Wi i
                rwa [hsec_comp]) t := by
          rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.app_eq_appLE,
            comp_appLE_apply, comp_appLE_apply]
        rw [hsc, appLE_of_eq hsec_comp (Wi i) Wi' _ le_rfl,
          ← Scheme.Hom.app_eq_appLE, ← openImm_appIso_hom (V i).ι (Wi i) hWi'_map]
      · intro s hsinv
        -- Pull back `hsinv` along `δ : U_i ⟶ G ⊗ Y` defined by `(tr i).e.hom ≫ trivDiag ≫ (G ◁
        -- e.inv ≫ jUi)`!
        let δ : OUi ⟶ G ⊗ Y :=
          (tr i).e.hom ≫ trivDiag G OVi ≫ (G ◁ (tr i).e.inv) ≫
            lift (fst G OUi) (snd G OUi ≫ jUi)
        have hδ_snd : δ ≫ snd G Y = jUi := by
          have h1 : (G ◁ (tr i).e.inv) ≫ lift (fst G OUi) (snd G OUi ≫ jUi) ≫ snd G Y =
              snd G (OVi ⊗ G) ≫ (tr i).e.inv ≫ jUi := by
            rw [lift_snd, whiskerLeft_snd_assoc]
          have h2 : trivDiag G OVi ≫ snd G (OVi ⊗ G) ≫ (tr i).e.inv ≫ jUi =
              (tr i).e.inv ≫ jUi := by
            dsimp [trivDiag]; rw [lift_snd_assoc, Category.id_comp]
          dsimp [δ]; simp only [Category.assoc]
          rw [h1, h2, (tr i).e.hom_inv_id_assoc]
        have hδ_act : δ ≫ γ[G, Y] =
            ((tr i).e.hom ≫ fst OVi G) ≫ secV ≫ jUi := by
          have heq1 := (tr i).equiv
          dsimp [δ, secV]
          calc
            (tr i).e.hom ≫ trivDiag G OVi ≫ (G ◁ (tr i).e.inv) ≫
                lift (fst G OUi) (snd G OUi ≫ jUi) ≫ γ[G, Y]
              = (tr i).e.hom ≫ (trivDiag G OVi ≫ trivAct G OVi) ≫ (tr i).e.inv ≫ jUi := by
                  rw [show (G ◁ (tr i).e.inv) ≫ lift (fst G OUi) (snd G OUi ≫ jUi) ≫ γ[G, Y] =
                    trivAct G OVi ≫ (tr i).e.inv ≫ jUi from heq1]
                  simp only [Category.assoc]
            _ = ((tr i).e.hom ≫ fst OVi G) ≫ (trivSec G OVi ≫ (tr i).e.inv) ≫ jUi := by
                  rw [trivDiag_comp_trivAct]; simp only [Category.assoc]
        have hδ_act' : δ.left ≫ γ[G, Y].left =
            (π.left ∣_ V i) ≫ secV.left ≫ (π.left ⁻¹ᵁ V i).ι := by
          rw [hres_eq i]; exact congrArg Over.Hom.left hδ_act
        -- Restrict to the open `UiW = (π⁻¹ V_i).ι ⁻¹ᵁ (π⁻¹ W_i) ⊆ U_i`.
        let UiW : OUi.left.Opens := (π.left ⁻¹ᵁ V i).ι ⁻¹ᵁ (π.left ⁻¹ᵁ Wi i)
        have hUiW_map : (π.left ⁻¹ᵁ V i).ι ''ᵁ UiW = π.left ⁻¹ᵁ Wi i := by
          ext y; simp only [UiW, Wi, Scheme.Hom.coe_image, Set.mem_image, SetLike.mem_coe,
            Scheme.Hom.mem_preimage, TopologicalSpace.Opens.mem_inf]
          exact ⟨by rintro ⟨z, hz, rfl⟩; exact hz, fun ⟨h1, h2⟩ => ⟨⟨y, h2⟩, ⟨h1, h2⟩, rfl⟩⟩
        have hUiW_le : UiW ≤ δ.left ⁻¹ᵁ ((snd G Y).left ⁻¹ᵁ (π.left ⁻¹ᵁ W)) := by
          intro y hy
          have h1 : (δ.left ≫ (snd G Y).left) y = (π.left ⁻¹ᵁ V i).ι y :=
            congrArg (fun f : OUi.left ⟶ Y.left => f y) (congrArg Over.Hom.left hδ_snd)
          change π.left ((δ.left ≫ (snd G Y).left) y) ∈ W
          rw [h1]
          exact hy.1
        have heq_on_UiW := congrArg
          (δ.left.appLE ((snd G Y).left ⁻¹ᵁ (π.left ⁻¹ᵁ W)) UiW hUiW_le) hsinv
        -- RHS of `heq_on_UiW` is `jUi.left.appLE (π⁻¹ W) UiW _ s`.
        have hrhs : δ.left.appLE _ UiW hUiW_le ((snd G Y).left.app (π.left ⁻¹ᵁ W) s) =
            (π.left ⁻¹ᵁ V i).ι.app (π.left ⁻¹ᵁ Wi i)
              (Y.left.presheaf.map (homOfLE (π.left.preimage_mono inf_le_left)).op s) := by
          have hδ_snd' : δ.left ≫ (snd G Y).left = (π.left ⁻¹ᵁ V i).ι :=
            congrArg Over.Hom.left hδ_snd
          rw [Scheme.Hom.app_eq_appLE, comp_appLE_apply,
            appLE_of_eq hδ_snd' (π.left ⁻¹ᵁ W) UiW _
              (fun y (hy : y ∈ UiW) => hy.1),
            Scheme.Hom.app_eq_appLE]
          exact (congrArg (fun g : Γ(Y.left, π.left ⁻¹ᵁ W) ⟶ Γ(OUi.left, UiW) => g s)
            (Scheme.Hom.map_appLE (π.left ⁻¹ᵁ V i).ι le_rfl
              (homOfLE (π.left.preimage_mono (inf_le_left : Wi i ≤ W))).op)).symm
        -- LHS of `heq_on_UiW` is `((π ∣_ V i) ≫ secV ≫ jUi).appLE (π⁻¹ W) UiW _ s`.
        have hπi_le : UiW ≤ (π.left ∣_ V i) ⁻¹ᵁ Wi' := by
          intro y hy
          have := congrArg (fun f : OUi.left ⟶ X.left => f y) (morphismRestrict_ι π.left (V i))
          change ((π.left ∣_ V i) ≫ (V i).ι) y ∈ Wi i
          rw [this]; exact hy
        have hlhs : δ.left.appLE _ UiW hUiW_le
            (γ[G, Y].left.appLE (π.left ⁻¹ᵁ W) ((snd G Y).left ⁻¹ᵁ (π.left ⁻¹ᵁ W))
              (fun _ hz => show (γ[G, Y] ≫ π).left _ ∈ W from hinv.symm ▸ hz) s) =
            (π.left ⁻¹ᵁ V i).ι.app (π.left ⁻¹ᵁ Wi i)
              (π.left.app (Wi i) (ret (Y.left.presheaf.map
                (homOfLE (π.left.preimage_mono inf_le_left)).op s))) := by
          have hle_actW : (snd G Y).left ⁻¹ᵁ (π.left ⁻¹ᵁ W) ≤ γ[G, Y].left ⁻¹ᵁ (π.left ⁻¹ᵁ W) :=
            fun _ hz => show (γ[G, Y] ≫ π).left _ ∈ W from hinv.symm ▸ hz
          have hc1 := comp_appLE_apply δ.left γ[G, Y].left (π.left ⁻¹ᵁ W)
            ((snd G Y).left ⁻¹ᵁ (π.left ⁻¹ᵁ W)) UiW hle_actW hUiW_le s
          refine hc1.trans ?_
          rw [appLE_of_eq hδ_act' _ _ _ (fun y hy => by
              change ((π.left ∣_ V i) ≫ secV.left ≫ (π.left ⁻¹ᵁ V i).ι) y ∈ π.left ⁻¹ᵁ W
              rw [← hδ_act']; exact hle_actW (hUiW_le hy))]
          dsimp [ret]
          have hiso_app : ∀ u : Γ(OVi.left, Wi'),
              (V i).ι.appLE (Wi i) Wi' (fun _ hz => hz) (isoW.inv u) = u := fun u => by
            have : (V i).ι.appLE (Wi i) Wi' (fun _ hz => hz) = isoW.hom :=
              (@Scheme.Hom.app_eq_appLE _ _ (V i).ι (Wi i)).symm.trans
                (openImm_appIso_hom (V i).ι (Wi i) hWi'_map).symm
            rw [this]
            exact congrArg
              (fun g : Γ(OVi.left, Wi') ⟶ Γ(OVi.left, Wi') => g u) isoW.inv_hom_id
          let sW := Y.left.presheaf.map (homOfLE (π.left.preimage_mono (inf_le_left (b :=
            V i)))).op s
          let u0 : Γ(OVi.left, Wi') :=
            secV.left.appLE _ Wi' hsec_le ((π.left ⁻¹ᵁ V i).ι.app (π.left ⁻¹ᵁ Wi i) sW)
          calc
            ((π.left ∣_ V i) ≫ secV.left ≫ (π.left ⁻¹ᵁ V i).ι).appLE (π.left ⁻¹ᵁ W) UiW _ s
              = (π.left ∣_ V i).appLE Wi' UiW hπi_le u0 := by
                  dsimp only [u0]
                  rw [Scheme.Hom.app_eq_appLE]
                  have hm : (π.left ⁻¹ᵁ V i).ι.appLE (π.left ⁻¹ᵁ Wi i) UiW le_rfl sW =
                      (π.left ⁻¹ᵁ V i).ι.appLE (π.left ⁻¹ᵁ W) UiW
                        (fun y (hy : y ∈ UiW) => hy.1) s :=
                    congrArg
                      (fun g : Γ(Y.left, π.left ⁻¹ᵁ W) ⟶ Γ(OUi.left, UiW) => g s)
                      (Scheme.Hom.map_appLE (π.left ⁻¹ᵁ V i).ι le_rfl
                        (homOfLE (π.left.preimage_mono (inf_le_left : Wi i ≤ W))).op)
                  have hca1 := comp_appLE_apply (π.left ∣_ V i) secV.left UiW Wi' UiW
                    hsec_le hπi_le
                    ((π.left ⁻¹ᵁ V i).ι.appLE (π.left ⁻¹ᵁ W) UiW
                      (fun y (hy : y ∈ UiW) => hy.1) s)
                  have hca2 := comp_appLE_apply ((π.left ∣_ V i) ≫ secV.left) (π.left ⁻¹ᵁ V i).ι
                    (π.left ⁻¹ᵁ W) UiW UiW (fun y (hy : y ∈ UiW) => hy.1)
                    (hπi_le.trans ((π.left ∣_ V i).preimage_mono hsec_le)) s
                  exact (appLE_of_eq (Category.assoc _ _ _).symm _ _ _ _ s).trans
                    (hca2.symm.trans (hca1.symm.trans (by rw [← hm])))
            _ = (π.left ∣_ V i).appLE Wi' UiW hπi_le
                  ((V i).ι.appLE (Wi i) Wi' (fun _ hz => hz) (isoW.inv u0)) := by
                  rw [hiso_app u0]
            _ = ((π.left ∣_ V i) ≫ (V i).ι).appLE (Wi i) UiW
                  (fun y hy => hπi_le hy) (isoW.inv u0) := by
                  rw [comp_appLE_apply]
            _ = ((π.left ⁻¹ᵁ V i).ι ≫ π.left).appLE (Wi i) UiW
                  (fun y hy => hy) (isoW.inv u0) :=
                  appLE_of_eq (morphismRestrict_ι π.left (V i)) (Wi i) UiW _ _ _
            _ = (π.left ⁻¹ᵁ V i).ι.app (π.left ⁻¹ᵁ Wi i) (π.left.app (Wi i) (isoW.inv u0)) := by
                  rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.app_eq_appLE,
                    comp_appLE_apply]
        rw [hlhs, hrhs] at heq_on_UiW
        -- `(π.left ⁻¹ᵁ V i).ι.app (π.left ⁻¹ᵁ Wi i)` is an isomorphism since `π⁻¹ W_i ≤ π⁻¹ V_i`!
        let isoU : Γ(Y.left, π.left ⁻¹ᵁ Wi i) ≅ Γ(OUi.left, UiW) :=
          Y.left.presheaf.mapIso (eqToIso hUiW_map).op ≪≫ (π.left ⁻¹ᵁ V i).ι.appIso UiW
        apply (fun h => congrArg isoU.inv h) at heq_on_UiW
        have happU : ∀ v : Γ(Y.left, π.left ⁻¹ᵁ Wi i),
            isoU.inv ((π.left ⁻¹ᵁ V i).ι.app (π.left ⁻¹ᵁ Wi i) v) = v := fun v => by
          have : (π.left ⁻¹ᵁ V i).ι.app (π.left ⁻¹ᵁ Wi i) = isoU.hom :=
            (openImm_appIso_hom (π.left ⁻¹ᵁ V i).ι (π.left ⁻¹ᵁ Wi i) hUiW_map).symm
          rw [this]
          exact congrArg
            (fun g : Γ(Y.left, π.left ⁻¹ᵁ Wi i) ⟶ Γ(Y.left, π.left ⁻¹ᵁ Wi i) => g v)
            isoU.hom_inv_id
        simpa only [happU] using heq_on_UiW
    choose ret hret_left hret_inv using hlocal
    have hinj : Function.Injective (π.left.app W) := by
      intro t₁ t₂ ht
      refine TopCat.Sheaf.eq_of_locally_eq' X.left.sheaf Wi W
        (fun i => homOfLE inf_le_left) (le_of_eq hWi_cov.symm) _ _ fun i => ?_
      change X.left.presheaf.map (homOfLE (inf_le_left : Wi i ≤ W)).op t₁ =
        X.left.presheaf.map (homOfLE (inf_le_left : Wi i ≤ W)).op t₂
      have hnat : ∀ t, X.left.presheaf.map (homOfLE (inf_le_left : Wi i ≤ W)).op t =
          ret i (Y.left.presheaf.map (homOfLE (π.left.preimage_mono inf_le_left)).op
            (π.left.app W t)) := fun t => by
        rw [← hom_app_restrict π.left inf_le_left t, hret_left]
      rw [hnat t₁, hnat t₂, ht]
    refine ⟨hinj, fun s => ⟨?_, ?_⟩⟩
    · rintro ⟨t, rfl⟩
      dsimp only [IsGInvariantSection]
      have hinv' : γ[G, Y].left ≫ π.left = (snd G Y).left ≫ π.left :=
        congrArg Over.Hom.left hinv
      have hle_act : (snd G Y).left ⁻¹ᵁ (π.left ⁻¹ᵁ W) ≤ γ[G, Y].left ⁻¹ᵁ (π.left ⁻¹ᵁ W) :=
        fun _ hz => show (γ[G, Y] ≫ π).left _ ∈ W from hinv.symm ▸ hz
      calc
        γ[G, Y].left.appLE (π.left ⁻¹ᵁ W) ((snd G Y).left ⁻¹ᵁ (π.left ⁻¹ᵁ W)) hle_act
            (π.left.app W t)
          = (γ[G, Y].left ≫ π.left).appLE W ((snd G Y).left ⁻¹ᵁ (π.left ⁻¹ᵁ W))
              (hle_act.trans (γ[G, Y].left.preimage_mono le_rfl)) t := by
              rw [Scheme.Hom.app_eq_appLE]
              exact comp_appLE_apply γ[G, Y].left π.left W (π.left ⁻¹ᵁ W)
                ((snd G Y).left ⁻¹ᵁ (π.left ⁻¹ᵁ W)) le_rfl hle_act t
        _ = ((snd G Y).left ≫ π.left).appLE W ((snd G Y).left ⁻¹ᵁ (π.left ⁻¹ᵁ W))
              (fun _ hz => hz) t := appLE_of_eq hinv' W _ _ _ t
        _ = (snd G Y).left.app (π.left ⁻¹ᵁ W) (π.left.app W t) := by
              rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.app_eq_appLE]
              exact (comp_appLE_apply (snd G Y).left π.left W (π.left ⁻¹ᵁ W)
                ((snd G Y).left ⁻¹ᵁ (π.left ⁻¹ᵁ W)) le_rfl le_rfl t).symm
    · intro hsinv
      let sf : ∀ i, Γ(X.left, Wi i) := fun i =>
        ret i (Y.left.presheaf.map (homOfLE (π.left.preimage_mono inf_le_left)).op s)
      have hsf_pi : ∀ i, π.left.app (Wi i) (sf i) =
          Y.left.presheaf.map (homOfLE (π.left.preimage_mono inf_le_left)).op s :=
        fun i => hret_inv i s hsinv
      have hinj_sub : ∀ U : X.left.Opens, ∀ i, U ≤ Wi i →
          Function.Injective (π.left.app U) := by
        intro U i hU a b hab
        -- Restrict `ret`? Even simpler: `π.left` is flat and surjective (faithfully flat), or
        -- pull back along `secV` over `V i`!
        let OVi := Over.mk ((V i).ι ≫ X.hom)
        let sec : (V i : Scheme.{0}) ⟶ Y.left :=
          (trivSec G OVi).left ≫ (tr i).e.inv.left ≫ (π.left ⁻¹ᵁ V i).ι
        have hsec : sec ≫ π.left = (V i).ι := by
          dsimp [sec]
          rw [Category.assoc, Category.assoc, ← morphismRestrict_ι, hres_eq i]
          have hmid : (trivSec G OVi).left ≫ (tr i).e.inv.left ≫ (tr i).e.hom.left ≫
              (fst OVi G).left = 𝟙 _ := by
            simp only [← Over.comp_left, (tr i).e.inv_hom_id_assoc, trivSec, lift_fst]; rfl
          rw [← Category.assoc (tr i).e.inv.left, ← Category.assoc (trivSec G OVi).left,
            hmid, Category.id_comp]
        have hUV : U ≤ V i := hU.trans inf_le_right
        have hmap : (V i).ι ''ᵁ ((V i).ι ⁻¹ᵁ U) = U := by
          ext x; simp only [Scheme.Hom.coe_image, Set.mem_image, SetLike.mem_coe,
            Scheme.Hom.mem_preimage]
          exact ⟨by rintro ⟨z, hz, rfl⟩; exact hz, fun hx => ⟨⟨x, hUV hx⟩, hx, rfl⟩⟩
        let isoU' : Γ(X.left, U) ≅ Γ(OVi.left, (V i).ι ⁻¹ᵁ U) :=
          X.left.presheaf.mapIso (eqToIso hmap).op ≪≫ (V i).ι.appIso ((V i).ι ⁻¹ᵁ U)
        have h2 : (V i).ι.app U a = (V i).ι.app U b := by
          have hsec_le' : (V i).ι ⁻¹ᵁ U ≤ sec ⁻¹ᵁ (π.left ⁻¹ᵁ U) := fun z hz => by
            have hz' : (V i).ι z ∈ U := hz
            have he := congrArg (fun g : (V i : Scheme.{0}) ⟶ X.left => g z) hsec
            change (sec ≫ π.left) z ∈ U; rwa [he]
          have hpull : ∀ x : Γ(X.left, U),
              sec.appLE (π.left ⁻¹ᵁ U) ((V i).ι ⁻¹ᵁ U) hsec_le' (π.left.app U x) =
                (V i).ι.app U x := fun x => by
            rw [Scheme.Hom.app_eq_appLE, comp_appLE_apply,
              appLE_of_eq hsec U ((V i).ι ⁻¹ᵁ U) _ le_rfl, ← Scheme.Hom.app_eq_appLE]
          rw [← hpull a, ← hpull b, hab]
        have hiso_eq : (V i).ι.app U = isoU'.hom :=
          (openImm_appIso_hom (V i).ι U hmap).symm
        rw [hiso_eq] at h2
        have h3 := congrArg isoU'.inv h2
        simpa only [← CommRingCat.comp_apply, isoU'.hom_inv_id, CommRingCat.id_apply] using h3
      obtain ⟨t0, ht0, _⟩ := X.left.sheaf.existsUnique_gluing Wi sf
        (fun i j => hinj_sub (Wi i ⊓ Wi j) i inf_le_left (by
            change π.left.app (Wi i ⊓ Wi j)
                (X.left.presheaf.map (homOfLE inf_le_left).op (sf i)) =
              π.left.app (Wi i ⊓ Wi j)
                (X.left.presheaf.map (homOfLE inf_le_right).op (sf j))
            rw [hom_app_restrict, hom_app_restrict, hsf_pi, hsf_pi,
              ← CommRingCat.comp_apply, ← CommRingCat.comp_apply,
              ← Functor.map_comp, ← Functor.map_comp]
            rfl))
      let t : Γ(X.left, W) := X.left.presheaf.map (eqToHom hWi_cov.symm).op t0
      have ht : ∀ i,
        X.left.presheaf.map (homOfLE (inf_le_left : Wi i ≤ W)).op t = sf i := fun i => by
        dsimp [t]
        have hcomp_map : X.left.presheaf.map (eqToHom hWi_cov.symm).op ≫
            X.left.presheaf.map (homOfLE (inf_le_left : Wi i ≤ W)).op =
            X.left.presheaf.map (homOfLE (le_iSup Wi i)).op := by
          rw [← Functor.map_comp]; rfl
        exact (congrArg (fun g : Γ(X.left, ⨆ j, Wi j) ⟶ Γ(X.left, Wi i) => g t0)
          hcomp_map).trans (ht0 i)
      refine ⟨t, ?_⟩
      have hcovY : ⨆ i, π.left ⁻¹ᵁ Wi i = π.left ⁻¹ᵁ W := by
        ext y
        change y ∈ ⨆ i, π.left ⁻¹ᵁ Wi i ↔ π.left y ∈ W
        rw [TopologicalSpace.Opens.mem_iSup, ← hWi_cov, TopologicalSpace.Opens.mem_iSup]
        rfl
      refine TopCat.Sheaf.eq_of_locally_eq' Y.left.sheaf (fun i => π.left ⁻¹ᵁ Wi i)
        (π.left ⁻¹ᵁ W) (fun i => homOfLE (π.left.preimage_mono inf_le_left))
        (le_of_eq hcovY.symm) _ _ fun i => ?_
      change Y.left.presheaf.map (homOfLE (π.left.preimage_mono inf_le_left)).op (π.left.app W t) =
        Y.left.presheaf.map (homOfLE (π.left.preimage_mono inf_le_left)).op s
      rw [← hom_app_restrict π.left inf_le_left t, ht i, hsf_pi]

end LocalTorsor

/-- If a topological space `T` is covered by finitely many opens `O i`, each of topological Krull
dimension at most `d`, then `topologicalKrullDim T ≤ d`. -/
lemma topologicalKrullDim_le_of_open_cover {T : Type*} [TopologicalSpace T]
    {I : Type*} (O : I → TopologicalSpace.Opens T) (hcov : ⨆ i, O i = ⊤)
    (d : WithBot ℕ∞) (hd : ∀ i, topologicalKrullDim (O i) ≤ d) :
    topologicalKrullDim T ≤ d := by
  refine iSup_le fun (s : LTSeries (TopologicalSpace.IrreducibleCloseds T)) => ?_
  obtain ⟨x, hx0⟩ := (s 0).isIrreducible'.nonempty
  have hxtop : x ∈ (⨆ i, O i : TopologicalSpace.Opens T) := hcov.symm ▸ trivial
  rw [TopologicalSpace.Opens.mem_iSup] at hxtop
  obtain ⟨i, hxi⟩ := hxtop
  have hmem : ∀ m : Fin (s.length + 1), x ∈ (s m : Set T) := fun m =>
    (s.monotone (Fin.zero_le m)) hx0
  let restrictIC : Fin (s.length + 1) → TopologicalSpace.IrreducibleCloseds (O i) := fun m =>
    { carrier := Subtype.val ⁻¹' (s m : Set T)
      isIrreducible' := ⟨⟨⟨x, hxi⟩, hmem m⟩, by
        intro u v hu hv ⟨⟨a, haO⟩, haS, hau⟩ ⟨⟨b, hbO⟩, hbS, hbv⟩
        have hu' : IsOpen (Subtype.val '' u) := (O i).2.isOpenMap_subtype_val u hu
        have hv' : IsOpen (Subtype.val '' v) := (O i).2.isOpenMap_subtype_val v hv
        obtain ⟨y, hyS, ⟨⟨a', ha'u, rfl⟩, ⟨b', hb'v, hab⟩⟩⟩ :=
          (s m).isIrreducible'.isPreirreducible _ _ hu' hv'
            ⟨a, haS, ⟨a, haO⟩, hau, rfl⟩ ⟨b, hbS, ⟨b, hbO⟩, hbv, rfl⟩
        cases Subtype.ext hab
        exact ⟨a', hyS, ha'u, hb'v⟩⟩
      isClosed' := (s m).isClosed'.preimage continuous_subtype_val }
  have hcl : ∀ m, closure (Subtype.val '' (restrictIC m : Set (O i))) = (s m : Set T) := fun m => by
    refine Set.Subset.antisymm ?_ ?_
    · refine closure_minimal ?_ (s m).isClosed'
      rintro _ ⟨z, hz, rfl⟩; exact hz
    · intro y hy
      by_contra hyn
      obtain ⟨z, hzS, hzC, hzO⟩ := (s m).isIrreducible'.isPreirreducible _ _
        isClosed_closure.isOpen_compl (O i).2 ⟨y, hy, hyn⟩ ⟨x, hmem m, hxi⟩
      exact hzC (subset_closure ⟨⟨z, hzO⟩, hzS, rfl⟩)
  let s' : LTSeries (TopologicalSpace.IrreducibleCloseds (O i)) :=
    { length := s.length
      toFun := restrictIC
      step := fun m => by
        have hlt : s m.castSucc < s m.succ := s.step m
        have hle' : restrictIC m.castSucc ≤ restrictIC m.succ :=
          fun (z : O i) (hz : z.1 ∈ s m.castSucc) => hlt.le hz
        refine lt_of_le_of_ne hle' fun heq => hlt.ne ?_
        ext y
        have := congrArg (fun S : TopologicalSpace.IrreducibleCloseds (O i) =>
          closure (Subtype.val '' (S : Set (O i)))) heq
        dsimp only at this
        rw [hcl, hcl] at this
        exact Set.ext_iff.mp this y }
  exact (le_iSup (fun t : LTSeries (TopologicalSpace.IrreducibleCloseds (O i)) =>
    (t.length : WithBot ℕ∞)) s').trans (hd i)

/-- `topologicalKrullDim (Spec (MvPolynomial (Fin 4) ℂ)) ≤ 4`. -/
lemma topologicalKrullDim_spec_mvPoly4_le :
    topologicalKrullDim (Spec (.of (MvPolynomial (Fin 4) ℂ))) ≤ (4 : WithBot ℕ∞) := by
  have h1 : topologicalKrullDim (Spec (.of (MvPolynomial (Fin 4) ℂ))) =
      ringKrullDim (MvPolynomial (Fin 4) ℂ) :=
    PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim (MvPolynomial (Fin 4) ℂ)
  rw [h1, MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field,
    Nat.card_fin, zero_add]
  exact le_rfl

/-- `((n + 1 : ℕ) : WithBot ℕ∞) ≤ topologicalKrullDim (Spec (Localization.Away (X 0) ℂ[Fin
  (n+1)]))`. -/
lemma topologicalKrullDim_spec_locAway_ge (n : ℕ) :
    ((n + 1 : ℕ) : WithBot ℕ∞) ≤
      topologicalKrullDim (Spec (.of (Localization.Away
        (MvPolynomial.X (0 : Fin (n + 1)) : MvPolynomial (Fin (n + 1)) ℂ)))) := by
  let P := MvPolynomial (Fin (n + 1)) ℂ
  let x0 : P := MvPolynomial.X 0
  let L := Localization.Away x0
  have hx0_ne : x0 ≠ 0 := MvPolynomial.X_ne_zero 0
  have hinj : Function.Injective (algebraMap P L) :=
    IsLocalization.injective L (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hx0_ne))
  have : IsDomain L := IsLocalization.isDomain_of_le_nonZeroDivisors L
    (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hx0_ne))
  have h1 : topologicalKrullDim (Spec (.of L)) = ringKrullDim L :=
    PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim L
  rw [h1]
  let φ : Fin (n + 2) → (P →+* L) := fun m =>
    (MvPolynomial.aeval (R := ℂ) (fun i : Fin (n + 1) =>
      if i.1 < m.1 then (1 : L) else algebraMap P L (MvPolynomial.X i))).toRingHom
  have hφ_unit : ∀ m : Fin (n + 2), IsUnit (φ m x0) := fun m => by
    have he : φ m x0 = if (0 : ℕ) < m.1 then (1 : L) else algebraMap P L x0 :=
      MvPolynomial.aeval_X _ 0
    rw [he]; split_ifs
    · exact isUnit_one
    · exact IsLocalization.Away.algebraMap_isUnit x0
  let ψ : Fin (n + 2) → (L →+* L) := fun m =>
    IsLocalization.lift (M := Submonoid.powers x0) (g := φ m) (by
      rintro ⟨_, k, rfl⟩; rw [map_pow]; exact (hφ_unit m).pow k)
  have hψ_alg : ∀ m (r : P), ψ m (algebraMap P L r) = φ m r := fun m r =>
    IsLocalization.lift_eq _ r
  let p : Fin (n + 2) → PrimeSpectrum L := fun m =>
    ⟨RingHom.ker (ψ m), RingHom.ker_isPrime (ψ m)⟩
  have hstep : ∀ m : Fin (n + 1), p m.castSucc < p m.succ := fun m => by
    let stepP : P →+* L :=
      (MvPolynomial.aeval (R := ℂ) (fun i : Fin (n + 1) =>
        if i.1 = m.1 then (1 : L) else algebraMap P L (MvPolynomial.X i))).toRingHom
    have hstep_unit : IsUnit (stepP x0) := by
      have he : stepP x0 = if (0 : ℕ) = m.1 then (1 : L) else algebraMap P L x0 :=
        MvPolynomial.aeval_X _ 0
      rw [he]; split_ifs
      · exact isUnit_one
      · exact IsLocalization.Away.algebraMap_isUnit x0
    let stepL : L →+* L :=
      IsLocalization.lift (M := Submonoid.powers x0) (g := stepP) (by
        rintro ⟨_, k, rfl⟩; rw [map_pow]; exact hstep_unit.pow k)
    have hstepL_eq : ∀ r : P, stepL (algebraMap P L r) = stepP r := fun r =>
      IsLocalization.lift_eq _ r
    have hstepL_C : ∀ a : ℂ, stepL (algebraMap ℂ L a) = algebraMap ℂ L a := fun a => by
      have hc : algebraMap ℂ L a = algebraMap P L (MvPolynomial.C a) := rfl
      rw [hc, hstepL_eq]; exact MvPolynomial.aeval_C _ a
    have halg : ∀ q : P, stepL (φ m.castSucc q) = φ m.succ q := by
      intro q
      induction q using MvPolynomial.induction_on with
      | C a =>
        have h1 : φ m.castSucc (MvPolynomial.C a) = algebraMap ℂ L a := MvPolynomial.aeval_C _ a
        have h2 : φ m.succ (MvPolynomial.C a) = algebraMap ℂ L a := MvPolynomial.aeval_C _ a
        rw [h1, h2, hstepL_C]
      | add q₁ q₂ h₁ h₂ => simp only [map_add, h₁, h₂]
      | mul_X q i hq =>
        have hX1 : φ m.castSucc (MvPolynomial.X i) =
            if i.1 < m.1 then (1 : L) else algebraMap P L (MvPolynomial.X i) :=
          MvPolynomial.aeval_X _ i
        have hX2 : φ m.succ (MvPolynomial.X i) =
            if i.1 < m.1 + 1 then (1 : L) else algebraMap P L (MvPolynomial.X i) :=
          MvPolynomial.aeval_X _ i
        rw [map_mul, map_mul, map_mul, hq, hX1, hX2]
        congr 1
        by_cases hlt : i.1 < m.1
        · have hlt' : i.1 < m.1 + 1 := Nat.lt_succ_of_lt hlt
          simp only [hlt, hlt', ↓reduceIte, map_one]
        · simp only [hlt, ↓reduceIte, hstepL_eq]
          have hsX : stepP (MvPolynomial.X i) =
              if i.1 = m.1 then (1 : L) else algebraMap P L (MvPolynomial.X i) :=
            MvPolynomial.aeval_X _ i
          rw [hsX]
          by_cases heq : i.1 = m.1
          · simp only [heq, Nat.lt_succ_self, ↓reduceIte]
          · have hnlt' : ¬ i.1 < m.1 + 1 := by omega
            simp only [heq, hnlt', ↓reduceIte]
    have hcomp : stepL.comp (ψ m.castSucc) = ψ m.succ :=
      IsLocalization.ringHom_ext (Submonoid.powers x0)
        (RingHom.ext fun r => by simp only [RingHom.comp_apply, hψ_alg, halg])
    have hle : (p m.castSucc).asIdeal ≤ (p m.succ).asIdeal := fun z hz => by
      change ψ m.succ z = 0
      rw [← hcomp, RingHom.comp_apply, show ψ m.castSucc z = 0 from hz, map_zero]
    refine lt_of_le_of_ne hle fun heq => ?_
    let w : L := algebraMap P L (MvPolynomial.X m - 1)
    have hmem_succ : w ∈ (p m.succ).asIdeal := by
      change ψ m.succ w = 0
      have hX : φ m.succ (MvPolynomial.X m) = 1 := by
        refine (MvPolynomial.aeval_X _ m).trans ?_
        simp [Fin.val_succ]
      rw [hψ_alg, map_sub, map_one, hX, sub_self]
    have hnmem : w ∉ (p m.castSucc).asIdeal := by
      change ψ m.castSucc w ≠ 0
      have hX : φ m.castSucc (MvPolynomial.X m) = algebraMap P L (MvPolynomial.X m) := by
        refine (MvPolynomial.aeval_X _ m).trans ?_
        simp
      rw [hψ_alg, map_sub, map_one, hX, ← map_one (algebraMap P L), ← map_sub]
      intro h0
      have hX1 : (MvPolynomial.X m : P) = 1 :=
        sub_eq_zero.mp (hinj (h0.trans (map_zero _).symm))
      have := congrArg (MvPolynomial.eval (0 : Fin (n + 1) → ℂ)) hX1
      simp at this
    exact hnmem (heq ▸ hmem_succ)
  let ser : LTSeries (PrimeSpectrum L) :=
    { length := n + 1
      toFun := p
      step := hstep }
  exact le_iSup (fun t : LTSeries (PrimeSpectrum L) =>
    (t.length : WithBot ℕ∞)) ser

/-- Global regular functions on `ℙ¹_ℂ` match at `0` and `∞`: if `τ : ℂ[T][T⁻¹] → ℂ[T][T⁻¹]` maps
`T ↦ T⁻¹` and `τ (g₁) = g₀` for `g₀, g₁ : ℂ[T]`, then `g₀.eval 0 = g₁.eval 0`. -/
lemma poly_inv_glue_eval_zero_eq (g₀ g₁ : Polynomial ℂ)
    (τ : Localization.Away (Polynomial.X : Polynomial ℂ) →ₐ[ℂ]
      Localization.Away (Polynomial.X : Polynomial ℂ))
    (hτX : τ (algebraMap (Polynomial ℂ) (Localization.Away (Polynomial.X : Polynomial ℂ))
        Polynomial.X) =
      IsLocalization.Away.invSelf (Polynomial.X : Polynomial ℂ))
    (h : τ (algebraMap (Polynomial ℂ) (Localization.Away (Polynomial.X : Polynomial ℂ)) g₁) =
      algebraMap (Polynomial ℂ) (Localization.Away (Polynomial.X : Polynomial ℂ)) g₀) :
    g₀.eval 0 = g₁.eval 0 := by
  let L := Localization.Away (Polynomial.X : Polynomial ℂ)
  have hinj : Function.Injective (algebraMap (Polynomial ℂ) L) :=
    IsLocalization.injective L
      (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero Polynomial.X_ne_zero))
  let d := g₁.natDegree
  let g₁rev : Polynomial ℂ :=
    ∑ i ∈ Finset.range (d + 1), Polynomial.C (g₁.coeff i) * Polynomial.X ^ (d - i)
  have hmul : ∀ i ≤ d,
      algebraMap (Polynomial ℂ) L (Polynomial.X ^ d) *
        (IsLocalization.Away.invSelf (Polynomial.X : Polynomial ℂ)) ^ i =
        algebraMap (Polynomial ℂ) L (Polynomial.X ^ (d - i)) := fun i hi => by
    have hsplit : d = (d - i) + i := (Nat.sub_add_cancel hi).symm
    have h1 : algebraMap (Polynomial ℂ) L (Polynomial.X ^ d) =
        algebraMap (Polynomial ℂ) L (Polynomial.X ^ (d - i)) *
          (algebraMap (Polynomial ℂ) L Polynomial.X) ^ i := by
      rw [← map_pow, ← map_mul, ← pow_add, ← hsplit]
    rw [h1, mul_assoc, ← mul_pow, IsLocalization.Away.mul_invSelf, one_pow, mul_one]
  have hrev : algebraMap (Polynomial ℂ) L (Polynomial.X ^ d) * τ (algebraMap (Polynomial ℂ) L g₁) =
      algebraMap (Polynomial ℂ) L g₁rev := by
    conv_lhs => rw [g₁.as_sum_range_C_mul_X_pow]
    simp only [g₁rev, d, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hle : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hC : τ (algebraMap (Polynomial ℂ) L (Polynomial.C (g₁.coeff i))) =
        algebraMap (Polynomial ℂ) L (Polynomial.C (g₁.coeff i)) := τ.commutes (g₁.coeff i)
    rw [map_mul, map_mul, map_pow, map_pow, map_pow, hC, hτX, ← mul_assoc,
      mul_comm (algebraMap (Polynomial ℂ) L Polynomial.X ^ g₁.natDegree), mul_assoc, ← map_pow]
    rw [hmul i hle, ← map_mul]
  have heq : Polynomial.X ^ d * g₀ = g₁rev :=
    hinj (by rw [map_mul, ← h, hrev])
  have hrev_deg : g₁rev.natDegree ≤ d := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
    exact (Polynomial.natDegree_C_mul_X_pow_le (g₁.coeff i) (d - i)).trans (Nat.sub_le d i)
  have hg₀_deg : g₀.natDegree = 0 := by
    by_cases hg0 : g₀ = 0
    · simp [hg0]
    · have h1 : (Polynomial.X ^ d * g₀).natDegree = d + g₀.natDegree := by
        rw [Polynomial.natDegree_mul (pow_ne_zero d Polynomial.X_ne_zero) hg0,
          Polynomial.natDegree_X_pow]
      rw [heq] at h1
      omega
  rw [Polynomial.eq_C_of_natDegree_eq_zero hg₀_deg] at heq ⊢
  have hcoeff := congrArg (fun p : Polynomial ℂ => p.coeff d) heq
  have hlhs : (Polynomial.X ^ d * Polynomial.C (g₀.coeff 0)).coeff d = g₀.coeff 0 := by
    rw [mul_comm, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_pos rfl, mul_one]
  have hrhs : g₁rev.coeff d = g₁.coeff 0 := by
    simp only [g₁rev, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro j hj hne
      have hjl : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hne' : d ≠ d - j := by omega
      simp only [hne', ↓reduceIte]
    · intro h0; exact False.elim (h0 (Finset.mem_range.mpr (Nat.zero_lt_succ d)))
  rw [hlhs, hrhs] at hcoeff
  rw [Polynomial.eval_C, ← Polynomial.coeff_zero_eq_eval_zero, hcoeff]

/-! ### Part 4: Concrete counterexample for every codimension threshold `c ≥ 2` -/

section InvGlueMore

variable (R : Type) [CommRing R] [Algebra ℂ R] (f : R)
  (τ : Localization.Away f ≃ₐ[ℂ] Localization.Away f)

/-- If `τ(f) = f⁻¹`, then `invGlueData R f τ hτ` is separated (as `R ⊗_ℂ R → R[f⁻¹]` sending
`r₁ ⊗ r₂ ↦ r₁ · τ(r₂)` is surjective). -/
lemma invGlued_isSeparated (hτ : ∀ z, τ (τ z) = z)
    (hτf : τ (algebraMap R (Localization.Away f) f) = IsLocalization.Away.invSelf f) :
    (invGlueData R f τ hτ).glued.IsSeparated := by
  let D := invGlueData R f τ hτ
  let X := invGluedOver R f τ hτ
  let pR : Spec (.of R) ⟶ baseC := Spec.map (CommRingCat.ofHom (algebraMap ℂ R))
  have hpR_compat : Spec.map (CommRingCat.ofHom τ.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away f))) ≫ pR =
      Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away f))) ≫ pR := by
    simp only [pR, ← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext τ.commutes))
  have hι_hom : ∀ b : Bool, D.ι b ≫ X.hom = pR := fun b => by
    cases b
    · exact ι_invGlueDesc_false R f τ pR pR hpR_compat
    · exact ι_invGlueDesc_true R f τ pR pR hpR_compat
  have hmd_fst : ∀ b₁ b₂ : Bool,
      pullback.mapDesc (D.ι b₁) (D.ι b₂) X.hom ≫
        pullback.fst (D.ι b₁ ≫ X.hom) (D.ι b₂ ≫ X.hom) =
        pullback.fst (D.ι b₁) (D.ι b₂) := fun _ _ => limit.lift_π _ _
  have hmd_snd : ∀ b₁ b₂ : Bool,
      pullback.mapDesc (D.ι b₁) (D.ι b₂) X.hom ≫
        pullback.snd (D.ι b₁ ≫ X.hom) (D.ι b₂ ≫ X.hom) =
        pullback.snd (D.ι b₁) (D.ι b₂) := fun _ _ => limit.lift_π _ _
  have hmapDesc_cl : ∀ b₁ b₂ : Bool,
      IsClosedImmersion (pullback.mapDesc (D.ι b₁) (D.ι b₂) X.hom) := by
    have hft : IsClosedImmersion (pullback.mapDesc (D.ι false) (D.ι true) X.hom) := by
      let ψ : R ⊗[ℂ] R →ₐ[ℂ] Localization.Away f :=
        Algebra.TensorProduct.lift (IsScalarTower.toAlgHom ℂ R (Localization.Away f))
          (τ.toAlgHom.comp (IsScalarTower.toAlgHom ℂ R (Localization.Away f))) (fun _ _ => mul_comm
            _ _)
      have hψ_surj : Function.Surjective ψ := fun z => by
        obtain ⟨⟨r, ⟨_, n, rfl⟩⟩, hz⟩ := IsLocalization.surj (Submonoid.powers f) z
        refine ⟨r ⊗ₜ[ℂ] (f ^ n), ?_⟩
        have htmul : ψ (r ⊗ₜ[ℂ] (f ^ n)) =
            algebraMap R (Localization.Away f) r *
              τ (algebraMap R (Localization.Away f) (f ^ n)) :=
          Algebra.TensorProduct.lift_tmul _ _ _ r (f ^ n)
        rw [htmul, map_pow, map_pow, hτf]
        have h1 : z = algebraMap R (Localization.Away f) r *
            (IsLocalization.Away.invSelf f) ^ n := by
          calc
            z = z * (algebraMap R (Localization.Away f) f *
                  IsLocalization.Away.invSelf f) ^ n := by
                rw [IsLocalization.Away.mul_invSelf, one_pow, mul_one]
            _ = (z * algebraMap R (Localization.Away f) (f ^ n)) *
                  (IsLocalization.Away.invSelf f) ^ n := by
                rw [mul_pow, ← mul_assoc, map_pow]
            _ = algebraMap R (Localization.Away f) r *
                  (IsLocalization.Away.invSelf f) ^ n := by rw [hz]
        exact h1.symm
      have hspec_cl : IsClosedImmersion (Spec.map (CommRingCat.ofHom ψ.toRingHom)) :=
        IsClosedImmersion.spec_of_surjective _ hψ_surj
      let lim := D.vPullbackConeIsLimit false true
      let eV : D.V (false, true) ≅ pullback (D.ι false) (D.ι true) :=
        lim.conePointUniqueUpToIso (limit.isLimit (cospan (D.ι false) (D.ι true)))
      have heV_fst : eV.hom ≫ pullback.fst (D.ι false) (D.ι true) =
          Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away f))) :=
        lim.conePointUniqueUpToIso_hom_comp (limit.isLimit _) WalkingCospan.left
      have heV_snd : eV.hom ≫ pullback.snd (D.ι false) (D.ι true) =
          Spec.map (CommRingCat.ofHom τ.toRingHom) ≫
            Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away f))) :=
        lim.conePointUniqueUpToIso_hom_comp (limit.isLimit _) WalkingCospan.right
      let eP : pullback (D.ι false ≫ X.hom) (D.ι true ≫ X.hom) ≅
          Spec (.of (R ⊗[ℂ] R)) :=
        pullback.congrHom (hι_hom false) (hι_hom true) ≪≫ pullbackSpecIso ℂ R R
      have hfac : eV.hom ≫ pullback.mapDesc (D.ι false) (D.ι true) X.hom =
          Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ eP.inv := by
        refine (cancel_mono eP.hom).mp (Eq.trans ?_
          ((Category.assoc (Spec.map (CommRingCat.ofHom ψ.toRingHom)) eP.inv eP.hom).trans
            ((congrArg _ eP.inv_hom_id).trans (Category.comp_id _))).symm)
        have : IsIso (pullbackSpecIso ℂ R R).inv := inferInstance
        apply (cancel_mono (pullbackSpecIso ℂ R R).inv).mp
        have heP_can : eP.hom ≫ (pullbackSpecIso ℂ R R).inv =
            (pullback.congrHom (hι_hom false) (hι_hom true)).hom :=
          (Category.assoc (pullback.congrHom (hι_hom false) (hι_hom true)).hom
            (pullbackSpecIso ℂ R R).hom (pullbackSpecIso ℂ R R).inv).trans
            ((congrArg _ (Iso.hom_inv_id _)).trans (Category.comp_id _))
        rw [Category.assoc, Category.assoc, heP_can]
        apply pullback.hom_ext
        · have hc1 : (pullback.congrHom (hι_hom false) (hι_hom true)).hom ≫
              pullback.fst _ _ = pullback.fst (D.ι false ≫ X.hom) (D.ι true ≫ X.hom) :=
            (limit.lift_π _ WalkingCospan.left).trans (Category.comp_id _)
          have hl : (eV.hom ≫ pullback.mapDesc (D.ι false) (D.ι true) X.hom ≫
              (pullback.congrHom (hι_hom false) (hι_hom true)).hom) ≫ pullback.fst _ _ =
              Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away f))) := by
            simp only [Category.assoc, hc1]
            rw [hmd_fst, heV_fst]
          refine hl.trans ((Category.assoc (Spec.map (CommRingCat.ofHom ψ.toRingHom))
            (pullbackSpecIso ℂ R R).inv _).trans ?_).symm
          rw [pullbackSpecIso_inv_fst, ← Spec.map_comp]
          exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun r =>
            (Algebra.TensorProduct.lift_tmul (IsScalarTower.toAlgHom ℂ R (Localization.Away f))
              (τ.toAlgHom.comp (IsScalarTower.toAlgHom ℂ R (Localization.Away f)))
              (fun _ _ => mul_comm _ _) r 1).trans (by rw [map_one, mul_one]; rfl)))
        · have hc2 : (pullback.congrHom (hι_hom false) (hι_hom true)).hom ≫
              pullback.snd _ _ = pullback.snd (D.ι false ≫ X.hom) (D.ι true ≫ X.hom) :=
            (limit.lift_π _ WalkingCospan.right).trans (Category.comp_id _)
          have hl : (eV.hom ≫ pullback.mapDesc (D.ι false) (D.ι true) X.hom ≫
              (pullback.congrHom (hι_hom false) (hι_hom true)).hom) ≫ pullback.snd _ _ =
              Spec.map (CommRingCat.ofHom τ.toRingHom) ≫
                Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away f))) := by
            simp only [Category.assoc, hc2]
            rw [hmd_snd, heV_snd]
          refine hl.trans ((Category.assoc (Spec.map (CommRingCat.ofHom ψ.toRingHom))
            (pullbackSpecIso ℂ R R).inv _).trans ?_).symm
          rw [pullbackSpecIso_inv_snd, ← Spec.map_comp, ← Spec.map_comp]
          exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun r =>
            (Algebra.TensorProduct.lift_tmul (IsScalarTower.toAlgHom ℂ R (Localization.Away f))
              (τ.toAlgHom.comp (IsScalarTower.toAlgHom ℂ R (Localization.Away f)))
              (fun _ _ => mul_comm _ _) 1 r).trans (by rw [map_one, one_mul]; rfl)))
      have : IsIso eP.inv := inferInstance
      have hcomp_cl : IsClosedImmersion
          (eV.hom ≫ pullback.mapDesc (D.ι false) (D.ι true) X.hom) := by
        rw [hfac]; exact @IsClosedImmersion.comp _ _ _ _ _ hspec_cl inferInstance
      have : pullback.mapDesc (D.ι false) (D.ι true) X.hom =
          eV.inv ≫ eV.hom ≫ pullback.mapDesc (D.ι false) (D.ι true) X.hom := by
        rw [eV.inv_hom_id_assoc]
      rw [this]; exact IsClosedImmersion.comp _ _
    have hdiag_same : ∀ b : Bool,
        IsClosedImmersion (pullback.mapDesc (D.ι b) (D.ι b) X.hom) := fun b => by
      have : IsSeparated (D.ι b ≫ X.hom) := by
        rw [hι_hom b]
        exact (inferInstance : IsSeparated (Spec.map (CommRingCat.ofHom (R := ℂ) (S := R)
          (algebraMap ℂ R))))
      have : IsOpenImmersion (D.ι b) := Scheme.GlueData.ι_isOpenImmersion D b
      have : IsIso (pullback.fst (D.ι b) (D.ι b)) := inferInstance
      have heq : pullback.mapDesc (D.ι b) (D.ι b) X.hom =
          pullback.fst (D.ι b) (D.ι b) ≫ pullback.diagonal (D.ι b ≫ X.hom) := by
        apply pullback.hom_ext
        · rw [hmd_fst, Category.assoc, pullback.diagonal_fst, Category.comp_id]
        · have hsnd : pullback.mapDesc (D.ι b) (D.ι b) X.hom ≫
              pullback.snd (D.ι b ≫ X.hom) (D.ι b ≫ X.hom) =
              pullback.snd (D.ι b) (D.ι b) := limit.lift_π _ _
          rw [hsnd, Category.assoc, pullback.diagonal_snd, Category.comp_id]
          have hc : pullback.snd (D.ι b) (D.ι b) ≫ D.ι b =
              pullback.fst (D.ι b) (D.ι b) ≫ D.ι b := pullback.condition.symm
          exact (cancel_mono (D.ι b)).mp hc
      rw [heq]; exact IsClosedImmersion.comp _ _
    intro b₁ b₂
    cases b₁ <;> cases b₂
    · exact hdiag_same false
    · exact hft
    · have heq : pullback.mapDesc (D.ι true) (D.ι false) X.hom =
          (pullbackSymmetry (D.ι true) (D.ι false)).hom ≫
            pullback.mapDesc (D.ι false) (D.ι true) X.hom ≫
              (pullbackSymmetry (D.ι false ≫ X.hom) (D.ι true ≫ X.hom)).hom := by
        apply pullback.hom_ext
        · rw [hmd_fst, Category.assoc, Category.assoc, pullbackSymmetry_hom_comp_fst,
            hmd_snd, pullbackSymmetry_hom_comp_snd]
        · rw [hmd_snd, Category.assoc, Category.assoc, pullbackSymmetry_hom_comp_snd,
            hmd_fst, pullbackSymmetry_hom_comp_fst]
      rw [heq]; exact IsClosedImmersion.comp _ _
    · exact hdiag_same true
  have hXsep : IsSeparated X.hom := by
    refine ⟨?_⟩
    let 𝒞 := Scheme.Pullback.openCoverOfLeftRight D.openCover D.openCover X.hom X.hom
    refine (IsZariskiLocalAtTarget.iff_of_openCover (P := @IsClosedImmersion.{0}) 𝒞).mpr
      fun ⟨b₁, b₂⟩ => ?_
    let pm : pullback (D.ι b₁ ≫ X.hom) (D.ι b₂ ≫ X.hom) ⟶ pullback X.hom X.hom :=
      pullback.map (D.ι b₁ ≫ X.hom) (D.ι b₂ ≫ X.hom) X.hom X.hom
        (D.ι b₁) (D.ι b₂) (𝟙 baseC) (Category.comp_id _) (Category.comp_id _)
    have hpb' : IsPullback (pullback.fst (D.ι b₁) (D.ι b₂) ≫ D.ι b₁)
        (pullback.mapDesc (D.ι b₁) (D.ι b₂) X.hom) (pullback.diagonal X.hom) pm :=
      pullback_map_diagonal_isPullback (D.ι b₁) (D.ι b₂) X.hom
    have hcf : 𝒞.f (b₁, b₂) = pm := by
      apply pullback.hom_ext <;> rfl
    have hcl_pm : IsClosedImmersion (pullback.snd (pullback.diagonal X.hom) pm) := by
      have := hmapDesc_cl b₁ b₂
      have heq : pullback.snd (pullback.diagonal X.hom) pm =
          hpb'.isoPullback.inv ≫ pullback.mapDesc (D.ι b₁) (D.ι b₂) X.hom := by
        apply (cancel_epi hpb'.isoPullback.hom).mp
        rw [Iso.hom_inv_id_assoc]; exact hpb'.isoPullback_hom_snd
      rw [heq]
      have : IsIso hpb'.isoPullback.inv := Iso.isIso_inv hpb'.isoPullback
      exact (MorphismProperty.cancel_left_of_respectsIso @IsClosedImmersion
        hpb'.isoPullback.inv _).mpr (hmapDesc_cl b₁ b₂)
    let ec := pullback.congrHom (rfl : pullback.diagonal X.hom = pullback.diagonal X.hom) hcf
    have hec : Scheme.Cover.pullbackHom 𝒞 (pullback.diagonal X.hom) (b₁, b₂) =
        ec.hom ≫ pullback.snd (pullback.diagonal X.hom) pm := by
      dsimp only [Scheme.Cover.pullbackHom, ec, pullback.congrHom_hom]
      exact (pullback.lift_snd _ _ _).symm
    rw [hec]
    have : IsIso ec.hom := Iso.isIso_hom ec
    exact (MorphismProperty.cancel_left_of_respectsIso @IsClosedImmersion ec.hom _).mpr hcl_pm
  have hterm : terminal.from D.glued = X.hom ≫ terminal.from baseC :=
    Subsingleton.elim _ _
  have : IsSeparated (terminal.from baseC) := inferInstance
  rw [Scheme.isSeparated_iff, hterm]
  exact MorphismProperty.comp_mem _ X.hom (terminal.from baseC) hXsep inferInstance

end InvGlueMore

section InvGlueMap

lemma invGlueOverMap_compat {R S : Type} [CommRing R] [Algebra ℂ R]
    [CommRing S] [Algebra ℂ S] (f : R) (g : S)
    (τR : Localization.Away f ≃ₐ[ℂ] Localization.Away f) (hτR : ∀ z, τR (τR z) = z)
    (τS : Localization.Away g ≃ₐ[ℂ] Localization.Away g)
    (φ : R →ₐ[ℂ] S) (hφf : φ f = g)
    (hφτ : ∀ r : R, τS (algebraMap S (Localization.Away g) (φ r)) =
      awayLiftAlg f ((IsScalarTower.toAlgHom ℂ S (Localization.Away g)).comp φ)
        (by
          change IsUnit (algebraMap S (Localization.Away g) (φ f))
          rw [hφf]; exact IsLocalization.Away.algebraMap_isUnit g)
        (τR (algebraMap R (Localization.Away f) r))) :
    Spec.map (CommRingCat.ofHom τS.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away g))) ≫
        (Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ invGlueι R f τR (hτ := hτR) true) =
      Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away g))) ≫
        (Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ invGlueι R f τR (hτ := hτR) false) := by
  let huφ : IsUnit (((IsScalarTower.toAlgHom ℂ S (Localization.Away g)).comp φ) f) := by
    change IsUnit (algebraMap S (Localization.Away g) (φ f))
    rw [hφf]; exact IsLocalization.Away.algebraMap_isUnit g
  let locφ : Localization.Away f →ₐ[ℂ] Localization.Away g :=
    awayLiftAlg f ((IsScalarTower.toAlgHom ℂ S (Localization.Away g)).comp φ) huφ
  have h1 : Spec.map (CommRingCat.ofHom τS.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away g))) ≫
        Spec.map (CommRingCat.ofHom φ.toRingHom) =
      Spec.map (CommRingCat.ofHom locφ.toRingHom) ≫
        Spec.map (CommRingCat.ofHom τR.toRingHom) ≫
          Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away f))) := by
    simp only [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext hφτ))
  have h2 : Spec.map (CommRingCat.ofHom locφ.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away f))) =
      Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away g))) ≫
        Spec.map (CommRingCat.ofHom φ.toRingHom) := by
    simp only [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun r =>
      awayLiftAlg_map f _ huφ r))
  calc
    Spec.map (CommRingCat.ofHom τS.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away g))) ≫
          (Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ invGlueι R f τR (hτ := hτR) true)
      = (Spec.map (CommRingCat.ofHom τS.toRingHom) ≫
          Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away g))) ≫
            Spec.map (CommRingCat.ofHom φ.toRingHom)) ≫ invGlueι R f τR (hτ := hτR) true := by
          simp only [Category.assoc]
    _ = Spec.map (CommRingCat.ofHom locφ.toRingHom) ≫
          (Spec.map (CommRingCat.ofHom τR.toRingHom) ≫
            Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away f))) ≫
              invGlueι R f τR (hτ := hτR) true) := by
          rw [h1]; simp only [Category.assoc]
    _ = (Spec.map (CommRingCat.ofHom locφ.toRingHom) ≫
          Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away f)))) ≫
            invGlueι R f τR (hτ := hτR) false := by
          rw [invGlue_condition R f τR hτR, Category.assoc]
    _ = Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away g))) ≫
          (Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ invGlueι R f τR (hτ := hτR) false) := by
          rw [h2, Category.assoc]

/-- Functoriality of `invGluedOver` for a `ℂ`-algebra homomorphism intertwining the involutions. -/
noncomputable def invGlueOverMap {R S : Type} [CommRing R] [Algebra ℂ R]
    [CommRing S] [Algebra ℂ S] (f : R) (g : S)
    (τR : Localization.Away f ≃ₐ[ℂ] Localization.Away f) (hτR : ∀ z, τR (τR z) = z)
    (τS : Localization.Away g ≃ₐ[ℂ] Localization.Away g) (hτS : ∀ z, τS (τS z) = z)
    (φ : R →ₐ[ℂ] S) (hφf : φ f = g)
    (hφτ : ∀ r : R, τS (algebraMap S (Localization.Away g) (φ r)) =
      awayLiftAlg f ((IsScalarTower.toAlgHom ℂ S (Localization.Away g)).comp φ)
        (by
          change IsUnit (algebraMap S (Localization.Away g) (φ f))
          rw [hφf]; exact IsLocalization.Away.algebraMap_isUnit g)
        (τR (algebraMap R (Localization.Away f) r))) :
    invGluedOver S g τS hτS ⟶ invGluedOver R f τR hτR :=
  Over.homMk (invGlueDesc (hτ := hτS) S g τS
    (Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ invGlueι R f τR (hτ := hτR) false)
    (Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ invGlueι R f τR (hτ := hτR) true)
    (invGlueOverMap_compat f g τR hτR τS φ hφf hφτ)) (by
    apply (invGlueData S g τS hτS).openCover.hom_ext
    intro (b : Bool)
    have hcompat := invGlueOverMap_compat f g τR hτR τS φ hφf hφτ
    have hφw : Spec.map (CommRingCat.ofHom φ.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap ℂ R)) =
        Spec.map (CommRingCat.ofHom (algebraMap ℂ S)) := by
      rw [← Spec.map_comp]
      exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext φ.commutes))
    have hR0 : (invGlueData R f τR hτR).ι false ≫ (invGluedOver R f τR hτR).hom =
        Spec.map (CommRingCat.ofHom (algebraMap ℂ R)) :=
      ι_invGlueDesc_false (hτ := hτR) R f τR _ _ (by
        simp only [← Spec.map_comp]
        exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext τR.commutes)))
    have hR1 : (invGlueData R f τR hτR).ι true ≫ (invGluedOver R f τR hτR).hom =
        Spec.map (CommRingCat.ofHom (algebraMap ℂ R)) :=
      ι_invGlueDesc_true (hτ := hτR) R f τR _ _ (by
        simp only [← Spec.map_comp]
        exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext τR.commutes)))
    have hS0' : (invGlueData S g τS hτS).ι false ≫ (invGluedOver S g τS hτS).hom =
        Spec.map (CommRingCat.ofHom (algebraMap ℂ S)) :=
      ι_invGlueDesc_false (hτ := hτS) S g τS _ _ (by
        simp only [← Spec.map_comp]
        exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext τS.commutes)))
    have hS1' : (invGlueData S g τS hτS).ι true ≫ (invGluedOver S g τS hτS).hom =
        Spec.map (CommRingCat.ofHom (algebraMap ℂ S)) :=
      ι_invGlueDesc_true (hτ := hτS) S g τS _ _ (by
        simp only [← Spec.map_comp]
        exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext τS.commutes)))
    cases b
    · have hS0 := ι_invGlueDesc_false (hτ := hτS) S g τS _ _ hcompat
      exact (congrArg (· ≫ (invGluedOver R f τR hτR).hom) hS0).trans
        ((Category.assoc _ _ _).trans
          ((congrArg _ hR0).trans (hφw.trans hS0'.symm)))
    · have hS1 := ι_invGlueDesc_true (hτ := hτS) S g τS _ _ hcompat
      exact (congrArg (· ≫ (invGluedOver R f τR hτR).hom) hS1).trans
        ((Category.assoc _ _ _).trans
          ((congrArg _ hR1).trans (hφw.trans hS1'.symm))))

lemma ι_invGlueOverMap {R S : Type} [CommRing R] [Algebra ℂ R]
    [CommRing S] [Algebra ℂ S] (f : R) (g : S)
    (τR : Localization.Away f ≃ₐ[ℂ] Localization.Away f) (hτR : ∀ z, τR (τR z) = z)
    (τS : Localization.Away g ≃ₐ[ℂ] Localization.Away g) (hτS : ∀ z, τS (τS z) = z)
    (φ : R →ₐ[ℂ] S) (hφf : φ f = g) (hφτ) (b : Bool) :
    invGlueι S g τS (hτ := hτS) b ≫
        (invGlueOverMap f g τR hτR τS hτS φ hφf hφτ).left =
      Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ invGlueι R f τR (hτ := hτR) b := by
  cases b
  · exact ι_invGlueDesc_false (hτ := hτS) S g τS _ _
      (invGlueOverMap_compat f g τR hτR τS φ hφf hφτ)
  · exact ι_invGlueDesc_true (hτ := hτS) S g τS _ _
      (invGlueOverMap_compat f g τR hτR τS φ hφf hφτ)

lemma invGlueOverMap_preimage_chart {R S : Type} [CommRing R] [Algebra ℂ R]
    [CommRing S] [Algebra ℂ S] (f : R) (g : S)
    (τR : Localization.Away f ≃ₐ[ℂ] Localization.Away f) (hτR : ∀ z, τR (τR z) = z)
    (τS : Localization.Away g ≃ₐ[ℂ] Localization.Away g) (hτS : ∀ z, τS (τS z) = z)
    (φ : R →ₐ[ℂ] S) (hφf : φ f = g) (hφτ) (b : Bool) :
    (invGlueOverMap f g τR hτR τS hτS φ hφf hφτ).left ⁻¹ᵁ
        (invGlueι R f τR (hτ := hτR) b).opensRange =
      (invGlueι S g τS (hτ := hτS) b).opensRange := by
  let m := (invGlueOverMap f g τR hτR τS hτS φ hφf hφτ).left
  have happ : ∀ (c : Bool) (q : Spec (.of S)),
      m (invGlueι S g τS (hτ := hτS) c q) =
        invGlueι R f τR (hτ := hτR) c (Spec.map (CommRingCat.ofHom φ.toRingHom) q) := fun c q =>
    congrArg (fun h : Spec (.of S) ⟶ _ => h q)
      (ι_invGlueOverMap f g τR hτR τS hτS φ hφf hφτ c)
  ext y
  obtain ⟨c, q, rfl⟩ := (invGlueData S g τS hτS).ι_jointly_surjective y
  change m (invGlueι S g τS (hτ := hτS) c q) ∈ Set.range (invGlueι R f τR (hτ := hτR) b) ↔
    invGlueι S g τS (hτ := hτS) c q ∈ Set.range (invGlueι S g τS (hτ := hτS) b)
  rw [happ c q]
  cases b <;> cases c
  · exact ⟨fun _ => ⟨q, rfl⟩, fun _ => ⟨_, rfl⟩⟩
  · refine (invGlued_inter_eq_true R f τR hτR _).trans
      (Iff.trans ?_ (invGlued_inter_eq_true S g τS hτS q).symm)
    change φ f ∉ q.asIdeal ↔ g ∉ q.asIdeal; rw [hφf]
  · refine (invGlued_inter_eq R f τR hτR _).trans
      (Iff.trans ?_ (invGlued_inter_eq S g τS hτS q).symm)
    change φ f ∉ q.asIdeal ↔ g ∉ q.asIdeal; rw [hφf]
  · exact ⟨fun _ => ⟨q, rfl⟩, fun _ => ⟨_, rfl⟩⟩

private lemma isoOpensRange_fac {A B : Scheme.{0}} (f : A ⟶ B) [IsOpenImmersion f] :
    f.isoOpensRange.hom ≫ f.opensRange.ι = f := by simp

lemma invGlueOverMap_isClosedImmersion {R S : Type} [CommRing R] [Algebra ℂ R]
    [CommRing S] [Algebra ℂ S] (f : R) (g : S)
    (τR : Localization.Away f ≃ₐ[ℂ] Localization.Away f) (hτR : ∀ z, τR (τR z) = z)
    (τS : Localization.Away g ≃ₐ[ℂ] Localization.Away g) (hτS : ∀ z, τS (τS z) = z)
    (φ : R →ₐ[ℂ] S) (hφf : φ f = g) (hφτ) (hsurj : Function.Surjective φ) :
    IsClosedImmersion (invGlueOverMap f g τR hτR τS hτS φ hφf hφτ).left := by
  let m := (invGlueOverMap f g τR hτR τS hτS φ hφf hφτ).left
  let V : Bool → (invGlueData R f τR hτR).glued.Opens := fun b =>
    (invGlueι R f τR (hτ := hτR) b).opensRange
  have hcov : ⨆ b : Bool, V b = ⊤ := by
    rw [eq_top_iff]; intro x _
    rw [TopologicalSpace.Opens.mem_iSup]
    obtain ⟨b, p, rfl⟩ := (invGlueData R f τR hτR).ι_jointly_surjective x
    exact ⟨b, p, rfl⟩
  refine (IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := @IsClosedImmersion.{0}) V hcov).mpr
    fun b => ?_
  have hpre := invGlueOverMap_preimage_chart f g τR hτR τS hτS φ hφf hφτ b
  have : IsOpenImmersion (invGlueι R f τR (hτ := hτR) b) := invGlueι_isOpenImmersion R f τR b
  have : IsOpenImmersion (invGlueι S g τS (hτ := hτS) b) := invGlueι_isOpenImmersion S g τS b
  let eS : Spec (.of S) ≅ (m ⁻¹ᵁ V b : Scheme.{0}) :=
    (invGlueι S g τS (hτ := hτS) b).isoOpensRange ≪≫
      (invGlueData S g τS hτS).glued.isoOfEq hpre.symm
  let eR : Spec (.of R) ≅ (V b : Scheme.{0}) :=
    (invGlueι R f τR (hτ := hτR) b).isoOpensRange
  have hfac : eS.hom ≫ (m ∣_ V b) = Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ eR.hom := by
    apply (cancel_mono (V b).ι).mp
    have heS : eS.hom ≫ (m ⁻¹ᵁ V b).ι = invGlueι S g τS (hτ := hτS) b :=
      (Category.assoc (invGlueι S g τS (hτ := hτS) b).isoOpensRange.hom
        ((invGlueData S g τS hτS).glued.isoOfEq hpre.symm).hom (m ⁻¹ᵁ V b).ι).trans
        ((congrArg _ (Scheme.isoOfEq_hom_ι _ _)).trans
          (isoOpensRange_fac (invGlueι S g τS (hτ := hτS) b)))
    have heR : eR.hom ≫ (V b).ι = invGlueι R f τR (hτ := hτR) b :=
      isoOpensRange_fac (invGlueι R f τR (hτ := hτR) b)
    exact (Category.assoc eS.hom (m ∣_ V b) (V b).ι).trans
      ((congrArg (eS.hom ≫ ·) (morphismRestrict_ι m (V b))).trans
        ((Category.assoc eS.hom (m ⁻¹ᵁ V b).ι m).symm.trans
          ((congrArg (· ≫ m) heS).trans
            ((ι_invGlueOverMap f g τR hτR τS hτS φ hφf hφτ b).trans
              ((congrArg _ heR.symm).trans
                (Category.assoc (Spec.map (CommRingCat.ofHom φ.toRingHom))
                  eR.hom (V b).ι).symm)))))
  have : IsClosedImmersion (Spec.map (CommRingCat.ofHom φ.toRingHom)) :=
    IsClosedImmersion.spec_of_surjective _ hsurj
  have : IsIso eR.hom := inferInstance
  have hcl : IsClosedImmersion (eS.hom ≫ (m ∣_ V b)) := by
    rw [hfac]
    exact (MorphismProperty.cancel_right_of_respectsIso @IsClosedImmersion _ eR.hom).mpr ‹_›
  have : m ∣_ V b = eS.inv ≫ eS.hom ≫ (m ∣_ V b) := by rw [eS.inv_hom_id_assoc]
  change IsClosedImmersion (m ∣_ V b)
  rw [this]
  exact (MorphismProperty.cancel_left_of_respectsIso @IsClosedImmersion eS.inv _).mpr hcl

end InvGlueMap

/-- Scheme isomorphism `Spec B ≅ Spec A` induced by a ring equivalence `A ≃+* B`. -/
noncomputable def specIsoOfRingEquiv {A B : Type} [CommRing A] [CommRing B] (e : A ≃+* B) :
    Spec (.of B) ≅ Spec (.of A) where
  hom := Spec.map (CommRingCat.ofHom e.toRingHom)
  inv := Spec.map (CommRingCat.ofHom e.symm.toRingHom)
  hom_inv_id := by
    rw [← Spec.map_comp, ← Spec.map_id]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext e.apply_symm_apply))
  inv_hom_id := by
    rw [← Spec.map_comp, ← Spec.map_id]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext e.symm_apply_apply))

section LocalTrivRestrict

/-- Direct restriction of `LocalTriv G π V` to the open subscheme `O ⊆ X.left`. -/
noncomputable def LocalTriv.restrictOpen {G Y X : Over baseC} [GrpObj G] [ModObj G Y]
    (π : Y ⟶ X) {V : X.left.Opens} (tr : LocalTriv G π V)
    (O : X.left.Opens) [ModObj G (Over.mk ((π.left ⁻¹ᵁ O).ι ≫ Y.hom))]
    (heqU : (G ◁ (Over.homMk (π.left ⁻¹ᵁ O).ι rfl :
        Over.mk ((π.left ⁻¹ᵁ O).ι ≫ Y.hom) ⟶ Y)) ≫ γ[G, Y] =
      γ[G, Over.mk ((π.left ⁻¹ᵁ O).ι ≫ Y.hom)] ≫ Over.homMk (π.left ⁻¹ᵁ O).ι rfl) :
    let UX : Over baseC := Over.mk (O.ι ≫ X.hom)
    let U : Over baseC := Over.mk ((π.left ⁻¹ᵁ O).ι ≫ Y.hom)
  let πO : U ⟶ UX := Over.homMk (π.left ∣_ O) (by
    change (π.left ∣_ O) ≫ O.ι ≫ X.hom = (π.left ⁻¹ᵁ O).ι ≫ Y.hom
    rw [morphismRestrict_ι_assoc, π.w])
  LocalTriv G πO (O.ι ⁻¹ᵁ V) := by
  intro UX U πO
  let OV : V.toScheme.Opens := V.ι ⁻¹ᵁ O
  let jU : U ⟶ Y := Over.homMk (π.left ⁻¹ᵁ O).ι rfl
  let jUV : Over.mk ((π.left ⁻¹ᵁ V).ι ≫ Y.hom) ⟶ Y := Over.homMk (π.left ⁻¹ᵁ V).ι rfl
  let W₁ : Over baseC := Over.mk ((πO.left ⁻¹ᵁ (O.ι ⁻¹ᵁ V)).ι ≫ U.hom)
  let W₂ : Over baseC := Over.mk ((O.ι ⁻¹ᵁ V).ι ≫ UX.hom)
  let jW₁U : W₁ ⟶ U := Over.homMk (πO.left ⁻¹ᵁ (O.ι ⁻¹ᵁ V)).ι rfl
  let jW₂V : W₂ ⟶ Over.mk (V.ι ≫ X.hom) :=
    Over.homMk (IsOpenImmersion.lift V.ι ((O.ι ⁻¹ᵁ V).ι ≫ O.ι) (by
      rintro _ ⟨z, rfl⟩; rw [Scheme.Opens.range_ι]; exact z.2))
      (by
        have hlf := IsOpenImmersion.lift_fac V.ι ((O.ι ⁻¹ᵁ V).ι ≫ O.ι)
          (by rintro _ ⟨z, rfl⟩; rw [Scheme.Opens.range_ι]; exact z.2)
        change (IsOpenImmersion.lift V.ι ((O.ι ⁻¹ᵁ V).ι ≫ O.ι) _ ≫ V.ι) ≫ X.hom = _
        rw [hlf]; exact Category.assoc _ _ _)
  have hjW₂V_open : IsOpenImmersion jW₂V.left := by
    have : IsOpenImmersion (jW₂V.left ≫ V.ι) := by
      have h : jW₂V.left ≫ V.ι = (O.ι ⁻¹ᵁ V).ι ≫ O.ι :=
        IsOpenImmersion.lift_fac V.ι ((O.ι ⁻¹ᵁ V).ι ≫ O.ι) _
      rw [h]; exact IsOpenImmersion.comp _ _
    exact IsOpenImmersion.of_comp jW₂V.left V.ι
  have hjW₂V_range : Set.range jW₂V.left = (OV : Set V) := by
    ext z; constructor
    · rintro ⟨w, rfl⟩
      have h1 : V.ι (jW₂V.left w) = O.ι ((O.ι ⁻¹ᵁ V).ι w) :=
        congrArg (fun h : W₂.left ⟶ X.left => h w)
          (IsOpenImmersion.lift_fac V.ι ((O.ι ⁻¹ᵁ V).ι ≫ O.ι) _)
      change V.ι (jW₂V.left w) ∈ O; rw [h1]; exact ((O.ι ⁻¹ᵁ V).ι w).2
    · intro hz
      have hzO : V.ι z ∈ O := hz
      have hzV : O.ι ⟨V.ι z, hzO⟩ ∈ V := z.2
      refine ⟨⟨⟨V.ι z, hzO⟩, hzV⟩, (V.ι.isOpenEmbedding.injective ?_)⟩
      exact congrArg (fun h : W₂.left ⟶ X.left => h ⟨⟨V.ι z, hzO⟩, hzV⟩)
        (IsOpenImmersion.lift_fac V.ι ((O.ι ⁻¹ᵁ V).ι ≫ O.ι) _)
  -- Lift `W₁ ⟶ π⁻¹(V)` and show its image is `(π ∣_ V) ⁻¹' OV`!
  let jW₁UV : W₁ ⟶ Over.mk ((π.left ⁻¹ᵁ V).ι ≫ Y.hom) :=
    Over.homMk (IsOpenImmersion.lift (π.left ⁻¹ᵁ V).ι (jW₁U ≫ jU).left (by
      rintro _ ⟨z, rfl⟩
      have hz : O.ι (πO.left z.1) ∈ V := z.2
      have h1 : O.ι (πO.left z.1) = π.left ((π.left ⁻¹ᵁ O).ι z.1) :=
        congrArg (fun h : U.left ⟶ X.left => h z.1) (morphismRestrict_ι π.left O)
      rw [Scheme.Opens.range_ι]; change π.left ((π.left ⁻¹ᵁ O).ι z.1) ∈ V
      rwa [← h1])) (by simp [IsOpenImmersion.lift_fac_assoc, jW₁U, jU, W₁, U])
  have hjW₁UV_fac : jW₁UV ≫ jUV = jW₁U ≫ jU := by
    ext1; exact IsOpenImmersion.lift_fac _ _ _
  have hjW₁UV_open : IsOpenImmersion jW₁UV.left := by
    have hc : IsOpenImmersion (jW₁UV.left ≫ (π.left ⁻¹ᵁ V).ι) := by
      rw [show jW₁UV.left ≫ (π.left ⁻¹ᵁ V).ι =
        (πO.left ⁻¹ᵁ (O.ι ⁻¹ᵁ V)).ι ≫ (π.left ⁻¹ᵁ O).ι from IsOpenImmersion.lift_fac _ _ _]
      infer_instance
    exact IsOpenImmersion.of_comp jW₁UV.left (π.left ⁻¹ᵁ V).ι
  have hjW₁UV_range : Set.range jW₁UV.left = (π.left ∣_ V) ⁻¹' (OV : Set V) := by
    ext y; constructor
    · rintro ⟨z, rfl⟩
      change V.ι ((π.left ∣_ V) (jW₁UV.left z)) ∈ O
      have h1 : V.ι ((π.left ∣_ V) (jW₁UV.left z)) = π.left ((jW₁UV ≫ jUV).left z) :=
        congrArg (fun h : _ ⟶ X.left => h (jW₁UV.left z)) (morphismRestrict_ι π.left V)
      rw [h1, hjW₁UV_fac]; exact ((πO.left ⁻¹ᵁ (O.ι ⁻¹ᵁ V)).ι z).2
    · intro hy
      have hyO : π.left (y.1) ∈ O := by
        have h1 : V.ι ((π.left ∣_ V) y) = π.left y.1 :=
          congrArg (fun h : _ ⟶ X.left => h y) (morphismRestrict_ι π.left V)
        rwa [← h1]
      have hyV : O.ι (πO.left ⟨y.1, hyO⟩) ∈ V := by
        have h1 : O.ι (πO.left ⟨y.1, hyO⟩) = π.left y.1 :=
          congrArg (fun h : U.left ⟶ X.left => h ⟨y.1, hyO⟩) (morphismRestrict_ι π.left O)
        rw [h1]; exact y.2
      refine ⟨⟨⟨y.1, hyO⟩, hyV⟩, (π.left ⁻¹ᵁ V).ι.isOpenEmbedding.injective ?_⟩
      exact congrArg (fun h : W₁.left ⟶ Y.left => h ⟨⟨y.1, hyO⟩, hyV⟩)
        (IsOpenImmersion.lift_fac (π.left ⁻¹ᵁ V).ι (jW₁U ≫ jU).left _)
  -- Also `(jW₂V ▷ G).left : (W₂ ⊗ G).left ⟶ (V ⊗ G).left` is an open immersion with range
  -- `(fst V G).left ⁻¹' OV`!
  let iProd : W₂ ⊗ G ⟶ Over.mk (V.ι ≫ X.hom) ⊗ G := jW₂V ▷ G
  have hiProd_pb : IsPullback iProd.left (fst W₂ G).left
      (fst (Over.mk (V.ι ≫ X.hom)) G).left jW₂V.left := by
    have h1 : iProd.left ≫ (fst (Over.mk (V.ι ≫ X.hom)) G).left =
        (fst W₂ G).left ≫ jW₂V.left := congrArg Over.Hom.left (whiskerRight_fst jW₂V G)
    have h2 : iProd.left ≫ (snd (Over.mk (V.ι ≫ X.hom)) G).left = (snd W₂ G).left :=
      congrArg Over.Hom.left (whiskerRight_snd jW₂V G)
    have hpb0 := IsPullback.of_hasPullback W₂.hom G.hom
    have hpb1 := IsPullback.of_hasPullback (Over.mk (V.ι ≫ X.hom)).hom G.hom
    let lft : ∀ s : PullbackCone (fst (Over.mk (V.ι ≫ X.hom)) G).left jW₂V.left,
        s.pt ⟶ (W₂ ⊗ G).left := fun s =>
      pullback.lift s.snd (s.fst ≫ (snd (Over.mk (V.ι ≫ X.hom)) G).left) (by
        have hpw : (snd (Over.mk (V.ι ≫ X.hom)) G).left ≫ G.hom =
            (fst (Over.mk (V.ι ≫ X.hom)) G).left ≫ (Over.mk (V.ι ≫ X.hom)).hom := hpb1.w.symm
        rw [Category.assoc, hpw, ← Category.assoc, s.condition, Category.assoc, jW₂V.w])
    have hlft_fst : ∀ s, lft s ≫ (fst W₂ G).left = s.snd := fun s => pullback.lift_fst _ _ _
    have hlft_snd : ∀ s, lft s ≫ (snd W₂ G).left =
        s.fst ≫ (snd (Over.mk (V.ι ≫ X.hom)) G).left := fun s => pullback.lift_snd _ _ _
    refine ⟨⟨h1⟩, ⟨PullbackCone.IsLimit.mk _ lft
      (fun s => hpb1.hom_ext
        (by
          have hsc : s.snd ≫ jW₂V.left = s.fst ≫ (fst (Over.mk (V.ι ≫ X.hom)) G).left :=
            s.condition.symm
          exact (Category.assoc (lft s) iProd.left _).trans
            ((congrArg (lft s ≫ ·) h1).trans
              ((Category.assoc (lft s) _ _).symm.trans
                ((congrArg (· ≫ jW₂V.left) (hlft_fst s)).trans hsc))))
        (by
          exact (Category.assoc (lft s) iProd.left _).trans
            ((congrArg (lft s ≫ ·) h2).trans (hlft_snd s))))
      hlft_fst
      (fun s m hm1 hm2 => hpb0.hom_ext
        (hm2.trans (hlft_fst s).symm)
        (by
          have : m ≫ (snd W₂ G).left = (m ≫ iProd.left) ≫ (snd (Over.mk (V.ι ≫ X.hom)) G).left := by
            rw [Category.assoc, h2]
          exact this.trans ((congrArg (· ≫ _) hm1).trans (hlft_snd s).symm)))⟩⟩
  have hiProd_open : IsOpenImmersion iProd.left :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion.{0}) hiProd_pb.flip hjW₂V_open
  have hiProd_range : Set.range iProd.left =
      (fst (Over.mk (V.ι ≫ X.hom)) G).left ⁻¹' (OV : Set V) := by
    rw [← hjW₂V_range]
    ext z; constructor
    · rintro ⟨w, rfl⟩
      exact ⟨(fst W₂ G).left w,
        (congrArg (fun h : (W₂ ⊗ G).left ⟶ V.toScheme => h w)
          (congrArg Over.Hom.left (whiskerRight_fst jW₂V G))).symm⟩
    · rintro ⟨v, hv⟩
      let VG : Scheme.{0} := (Over.mk (V.ι ≫ X.hom) ⊗ G).left
      let kz : Spec (VG.residueField z) ⟶ VG := VG.fromSpecResidueField z
      let ptz : Spec (VG.residueField z) := Classical.arbitrary _
      have hkz_range : Set.range (kz ≫ (fst (Over.mk (V.ι ≫ X.hom)) G).left) ⊆
          Set.range jW₂V.left := by
        rintro _ ⟨pt, rfl⟩
        change (fst (Over.mk (V.ι ≫ X.hom)) G).left (VG.fromSpecResidueField z pt) ∈
          Set.range jW₂V.left
        rw [Scheme.fromSpecResidueField_apply z pt, ← hv]; exact ⟨v, rfl⟩
      let liftV := IsOpenImmersion.lift jW₂V.left
        (kz ≫ (fst (Over.mk (V.ι ≫ X.hom)) G).left) hkz_range
      let liftW := hiProd_pb.lift kz liftV (IsOpenImmersion.lift_fac _ _ _).symm
      refine ⟨liftW ptz, ?_⟩
      change (liftW ≫ iProd.left) ptz = z
      rw [hiProd_pb.lift_fst]
      exact Scheme.fromSpecResidueField_apply z ptz
  -- Now `jW₁UV ≫ tr.e.hom` and `iProd` are two open immersions into `V ⊗ G` with the SAME range!
  have hhom_range : Set.range (jW₁UV ≫ tr.e.hom).left ⊆ Set.range iProd.left := by
    rw [hiProd_range]
    rintro _ ⟨w, rfl⟩
    change ((jW₁UV.left ≫ tr.e.hom.left) ≫ (fst (Over.mk (V.ι ≫ X.hom)) G).left) w ∈ (OV : Set V)
    rw [Category.assoc, show tr.e.hom.left ≫ (fst (Over.mk (V.ι ≫ X.hom)) G).left =
      π.left ∣_ V from congrArg Over.Hom.left tr.proj]
    have : jW₁UV.left w ∈ Set.range jW₁UV.left := ⟨w, rfl⟩
    rw [hjW₁UV_range] at this; exact this
  have hinv_range : Set.range (iProd ≫ tr.e.inv).left ⊆ Set.range jW₁UV.left := by
    rw [hjW₁UV_range]
    rintro _ ⟨w, rfl⟩
    change (π.left ∣_ V) (tr.e.inv.left (iProd.left w)) ∈ (OV : Set V)
    have : (π.left ∣_ V) (tr.e.inv.left (iProd.left w)) =
        (fst (Over.mk (V.ι ≫ X.hom)) G).left (iProd.left w) := by
      rw [show π.left ∣_ V = tr.e.hom.left ≫ (fst (Over.mk (V.ι ≫ X.hom)) G).left from
        (congrArg Over.Hom.left tr.proj).symm]
      exact congrArg
        (fun h : (Over.mk (V.ι ≫ X.hom) ⊗ G).left ⟶ V.toScheme => h (iProd.left w))
        (congrArg Over.Hom.left (tr.e.inv_hom_id_assoc (fst _ G)))
    rw [this]
    have hm : iProd.left w ∈ Set.range iProd.left := ⟨w, rfl⟩
    rwa [hiProd_range] at hm
  let eHomL : W₁.left ⟶ (W₂ ⊗ G).left :=
    IsOpenImmersion.lift iProd.left (jW₁UV ≫ tr.e.hom).left hhom_range
  let eInvL : (W₂ ⊗ G).left ⟶ W₁.left :=
    IsOpenImmersion.lift jW₁UV.left (iProd ≫ tr.e.inv).left hinv_range
  have heHom_fac : eHomL ≫ iProd.left = (jW₁UV ≫ tr.e.hom).left :=
    IsOpenImmersion.lift_fac _ _ _
  have heInv_fac : eInvL ≫ jW₁UV.left = (iProd ≫ tr.e.inv).left :=
    IsOpenImmersion.lift_fac _ _ _
  let eIso : W₁ ≅ W₂ ⊗ G :=
    { hom := Over.homMk eHomL (by
        rw [← Over.w iProd, ← Category.assoc, heHom_fac]; exact (jW₁UV ≫ tr.e.hom).w)
      inv := Over.homMk eInvL (by
        rw [← Over.w jW₁UV, ← Category.assoc, heInv_fac]; exact (iProd ≫ tr.e.inv).w)
      hom_inv_id := by
        ext1; rw [← cancel_mono jW₁UV.left]
        have hte : tr.e.hom.left ≫ tr.e.inv.left = 𝟙 _ :=
          congrArg Over.Hom.left tr.e.hom_inv_id
        change (eHomL ≫ eInvL) ≫ jW₁UV.left = 𝟙 W₁.left ≫ jW₁UV.left
        rw [Category.assoc, heInv_fac, Over.comp_left, ← Category.assoc eHomL, heHom_fac,
          Over.comp_left, Category.assoc, hte, Category.comp_id, Category.id_comp]
      inv_hom_id := by
        apply Over.OverMorphism.ext; apply (cancel_mono iProd.left).mp
        have hte : tr.e.inv.left ≫ tr.e.hom.left = 𝟙 _ :=
          congrArg Over.Hom.left tr.e.inv_hom_id
        change (eInvL ≫ eHomL) ≫ iProd.left = 𝟙 (W₂ ⊗ G).left ≫ iProd.left
        rw [Category.assoc, heHom_fac, Over.comp_left, ← Category.assoc eInvL, heInv_fac,
          Over.comp_left, Category.assoc, hte, Category.comp_id, Category.id_comp] }
  refine { e := eIso, proj := ?_, equiv := ?_ }
  · ext1
    have hjW₂ : jW₂V.left ≫ V.ι = (O.ι ⁻¹ᵁ V).ι ≫ O.ι :=
      IsOpenImmersion.lift_fac V.ι ((O.ι ⁻¹ᵁ V).ι ≫ O.ι) _
    have hwr : iProd.left ≫ (fst (Over.mk (V.ι ≫ X.hom)) G).left = (fst W₂ G).left ≫ jW₂V.left :=
      congrArg Over.Hom.left (whiskerRight_fst jW₂V G)
    have htrp : tr.e.hom.left ≫ (fst (Over.mk (V.ι ≫ X.hom)) G).left = π.left ∣_ V :=
      congrArg Over.Hom.left tr.proj
    have hlhs : (eIso.hom ≫ fst W₂ G).left ≫ jW₂V.left = jW₁UV.left ≫ (π.left ∣_ V) := by
      change eHomL ≫ (fst W₂ G).left ≫ jW₂V.left = _
      rw [← hwr, ← Category.assoc, heHom_fac, Over.comp_left, Category.assoc, htrp]
    have hfac' : jW₁UV.left ≫ (π.left ⁻¹ᵁ V).ι =
        (πO.left ⁻¹ᵁ (O.ι ⁻¹ᵁ V)).ι ≫ (π.left ⁻¹ᵁ O).ι := IsOpenImmersion.lift_fac _ _ _
    have h1 : ((eIso.hom ≫ fst W₂ G).left ≫ jW₂V.left) ≫ V.ι =
        ((πO.left ∣_ (O.ι ⁻¹ᵁ V)) ≫ jW₂V.left) ≫ V.ι := by
      rw [hlhs, Category.assoc, morphismRestrict_ι, ← Category.assoc, hfac',
        Category.assoc (πO.left ∣_ (O.ι ⁻¹ᵁ V)), hjW₂, ← Category.assoc (πO.left ∣_ (O.ι ⁻¹ᵁ V)),
        morphismRestrict_ι πO.left (O.ι ⁻¹ᵁ V), Category.assoc, Category.assoc]
      exact congrArg ((πO.left ⁻¹ᵁ (O.ι ⁻¹ᵁ V)).ι ≫ ·) (morphismRestrict_ι π.left O).symm
    exact (cancel_mono jW₂V.left).mp ((cancel_mono V.ι).mp h1)
  · have hmonoU : Mono jU := ⟨fun a b hab => by
      ext1; exact (cancel_mono (π.left ⁻¹ᵁ O).ι).mp (congrArg Over.Hom.left hab)⟩
    rw [← cancel_mono jU]
    have htriv_nat : trivAct G W₂ ≫ iProd = (G ◁ iProd) ≫ trivAct G (Over.mk (V.ι ≫ X.hom)) := by
      dsimp only [trivAct, iProd]
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · simp only [Category.assoc, lift_snd, whiskerRight_snd, comp_lift_assoc,
          whiskerLeft_snd_assoc, whiskerLeft_fst_assoc]
    have heInv_over : eIso.inv ≫ jW₁UV = iProd ≫ tr.e.inv := by ext1; exact heInv_fac
    have hstep1 : lift (fst G W₁) (snd G W₁ ≫ jW₁U) ≫ γ[G, U] ≫ jU =
        (G ◁ jW₁U) ≫ (G ◁ jU) ≫ γ[G, Y] := by
      rw [← heqU, ← Category.assoc]
      exact congrArg (· ≫ (G ◁ jU) ≫ γ[G, Y])
        (CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp))
    have hstep2 : (G ◁ eIso.inv) ≫ (G ◁ jW₁U) ≫ (G ◁ jU) =
        (G ◁ iProd) ≫ (G ◁ tr.e.inv) ≫ lift (fst G _) (snd G _ ≫ jUV) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · simp only [Category.assoc, whiskerLeft_snd_assoc, whiskerLeft_snd, lift_snd]
        rw [show jW₁U ≫ jU = jW₁UV ≫ jUV from hjW₁UV_fac.symm,
          ← Category.assoc eIso.inv, heInv_over, Category.assoc]
    calc
      ((G ◁ eIso.inv) ≫ (lift (fst G W₁) (snd G W₁ ≫ jW₁U) ≫ γ[G, U])) ≫ jU
        = (G ◁ eIso.inv) ≫ lift (fst G W₁) (snd G W₁ ≫ jW₁U) ≫ γ[G, U] ≫ jU := by
            simp only [Category.assoc]
      _ = ((G ◁ eIso.inv) ≫ (G ◁ jW₁U) ≫ (G ◁ jU)) ≫ γ[G, Y] := by
            rw [hstep1]; simp only [Category.assoc]
      _ = (G ◁ iProd) ≫ ((G ◁ tr.e.inv) ≫ (lift (fst G _) (snd G _ ≫ jUV) ≫ γ[G, Y])) := by
            rw [hstep2]; simp only [Category.assoc]
      _ = ((G ◁ iProd) ≫ trivAct G (Over.mk (V.ι ≫ X.hom))) ≫ tr.e.inv ≫ jUV := by
            have hteq : (G ◁ tr.e.inv) ≫ (lift (fst G _) (snd G _ ≫ jUV) ≫ γ[G, Y]) =
                trivAct G (Over.mk (V.ι ≫ X.hom)) ≫ tr.e.inv ≫ jUV := tr.equiv
            rw [hteq]; simp only [Category.assoc]
      _ = trivAct G W₂ ≫ (iProd ≫ tr.e.inv) ≫ jUV := by
            rw [← htriv_nat]; simp only [Category.assoc]
      _ = (trivAct G W₂ ≫ eIso.inv ≫ jW₁U) ≫ jU := by
            rw [← heInv_over, Category.assoc eIso.inv, hjW₁UV_fac]; simp only [Category.assoc]

end LocalTrivRestrict

section ConcreteCounterexample

/-! #### 1. The smooth non-quasi-affine quotient variety `X c = Tot(𝒪_{ℙ¹}(-1)^{⊕ c})` -/

abbrev RX (c : ℕ) : Type := MvPolynomial (Option (Fin c)) ℂ

noncomputable def fX (c : ℕ) : RX c := MvPolynomial.X none

lemma fX_ne_zero (c : ℕ) : fX c ≠ 0 := MvPolynomial.X_ne_zero none

noncomputable def τXHom (c : ℕ) :
    Localization.Away (fX c) →ₐ[ℂ] Localization.Away (fX c) :=
  awayLiftAlg (fX c)
    (MvPolynomial.aeval fun
      | none => IsLocalization.Away.invSelf (fX c)
      | some k => algebraMap (RX c) (Localization.Away (fX c)) (fX c * MvPolynomial.X (some k)))
    (by
      change IsUnit (MvPolynomial.aeval _ (MvPolynomial.X (none : Option (Fin c))))
      rw [MvPolynomial.aeval_X]
      exact IsUnit.of_mul_eq_one_right _ (IsLocalization.Away.mul_invSelf (fX c)))

lemma τXHom_fX (c : ℕ) :
    τXHom c (algebraMap (RX c) (Localization.Away (fX c)) (fX c)) =
      IsLocalization.Away.invSelf (fX c) :=
  (awayLiftAlg_map (fX c) _ _ (fX c)).trans (MvPolynomial.aeval_X _ none)

lemma τXHom_invSelf (c : ℕ) :
    τXHom c (IsLocalization.Away.invSelf (fX c)) = algebraMap (RX c) _ (fX c) := by
  have h1 : τXHom c (algebraMap (RX c) _ (fX c)) *
      τXHom c (IsLocalization.Away.invSelf (fX c)) = 1 := by
    rw [← map_mul, IsLocalization.Away.mul_invSelf, map_one]
  rw [τXHom_fX] at h1
  calc
    τXHom c (IsLocalization.Away.invSelf (fX c))
      = (algebraMap (RX c) _ (fX c) * IsLocalization.Away.invSelf (fX c)) *
          τXHom c (IsLocalization.Away.invSelf (fX c)) := by
          rw [IsLocalization.Away.mul_invSelf, one_mul]
    _ = algebraMap (RX c) _ (fX c) := by rw [mul_assoc, h1, mul_one]

lemma τXHom_some (c : ℕ) (k : Fin c) :
    τXHom c (algebraMap (RX c) (Localization.Away (fX c)) (MvPolynomial.X (some k))) =
      algebraMap (RX c) (Localization.Away (fX c)) (fX c * MvPolynomial.X (some k)) :=
  (awayLiftAlg_map (fX c) _ _ (MvPolynomial.X (some k))).trans (MvPolynomial.aeval_X _ (some k))

lemma τXHom_invol (c : ℕ) (z : Localization.Away (fX c)) : τXHom c (τXHom c z) = z := by
  have hcomp : (τXHom c).comp (τXHom c) = AlgHom.id ℂ _ := by
    apply away_algHom_ext (fX c)
    intro r
    have hext : ((τXHom c).comp (τXHom c)).comp
        (IsScalarTower.toAlgHom ℂ (RX c) (Localization.Away (fX c))) =
        IsScalarTower.toAlgHom ℂ (RX c) (Localization.Away (fX c)) := by
      apply MvPolynomial.algHom_ext
      intro v; cases v
      · change τXHom c (τXHom c (algebraMap (RX c) _ (fX c))) = algebraMap (RX c) _ (fX c)
        rw [τXHom_fX, τXHom_invSelf]
      · rename_i k
        change τXHom c (τXHom c (algebraMap (RX c) _ (MvPolynomial.X (some k)))) =
          algebraMap (RX c) _ (MvPolynomial.X (some k))
        rw [τXHom_some, map_mul, map_mul, τXHom_fX, τXHom_some, map_mul, ← mul_assoc,
          mul_comm (IsLocalization.Away.invSelf (fX c)), IsLocalization.Away.mul_invSelf, one_mul]
    exact AlgHom.congr_fun hext r
  exact AlgHom.congr_fun hcomp z

noncomputable def τX (c : ℕ) : Localization.Away (fX c) ≃ₐ[ℂ] Localization.Away (fX c) :=
  AlgEquiv.ofAlgHom (τXHom c) (τXHom c)
    (AlgHom.ext (τXHom_invol c)) (AlgHom.ext (τXHom_invol c))

noncomputable def XOver (c : ℕ) : Over baseC :=
  invGluedOver (RX c) (fX c) (τX c) (τXHom_invol c)

lemma XOver_smooth (c : ℕ) : Smooth (XOver c).hom := by
  refine invGlued_smooth (RX c) (fX c) (τX c) (τXHom_invol c) ?_
  rw [HasRingHomProperty.Spec_iff (P := @Smooth.{0}), CommRingCat.hom_ofHom,
    RingHom.smooth_algebraMap]
  exact (⟨inferInstance, inferInstance⟩ : Algebra.Smooth ℂ (RX c))

lemma XOver_isComplexVariety (c : ℕ) : IsComplexVariety (XOver c) :=
  ⟨invGlued_isIntegral (RX c) (fX c) (τX c) (τXHom_invol c) (fX_ne_zero c),
   invGlued_isSeparated (RX c) (fX c) (τX c) (τXHom_invol c) (τXHom_fX c),
   invGlued_compact (RX c) (fX c) (τX c) (τXHom_invol c),
   invGlued_locallyOfFiniteType (RX c) (fX c) (τX c) (τXHom_invol c)⟩

/-- `XOver c = Tot(𝒪_{ℙ¹}(-1)^{⊕ c})` is NOT quasi-affine (its global regular functions fail to
separate the two origins over `0` and `∞` of the zero section `ℙ¹`). -/
lemma XOver_not_isQuasiAffine (c : ℕ) : ¬ (XOver c).left.IsQuasiAffine := by
  intro hqa
  let ι₀ := invGlueι (RX c) (fX c) (τX c) (hτ := τXHom_invol c) false
  let ι₁ := invGlueι (RX c) (fX c) (τX c) (hτ := τXHom_invol c) true
  let ev0 : RX c →ₐ[ℂ] ℂ := MvPolynomial.aeval 0
  let pt0 : baseC := ⟨⊥, Ideal.isPrime_bot⟩
  let p0 : Spec (.of (RX c)) := Spec.map (CommRingCat.ofHom ev0.toRingHom) pt0
  have hp0_not : p0 ∉ PrimeSpectrum.basicOpen (fX c) := by
    change ¬ (fX c ∉ p0.asIdeal)
    rw [not_not]
    change ev0 (fX c) ∈ pt0.asIdeal
    have h0 : ev0 (fX c) = 0 := MvPolynomial.aeval_X 0 none
    rw [h0]; exact pt0.asIdeal.zero_mem
  have hne : ι₀ p0 ≠ ι₁ p0 := fun heq =>
    hp0_not ((invGlued_inter_eq (RX c) (fX c) (τX c) (τXHom_invol c) p0).mp ⟨p0, heq.symm⟩)
  -- Restriction to the zero section `ℂ[T]`: `none ↦ T, some _ ↦ 0`.
  let toP : RX c →ₐ[ℂ] Polynomial ℂ :=
    MvPolynomial.aeval fun | none => Polynomial.X | some _ => 0
  have htoP_eval0 : ∀ r : RX c, (toP r).eval 0 = ev0 r := fun r => by
    have hcomp : (Polynomial.aeval (R := ℂ) (0 : ℂ)).comp toP = ev0 := by
      apply MvPolynomial.algHom_ext; intro v; cases v <;> simp [toP, ev0]
    exact AlgHom.congr_fun hcomp r
  let LP := Localization.Away (Polynomial.X : Polynomial ℂ)
  let τP : LP →ₐ[ℂ] LP :=
    awayLiftAlg (Polynomial.X : Polynomial ℂ)
      (Polynomial.aeval (IsLocalization.Away.invSelf (Polynomial.X : Polynomial ℂ)))
      (by
        change IsUnit ((Polynomial.aeval _) Polynomial.X)
        rw [Polynomial.aeval_X]
        exact IsUnit.of_mul_eq_one_right _
          (IsLocalization.Away.mul_invSelf (Polynomial.X : Polynomial ℂ)))
  have hτPX : τP (algebraMap (Polynomial ℂ) LP Polynomial.X) =
      IsLocalization.Away.invSelf (Polynomial.X : Polynomial ℂ) := by
    dsimp only [τP]; rw [awayLiftAlg_map, Polynomial.aeval_X]
  let locToP : Localization.Away (fX c) →ₐ[ℂ] LP :=
    awayLiftAlg (fX c) ((IsScalarTower.toAlgHom ℂ (Polynomial ℂ) LP).comp toP) (by
      change IsUnit (algebraMap (Polynomial ℂ) LP (toP (fX c)))
      have : toP (fX c) = Polynomial.X := MvPolynomial.aeval_X _ none
      rw [this]; exact IsLocalization.Away.algebraMap_isUnit (Polynomial.X : Polynomial ℂ))
  have hintertw : ∀ r : RX c,
      locToP (τX c (algebraMap (RX c) _ r)) = τP (algebraMap (Polynomial ℂ) LP (toP r)) := by
    have halg : locToP.comp ((τXHom c).comp (IsScalarTower.toAlgHom ℂ (RX c) _)) =
        τP.comp ((IsScalarTower.toAlgHom ℂ (Polynomial ℂ) LP).comp toP) := by
      apply MvPolynomial.algHom_ext; intro v; cases v
      · simp only [AlgHom.comp_apply, IsScalarTower.toAlgHom_apply ℂ]
        change locToP (τXHom c (algebraMap (RX c) _ (fX c))) = _
        rw [τXHom_fX]
        have htoPf : toP (fX c) = Polynomial.X := MvPolynomial.aeval_X _ none
        rw [show toP (MvPolynomial.X none) = Polynomial.X from htoPf, hτPX]
        have hmul : algebraMap (Polynomial ℂ) LP Polynomial.X *
            locToP (IsLocalization.Away.invSelf (fX c)) = 1 := by
          have : algebraMap (Polynomial ℂ) LP Polynomial.X =
              locToP (algebraMap (RX c) _ (fX c)) := by
            dsimp only [locToP]; rw [awayLiftAlg_map]; simp [htoPf]
          rw [this, ← map_mul, IsLocalization.Away.mul_invSelf, map_one]
        calc
          locToP (IsLocalization.Away.invSelf (fX c))
            = (IsLocalization.Away.invSelf (Polynomial.X : Polynomial ℂ) *
                algebraMap (Polynomial ℂ) LP Polynomial.X) *
                locToP (IsLocalization.Away.invSelf (fX c)) := by
                rw [mul_comm (IsLocalization.Away.invSelf _),
                  IsLocalization.Away.mul_invSelf, one_mul]
          _ = IsLocalization.Away.invSelf (Polynomial.X : Polynomial ℂ) := by
                rw [mul_assoc, hmul, mul_one]
      · rename_i k
        simp only [AlgHom.comp_apply, IsScalarTower.toAlgHom_apply ℂ, τXHom_some, map_mul]
        have h0 : toP (MvPolynomial.X (some k)) = 0 := MvPolynomial.aeval_X _ (some k)
        have h0' : locToP (algebraMap (RX c) _ (MvPolynomial.X (some k))) = 0 := by
          dsimp only [locToP]; rw [awayLiftAlg_map]; simp [h0]
        rw [h0, h0', mul_zero, map_zero, map_zero]
    exact AlgHom.congr_fun halg
  -- Show `Spec ev0 ≫ ι₀ ≫ toSpecΓ = Spec ev0 ≫ ι₁ ≫ toSpecΓ`!
  have hsame : Spec.map (CommRingCat.ofHom ev0.toRingHom) ≫ ι₀ ≫ (XOver c).left.toSpecΓ =
      Spec.map (CommRingCat.ofHom ev0.toRingHom) ≫ ι₁ ≫ (XOver c).left.toSpecΓ := by
    apply (toSpecEquiv _ _).injective
    ext s
    have hpull : ∀ (b : Bool),
        (toSpecEquiv _ _ (Spec.map (CommRingCat.ofHom ev0.toRingHom) ≫
          invGlueι (RX c) (fX c) (τX c) (hτ := τXHom_invol c) b ≫
            (XOver c).left.toSpecΓ)) s =
        (Scheme.ΓSpecIso (.of ℂ)).inv
          (ev0 ((Scheme.ΓSpecIso (.of (RX c))).hom
            ((invGlueι (RX c) (fX c) (τX c) (hτ := τXHom_invol c) b).appTop s))) := fun b => by
      dsimp only [toSpecEquiv, Equiv.coe_fn_mk]
      have hto : (XOver c).left.toSpecΓ.appTop
          ((Scheme.ΓSpecIso Γ((XOver c).left, ⊤)).inv s) = s := by
        rw [← CommRingCat.comp_apply, Scheme.toSpecΓ_appTop, Iso.inv_hom_id]; rfl
      let ιb := invGlueι (RX c) (fX c) (τX c) (hτ := τXHom_invol c) b
      have hstep : (Spec.map (CommRingCat.ofHom ev0.toRingHom) ≫ ιb ≫
          (XOver c).left.toSpecΓ).appTop ((Scheme.ΓSpecIso Γ((XOver c).left, ⊤)).inv s) =
          (Spec.map (CommRingCat.ofHom ev0.toRingHom)).appTop (ιb.appTop s) := by
        change (Spec.map (CommRingCat.ofHom ev0.toRingHom)).appTop
          (ιb.appTop ((XOver c).left.toSpecΓ.appTop
            ((Scheme.ΓSpecIso Γ((XOver c).left, ⊤)).inv s))) = _
        rw [hto]
      change (Spec.map (CommRingCat.ofHom ev0.toRingHom) ≫ ιb ≫
          (XOver c).left.toSpecΓ).appTop ((Scheme.ΓSpecIso Γ((XOver c).left, ⊤)).inv s) = _
      rw [hstep]
      set u := ιb.appTop s
      have hu : u = (Scheme.ΓSpecIso (.of (RX c))).inv ((Scheme.ΓSpecIso (.of (RX c))).hom u) := by
        rw [← CommRingCat.comp_apply, Iso.hom_inv_id]; rfl
      conv_lhs => rw [hu]
      rw [← CommRingCat.comp_apply, ← Scheme.ΓSpecIso_inv_naturality]; rfl
    rw [hpull false, hpull true]
    congr 1
    set r₀ : RX c := (Scheme.ΓSpecIso (.of (RX c))).hom (ι₀.appTop s)
    set r₁ : RX c := (Scheme.ΓSpecIso (.of (RX c))).hom (ι₁.appTop s)
    have hglue : τX c (algebraMap (RX c) (Localization.Away (fX c)) r₁) =
        algebraMap (RX c) (Localization.Away (fX c)) r₀ := by
      have hcond := congrArg
        (fun h : Spec (.of (Localization.Away (fX c))) ⟶ (XOver c).left =>
          (Scheme.ΓSpecIso (.of (Localization.Away (fX c)))).hom (h.appTop s))
        (invGlue_condition (RX c) (fX c) (τX c) (τXHom_invol c))
      have hnat : ∀ (A B : Type) [CommRing A] [CommRing B] (φ : A →+* B)
          (x : Γ(Spec (.of A), ⊤)),
          (Scheme.ΓSpecIso (.of B)).hom ((Spec.map (CommRingCat.ofHom φ)).appTop x) =
            φ ((Scheme.ΓSpecIso (.of A)).hom x) := fun A B _ _ φ x =>
        congrArg (fun k : Γ(Spec (.of A), ⊤) ⟶ .of B => k x)
          (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom φ))
      change (Scheme.ΓSpecIso (.of (Localization.Away (fX c)))).hom
          ((Spec.map (CommRingCat.ofHom (τX c).toRingHom)).appTop
            ((Spec.map (CommRingCat.ofHom (algebraMap (RX c) (Localization.Away (fX c))))).appTop
              (ι₁.appTop s))) =
        (Scheme.ΓSpecIso (.of (Localization.Away (fX c)))).hom
          ((Spec.map (CommRingCat.ofHom (algebraMap (RX c) (Localization.Away (fX c))))).appTop
            (ι₀.appTop s)) at hcond
      rw [hnat _ _, hnat _ _, hnat _ _] at hcond
      exact hcond
    have hP : τP (algebraMap (Polynomial ℂ) LP (toP r₁)) =
        algebraMap (Polynomial ℂ) LP (toP r₀) := by
      rw [← hintertw r₁, hglue]; dsimp only [locToP]; rw [awayLiftAlg_map]; rfl
    rw [← htoP_eval0 r₀, ← htoP_eval0 r₁]
    exact poly_inv_glue_eval_zero_eq (toP r₀) (toP r₁) τP hτPX hP
  have himg : (XOver c).left.toSpecΓ (ι₀ p0) = (XOver c).left.toSpecΓ (ι₁ p0) :=
    congrArg (fun h : Spec (.of ℂ) ⟶ _ => h pt0) hsame
  exact hne ((XOver c).left.toSpecΓ.isOpenEmbedding.injective himg)

/-! #### 2. The smooth quasi-affine open subvariety `UX c = X c \ Z c` (for `c ≥ 2`) -/

/-- Helper: an open subscheme `O ⊆ Z` that is a finite union of affine basic opens of global
sections of `Z` is compact and quasi-affine. -/
lemma isQuasiAffine_of_finite_iSup_basicOpen {Z : Scheme.{0}} {I : Type} [Finite I]
    (s : I → Γ(Z, ⊤)) (haff : ∀ i, IsAffineOpen (Z.basicOpen (s i))) :
    let O : Z.Opens := ⨆ i, Z.basicOpen (s i)
    CompactSpace O.toScheme ∧ O.toScheme.IsQuasiAffine := by
  intro O
  have hle : ∀ i, Z.basicOpen (s i) ≤ O := fun i => le_iSup (fun j => Z.basicOpen (s j)) i
  have hpre_bo : ∀ i, O.toScheme.basicOpen (O.ι.appTop (s i)) = O.ι ⁻¹ᵁ Z.basicOpen (s i) :=
    fun i => (Scheme.preimage_basicOpen_top O.ι (s i)).symm
  have hbo_aff : ∀ i, IsAffineOpen (O.toScheme.basicOpen (O.ι.appTop (s i))) := fun i => by
    rw [hpre_bo i]
    have himg : O.ι ''ᵁ (O.ι ⁻¹ᵁ Z.basicOpen (s i)) = Z.basicOpen (s i) := by
      ext x; simp only [Scheme.Hom.coe_image, Set.mem_image, SetLike.mem_coe,
        Scheme.Hom.mem_preimage]
      exact ⟨by rintro ⟨y, hy, rfl⟩; exact hy, fun hx => ⟨⟨x, hle i hx⟩, hx, rfl⟩⟩
    have haffi : IsAffineOpen (O.ι ''ᵁ (O.ι ⁻¹ᵁ Z.basicOpen (s i))) := by
      rw [himg]; exact haff i
    exact O.ι.isAffineOpen_iff_of_isOpenImmersion.mp haffi
  have hcovO : ∀ y : O.toScheme, ∃ i, y ∈ O.toScheme.basicOpen (O.ι.appTop (s i)) := fun y => by
    have hy : y.1 ∈ O := y.2
    rw [TopologicalSpace.Opens.mem_iSup] at hy
    obtain ⟨i, hi⟩ := hy
    exact ⟨i, (hpre_bo i).symm ▸ hi⟩
  have hcomp : CompactSpace O.toScheme := by
    refine ⟨?_⟩
    have huniv : (Set.univ : Set O.toScheme) =
        ⋃ i, (O.toScheme.basicOpen (O.ι.appTop (s i)) : Set O.toScheme) := by
      ext y; simp only [Set.mem_univ, Set.mem_iUnion, SetLike.mem_coe, true_iff]
      exact hcovO y
    rw [huniv]
    exact isCompact_iUnion fun i => (hbo_aff i).isCompact
  refine ⟨hcomp, Scheme.IsQuasiAffine.of_forall_exists_mem_basicOpen O.toScheme fun y => ?_⟩
  obtain ⟨i, hi⟩ := hcovO y
  exact ⟨O.ι.appTop (s i), hbo_aff i, hi⟩

noncomputable def secX (c : ℕ) (p : Bool × Fin c) : Γ((XOver c).left, ⊤) :=
  match p.1 with
  | false => invGlueSection (RX c) (fX c) (τX c) (τXHom_invol c)
      (MvPolynomial.X (some p.2)) (fX c * MvPolynomial.X (some p.2)) (by
        change τXHom c (algebraMap (RX c) _ (fX c * MvPolynomial.X (some p.2))) = _
        rw [map_mul, map_mul, τXHom_fX, τXHom_some, map_mul, ← mul_assoc,
          mul_comm (IsLocalization.Away.invSelf (fX c)), IsLocalization.Away.mul_invSelf, one_mul])
  | true => invGlueSection (RX c) (fX c) (τX c) (τXHom_invol c)
      (fX c * MvPolynomial.X (some p.2)) (MvPolynomial.X (some p.2)) (τXHom_some c p.2)

lemma secX_basicOpen_eq (c : ℕ) (b : Bool) (k : Fin c) :
    have : IsOpenImmersion (invGlueι (RX c) (fX c) (τX c) (hτ := τXHom_invol c) b) :=
      invGlueι_isOpenImmersion (RX c) (fX c) (τX c) b
    (XOver c).left.basicOpen (secX c (b, k)) =
      (invGlueι (RX c) (fX c) (τX c) (hτ := τXHom_invol c) b) ''ᵁ
        PrimeSpectrum.basicOpen (MvPolynomial.X (some k)) ∧
    IsAffineOpen ((XOver c).left.basicOpen (secX c (b, k))) := by
  intro _
  cases b
  · exact invGlueSection_basicOpen_false_isAffine (RX c) (fX c) (τX c) (τXHom_invol c) _ _ (by
      change τXHom c (algebraMap (RX c) _ (fX c * MvPolynomial.X (some k))) = _
      rw [map_mul, map_mul, τXHom_fX, τXHom_some, map_mul, ← mul_assoc,
        mul_comm (IsLocalization.Away.invSelf (fX c)), IsLocalization.Away.mul_invSelf, one_mul])
  · exact invGlueSection_basicOpen_true_isAffine (RX c) (fX c) (τX c) (τXHom_invol c) _ _
      (τXHom_some c k)

noncomputable def uxOpen (c : ℕ) : (XOver c).left.Opens :=
  ⨆ p : Bool × Fin c, (XOver c).left.basicOpen (secX c p)

noncomputable def UXOver (c : ℕ) : Over baseC :=
  Over.mk ((uxOpen c).ι ≫ (XOver c).hom)

noncomputable def jUXOver (c : ℕ) : UXOver c ⟶ XOver c :=
  Over.homMk (uxOpen c).ι rfl

lemma UXOver_props (c : ℕ) (hc : 2 ≤ c) :
    IsComplexVariety (UXOver c) ∧ Smooth (UXOver c).hom ∧ (UXOver c).left.IsQuasiAffine := by
  have ⟨hcomp, hqa⟩ := isQuasiAffine_of_finite_iSup_basicOpen (secX c)
    (fun p => (secX_basicOpen_eq c p.1 p.2).2)
  change CompactSpace (UXOver c).left at hcomp
  change (UXOver c).left.IsQuasiAffine at hqa
  have hsep : (UXOver c).left.IsSeparated := inferInstance
  have : IsIntegral (XOver c).left := (XOver_isComplexVariety c).1
  have : Nonempty (uxOpen c : Scheme.{0}) := by
    let k0 : Fin c := ⟨0, by omega⟩
    let ev1 : RX c →ₐ[ℂ] ℂ := MvPolynomial.aeval (fun _ => (1 : ℂ))
    let pt0 : baseC := ⟨⊥, Ideal.isPrime_bot⟩
    let p1 : Spec (.of (RX c)) := Spec.map (CommRingCat.ofHom ev1.toRingHom) pt0
    have hp1 : p1 ∈ PrimeSpectrum.basicOpen (MvPolynomial.X (some k0)) := by
      change ev1 (MvPolynomial.X (some k0)) ∉ pt0.asIdeal
      have : ev1 (MvPolynomial.X (some k0)) = 1 := MvPolynomial.aeval_X _ _
      rw [this]; exact pt0.isPrime.one_notMem
    have hx : invGlueι (RX c) (fX c) (τX c) (hτ := τXHom_invol c) false p1 ∈ uxOpen c := by
      refine TopologicalSpace.Opens.mem_iSup.mpr ⟨(false, k0), ?_⟩
      rw [(secX_basicOpen_eq c false k0).1]
      exact ⟨p1, hp1, rfl⟩
    exact ⟨⟨_, hx⟩⟩
  have : IsOpenImmersion (uxOpen c).ι := inferInstance
  have hint : IsIntegral (uxOpen c : Scheme.{0}) :=
    isIntegral_of_isOpenImmersion (uxOpen c).ι
  have : LocallyOfFiniteType (XOver c).hom := (XOver_isComplexVariety c).2.2.2
  have : Smooth (XOver c).hom := XOver_smooth c
  have hlft : LocallyOfFiniteType (UXOver c).hom :=
    MorphismProperty.comp_mem _ (uxOpen c).ι (XOver c).hom
      (inferInstance : LocallyOfFiniteType (uxOpen c).ι) ‹_›
  have hsm : Smooth (UXOver c).hom :=
    MorphismProperty.comp_mem _ (uxOpen c).ι (XOver c).hom
      (inferInstance : Smooth (uxOpen c).ι) ‹_›
  exact ⟨⟨hint, hsep, hcomp, hlft⟩, hsm, hqa⟩

/-! #### 3. The smooth quasi-affine total space `Y c = X c ×_{ℙ¹} Isom_{det=1}(𝒪², 𝒪(1)⊕𝒪(-1))` -/

abbrev RY (c : ℕ) : Type := MvPolynomial (Option (Fin c)) SL2Ring

noncomputable def fY (c : ℕ) : RY c := MvPolynomial.X none

lemma fY_ne_zero (c : ℕ) : fY c ≠ 0 := MvPolynomial.X_ne_zero none

/-- Diagonal-twist matrix `diag(t, t⁻¹) * M` in `SL₂((RY c)[t⁻¹])`. -/
noncomputable def τYMat (c : ℕ) :
    Matrix.SpecialLinearGroup (Fin 2) (Localization.Away (fY c)) :=
    ⟨!![algebraMap (RY c) (Localization.Away (fY c)) (fY c * MvPolynomial.C (sl2Coord (0, 0))),
        algebraMap (RY c) (Localization.Away (fY c)) (fY c * MvPolynomial.C (sl2Coord (0, 1)));
        IsLocalization.Away.invSelf (fY c) *
          algebraMap (RY c) (Localization.Away (fY c)) (MvPolynomial.C (sl2Coord (1, 0))),
        IsLocalization.Away.invSelf (fY c) *
          algebraMap (RY c) (Localization.Away (fY c)) (MvPolynomial.C (sl2Coord (1, 1)))], by
      rw [Matrix.det_fin_two]
      have htf : algebraMap (RY c) (Localization.Away (fY c)) (fY c) *
          IsLocalization.Away.invSelf (fY c) = 1 := IsLocalization.Away.mul_invSelf (fY c)
      have hdet : algebraMap (RY c) (Localization.Away (fY c))
          (MvPolynomial.C (sl2Coord (0, 0))) *
            algebraMap (RY c) (Localization.Away (fY c)) (MvPolynomial.C (sl2Coord (1, 1))) -
          algebraMap (RY c) (Localization.Away (fY c)) (MvPolynomial.C (sl2Coord (0, 1))) *
            algebraMap (RY c) (Localization.Away (fY c)) (MvPolynomial.C (sl2Coord (1,
              0))) = 1 := by
        have h1 : MvPolynomial.C (sl2Coord (0, 0)) * MvPolynomial.C (sl2Coord (1, 1)) -
            MvPolynomial.C (sl2Coord (0, 1)) * MvPolynomial.C (sl2Coord (1, 0)) = (1 : RY c) := by
          rw [← MvPolynomial.C_mul, ← MvPolynomial.C_mul, ← MvPolynomial.C_sub,
            sl2Coord_det, MvPolynomial.C_1]
        simpa only [map_sub, map_mul, map_one] using
          congrArg (algebraMap (RY c) (Localization.Away (fY c))) h1
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, map_mul]
      linear_combination
        (algebraMap (RY c) (Localization.Away (fY c)) (MvPolynomial.C (sl2Coord (0, 0))) *
            algebraMap (RY c) (Localization.Away (fY c)) (MvPolynomial.C (sl2Coord (1, 1))) -
          algebraMap (RY c) (Localization.Away (fY c)) (MvPolynomial.C (sl2Coord (0, 1))) *
            algebraMap (RY c) (Localization.Away (fY c)) (MvPolynomial.C (sl2Coord (1, 0)))) *
          htf + hdet⟩

/-- Left multiplication of `SL₂` coordinates by `diag(t, t⁻¹)` in `(RY c)[t⁻¹]`. -/
noncomputable def τYCoeff (c : ℕ) : SL2Ring →ₐ[ℂ] Localization.Away (fY c) :=
  (sl2AlgHomEquiv (Localization.Away (fY c))).symm (τYMat c)

noncomputable def τYBase (c : ℕ) : RY c →ₐ[ℂ] Localization.Away (fY c) :=
  { toRingHom := MvPolynomial.eval₂Hom (τYCoeff c).toRingHom fun
      | none => IsLocalization.Away.invSelf (fY c)
      | some k => algebraMap (RY c) (Localization.Away (fY c)) (fY c * MvPolynomial.X (some k))
    commutes' := fun a => by
      change MvPolynomial.eval₂ (τYCoeff c).toRingHom _ (MvPolynomial.C (algebraMap ℂ SL2Ring a)) =
        _
      rw [MvPolynomial.eval₂_C]; exact (τYCoeff c).commutes a }

noncomputable def τYHom (c : ℕ) :
    Localization.Away (fY c) →ₐ[ℂ] Localization.Away (fY c) :=
  awayLiftAlg (fY c) (τYBase c) (by
    change IsUnit (MvPolynomial.eval₂ _ _ (MvPolynomial.X (none : Option (Fin c))))
    rw [MvPolynomial.eval₂_X]
    exact IsUnit.of_mul_eq_one_right _ (IsLocalization.Away.mul_invSelf (fY c)))

lemma τYHom_fY (c : ℕ) :
    τYHom c (algebraMap (RY c) (Localization.Away (fY c)) (fY c)) =
      IsLocalization.Away.invSelf (fY c) :=
  (awayLiftAlg_map (fY c) _ _ (fY c)).trans (MvPolynomial.eval₂_X _ _ none)

lemma τYHom_invSelf (c : ℕ) :
    τYHom c (IsLocalization.Away.invSelf (fY c)) = algebraMap (RY c) _ (fY c) := by
  have h1 : τYHom c (algebraMap (RY c) _ (fY c)) *
      τYHom c (IsLocalization.Away.invSelf (fY c)) = 1 := by
    rw [← map_mul, IsLocalization.Away.mul_invSelf, map_one]
  rw [τYHom_fY] at h1
  calc
    τYHom c (IsLocalization.Away.invSelf (fY c))
      = (algebraMap (RY c) _ (fY c) * IsLocalization.Away.invSelf (fY c)) *
          τYHom c (IsLocalization.Away.invSelf (fY c)) := by
          rw [IsLocalization.Away.mul_invSelf, one_mul]
    _ = algebraMap (RY c) _ (fY c) := by rw [mul_assoc, h1, mul_one]

lemma τYHom_some (c : ℕ) (k : Fin c) :
    τYHom c (algebraMap (RY c) (Localization.Away (fY c)) (MvPolynomial.X (some k))) =
      algebraMap (RY c) (Localization.Away (fY c)) (fY c * MvPolynomial.X (some k)) :=
  (awayLiftAlg_map (fY c) _ _ (MvPolynomial.X (some k))).trans (MvPolynomial.eval₂_X _ _ (some k))

lemma τYHom_C (c : ℕ) (r : SL2Ring) :
    τYHom c (algebraMap (RY c) (Localization.Away (fY c)) (MvPolynomial.C r)) = τYCoeff c r :=
  (awayLiftAlg_map (fY c) _ _ (MvPolynomial.C r)).trans (MvPolynomial.eval₂_C _ _ r)

lemma τYHom_coord0 (c : ℕ) (j : Fin 2) :
    τYHom c (algebraMap (RY c) _ (MvPolynomial.C (sl2Coord (0, j)))) =
      algebraMap (RY c) _ (fY c * MvPolynomial.C (sl2Coord (0, j))) := by
  rw [τYHom_C]
  have := sl2AlgHomEquiv_symm_coord (τYMat c) 0 j
  change τYCoeff c (sl2Coord (0, j)) = (τYMat c).1 0 j at this
  rw [this]; fin_cases j <;> rfl

lemma τYHom_coord1 (c : ℕ) (j : Fin 2) :
    τYHom c (algebraMap (RY c) _ (MvPolynomial.C (sl2Coord (1, j)))) =
      IsLocalization.Away.invSelf (fY c) *
        algebraMap (RY c) _ (MvPolynomial.C (sl2Coord (1, j))) := by
  rw [τYHom_C]
  have := sl2AlgHomEquiv_symm_coord (τYMat c) 1 j
  change τYCoeff c (sl2Coord (1, j)) = (τYMat c).1 1 j at this
  rw [this]; fin_cases j <;> rfl

lemma τYHom_invol (c : ℕ) (z : Localization.Away (fY c)) : τYHom c (τYHom c z) = z := by
  have htf : IsLocalization.Away.invSelf (fY c) *
      algebraMap (RY c) (Localization.Away (fY c)) (fY c) = 1 := by
    rw [mul_comm]; exact IsLocalization.Away.mul_invSelf (fY c)
  have hC : ∀ r : SL2Ring,
      τYHom c (τYHom c (algebraMap (RY c) _ (MvPolynomial.C r))) =
        algebraMap (RY c) _ (MvPolynomial.C r) := by
    let lhs : SL2Ring →ₐ[ℂ] Localization.Away (fY c) :=
      ((τYHom c).comp (τYHom c)).comp
        ((IsScalarTower.toAlgHom ℂ (RY c) _).comp (IsScalarTower.toAlgHom ℂ SL2Ring (RY c)))
    let rhs : SL2Ring →ₐ[ℂ] Localization.Away (fY c) :=
      (IsScalarTower.toAlgHom ℂ (RY c) _).comp (IsScalarTower.toAlgHom ℂ SL2Ring (RY c))
    suffices lhs = rhs from AlgHom.congr_fun this
    apply (sl2AlgHomEquiv _).injective; ext i j
    change τYHom c (τYHom c (algebraMap (RY c) _ (MvPolynomial.C (sl2Coord (i, j))))) =
      algebraMap (RY c) _ (MvPolynomial.C (sl2Coord (i, j)))
    fin_cases i
    · simp only [Fin.zero_eta]
      rw [τYHom_coord0, map_mul, map_mul, τYHom_fY, τYHom_coord0, map_mul, ← mul_assoc, htf,
        one_mul]
    · simp only [Fin.mk_one]
      rw [τYHom_coord1, map_mul, τYHom_invSelf, τYHom_coord1, ← mul_assoc,
        IsLocalization.Away.mul_invSelf, one_mul]
  have hcomp : (τYHom c).comp (τYHom c) = AlgHom.id ℂ _ := by
    apply away_algHom_ext (fY c); intro p
    change τYHom c (τYHom c (algebraMap (RY c) _ p)) = algebraMap (RY c) _ p
    induction p using MvPolynomial.induction_on with
    | C r => exact hC r
    | add p₁ p₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | mul_X p v hp =>
      simp only [map_mul, hp]; congr 1
      cases v
      · change τYHom c (τYHom c (algebraMap (RY c) _ (fY c))) = algebraMap (RY c) _ (fY c)
        rw [τYHom_fY, τYHom_invSelf]
      · rename_i k
        rw [τYHom_some, map_mul, map_mul, τYHom_fY, τYHom_some, map_mul, ← mul_assoc, htf, one_mul]
  exact AlgHom.congr_fun hcomp z

noncomputable def τY (c : ℕ) : Localization.Away (fY c) ≃ₐ[ℂ] Localization.Away (fY c) :=
  AlgEquiv.ofAlgHom (τYHom c) (τYHom c)
    (AlgHom.ext (τYHom_invol c)) (AlgHom.ext (τYHom_invol c))

noncomputable def YOver (c : ℕ) : Over baseC :=
  invGluedOver (RY c) (fY c) (τY c) (τYHom_invol c)

/-- The 4 global regular functions `(x₀₀, t x₀₀), (x₀₁, t x₀₁), (t x₀₀, x₀₀), (t x₀₁, x₀₁)` on
`YOver c` whose affine basic opens cover `YOver c`. -/
noncomputable def secY (c : ℕ) (p : Bool × Fin 2) : Γ((YOver c).left, ⊤) :=
  match p.1 with
  | false => invGlueSection (RY c) (fY c) (τY c) (τYHom_invol c)
      (MvPolynomial.C (sl2Coord (0, p.2))) (fY c * MvPolynomial.C (sl2Coord (0, p.2))) (by
        change τYHom c (algebraMap (RY c) _ (fY c * MvPolynomial.C (sl2Coord (0, p.2)))) = _
        rw [map_mul, map_mul, τYHom_fY, τYHom_coord0, map_mul, ← mul_assoc,
          mul_comm (IsLocalization.Away.invSelf (fY c)), IsLocalization.Away.mul_invSelf, one_mul])
  | true => invGlueSection (RY c) (fY c) (τY c) (τYHom_invol c)
      (fY c * MvPolynomial.C (sl2Coord (0, p.2))) (MvPolynomial.C (sl2Coord (0, p.2)))
      (τYHom_coord0 c p.2)

lemma secY_basicOpen_eq (c : ℕ) (b : Bool) (j : Fin 2) :
    have : IsOpenImmersion (invGlueι (RY c) (fY c) (τY c) (hτ := τYHom_invol c) b) :=
      invGlueι_isOpenImmersion (RY c) (fY c) (τY c) b
    (YOver c).left.basicOpen (secY c (b, j)) =
      (invGlueι (RY c) (fY c) (τY c) (hτ := τYHom_invol c) b) ''ᵁ
        PrimeSpectrum.basicOpen (MvPolynomial.C (sl2Coord (0, j))) ∧
    IsAffineOpen ((YOver c).left.basicOpen (secY c (b, j))) := by
  intro _
  cases b
  · exact invGlueSection_basicOpen_false_isAffine (RY c) (fY c) (τY c) (τYHom_invol c) _ _ (by
      change τYHom c (algebraMap (RY c) _ (fY c * MvPolynomial.C (sl2Coord (0, j)))) = _
      rw [map_mul, map_mul, τYHom_fY, τYHom_coord0, map_mul, ← mul_assoc,
        mul_comm (IsLocalization.Away.invSelf (fY c)), IsLocalization.Away.mul_invSelf, one_mul])
  · exact invGlueSection_basicOpen_true_isAffine (RY c) (fY c) (τY c) (τYHom_invol c) _ _
      (τYHom_coord0 c j)

lemma secY_iSup_eq_top (c : ℕ) :
    (⨆ p : Bool × Fin 2, (YOver c).left.basicOpen (secY c p)) = ⊤ := by
  rw [eq_top_iff]; intro y _
  rw [TopologicalSpace.Opens.mem_iSup]
  obtain ⟨b, q, rfl⟩ := (invGlueData (RY c) (fY c) (τY c) (τYHom_invol c)).ι_jointly_surjective y
  have hnotboth : ¬ (MvPolynomial.C (sl2Coord (0, 0)) ∈ q.asIdeal ∧
      MvPolynomial.C (sl2Coord (0, 1)) ∈ q.asIdeal) := by
    rintro ⟨h0, h1⟩
    have hdet : (1 : RY c) =
        MvPolynomial.C (sl2Coord (0, 0)) * MvPolynomial.C (sl2Coord (1, 1)) -
          MvPolynomial.C (sl2Coord (0, 1)) * MvPolynomial.C (sl2Coord (1, 0)) := by
      rw [← MvPolynomial.C_mul, ← MvPolynomial.C_mul, ← MvPolynomial.C_sub,
        sl2Coord_det, MvPolynomial.C_1]
    have h1mem : (1 : RY c) ∈ q.asIdeal := by
      rw [hdet]
      exact q.asIdeal.sub_mem (q.asIdeal.mul_mem_right _ h0) (q.asIdeal.mul_mem_right _ h1)
    exact q.isPrime.one_notMem h1mem
  by_cases h0 : MvPolynomial.C (sl2Coord (0, 0)) ∈ q.asIdeal
  · have h1 : MvPolynomial.C (sl2Coord (0, 1)) ∉ q.asIdeal := fun h => hnotboth ⟨h0, h⟩
    refine ⟨(b, 1), ?_⟩
    rw [(secY_basicOpen_eq c b 1).1]; exact ⟨q, h1, rfl⟩
  · refine ⟨(b, 0), ?_⟩
    rw [(secY_basicOpen_eq c b 0).1]; exact ⟨q, h0, rfl⟩

lemma YOver_isQuasiAffine (c : ℕ) : (YOver c).left.IsQuasiAffine := by
  have : CompactSpace (YOver c).left :=
    invGlued_compact (RY c) (fY c) (τY c) (τYHom_invol c)
  refine Scheme.IsQuasiAffine.of_forall_exists_mem_basicOpen (YOver c).left fun y => ?_
  have hy : y ∈ ⨆ p : Bool × Fin 2, (YOver c).left.basicOpen (secY c p) :=
    (secY_iSup_eq_top c).symm ▸ trivial
  rw [TopologicalSpace.Opens.mem_iSup] at hy
  obtain ⟨p, hp⟩ := hy
  exact ⟨secY c p, (secY_basicOpen_eq c p.1 p.2).2, hp⟩

lemma YOver_smooth (c : ℕ) : Smooth (YOver c).hom := by
  refine invGlued_smooth (RY c) (fY c) (τY c) (τYHom_invol c) ?_
  have h1 : Smooth sl2Over.hom := inferInstance
  have h2 : Smooth (Spec.map (CommRingCat.ofHom (R := SL2Ring) (S := RY c)
      (algebraMap SL2Ring (RY c)))) := by
    rw [HasRingHomProperty.Spec_iff (P := @Smooth.{0}), CommRingCat.hom_ofHom,
      RingHom.smooth_algebraMap]
    exact (⟨inferInstance, inferInstance⟩ : Algebra.Smooth SL2Ring (RY c))
  have hcomp : Spec.map (CommRingCat.ofHom (R := ℂ) (S := RY c) (algebraMap ℂ (RY c))) =
      Spec.map (CommRingCat.ofHom (R := SL2Ring) (S := RY c)
        (algebraMap SL2Ring (RY c))) ≫ sl2Over.hom := by
    change Spec.map _ = Spec.map _ ≫ Spec.map _
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (IsScalarTower.algebraMap_eq ℂ SL2Ring (RY c)))
  rw [hcomp]
  exact MorphismProperty.comp_mem _ _ _ h2 h1

lemma YOver_isComplexVariety (c : ℕ) : IsComplexVariety (YOver c) := by
  have : (YOver c).left.IsQuasiAffine := YOver_isQuasiAffine c
  have hft1 : Algebra.FiniteType ℂ SL2Ring :=
    Algebra.FiniteType.of_surjective
      (Ideal.Quotient.mkₐ ℂ sl2Ideal) Ideal.Quotient.mk_surjective
  have : Algebra.FiniteType ℂ (RY c) :=
    Algebra.FiniteType.trans hft1 inferInstance
  exact ⟨invGlued_isIntegral (RY c) (fY c) (τY c) (τYHom_invol c) (fY_ne_zero c),
    inferInstance,
    invGlued_compact (RY c) (fY c) (τY c) (τYHom_invol c),
    invGlued_locallyOfFiniteType (RY c) (fY c) (τY c) (τYHom_invol c)⟩

/-! #### 4. Projection `πOver c : YOver c ⟶ XOver c`, left `SL₂`-action, and local triviality -/

noncomputable def inlXY (c : ℕ) : RX c →ₐ[ℂ] RY c :=
  { toRingHom := MvPolynomial.map (algebraMap ℂ SL2Ring)
    commutes' := fun a => MvPolynomial.map_C (algebraMap ℂ SL2Ring) a }

lemma inlXY_fX (c : ℕ) : inlXY c (fX c) = fY c := MvPolynomial.map_X _ none

lemma inlXY_intertwine (c : ℕ) (r : RX c) :
    τY c (algebraMap (RY c) (Localization.Away (fY c)) (inlXY c r)) =
      awayLiftAlg (fX c)
        ((IsScalarTower.toAlgHom ℂ (RY c) (Localization.Away (fY c))).comp (inlXY c))
        (by
          change IsUnit (algebraMap (RY c) (Localization.Away (fY c)) (inlXY c (fX c)))
          rw [inlXY_fX]; exact IsLocalization.Away.algebraMap_isUnit (fY c))
        (τX c (algebraMap (RX c) (Localization.Away (fX c)) r)) := by
  let locInl := awayLiftAlg (fX c)
    ((IsScalarTower.toAlgHom ℂ (RY c) (Localization.Away (fY c))).comp (inlXY c)) (by
      change IsUnit (algebraMap (RY c) (Localization.Away (fY c)) (inlXY c (fX c)))
      rw [inlXY_fX]; exact IsLocalization.Away.algebraMap_isUnit (fY c))
  have halg : (τYHom c).comp ((IsScalarTower.toAlgHom ℂ (RY c) _).comp (inlXY c)) =
      locInl.comp ((τXHom c).comp (IsScalarTower.toAlgHom ℂ (RX c) _)) := by
    apply MvPolynomial.algHom_ext; intro v; cases v
    · simp only [AlgHom.comp_apply, IsScalarTower.toAlgHom_apply ℂ]
      change τYHom c (algebraMap (RY c) _ (inlXY c (fX c))) =
        locInl (τXHom c (algebraMap (RX c) _ (fX c)))
      rw [inlXY_fX, τYHom_fY, τXHom_fX]
      have hmul : algebraMap (RY c) _ (fY c) * locInl (IsLocalization.Away.invSelf (fX c)) = 1 := by
        have : algebraMap (RY c) _ (fY c) = locInl (algebraMap (RX c) _ (fX c)) := by
          dsimp only [locInl]; rw [awayLiftAlg_map]; simp [inlXY_fX]
        rw [this, ← map_mul, IsLocalization.Away.mul_invSelf, map_one]
      symm
      calc
        locInl (IsLocalization.Away.invSelf (fX c))
          = (IsLocalization.Away.invSelf (fY c) * algebraMap (RY c) _ (fY c)) *
              locInl (IsLocalization.Away.invSelf (fX c)) := by
              rw [mul_comm (IsLocalization.Away.invSelf _),
                IsLocalization.Away.mul_invSelf, one_mul]
        _ = IsLocalization.Away.invSelf (fY c) := by rw [mul_assoc, hmul, mul_one]
    · rename_i k
      simp only [AlgHom.comp_apply, IsScalarTower.toAlgHom_apply ℂ]
      have hX : inlXY c (MvPolynomial.X (some k)) = MvPolynomial.X (some k) :=
        MvPolynomial.map_X _ (some k)
      rw [hX, τYHom_some, τXHom_some]
      dsimp only [locInl]; rw [awayLiftAlg_map]
      simp only [AlgHom.comp_apply, IsScalarTower.toAlgHom_apply ℂ, map_mul, inlXY_fX, hX]
  exact AlgHom.congr_fun halg r

noncomputable def πOver (c : ℕ) : YOver c ⟶ XOver c :=
  invGlueOverMap (fX c) (fY c) (τX c) (τXHom_invol c) (τY c) (τYHom_invol c)
    (inlXY c) (inlXY_fX c) (inlXY_intertwine c)

/-- Chart object `Spec (RX c)` over `baseC`. -/
noncomputable def uxChart (c : ℕ) : Over baseC :=
  Over.mk (Spec.map (CommRingCat.ofHom (R := ℂ) (S := RX c) (algebraMap ℂ (RX c))))

/-- Chart object `Spec (RY c)` over `baseC`. -/
noncomputable def uyChart (c : ℕ) : Over baseC :=
  Over.mk (Spec.map (CommRingCat.ofHom (R := ℂ) (S := RY c) (algebraMap ℂ (RY c))))

noncomputable def ryToTensorFwd (c : ℕ) : RY c →ₐ[ℂ] RX c ⊗[ℂ] SL2Ring where
  toRingHom := MvPolynomial.eval₂Hom
    (Algebra.TensorProduct.includeRight (R := ℂ) (A := RX c) (B := SL2Ring)).toRingHom
    (fun v : Option (Fin c) => (MvPolynomial.X v : RX c) ⊗ₜ[ℂ] (1 : SL2Ring))
  commutes' a := by
    have h1 : MvPolynomial.eval₂
        (Algebra.TensorProduct.includeRight (R := ℂ) (A := RX c) (B := SL2Ring)).toRingHom
        (fun v : Option (Fin c) => (MvPolynomial.X v : RX c) ⊗ₜ[ℂ] (1 : SL2Ring))
        (MvPolynomial.C (algebraMap ℂ SL2Ring a)) =
        (1 : RX c) ⊗ₜ[ℂ] (algebraMap ℂ SL2Ring a) := MvPolynomial.eval₂_C _ _ _
    have h2 : (1 : RX c) ⊗ₜ[ℂ] (algebraMap ℂ SL2Ring a) =
        algebraMap ℂ (RX c ⊗[ℂ] SL2Ring) a :=
      (Algebra.TensorProduct.includeRight (R := ℂ) (A := RX c) (B := SL2Ring)).commutes a
    exact h1.trans h2

noncomputable def ryToTensorBwd (c : ℕ) : RX c ⊗[ℂ] SL2Ring →ₐ[ℂ] RY c :=
  Algebra.TensorProduct.lift (inlXY c) (IsScalarTower.toAlgHom ℂ SL2Ring (RY c))
    (fun _ _ => mul_comm _ _)

/-- Canonical `ℂ`-algebra isomorphism `RY c ≃ₐ[ℂ] RX c ⊗[ℂ] SL2Ring`. -/
noncomputable def ryToTensor (c : ℕ) : RY c ≃ₐ[ℂ] RX c ⊗[ℂ] SL2Ring :=
  AlgEquiv.ofAlgHom (ryToTensorFwd c) (ryToTensorBwd c)
    (by
      apply Algebra.TensorProduct.ext
      · apply MvPolynomial.algHom_ext; intro v
        simp only [AlgHom.comp_apply, AlgHom.id_apply, Algebra.TensorProduct.includeLeft_apply]
        have hbt : ryToTensorBwd c ((MvPolynomial.X v : RX c) ⊗ₜ[ℂ] (1 : SL2Ring)) =
            MvPolynomial.X v :=
          (Algebra.TensorProduct.lift_tmul _ _ _ (MvPolynomial.X v) 1).trans
            (by rw [map_one, mul_one]; exact MvPolynomial.map_X _ v)
        rw [hbt]; exact MvPolynomial.eval₂_X _ _ v
      · apply AlgHom.ext; intro r
        change ryToTensorFwd c (ryToTensorBwd c ((1 : RX c) ⊗ₜ[ℂ] r)) = (1 : RX c) ⊗ₜ[ℂ] r
        have hbt : ryToTensorBwd c ((1 : RX c) ⊗ₜ[ℂ] r) = MvPolynomial.C r :=
          (Algebra.TensorProduct.lift_tmul _ _ _ 1 r).trans (by rw [map_one, one_mul]; rfl)
        rw [hbt]; exact MvPolynomial.eval₂_C _ _ r)
    (by
      apply AlgHom.ext; intro p
      change ryToTensorBwd c (ryToTensorFwd c p) = p
      induction p using MvPolynomial.induction_on with
      | C r =>
        have hC : ryToTensorFwd c (MvPolynomial.C r) = (1 : RX c) ⊗ₜ[ℂ] r :=
          MvPolynomial.eval₂_C _ _ r
        rw [hC]; exact (Algebra.TensorProduct.lift_tmul _ _ _ 1 r).trans
          (by rw [map_one, one_mul]; rfl)
      | add p₁ p₂ h₁ h₂ => simp only [map_add, h₁, h₂]
      | mul_X p v hp =>
        have hX : ryToTensorFwd c (MvPolynomial.X v) =
            (MvPolynomial.X v : RX c) ⊗ₜ[ℂ] (1 : SL2Ring) := MvPolynomial.eval₂_X _ _ v
        rw [map_mul, map_mul, hp, hX]; congr 1
        exact (Algebra.TensorProduct.lift_tmul _ _ _ (MvPolynomial.X v) 1).trans
          (by rw [map_one, mul_one]; exact MvPolynomial.map_X _ v))

lemma ryToTensor_symm_tmul (c : ℕ) (x : RX c) (s : SL2Ring) :
    (ryToTensor c).symm (x ⊗ₜ[ℂ] s) = inlXY c x * MvPolynomial.C s :=
  Algebra.TensorProduct.lift_tmul (inlXY c) (IsScalarTower.toAlgHom ℂ SL2Ring (RY c))
    (fun _ _ => mul_comm _ _) x s

/-- Canonical isomorphism `uyChart c ≅ uxChart c ⊗ sl2Over` in `Over baseC`. -/
noncomputable def uyChartIso (c : ℕ) : uyChart c ≅ uxChart c ⊗ sl2Over := by
  let eScheme : (uyChart c).left ≅ (uxChart c ⊗ sl2Over).left :=
    specIsoOfRingEquiv (ryToTensor c).symm.toRingEquiv ≪≫
      (pullbackSpecIso ℂ (RX c) SL2Ring).symm
  have hfst : eScheme.hom ≫ (fst (uxChart c) sl2Over).left =
      Spec.map (CommRingCat.ofHom (R := RX c) (S := RY c) (inlXY c).toRingHom) := by
    have h1 : eScheme.hom ≫ (fst (uxChart c) sl2Over).left =
        Spec.map (CommRingCat.ofHom (ryToTensor c).symm.toRingEquiv.toRingHom) ≫
          ((pullbackSpecIso ℂ (RX c) SL2Ring).inv ≫
            pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap ℂ (RX c))))
              (Spec.map (CommRingCat.ofHom (algebraMap ℂ SL2Ring)))) := Category.assoc _ _ _
    rw [h1, pullbackSpecIso_inv_fst, ← Spec.map_comp]
    refine congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun r => ?_))
    change (ryToTensor c).symm (r ⊗ₜ[ℂ] 1) = inlXY c r
    rw [ryToTensor_symm_tmul, map_one, mul_one]
  refine Over.isoMk eScheme ?_
  change eScheme.hom ≫ (fst (uxChart c) sl2Over).left ≫ (uxChart c).hom = (uyChart c).hom
  rw [← Category.assoc, hfst]
  change Spec.map (CommRingCat.ofHom (R := RX c) (S := RY c) (inlXY c).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (R := ℂ) (S := RX c) (algebraMap ℂ (RX c))) =
    Spec.map (CommRingCat.ofHom (R := ℂ) (S := RY c) (algebraMap ℂ (RY c)))
  rw [← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext (inlXY c).commutes))

lemma uyChartIso_hom_fst (c : ℕ) :
    ((uyChartIso c).hom ≫ fst (uxChart c) sl2Over).left =
      Spec.map (CommRingCat.ofHom (R := RX c) (S := RY c) (inlXY c).toRingHom) := by
  have h1 : ((uyChartIso c).hom ≫ fst (uxChart c) sl2Over).left =
      Spec.map (CommRingCat.ofHom (ryToTensor c).symm.toRingEquiv.toRingHom) ≫
        ((pullbackSpecIso ℂ (RX c) SL2Ring).inv ≫
          pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap ℂ (RX c))))
            (Spec.map (CommRingCat.ofHom (algebraMap ℂ SL2Ring)))) := Category.assoc _ _ _
  rw [h1, pullbackSpecIso_inv_fst, ← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun r => by
    change (ryToTensor c).symm (r ⊗ₜ[ℂ] 1) = inlXY c r
    rw [ryToTensor_symm_tmul, map_one, mul_one]))

lemma uyChartIso_hom_snd (c : ℕ) :
    ((uyChartIso c).hom ≫ snd (uxChart c) sl2Over).left =
      Spec.map (CommRingCat.ofHom (R := SL2Ring) (S := RY c)
        (MvPolynomial.C (R := SL2Ring) (σ := Option (Fin c)))) := by
  have h1 : ((uyChartIso c).hom ≫ snd (uxChart c) sl2Over).left =
      Spec.map (CommRingCat.ofHom (ryToTensor c).symm.toRingEquiv.toRingHom) ≫
        ((pullbackSpecIso ℂ (RX c) SL2Ring).inv ≫
          pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap ℂ (RX c))))
            (Spec.map (CommRingCat.ofHom (algebraMap ℂ SL2Ring)))) := Category.assoc _ _ _
  rw [h1, pullbackSpecIso_inv_snd, ← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun r => by
    change (ryToTensor c).symm (1 ⊗ₜ[ℂ] r) = MvPolynomial.C r
    rw [ryToTensor_symm_tmul, map_one, one_mul]))

/-- Functor-of-points characterization of `T ⟶ uyChart c`: a tuple of coordinates
`Option (Fin c) → Γ(T.left, ⊤)` together with a matrix in `SL₂(Γ(T.left, ⊤))`. -/
private lemma appTop_comp_apply {A B C : Scheme.{0}} (f : A ⟶ B) (g : B ⟶ C)
    (s : Γ(C, ⊤)) : (f ≫ g).appTop.hom s = f.appTop.hom (g.appTop.hom s) := by
  rw [Scheme.Hom.comp_appTop f g]; rfl

private lemma over_appTop_comp {A B C : Over baseC} (f : A ⟶ B) (g : B ⟶ C)
    (s : Γ(C.left, ⊤)) : (f ≫ g).left.appTop.hom s = f.left.appTop.hom (g.left.appTop.hom s) :=
  appTop_comp_apply f.left g.left s

private lemma over_appTop_congr {A B : Over baseC} {f g : A ⟶ B} (h : f = g)
    (s : Γ(B.left, ⊤)) : f.left.appTop.hom s = g.left.appTop.hom s := by
  subst h; rfl

private lemma spec_appTop_inv' {A B : CommRingCat.{0}} (f : A ⟶ B) (a : A) :
    (Spec.map f).appTop.hom ((Scheme.ΓSpecIso A).inv.hom a) =
      (Scheme.ΓSpecIso B).inv.hom (f.hom a) :=
  congrArg (fun m : A ⟶ Γ(Spec B, ⊤) => m.hom a) (Scheme.ΓSpecIso_inv_naturality f).symm

private lemma comp_spec_appTop' {Z : Scheme.{0}} {A B : CommRingCat.{0}}
    {f : A ⟶ B} (u : Z ⟶ Spec B) (k : Z ⟶ Spec A)
    (hk : k = u ≫ Spec.map f) (a : A) :
    k.appTop.hom ((Scheme.ΓSpecIso A).inv.hom a) =
      u.appTop.hom ((Scheme.ΓSpecIso B).inv.hom (f.hom a)) := by
  subst hk
  exact (appTop_comp_apply u (Spec.map f) _).trans
    (congrArg u.appTop.hom (spec_appTop_inv' f a))

private lemma mul_smul_chart_eq {G U Y : Over baseC} [MonObj G]
    (iU : U ⟶ Y) (aU : G ⊗ U ⟶ U) (aY : G ⊗ Y ⟶ Y) (hw : (G ◁ iU) ≫ aY = aU ≫ iU) :
    (((G ⊗ G) ◁ iU) ≫ (μ[G] ▷ Y) ≫ aY =
      (lift (lift (fst (G ⊗ G) U ≫ fst G G) (fst (G ⊗ G) U ≫ snd G G) ≫ μ[G])
        (snd (G ⊗ G) U) ≫ aU) ≫ iU) ∧
    (((G ⊗ G) ◁ iU) ≫ (α_ G G Y).hom ≫ (G ◁ aY) ≫ aY =
      (lift (fst (G ⊗ G) U ≫ fst G G)
        (lift (fst (G ⊗ G) U ≫ snd G G) (snd (G ⊗ G) U) ≫ aU) ≫ aU) ≫ iU) := by
  let g1 : (G ⊗ G) ⊗ U ⟶ G := fst (G ⊗ G) U ≫ fst G G
  let g2 : (G ⊗ G) ⊗ U ⟶ G := fst (G ⊗ G) U ≫ snd G G
  let u0 : (G ⊗ G) ⊗ U ⟶ U := snd (G ⊗ G) U
  refine ⟨?_, ?_⟩
  · have h0 : ((G ⊗ G) ◁ iU) ≫ (μ[G] ▷ Y) = lift (lift g1 g2 ≫ μ[G]) u0 ≫ (G ◁ iU) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp only [Category.assoc, whiskerRight_fst, lift_fst, whiskerLeft_fst]
        rw [← Category.assoc ((G ⊗ G) ◁ iU) (fst (G ⊗ G) Y) μ[G]]
        refine congrArg (· ≫ μ[G]) ?_
        apply CartesianMonoidalCategory.hom_ext <;> simp [g1, g2]
      · simp [u0]
    rw [← Category.assoc, h0, Category.assoc, hw, Category.assoc]
  · have h1 : ((G ⊗ G) ◁ iU) ≫ (α_ G G Y).hom = lift g1 (lift g2 u0 ≫ (G ◁ iU)) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [g1]
      · apply CartesianMonoidalCategory.hom_ext <;> simp [g2, u0]
    have h2 : lift g1 (lift g2 u0 ≫ (G ◁ iU)) ≫ (G ◁ aY) =
        lift g1 (lift g2 u0 ≫ aU) ≫ (G ◁ iU) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · simp only [Category.assoc, whiskerLeft_snd, lift_snd_assoc, hw]
    rw [← Category.assoc, h1, Category.assoc, ← Category.assoc _ (G ◁ aY), h2,
      Category.assoc, hw, ← Category.assoc]

lemma uyChart_hom_ext {c : ℕ} {T : Over baseC} (u₁ u₂ : T ⟶ uyChart c)
    (hv : ∀ v : Option (Fin c),
      u₁.left.appTop.hom ((Scheme.ΓSpecIso (.of (RY c))).inv.hom (MvPolynomial.X v)) =
        u₂.left.appTop.hom ((Scheme.ΓSpecIso (.of (RY c))).inv.hom (MvPolynomial.X v)))
    (hm : sl2HomEquiv T (u₁ ≫ (uyChartIso c).hom ≫ snd (uxChart c) sl2Over) =
        sl2HomEquiv T (u₂ ≫ (uyChartIso c).hom ≫ snd (uxChart c) sl2Over)) :
    u₁ = u₂ := by
  rw [← cancel_mono (uyChartIso c).hom]
  apply CartesianMonoidalCategory.hom_ext
  · ext1
    apply (toSpecEquiv T.left (.of (RX c))).injective
    apply CommRingCat.hom_ext; apply RingHom.ext; intro p
    let φ₁ : RX c →+* Γ(T.left, ⊤) :=
      (toSpecEquiv T.left (.of (RX c))
        (u₁ ≫ (uyChartIso c).hom ≫ fst (uxChart c) sl2Over).left).hom
    let φ₂ : RX c →+* Γ(T.left, ⊤) :=
      (toSpecEquiv T.left (.of (RX c))
        (u₂ ≫ (uyChartIso c).hom ≫ fst (uxChart c) sl2Over).left).hom
    change φ₁ p = φ₂ p
    have hcalc : ∀ (u : T ⟶ uyChart c) (v : Option (Fin c)),
        (toSpecEquiv T.left (.of (RX c))
            (u ≫ (uyChartIso c).hom ≫ fst (uxChart c) sl2Over).left).hom (MvPolynomial.X v) =
          u.left.appTop.hom ((Scheme.ΓSpecIso (.of (RY c))).inv.hom (MvPolynomial.X v)) :=
      fun u v =>
        (comp_spec_appTop' u.left (u ≫ (uyChartIso c).hom ≫ fst (uxChart c) sl2Over).left
          (congrArg (u.left ≫ ·) (uyChartIso_hom_fst c)) (MvPolynomial.X v)).trans
          (congrArg (fun r => u.left.appTop.hom ((Scheme.ΓSpecIso (.of (RY c))).inv.hom r))
            (MvPolynomial.map_X (algebraMap ℂ SL2Ring) v))
    have hc : ∀ (u : T ⟶ uyChart c) (a : ℂ),
        (toSpecEquiv T.left (.of (RX c))
            (u ≫ (uyChartIso c).hom ≫ fst (uxChart c) sl2Over).left).hom (MvPolynomial.C a) =
          T.hom.appTop.hom ((Scheme.ΓSpecIso (.of ℂ)).inv.hom a) := fun u a =>
      (comp_spec_appTop' (u ≫ (uyChartIso c).hom ≫ fst (uxChart c) sl2Over).left T.hom
        (u ≫ (uyChartIso c).hom ≫ fst (uxChart c) sl2Over).w.symm a).symm
    induction p using MvPolynomial.induction_on with
    | C a => exact (hc u₁ a).trans (hc u₂ a).symm
    | add p₁ p₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | mul_X p v hp =>
      simp only [map_mul, hp]; congr 1
      exact (hcalc u₁ v).trans ((hv v).trans (hcalc u₂ v).symm)
  · exact (sl2HomEquiv T).injective (by simpa only [Category.assoc] using hm)

/-- Chart left `sl2Over`-action `(g, (v, M)) ↦ (v, M * g⁻¹)` on `uyChart c`. -/
noncomputable def uyChartAct (c : ℕ) : sl2Over ⊗ uyChart c ⟶ uyChart c :=
  (sl2Over ◁ (uyChartIso c).hom) ≫ trivAct sl2Over (uxChart c) ≫ (uyChartIso c).inv

lemma uyChartAct_appTop_X (c : ℕ) (v : Option (Fin c)) :
    (uyChartAct c).left.appTop.hom ((Scheme.ΓSpecIso (.of (RY c))).inv.hom (MvPolynomial.X v)) =
      (snd sl2Over (uyChart c)).left.appTop.hom
        ((Scheme.ΓSpecIso (.of (RY c))).inv.hom (MvPolynomial.X v)) := by
  have hfst : uyChartAct c ≫ (uyChartIso c).hom ≫ fst (uxChart c) sl2Over =
      snd sl2Over (uyChart c) ≫ (uyChartIso c).hom ≫ fst (uxChart c) sl2Over := by
    dsimp only [uyChartAct, trivAct]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, lift_fst, whiskerLeft_snd_assoc]
  have hcalc : ∀ u : sl2Over ⊗ uyChart c ⟶ uyChart c,
      u.left.appTop.hom ((Scheme.ΓSpecIso (.of (RY c))).inv.hom (MvPolynomial.X v)) =
        (u ≫ (uyChartIso c).hom ≫ fst (uxChart c) sl2Over).left.appTop.hom
          ((Scheme.ΓSpecIso (.of (RX c))).inv.hom (MvPolynomial.X v)) := fun u =>
    ((comp_spec_appTop' u.left (u ≫ (uyChartIso c).hom ≫ fst (uxChart c) sl2Over).left
      (congrArg (u.left ≫ ·) (uyChartIso_hom_fst c)) (MvPolynomial.X v)).trans
      (congrArg (fun r => u.left.appTop.hom ((Scheme.ΓSpecIso (.of (RY c))).inv.hom r))
        (MvPolynomial.map_X (algebraMap ℂ SL2Ring) v))).symm
  exact (hcalc (uyChartAct c)).trans
    ((congrArg (fun m : sl2Over ⊗ uyChart c ⟶ uxChart c =>
      m.left.appTop.hom ((Scheme.ΓSpecIso (.of (RX c))).inv.hom (MvPolynomial.X v))) hfst).trans
      (hcalc (snd sl2Over (uyChart c))).symm)

lemma uyChartAct_sl2 {c : ℕ} {T : Over baseC} (g : T ⟶ sl2Over) (u : T ⟶ uyChart c) :
    sl2HomEquiv T (lift g u ≫ uyChartAct c ≫ (uyChartIso c).hom ≫ snd (uxChart c) sl2Over) =
      sl2HomEquiv T (u ≫ (uyChartIso c).hom ≫ snd (uxChart c) sl2Over) *
        (sl2HomEquiv T g)⁻¹ := by
  have heq : lift g u ≫ uyChartAct c ≫ (uyChartIso c).hom ≫ snd (uxChart c) sl2Over =
      lift (u ≫ (uyChartIso c).hom ≫ snd (uxChart c) sl2Over) (g ≫ ι[sl2Over]) ≫ μ[sl2Over] := by
    dsimp only [uyChartAct, trivAct]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, lift_snd, comp_lift_assoc,
      whiskerLeft_snd_assoc, lift_snd_assoc, whiskerLeft_fst_assoc, lift_fst_assoc]
  rw [heq, sl2HomEquiv_mul, sl2HomEquiv_inv]

/-- Overlap chart `Spec (Localization.Away (fY c))` over `baseC` and its compatibility with
`uyChartAct c` and `τY c`: `diag(t, t⁻¹) * (M * g⁻¹) = (diag(t, t⁻¹) * M) * g⁻¹`! -/
noncomputable def uyLocOver (c : ℕ) : Over baseC :=
  Over.mk (Spec.map (CommRingCat.ofHom (R := ℂ) (S := Localization.Away (fY c))
    (algebraMap ℂ (Localization.Away (fY c)))))

noncomputable def uyLocToChart (c : ℕ) : uyLocOver c ⟶ uyChart c :=
  Over.homMk (Spec.map (CommRingCat.ofHom (R := RY c) (S := Localization.Away (fY c))
    (algebraMap (RY c) (Localization.Away (fY c))))) (by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]; rfl)

noncomputable def uyLocTau (c : ℕ) : uyLocOver c ⟶ uyLocOver c :=
  Over.homMk (Spec.map (CommRingCat.ofHom (R := Localization.Away (fY c))
    (S := Localization.Away (fY c)) (τY c).toRingHom)) (by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext (τY c).commutes)))

noncomputable def uyChartι (c : ℕ) (b : Bool) : uyChart c ⟶ YOver c :=
  Over.homMk (invGlueι (RY c) (fY c) (τY c) (hτ := τYHom_invol c) b) (by
    have hcomp : Spec.map (CommRingCat.ofHom (τY c).toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap (RY c) (Localization.Away (fY c)))) ≫
          Spec.map (CommRingCat.ofHom (R := ℂ) (S := RY c) (algebraMap ℂ (RY c))) =
        Spec.map (CommRingCat.ofHom (algebraMap (RY c) (Localization.Away (fY c)))) ≫
          Spec.map (CommRingCat.ofHom (R := ℂ) (S := RY c) (algebraMap ℂ (RY c))) := by
      simp only [← Spec.map_comp]
      exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext (τY c).commutes))
    cases b
    · exact ι_invGlueDesc_false (hτ := τYHom_invol c) (RY c) (fY c) (τY c) _ _ hcomp
    · exact ι_invGlueDesc_true (hτ := τYHom_invol c) (RY c) (fY c) (τY c) _ _ hcomp)

/-- Open cover `Bool` of `(K ⊗ YOver c).left` by `(K ⊗ uyChart c).left` via `K ◁ uyChartι c b`. -/
noncomputable def prodYCover (c : ℕ) (K : Over baseC) : (K ⊗ YOver c).left.OpenCover :=
  let DY := invGlueData (RY c) (fY c) (τY c) (τYHom_invol c)
  let 𝒜 := Scheme.Pullback.openCoverOfRight DY.openCover K.hom (YOver c).hom
  𝒜.copy Bool (fun _ => (K ⊗ uyChart c).left) (fun b => (K ◁ uyChartι c b).left)
    (Equiv.refl Bool)
    (fun b => pullback.congrHom rfl (uyChartι c b).w.symm)
    (fun b => by
      have hf1 : ((pullback.congrHom (rfl : K.hom = K.hom) (uyChartι c b).w.symm).hom ≫
          𝒜.f b) ≫ pullback.fst K.hom (YOver c).hom =
          pullback.fst K.hom (uyChart c).hom :=
        (Category.assoc _ (𝒜.f b) _).trans
          ((congrArg _ ((limit.lift_π _ WalkingCospan.left).trans (Category.comp_id _))).trans
            ((limit.lift_π _ WalkingCospan.left).trans (Category.comp_id _)))
      have hf2 : ((pullback.congrHom (rfl : K.hom = K.hom) (uyChartι c b).w.symm).hom ≫
          𝒜.f b) ≫ pullback.snd K.hom (YOver c).hom =
          pullback.snd K.hom (uyChart c).hom ≫ (uyChartι c b).left :=
        (Category.assoc _ (𝒜.f b) _).trans
          ((congrArg _ (limit.lift_π _ WalkingCospan.right)).trans
            ((Category.assoc _ _ (DY.ι b)).symm.trans
              (congrArg (· ≫ DY.ι b) (limit.lift_π _ WalkingCospan.right))))
      apply pullback.hom_ext
      · exact (congrArg Over.Hom.left (whiskerLeft_fst K (uyChartι c b))).trans hf1.symm
      · exact (congrArg Over.Hom.left (whiskerLeft_snd K (uyChartι c b))).trans hf2.symm)

private lemma locAway_openImm {A : Type} [CommRing A] (x : A) :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom (R := A) (S := Localization.Away x)
      (algebraMap A (Localization.Away x)))) :=
  IsOpenImmersion.of_isLocalization x

/-- Lift of `uyChartAct c` to the overlap localization `uyLocOver c`. -/
private noncomputable def actYLocPair (c : ℕ) :
    { actLoc : sl2Over ⊗ uyLocOver c ⟶ uyLocOver c //
      actLoc ≫ uyLocToChart c = (sl2Over ◁ uyLocToChart c) ≫ uyChartAct c } := by
  let L := Localization.Away (fY c)
  let u := (sl2Over ◁ uyLocToChart c) ≫ uyChartAct c
  have hopen : IsOpenImmersion (uyLocToChart c).left := locAway_openImm (fY c)
  have hrange : Set.range u.left ⊆ Set.range (uyLocToChart c).left := by
    have hr : Set.range (uyLocToChart c).left = (PrimeSpectrum.basicOpen (fY c)).1 :=
      PrimeSpectrum.localization_away_comap_range L (fY c)
    let sf : Γ(Spec (.of (RY c)), ⊤) := (Scheme.ΓSpecIso (.of (RY c))).inv.hom (fY c)
    have hsfb : ((Spec (.of (RY c))).basicOpen sf).1 = (PrimeSpectrum.basicOpen (fY c)).1 :=
      congrArg SetLike.coe (spec_basicOpen_inv (RY c) (fY c))
    rw [hr, ← hsfb]
    rintro _ ⟨z, rfl⟩
    have hpre1 : u.left ⁻¹ᵁ (Spec (.of (RY c))).basicOpen sf =
        (sl2Over ⊗ uyLocOver c).left.basicOpen (u.left.appTop sf) :=
      Scheme.preimage_basicOpen_top u.left sf
    have hpre2 : (snd sl2Over (uyLocOver c) ≫ uyLocToChart c).left ⁻¹ᵁ
        (Spec (.of (RY c))).basicOpen sf =
        (sl2Over ⊗ uyLocOver c).left.basicOpen
          ((snd sl2Over (uyLocOver c) ≫ uyLocToChart c).left.appTop sf) :=
      Scheme.preimage_basicOpen_top _ sf
    have happ : u.left.appTop sf =
        (snd sl2Over (uyLocOver c) ≫ uyLocToChart c).left.appTop sf :=
      (over_appTop_comp (sl2Over ◁ uyLocToChart c) (uyChartAct c) sf).trans
        ((congrArg _ (uyChartAct_appTop_X c none)).trans
          ((over_appTop_comp (sl2Over ◁ uyLocToChart c) (snd sl2Over (uyChart c)) sf).symm.trans
            (congrArg (fun k : sl2Over ⊗ uyLocOver c ⟶ uyChart c => k.left.appTop sf)
              (whiskerLeft_snd sl2Over (uyLocToChart c)))))
    change z ∈ u.left ⁻¹ᵁ (Spec (.of (RY c))).basicOpen sf
    rw [hpre1, happ, ← hpre2]
    change (uyLocToChart c).left ((snd sl2Over (uyLocOver c)).left z) ∈
      ((Spec (.of (RY c))).basicOpen sf).1
    rw [hsfb, ← hr]
    exact ⟨(snd sl2Over (uyLocOver c)).left z, rfl⟩
  let lmor := @IsOpenImmersion.lift _ _ _ (uyLocToChart c).left u.left hopen hrange
  have hlfac : lmor ≫ (uyLocToChart c).left = u.left :=
    @IsOpenImmersion.lift_fac _ _ _ (uyLocToChart c).left u.left hopen hrange
  refine ⟨Over.homMk lmor
    ((congrArg (lmor ≫ ·) (uyLocToChart c).w.symm).trans
      ((Category.assoc lmor _ _).symm.trans ((congrArg (· ≫ _) hlfac).trans u.w))),
    Over.OverMorphism.ext hlfac⟩

private lemma appTop_inv_mul {Z : Scheme.{0}} {A : Type} [CommRing A]
    (g : Z ⟶ Spec (.of A)) (a b : A) :
    g.appTop.hom ((Scheme.ΓSpecIso (.of A)).inv.hom (a * b)) =
      g.appTop.hom ((Scheme.ΓSpecIso (.of A)).inv.hom a) *
        g.appTop.hom ((Scheme.ΓSpecIso (.of A)).inv.hom b) := by
  rw [map_mul, map_mul]

/-- Matrix-coordinate action of `uyLocTau c` on `T`-points of `uyLocOver c`. -/
private lemma uyLocTau_sl2_eq {c : ℕ} {T : Over baseC} (w : T ⟶ uyLocOver c)
    (tf tfinv : Γ(T.left, ⊤))
    (diag : Matrix.SpecialLinearGroup (Fin 2) Γ(T.left, ⊤))
    (hdiag : diag.1 = !![tf, 0; 0, tfinv])
    (hwf : w.left.appTop.hom ((Scheme.ΓSpecIso (.of (Localization.Away (fY c)))).inv.hom
      (algebraMap (RY c) (Localization.Away (fY c)) (fY c))) = tf)
    (hwi : w.left.appTop.hom ((Scheme.ΓSpecIso (.of (Localization.Away (fY c)))).inv.hom
      (IsLocalization.Away.invSelf (fY c))) = tfinv) :
    sl2HomEquiv T (w ≫ uyLocTau c ≫ uyLocToChart c ≫
      (uyChartIso c).hom ≫ snd (uxChart c) sl2Over) =
    diag * sl2HomEquiv T (w ≫ uyLocToChart c ≫
      (uyChartIso c).hom ≫ snd (uxChart c) sl2Over) := by
  let L := Localization.Away (fY c)
  have htoChart_app : ∀ r : RY c,
      (uyLocToChart c).left.appTop.hom ((Scheme.ΓSpecIso (.of (RY c))).inv.hom r) =
        (Scheme.ΓSpecIso (.of L)).inv.hom (algebraMap (RY c) L r) := fun r =>
    spec_appTop_inv' (CommRingCat.ofHom (R := RY c) (S := L) (algebraMap (RY c) L)) r
  have htau_app : ∀ x : L,
      (uyLocTau c).left.appTop.hom ((Scheme.ΓSpecIso (.of L)).inv.hom x) =
        (Scheme.ΓSpecIso (.of L)).inv.hom (τYHom c x) := fun x =>
    spec_appTop_inv' (CommRingCat.ofHom (R := L) (S := L) (τY c).toRingHom) x
  have hentry : ∀ (u : T ⟶ uyChart c) (i j : Fin 2),
      (sl2HomEquiv T (u ≫ (uyChartIso c).hom ≫ snd (uxChart c) sl2Over)).1 i j =
        u.left.appTop.hom ((Scheme.ΓSpecIso (.of (RY c))).inv.hom
          (MvPolynomial.C (sl2Coord (i, j)))) := fun u i j =>
    comp_spec_appTop' u.left (u ≫ (uyChartIso c).hom ≫ snd (uxChart c) sl2Over).left
      (congrArg (u.left ≫ ·) (uyChartIso_hom_snd c)) (sl2Coord (i, j))
  ext i j
  have hL : (sl2HomEquiv T (w ≫ uyLocTau c ≫ uyLocToChart c ≫
      (uyChartIso c).hom ≫ snd (uxChart c) sl2Over)).1 i j =
      w.left.appTop.hom ((Scheme.ΓSpecIso (.of L)).inv.hom
        (τYHom c (algebraMap (RY c) L (MvPolynomial.C (sl2Coord (i, j)))))) :=
    (congrArg (fun m => (sl2HomEquiv T m).1 i j)
      (show w ≫ uyLocTau c ≫ uyLocToChart c ≫ (uyChartIso c).hom ≫ snd (uxChart c) sl2Over =
        (w ≫ uyLocTau c ≫ uyLocToChart c) ≫ (uyChartIso c).hom ≫ snd (uxChart c) sl2Over by
        simp only [Category.assoc])).trans
      ((hentry (w ≫ uyLocTau c ≫ uyLocToChart c) i j).trans
        ((over_appTop_comp w (uyLocTau c ≫ uyLocToChart c) _).trans
          (congrArg w.left.appTop.hom ((over_appTop_comp (uyLocTau c) (uyLocToChart c) _).trans
            ((congrArg (uyLocTau c).left.appTop.hom (htoChart_app _)).trans (htau_app _))))))
  have hR : ∀ i' j', (sl2HomEquiv T (w ≫ uyLocToChart c ≫
      (uyChartIso c).hom ≫ snd (uxChart c) sl2Over)).1 i' j' =
      w.left.appTop.hom ((Scheme.ΓSpecIso (.of L)).inv.hom
        (algebraMap (RY c) L (MvPolynomial.C (sl2Coord (i', j'))))) := fun i' j' =>
    (congrArg (fun m => (sl2HomEquiv T m).1 i' j')
      (Category.assoc w (uyLocToChart c) _).symm).trans
      ((hentry (w ≫ uyLocToChart c) i' j').trans
        ((over_appTop_comp w (uyLocToChart c) _).trans
          (congrArg w.left.appTop.hom (htoChart_app _))))
  let B := sl2HomEquiv T (w ≫ uyLocToChart c ≫ (uyChartIso c).hom ≫ snd (uxChart c) sl2Over)
  have hmul : (diag * B).1 i j = !![tf, 0; 0, tfinv] i 0 * B.1 0 j +
      !![tf, 0; 0, tfinv] i 1 * B.1 1 j := by
    rw [Matrix.SpecialLinearGroup.coe_mul, hdiag, Matrix.mul_apply, Fin.sum_univ_two]
  rw [hL, hmul]
  fin_cases i
  · exact (congrArg (fun z : L => w.left.appTop.hom ((Scheme.ΓSpecIso (.of L)).inv.hom z))
        ((τYHom_coord0 c j).trans
          (map_mul (algebraMap (RY c) L) (fY c) (MvPolynomial.C (sl2Coord (0, j)))))).trans
      ((appTop_inv_mul (A := L) w.left _ _).trans
        ((congrArg₂ (· * ·) hwf (hR 0 j).symm).trans
          (show tf * B.1 0 j = tf * B.1 0 j + 0 * B.1 1 j by rw [zero_mul, add_zero])))
  · exact (congrArg (fun z : L => w.left.appTop.hom ((Scheme.ΓSpecIso (.of L)).inv.hom z))
        (τYHom_coord1 c j)).trans
      ((appTop_inv_mul (A := L) w.left _ _).trans
        ((congrArg₂ (· * ·) hwi (hR 1 j).symm).trans
          (show tfinv * B.1 1 j = 0 * B.1 0 j + tfinv * B.1 1 j by rw [zero_mul, zero_add])))

private lemma appTop_inv_mul_invSelf {Z : Scheme.{0}} {A : Type} [CommRing A] (x : A)
    (g : Z ⟶ Spec (.of (Localization.Away x))) :
    g.appTop.hom ((Scheme.ΓSpecIso (.of (Localization.Away x))).inv.hom
        (algebraMap A (Localization.Away x) x)) *
      g.appTop.hom ((Scheme.ΓSpecIso (.of (Localization.Away x))).inv.hom
        (IsLocalization.Away.invSelf x)) = 1 := by
  rw [← map_mul, ← map_mul, IsLocalization.Away.mul_invSelf, map_one, map_one]

/-- Action of `actYLocPair c` on `fY c`, `(fY c)⁻¹`, and `algebraMap r`. -/
private lemma actYLoc_fY_inv (c : ℕ) :
    let L := Localization.Away (fY c)
    (∀ r : RY c,
      (actYLocPair c).1.left.appTop.hom ((Scheme.ΓSpecIso (.of L)).inv.hom (algebraMap (RY c) L r))
        =
        ((sl2Over ◁ uyLocToChart c) ≫ uyChartAct c).left.appTop.hom
          ((Scheme.ΓSpecIso (.of (RY c))).inv.hom r)) ∧
    ((actYLocPair c).1.left.appTop.hom
      ((Scheme.ΓSpecIso (.of L)).inv.hom (algebraMap (RY c) L (fY c))) =
      (snd sl2Over (uyLocOver c)).left.appTop.hom
        ((Scheme.ΓSpecIso (.of L)).inv.hom (algebraMap (RY c) L (fY c)))) ∧
    ((actYLocPair c).1.left.appTop.hom
      ((Scheme.ΓSpecIso (.of L)).inv.hom (IsLocalization.Away.invSelf (fY c))) =
      (snd sl2Over (uyLocOver c)).left.appTop.hom
        ((Scheme.ΓSpecIso (.of L)).inv.hom (IsLocalization.Away.invSelf (fY c)))) := by
  intro L
  let actLoc := (actYLocPair c).1
  have hactLoc : actLoc ≫ uyLocToChart c = (sl2Over ◁ uyLocToChart c) ≫ uyChartAct c :=
    (actYLocPair c).2
  have htoChart_app : ∀ r : RY c,
      (uyLocToChart c).left.appTop.hom ((Scheme.ΓSpecIso (.of (RY c))).inv.hom r) =
        (Scheme.ΓSpecIso (.of L)).inv.hom (algebraMap (RY c) L r) := fun r =>
    spec_appTop_inv' (CommRingCat.ofHom (R := RY c) (S := L) (algebraMap (RY c) L)) r
  have hmap : ∀ r : RY c,
      actLoc.left.appTop.hom ((Scheme.ΓSpecIso (.of L)).inv.hom (algebraMap (RY c) L r)) =
        ((sl2Over ◁ uyLocToChart c) ≫ uyChartAct c).left.appTop.hom
          ((Scheme.ΓSpecIso (.of (RY c))).inv.hom r) := fun r =>
    (congrArg actLoc.left.appTop.hom (htoChart_app r).symm).trans
      ((over_appTop_comp actLoc (uyLocToChart c) _).symm.trans
        (over_appTop_congr hactLoc _))
  let tf := (snd sl2Over (uyLocOver c)).left.appTop.hom
    ((Scheme.ΓSpecIso (.of L)).inv.hom (algebraMap (RY c) L (fY c)))
  let tfinv := (snd sl2Over (uyLocOver c)).left.appTop.hom
    ((Scheme.ΓSpecIso (.of L)).inv.hom (IsLocalization.Away.invSelf (fY c)))
  have htf_mul : tf * tfinv = 1 :=
    appTop_inv_mul_invSelf (fY c) (snd sl2Over (uyLocOver c)).left
  have hfY : actLoc.left.appTop.hom
      ((Scheme.ΓSpecIso (.of L)).inv.hom (algebraMap (RY c) L (fY c))) = tf :=
    (hmap (fY c)).trans
      ((over_appTop_comp (sl2Over ◁ uyLocToChart c) (uyChartAct c) _).trans
        ((congrArg _ (uyChartAct_appTop_X c none)).trans
          ((over_appTop_comp (sl2Over ◁ uyLocToChart c) (snd sl2Over (uyChart c)) _).symm.trans
            ((over_appTop_congr (whiskerLeft_snd sl2Over (uyLocToChart c)) _).trans
              ((over_appTop_comp (snd sl2Over (uyLocOver c)) (uyLocToChart c) _).trans
                (congrArg _ (htoChart_app (fY c))))))))
  have hinv : actLoc.left.appTop.hom
      ((Scheme.ΓSpecIso (.of L)).inv.hom (IsLocalization.Away.invSelf (fY c))) = tfinv := by
    have h2 : tf * actLoc.left.appTop.hom
        ((Scheme.ΓSpecIso (.of L)).inv.hom (IsLocalization.Away.invSelf (fY c))) = 1 := by
      rw [← hfY]; exact appTop_inv_mul_invSelf (fY c) actLoc.left
    calc
      actLoc.left.appTop.hom
          ((Scheme.ΓSpecIso (.of L)).inv.hom (IsLocalization.Away.invSelf (fY c)))
        = (tfinv * tf) * actLoc.left.appTop.hom
            ((Scheme.ΓSpecIso (.of L)).inv.hom (IsLocalization.Away.invSelf (fY c))) := by
            rw [mul_comm tfinv, htf_mul, one_mul]
      _ = tfinv := by rw [mul_assoc, h2, mul_one]
  exact ⟨hmap, hfY, hinv⟩

/-- Base-coordinate part of `actYLoc_tau_comm`. -/
private lemma actYLoc_tau_X (c : ℕ) (v : Option (Fin c)) :
    ((actYLocPair c).1 ≫ uyLocTau c ≫ uyLocToChart c).left.appTop.hom
        ((Scheme.ΓSpecIso (.of (RY c))).inv.hom (MvPolynomial.X v)) =
      ((sl2Over ◁ (uyLocTau c ≫ uyLocToChart c)) ≫ uyChartAct c).left.appTop.hom
        ((Scheme.ΓSpecIso (.of (RY c))).inv.hom (MvPolynomial.X v)) := by
  let L := Localization.Away (fY c)
  obtain ⟨hmap, hfY, hinv⟩ := actYLoc_fY_inv c
  have htoChart_app : ∀ r : RY c,
      (uyLocToChart c).left.appTop.hom ((Scheme.ΓSpecIso (.of (RY c))).inv.hom r) =
        (Scheme.ΓSpecIso (.of L)).inv.hom (algebraMap (RY c) L r) := fun r =>
    spec_appTop_inv' (CommRingCat.ofHom (R := RY c) (S := L) (algebraMap (RY c) L)) r
  have htau_app : ∀ x : L,
      (uyLocTau c).left.appTop.hom ((Scheme.ΓSpecIso (.of L)).inv.hom x) =
        (Scheme.ΓSpecIso (.of L)).inv.hom (τYHom c x) := fun x =>
    spec_appTop_inv' (CommRingCat.ofHom (R := L) (S := L) (τY c).toRingHom) x
  have hws : ∀ {Q : Over baseC} (m : Q ⟶ uyChart c) (u : Option (Fin c)),
      ((sl2Over ◁ m) ≫ uyChartAct c).left.appTop.hom
        ((Scheme.ΓSpecIso (.of (RY c))).inv.hom (MvPolynomial.X u)) =
      (snd sl2Over Q).left.appTop.hom
        (m.left.appTop.hom ((Scheme.ΓSpecIso (.of (RY c))).inv.hom (MvPolynomial.X u))) :=
    fun {Q} m u =>
      (over_appTop_comp (sl2Over ◁ m) (uyChartAct c) _).trans
        ((congrArg _ (uyChartAct_appTop_X c u)).trans
          ((over_appTop_comp (sl2Over ◁ m) (snd sl2Over (uyChart c)) _).symm.trans
            ((over_appTop_congr (whiskerLeft_snd sl2Over m) _).trans
              (over_appTop_comp (snd sl2Over Q) m _))))
  have htc : ∀ u : Option (Fin c),
      (uyLocTau c ≫ uyLocToChart c).left.appTop.hom
        ((Scheme.ΓSpecIso (.of (RY c))).inv.hom (MvPolynomial.X u)) =
      (Scheme.ΓSpecIso (.of L)).inv.hom (τYHom c (algebraMap (RY c) L (MvPolynomial.X u))) :=
    fun u => (over_appTop_comp (uyLocTau c) (uyLocToChart c) _).trans
      ((congrArg (uyLocTau c).left.appTop.hom (htoChart_app _)).trans (htau_app _))
  have hLHS : ((actYLocPair c).1 ≫ uyLocTau c ≫ uyLocToChart c).left.appTop.hom
      ((Scheme.ΓSpecIso (.of (RY c))).inv.hom (MvPolynomial.X v)) =
      (actYLocPair c).1.left.appTop.hom
        ((Scheme.ΓSpecIso (.of L)).inv.hom (τYHom c (algebraMap (RY c) L (MvPolynomial.X v)))) :=
    (over_appTop_comp (actYLocPair c).1 (uyLocTau c ≫ uyLocToChart c) _).trans
      (congrArg (actYLocPair c).1.left.appTop.hom (htc v))
  have hRHS : ((sl2Over ◁ (uyLocTau c ≫ uyLocToChart c)) ≫ uyChartAct c).left.appTop.hom
      ((Scheme.ΓSpecIso (.of (RY c))).inv.hom (MvPolynomial.X v)) =
      (snd sl2Over (uyLocOver c)).left.appTop.hom
        ((Scheme.ΓSpecIso (.of L)).inv.hom (τYHom c (algebraMap (RY c) L (MvPolynomial.X v)))) :=
    (hws (uyLocTau c ≫ uyLocToChart c) v).trans
      (congrArg (snd sl2Over (uyLocOver c)).left.appTop.hom (htc v))
  refine hLHS.trans (Eq.trans ?_ hRHS.symm)
  cases v
  · exact (congrArg (fun z => (actYLocPair c).1.left.appTop.hom
        ((Scheme.ΓSpecIso (.of L)).inv.hom z)) (τYHom_fY c)).trans
      (hinv.trans (congrArg (fun z => (snd sl2Over (uyLocOver c)).left.appTop.hom
        ((Scheme.ΓSpecIso (.of L)).inv.hom z)) (τYHom_fY c)).symm)
  · rename_i k
    have hts : τYHom c (algebraMap (RY c) L (MvPolynomial.X (some k))) =
        algebraMap (RY c) L (fY c) * algebraMap (RY c) L (MvPolynomial.X (some k)) :=
      (τYHom_some c k).trans (map_mul (algebraMap (RY c) L) (fY c) (MvPolynomial.X (some k)))
    have hm1 := appTop_inv_mul (A := L) (actYLocPair c).1.left
      (algebraMap (RY c) L (fY c)) (algebraMap (RY c) L (MvPolynomial.X (some k)))
    have hm2 := appTop_inv_mul (A := L) (snd sl2Over (uyLocOver c)).left
      (algebraMap (RY c) L (fY c)) (algebraMap (RY c) L (MvPolynomial.X (some k)))
    have hmk : (actYLocPair c).1.left.appTop.hom
        ((Scheme.ΓSpecIso (.of L)).inv.hom (algebraMap (RY c) L (MvPolynomial.X (some k)))) =
        (snd sl2Over (uyLocOver c)).left.appTop.hom
          ((Scheme.ΓSpecIso (.of L)).inv.hom (algebraMap (RY c) L (MvPolynomial.X (some k)))) :=
      (hmap (MvPolynomial.X (some k))).trans
        ((hws (uyLocToChart c) (some k)).trans (congrArg _ (htoChart_app _)))
    exact (congrArg (fun z : L => (actYLocPair c).1.left.appTop.hom
        ((Scheme.ΓSpecIso (.of L)).inv.hom z)) hts).trans
      (hm1.trans ((congrArg₂ (· * ·) hfY hmk).trans
        (hm2.symm.trans (congrArg (fun z : L => (snd sl2Over (uyLocOver c)).left.appTop.hom
          ((Scheme.ΓSpecIso (.of L)).inv.hom z)) hts).symm)))

/-- `τY c`-equivariance of `actYLocPair c` on the overlap localization `uyLocOver c`. -/
private lemma actYLoc_tau_comm (c : ℕ) :
    (actYLocPair c).1 ≫ uyLocTau c ≫ uyLocToChart c =
      (sl2Over ◁ (uyLocTau c ≫ uyLocToChart c)) ≫ uyChartAct c := by
  apply uyChart_hom_ext _ _ (actYLoc_tau_X c)
  let L := Localization.Away (fY c)
  obtain ⟨_, hfY, hinv⟩ := actYLoc_fY_inv c
  let tf := (snd sl2Over (uyLocOver c)).left.appTop.hom
    ((Scheme.ΓSpecIso (.of L)).inv.hom (algebraMap (RY c) L (fY c)))
  let tfinv := (snd sl2Over (uyLocOver c)).left.appTop.hom
    ((Scheme.ΓSpecIso (.of L)).inv.hom (IsLocalization.Away.invSelf (fY c)))
  have htf_mul : tf * tfinv = 1 :=
    appTop_inv_mul_invSelf (fY c) (snd sl2Over (uyLocOver c)).left
  let D : Matrix.SpecialLinearGroup (Fin 2) Γ((sl2Over ⊗ uyLocOver c).left, ⊤) :=
    ⟨!![tf, 0; 0, tfinv], by rw [Matrix.det_fin_two]; simpa using htf_mul⟩
  let pr2 : uyChart c ⟶ sl2Over := (uyChartIso c).hom ≫ snd (uxChart c) sl2Over
  let g0 := fst sl2Over (uyLocOver c)
  let s0 := snd sl2Over (uyLocOver c)
  have hwh : ∀ {Q : Over baseC} (m : Q ⟶ uyChart c),
      sl2Over ◁ m = lift (fst sl2Over Q) (snd sl2Over Q ≫ m) := fun m => by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  have h1 : sl2HomEquiv _ (((actYLocPair c).1 ≫ uyLocTau c ≫ uyLocToChart c) ≫ pr2) =
      D * sl2HomEquiv _ (((actYLocPair c).1 ≫ uyLocToChart c) ≫ pr2) := by
    simpa only [pr2, Category.assoc] using
      uyLocTau_sl2_eq (actYLocPair c).1 tf tfinv D rfl hfY hinv
  have h2 : sl2HomEquiv _ (((actYLocPair c).1 ≫ uyLocToChart c) ≫ pr2) =
      sl2HomEquiv _ ((s0 ≫ uyLocToChart c) ≫ pr2) * (sl2HomEquiv _ g0)⁻¹ := by
    rw [(actYLocPair c).2, hwh (uyLocToChart c), Category.assoc]
    exact uyChartAct_sl2 g0 (s0 ≫ uyLocToChart c)
  have h3 : sl2HomEquiv _ (((sl2Over ◁ (uyLocTau c ≫ uyLocToChart c)) ≫ uyChartAct c) ≫ pr2) =
      sl2HomEquiv _ ((s0 ≫ uyLocTau c ≫ uyLocToChart c) ≫ pr2) * (sl2HomEquiv _ g0)⁻¹ := by
    rw [hwh (uyLocTau c ≫ uyLocToChart c), Category.assoc]
    exact uyChartAct_sl2 g0 (s0 ≫ uyLocTau c ≫ uyLocToChart c)
  have h4 : sl2HomEquiv _ ((s0 ≫ uyLocTau c ≫ uyLocToChart c) ≫ pr2) =
      D * sl2HomEquiv _ ((s0 ≫ uyLocToChart c) ≫ pr2) := by
    simpa only [s0, pr2, Category.assoc] using uyLocTau_sl2_eq s0 tf tfinv D rfl rfl rfl
  change sl2HomEquiv _ (((actYLocPair c).1 ≫ uyLocTau c ≫ uyLocToChart c) ≫ pr2) =
    sl2HomEquiv _ (((sl2Over ◁ (uyLocTau c ≫ uyLocToChart c)) ≫ uyChartAct c) ≫ pr2)
  rw [h1, h2, h3, h4, mul_assoc]

/-- Glued left `sl2Over`-action on `YOver c`, bundled with its chart intertwining law. -/
private noncomputable def actYOverAux (c : ℕ) :
    { m : sl2Over ⊗ YOver c ⟶ YOver c //
      ∀ b : Bool, (sl2Over ◁ uyChartι c b) ≫ m = uyChartAct c ≫ uyChartι c b } := by
  let DY := invGlueData (RY c) (fY c) (τY c) (τYHom_invol c)
  let 𝒜 := prodYCover c sl2Over
  have h𝒜f : ∀ b : Bool, 𝒜.f b = (sl2Over ◁ uyChartι c b).left := fun _ => rfl
  let actLoc := (actYLocPair c).1
  have hactLoc := (actYLocPair c).2
  have htau_comm := actYLoc_tau_comm c
  let gmor : ∀ b : 𝒜.I₀, 𝒜.X b ⟶ (YOver c).left := fun b =>
    (uyChartAct c ≫ uyChartι c b).left
  have hglue_ft : ∀ {Z : Scheme.{0}} (p₁ p₂ : Z ⟶ (sl2Over ⊗ uyChart c).left),
      p₁ ≫ (sl2Over ◁ uyChartι c false).left = p₂ ≫ (sl2Over ◁ uyChartι c true).left →
      p₁ ≫ (uyChartAct c ≫ uyChartι c false).left =
        p₂ ≫ (uyChartAct c ≫ uyChartι c true).left := by
    intro Z p₁ p₂ hp
    have hfst_eq : p₁ ≫ (fst sl2Over (uyChart c)).left =
        p₂ ≫ (fst sl2Over (uyChart c)).left := by
      have := hp =≫ (fst sl2Over (YOver c)).left
      simpa only [Category.assoc, ← Over.comp_left, whiskerLeft_fst] using this
    have hsnd_eq : (p₁ ≫ (snd sl2Over (uyChart c)).left) ≫ DY.ι false =
        (p₂ ≫ (snd sl2Over (uyChart c)).left) ≫ DY.ι true := by
      have := hp =≫ (snd sl2Over (YOver c)).left
      rw [Category.assoc, Category.assoc, ← Over.comp_left, ← Over.comp_left,
        whiskerLeft_snd, whiskerLeft_snd, Over.comp_left, Over.comp_left,
        ← Category.assoc, ← Category.assoc] at this
      exact this
    let lim := DY.vPullbackConeIsLimit false true
    let coneZ := PullbackCone.mk (p₁ ≫ (snd sl2Over (uyChart c)).left)
      (p₂ ≫ (snd sl2Over (uyChart c)).left) hsnd_eq
    let l := lim.lift coneZ
    have hl1 : l ≫ (uyLocToChart c).left = p₁ ≫ (snd sl2Over (uyChart c)).left :=
      lim.fac coneZ WalkingCospan.left
    have hl2 : l ≫ (uyLocTau c ≫ uyLocToChart c).left = p₂ ≫ (snd sl2Over (uyChart c)).left :=
      lim.fac coneZ WalkingCospan.right
    let TZ : Over baseC := Over.mk (p₁ ≫ (sl2Over ⊗ uyChart c).hom)
    let gZ : TZ ⟶ sl2Over := Over.homMk (p₁ ≫ (fst sl2Over (uyChart c)).left) (by
      change (p₁ ≫ (fst sl2Over (uyChart c)).left) ≫ sl2Over.hom =
        p₁ ≫ (sl2Over ⊗ uyChart c).hom
      rw [Category.assoc p₁, Over.w (fst sl2Over (uyChart c))])
    let lZ : TZ ⟶ uyLocOver c := Over.homMk l
      ((congrArg (l ≫ ·) (uyLocToChart c).w.symm).trans
        ((Category.assoc l _ _).symm.trans
          ((congrArg (· ≫ (uyChart c).hom) hl1).trans
            ((Category.assoc p₁ _ _).trans
              (congrArg (p₁ ≫ ·) (snd sl2Over (uyChart c)).w)))))
    have hp1 : p₁ = (lift gZ lZ ≫ (sl2Over ◁ uyLocToChart c)).left := by
      apply pullback.hom_ext
      · change p₁ ≫ (fst sl2Over (uyChart c)).left =
          ((lift gZ lZ ≫ (sl2Over ◁ uyLocToChart c)) ≫ fst sl2Over (uyChart c)).left
        rw [Category.assoc, whiskerLeft_fst, lift_fst]; rfl
      · change p₁ ≫ (snd sl2Over (uyChart c)).left =
          ((lift gZ lZ ≫ (sl2Over ◁ uyLocToChart c)) ≫ snd sl2Over (uyChart c)).left
        rw [Category.assoc, whiskerLeft_snd, lift_snd_assoc]; exact hl1.symm
    have hp2 : p₂ = (lift gZ lZ ≫ (sl2Over ◁ (uyLocTau c ≫ uyLocToChart c))).left := by
      apply pullback.hom_ext
      · change p₂ ≫ (fst sl2Over (uyChart c)).left =
          ((lift gZ lZ ≫ (sl2Over ◁ (uyLocTau c ≫ uyLocToChart c))) ≫ fst sl2Over (uyChart c)).left
        rw [Category.assoc, whiskerLeft_fst, lift_fst]; exact hfst_eq.symm
      · change p₂ ≫ (snd sl2Over (uyChart c)).left =
          ((lift gZ lZ ≫ (sl2Over ◁ (uyLocTau c ≫ uyLocToChart c))) ≫ snd sl2Over (uyChart c)).left
        rw [Category.assoc, whiskerLeft_snd, lift_snd_assoc]; exact hl2.symm
    have hcond_over : uyLocTau c ≫ uyLocToChart c ≫ uyChartι c true =
        uyLocToChart c ≫ uyChartι c false := by
      ext1; exact invGlue_condition (RY c) (fY c) (τY c) (τYHom_invol c)
    rw [hp1, hp2, ← Over.comp_left, ← Over.comp_left]
    congr 1
    calc
      (lift gZ lZ ≫ sl2Over ◁ uyLocToChart c) ≫ uyChartAct c ≫ uyChartι c false
        = lift gZ lZ ≫ actLoc ≫ uyLocToChart c ≫ uyChartι c false := by
            rw [Category.assoc, ← Category.assoc (sl2Over ◁ uyLocToChart c), ← hactLoc,
              Category.assoc]
      _ = lift gZ lZ ≫ (actLoc ≫ uyLocTau c ≫ uyLocToChart c) ≫ uyChartι c true := by
            rw [← hcond_over]; simp only [Category.assoc]
      _ = (lift gZ lZ ≫ sl2Over ◁ (uyLocTau c ≫ uyLocToChart c)) ≫
            uyChartAct c ≫ uyChartι c true := by
            rw [htau_comm]; simp only [Category.assoc]
  have hgcond : ∀ b₁ b₂ : 𝒜.I₀,
      pullback.fst (𝒜.f b₁) (𝒜.f b₂) ≫ gmor b₁ =
        pullback.snd (𝒜.f b₁) (𝒜.f b₂) ≫ gmor b₂ := fun b₁ b₂ => by
    have hc : pullback.fst (𝒜.f b₁) (𝒜.f b₂) ≫ 𝒜.f b₁ =
        pullback.snd (𝒜.f b₁) (𝒜.f b₂) ≫ 𝒜.f b₂ := pullback.condition
    cases b₁ <;> cases b₂
    · have : IsOpenImmersion (𝒜.f false) := 𝒜.map_prop false
      rw [(cancel_mono (𝒜.f false)).mp hc]
    · rw [h𝒜f false, h𝒜f true] at hc; exact hglue_ft _ _ hc
    · rw [h𝒜f true, h𝒜f false] at hc; exact (hglue_ft _ _ hc.symm).symm
    · have : IsOpenImmersion (𝒜.f true) := 𝒜.map_prop true
      rw [(cancel_mono (𝒜.f true)).mp hc]
  let gluedMor : (sl2Over ⊗ YOver c).left ⟶ (YOver c).left := 𝒜.glueMorphisms gmor hgcond
  have hw : gluedMor ≫ (YOver c).hom = (sl2Over ⊗ YOver c).hom := by
    apply 𝒜.hom_ext; intro b
    rw [← Category.assoc, 𝒜.ι_glueMorphisms gmor hgcond b]
    exact (congrArg ((uyChartAct c).left ≫ ·) (uyChartι c b).w).trans
      ((uyChartAct c).w.trans (sl2Over ◁ uyChartι c b).w.symm)
  exact ⟨Over.homMk gluedMor hw, fun b =>
    Over.OverMorphism.ext (𝒜.ι_glueMorphisms gmor hgcond b)⟩

noncomputable def actYOver (c : ℕ) : sl2Over ⊗ YOver c ⟶ YOver c := (actYOverAux c).1

lemma whisker_actYOver (c : ℕ) (b : Bool) :
    (sl2Over ◁ uyChartι c b) ≫ actYOver c = uyChartAct c ≫ uyChartι c b :=
  (actYOverAux c).2 b

private lemma uyChartAct_mul_assoc (c : ℕ) :
    lift (lift (fst (sl2Over ⊗ sl2Over) (uyChart c) ≫ fst sl2Over sl2Over)
        (fst (sl2Over ⊗ sl2Over) (uyChart c) ≫ snd sl2Over sl2Over) ≫ μ[sl2Over])
      (snd (sl2Over ⊗ sl2Over) (uyChart c)) ≫ uyChartAct c =
    lift (fst (sl2Over ⊗ sl2Over) (uyChart c) ≫ fst sl2Over sl2Over)
      (lift (fst (sl2Over ⊗ sl2Over) (uyChart c) ≫ snd sl2Over sl2Over)
        (snd (sl2Over ⊗ sl2Over) (uyChart c)) ≫ uyChartAct c) ≫ uyChartAct c := by
  have hact_s : ∀ {Q : Over baseC} (a : Q ⟶ sl2Over) (w : Q ⟶ uyChart c) (v : Option (Fin c)),
      (lift a w ≫ uyChartAct c).left.appTop.hom
        ((Scheme.ΓSpecIso (.of (RY c))).inv.hom (MvPolynomial.X v)) =
      w.left.appTop.hom ((Scheme.ΓSpecIso (.of (RY c))).inv.hom (MvPolynomial.X v)) :=
    fun a w v =>
      (over_appTop_comp (lift a w) (uyChartAct c) _).trans
        ((congrArg _ (uyChartAct_appTop_X c v)).trans
          ((over_appTop_comp (lift a w) (snd sl2Over (uyChart c)) _).symm.trans
            (over_appTop_congr (lift_snd a w) _)))
  apply uyChart_hom_ext
  · intro v
    exact (hact_s _ _ v).trans ((hact_s _ _ v).trans (hact_s _ _ v)).symm
  · simp only [Category.assoc, uyChartAct_sl2, sl2HomEquiv_mul, mul_inv_rev, mul_assoc]

noncomputable instance instModObjYOver (c : ℕ) : ModObj sl2Over (YOver c) where
  smul := actYOver c
  one_smul := by
    ext1
    let 𝒰 := (prodYCover c (𝟙_ (Over baseC)))
    apply 𝒰.hom_ext; intro (b : Bool)
    change ((𝟙_ (Over baseC) ◁ uyChartι c b) ≫ (η[sl2Over] ▷ YOver c) ≫ actYOver c).left =
      ((𝟙_ (Over baseC) ◁ uyChartι c b) ≫ (λ_ (YOver c)).hom).left
    congr 1
    have h1 : (𝟙_ (Over baseC) ◁ uyChartι c b) ≫ (η[sl2Over] ▷ YOver c) ≫ actYOver c =
        ((η[sl2Over] ▷ uyChart c) ≫ uyChartAct c) ≫ uyChartι c b := by
      have h0 : (𝟙_ (Over baseC) ◁ uyChartι c b) ≫ (η[sl2Over] ▷ YOver c) =
          (η[sl2Over] ▷ uyChart c) ≫ (sl2Over ◁ uyChartι c b) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp; exact congrArg (· ≫ η[sl2Over]) (toUnit_unique _ _)
        · simp only [Category.assoc, whiskerLeft_snd, whiskerRight_snd,
            whiskerRight_snd_assoc]
      rw [← Category.assoc, h0, Category.assoc, whisker_actYOver, Category.assoc]
    have h2 : (η[sl2Over] ▷ uyChart c) ≫ uyChartAct c = (λ_ (uyChart c)).hom := by
      apply uyChart_hom_ext
      · intro v
        have hws : (η[sl2Over] ▷ uyChart c) ≫ snd sl2Over (uyChart c) = (λ_ (uyChart c)).hom :=
          whiskerRight_snd η[sl2Over] (uyChart c)
        exact (over_appTop_comp (η[sl2Over] ▷ uyChart c) (uyChartAct c) _).trans
          ((congrArg _ (uyChartAct_appTop_X c v)).trans
            ((over_appTop_comp (η[sl2Over] ▷ uyChart c) (snd sl2Over (uyChart c)) _).symm.trans
              (over_appTop_congr hws _)))
      · have hlift : η[sl2Over] ▷ uyChart c =
            lift (toUnit _ ≫ η[sl2Over]) (snd (𝟙_ (Over baseC)) (uyChart c)) := by
          apply CartesianMonoidalCategory.hom_ext
          · simp; exact congrArg (· ≫ η[sl2Over]) (toUnit_unique _ _)
          · simp
        rw [Category.assoc, hlift, uyChartAct_sl2]
        have hone : sl2HomEquiv _ (toUnit (𝟙_ (Over baseC) ⊗ uyChart c) ≫ η[sl2Over]) = 1 := by
          rw [← sl2HomEquiv_sl2One]; rfl
        rw [hone, inv_one, mul_one]; rfl
    rw [h1, h2]
    exact (leftUnitor_naturality (uyChartι c b)).symm
  mul_smul := by
    ext1
    let ℬ := prodYCover c (sl2Over ⊗ sl2Over)
    apply ℬ.hom_ext; intro (b : Bool)
    change (((sl2Over ⊗ sl2Over) ◁ uyChartι c b) ≫ (μ[sl2Over] ▷ YOver c) ≫ actYOver c).left =
      (((sl2Over ⊗ sl2Over) ◁ uyChartι c b) ≫ (α_ sl2Over sl2Over (YOver c)).hom ≫
        (sl2Over ◁ actYOver c) ≫ actYOver c).left
    obtain ⟨hlhs, hrhs'⟩ := mul_smul_chart_eq (uyChartι c b) (uyChartAct c) (actYOver c)
      (whisker_actYOver c b)
    exact congrArg Over.Hom.left
      (hlhs.trans ((congrArg (· ≫ uyChartι c b) (uyChartAct_mul_assoc c)).trans hrhs'.symm))

lemma πOver_inv (c : ℕ) :
    γ[sl2Over, YOver c] ≫ πOver c = snd sl2Over (YOver c) ≫ πOver c := by
  ext1
  let 𝒜 := prodYCover c sl2Over
  apply 𝒜.hom_ext; intro (b : Bool)
  change ((sl2Over ◁ uyChartι c b) ≫ actYOver c ≫ πOver c).left =
    ((sl2Over ◁ uyChartι c b) ≫ snd sl2Over (YOver c) ≫ πOver c).left
  rw [← Category.assoc, whisker_actYOver, Category.assoc, whiskerLeft_snd_assoc]
  have hchart : (uyChartι c b ≫ πOver c).left =
      ((uyChartIso c).hom ≫ fst (uxChart c) sl2Over).left ≫
        invGlueι (RX c) (fX c) (τX c) (hτ := τXHom_invol c) b := by
    rw [uyChartIso_hom_fst]
    exact ι_invGlueOverMap (fX c) (fY c) (τX c) (τXHom_invol c) (τY c) (τYHom_invol c)
      (inlXY c) (inlXY_fX c) (inlXY_intertwine c) b
  have ha : uyChartAct c ≫ (uyChartIso c).hom ≫ fst (uxChart c) sl2Over =
      snd sl2Over (uyChart c) ≫ (uyChartIso c).hom ≫ fst (uxChart c) sl2Over := by
    dsimp only [uyChartAct, trivAct]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, lift_fst, whiskerLeft_snd_assoc]
  change (uyChartAct c).left ≫ (uyChartι c b ≫ πOver c).left =
    (snd sl2Over (uyChart c)).left ≫ (uyChartι c b ≫ πOver c).left
  rw [hchart]
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ invGlueι (RX c) (fX c) (τX c) (hτ := τXHom_invol c) b)
      (congrArg Over.Hom.left ha)).trans (Category.assoc _ _ _))

noncomputable def xChartOpen (c : ℕ) (b : Bool) : (XOver c).left.Opens :=
  @Scheme.Hom.opensRange _ _ (invGlueι (RX c) (fX c) (τX c) (hτ := τXHom_invol c) b)
    (invGlueι_isOpenImmersion (RX c) (fX c) (τX c) b)

private lemma trivAct_whiskerRight {G V₁ V₂ : Over baseC} [GrpObj G] (k : V₁ ⟶ V₂) :
    (G ◁ (k ▷ G)) ≫ trivAct G V₂ = trivAct G V₁ ≫ (k ▷ G) := by
  dsimp only [trivAct]
  apply CartesianMonoidalCategory.hom_ext
  · simp only [Category.assoc, lift_fst, lift_fst_assoc, whiskerLeft_snd_assoc,
      whiskerRight_fst]
  · simp only [Category.assoc, lift_snd, comp_lift_assoc, whiskerLeft_snd_assoc,
      whiskerRight_snd, whiskerLeft_fst_assoc]

private noncomputable def mkLocalTrivOfChart {G Y X UY UX : Over baseC} [GrpObj G] [ModObj G Y]
    {π : Y ⟶ X} {Vb : X.left.Opens} (ιX : UX ⟶ X) (ιY : UY ⟶ Y)
    (eU : UY ≅ Over.mk ((π.left ⁻¹ᵁ Vb).ι ≫ Y.hom))
    (heU : eU.hom ≫ Over.homMk (π.left ⁻¹ᵁ Vb).ι rfl = ιY)
    (eV : UX ≅ Over.mk (Vb.ι ≫ X.hom))
    (heV : eV.hom ≫ Over.homMk Vb.ι rfl = ιX)
    (eC : UY ≅ UX ⊗ G)
    (hproj : (eC.hom ≫ fst UX G) ≫ ιX = ιY ≫ π)
    (hact : (G ◁ ιY) ≫ γ[G, Y] = ((G ◁ eC.hom) ≫ trivAct G UX ≫ eC.inv) ≫ ιY) :
    LocalTriv G π Vb where
  e := eU.symm ≪≫ eC ≪≫ MonoidalCategory.whiskerRightIso eV G
  proj := by
    let jV : Over.mk (Vb.ι ≫ X.hom) ⟶ X := Over.homMk Vb.ι rfl
    let pV : Over.mk ((π.left ⁻¹ᵁ Vb).ι ≫ Y.hom) ⟶ Over.mk (Vb.ι ≫ X.hom) :=
      Over.homMk (π.left ∣_ Vb) (by simp [morphismRestrict_ι_assoc, π.w])
    have : Mono jV := ⟨fun _ _ h =>
      Over.OverMorphism.ext ((cancel_mono Vb.ι).mp (congrArg Over.Hom.left h))⟩
    apply (cancel_mono jV).mp
    apply (cancel_epi eU.hom).mp
    have h1 : eU.hom ≫ ((eU.symm ≪≫ eC ≪≫ MonoidalCategory.whiskerRightIso eV G).hom ≫
        fst (Over.mk (Vb.ι ≫ X.hom)) G) ≫ jV = (eC.hom ≫ fst UX G) ≫ ιX := by
      simp only [Iso.trans_hom, Iso.symm_hom, MonoidalCategory.whiskerRightIso_hom,
        Category.assoc, Iso.hom_inv_id_assoc, whiskerRight_fst_assoc, jV, heV]
    have hm : pV ≫ jV = Over.homMk (π.left ⁻¹ᵁ Vb).ι rfl ≫ π :=
      Over.OverMorphism.ext (morphismRestrict_ι π.left Vb)
    have h2 : eU.hom ≫ pV ≫ jV = ιY ≫ π := by rw [hm, ← Category.assoc, heU]
    exact h1.trans (hproj.trans h2.symm)
  equiv := by
    let jU : Over.mk ((π.left ⁻¹ᵁ Vb).ι ≫ Y.hom) ⟶ Y := Over.homMk (π.left ⁻¹ᵁ Vb).ι rfl
    have hinv : (eU.symm ≪≫ eC ≪≫ MonoidalCategory.whiskerRightIso eV G).inv =
        (eV.inv ▷ G) ≫ eC.inv ≫ eU.hom := by
      simp only [Iso.trans_inv, Iso.symm_inv, MonoidalCategory.whiskerRightIso_inv, Category.assoc]
    have hstep : (G ◁ ((eV.inv ▷ G) ≫ eC.inv ≫ eU.hom)) ≫ lift (fst G _) (snd G _ ≫ jU) =
        (G ◁ (eV.inv ▷ G)) ≫ (G ◁ eC.inv) ≫ (G ◁ ιY) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · simp only [Category.assoc, lift_snd, whiskerLeft_snd, whiskerLeft_snd_assoc, jU, heU]
    rw [hinv, ← Category.assoc, hstep, Category.assoc, Category.assoc, hact]
    simp only [Category.assoc, ← whiskerLeft_comp_assoc, Iso.inv_hom_id,
      whiskerLeft_id, Category.id_comp]
    rw [← Category.assoc (G ◁ (eV.inv ▷ G)), trivAct_whiskerRight (G := G) eV.inv]
    simp only [Category.assoc, jU, heU]

/-- Equivariant local trivialization of `πOver c : YOver c ⟶ XOver c` over chart `b : Bool`. -/
noncomputable def πOverLocalTriv (c : ℕ) (b : Bool) :
    LocalTriv sl2Over (πOver c) (xChartOpen c b) := by
  let ιXb := invGlueι (RX c) (fX c) (τX c) (hτ := τXHom_invol c) b
  let ιYb := invGlueι (RY c) (fY c) (τY c) (hτ := τYHom_invol c) b
  have : IsOpenImmersion ιXb := invGlueι_isOpenImmersion (RX c) (fX c) (τX c) b
  have : IsOpenImmersion ιYb := invGlueι_isOpenImmersion (RY c) (fY c) (τY c) b
  let Vb := xChartOpen c b
  have hpre : (πOver c).left ⁻¹ᵁ Vb = ιYb.opensRange :=
    invGlueOverMap_preimage_chart (fX c) (fY c) (τX c) (τXHom_invol c) (τY c) (τYHom_invol c)
      (inlXY c) (inlXY_fX c) (inlXY_intertwine c) b
  let eU0 : Spec (.of (RY c)) ≅ ((πOver c).left ⁻¹ᵁ Vb : Scheme.{0}) :=
    ιYb.isoOpensRange ≪≫ (invGlueData (RY c) (fY c) (τY c) (τYHom_invol c)).glued.isoOfEq hpre.symm
  have heU0_fac : eU0.hom ≫ ((πOver c).left ⁻¹ᵁ Vb).ι = ιYb :=
    (Category.assoc ιYb.isoOpensRange.hom
      ((invGlueData (RY c) (fY c) (τY c) (τYHom_invol c)).glued.isoOfEq hpre.symm).hom
      ((πOver c).left ⁻¹ᵁ Vb).ι).trans
      ((congrArg _ (Scheme.isoOfEq_hom_ι _ _)).trans (isoOpensRange_fac ιYb))
  have hcompX : Spec.map (CommRingCat.ofHom (τX c).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap (RX c) (Localization.Away (fX c)))) ≫
        Spec.map (CommRingCat.ofHom (algebraMap ℂ (RX c))) =
      Spec.map (CommRingCat.ofHom (algebraMap (RX c) (Localization.Away (fX c)))) ≫
        Spec.map (CommRingCat.ofHom (algebraMap ℂ (RX c))) := by
    simp only [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext (τX c).commutes))
  have hιX_w : ιXb ≫ (XOver c).hom = (uxChart c).hom := by
    cases b
    · exact ι_invGlueDesc_false (hτ := τXHom_invol c) (RX c) (fX c) (τX c) _ _ hcompX
    · exact ι_invGlueDesc_true (hτ := τXHom_invol c) (RX c) (fX c) (τX c) _ _ hcompX
  let iX : uxChart c ⟶ XOver c := Over.homMk ιXb hιX_w
  have hproj : ((uyChartIso c).hom ≫ fst (uxChart c) sl2Over) ≫ iX =
      uyChartι c b ≫ πOver c :=
    Over.OverMorphism.ext ((congrArg (· ≫ ιXb) (uyChartIso_hom_fst c)).trans
      (ι_invGlueOverMap (fX c) (fY c) (τX c) (τXHom_invol c) (τY c) (τYHom_invol c)
        (inlXY c) (inlXY_fX c) (inlXY_intertwine c) b).symm)
  exact mkLocalTrivOfChart iX (uyChartι c b)
    (Over.isoMk eU0 ((Category.assoc eU0.hom ((πOver c).left ⁻¹ᵁ Vb).ι (YOver c).hom).symm.trans
      ((congrArg (· ≫ (YOver c).hom) heU0_fac).trans (uyChartι c b).w)))
    (Over.OverMorphism.ext heU0_fac)
    (Over.isoMk ιXb.isoOpensRange
      ((Category.assoc ιXb.isoOpensRange.hom Vb.ι (XOver c).hom).symm.trans
        ((congrArg (· ≫ (XOver c).hom) (isoOpensRange_fac ιXb)).trans hιX_w)))
    (Over.OverMorphism.ext (isoOpensRange_fac ιXb))
    (uyChartIso c) hproj (whisker_actYOver c b)

lemma πOver_torsor_quotient_free (c : ℕ) :
    IsGTorsor sl2Over (YOver c) (XOver c) (πOver c) ∧
      IsGeometricQuotient sl2Over (YOver c) (XOver c) (πOver c) ∧
      IsFreeAction sl2Over (YOver c) := by
  have : (XOver c).left.IsSeparated := (XOver_isComplexVariety c).2.1
  have hcov : ⨆ b : Bool, xChartOpen c b = ⊤ := by
    rw [eq_top_iff]; intro x _; rw [TopologicalSpace.Opens.mem_iSup]
    obtain ⟨b, p, rfl⟩ := (invGlueData (RX c) (fX c) (τX c) (τXHom_invol c)).ι_jointly_surjective x
    exact ⟨b, ⟨p, rfl⟩⟩
  exact torsor_quotient_free_of_localTriv sl2Over (πOver c) (πOver_inv c)
    (xChartOpen c) hcov (πOverLocalTriv c)

/-! #### 5. The closed `G`-stable subvariety `W c = YOver 0 ↪ YOver c` of codimension `c` -/

noncomputable def killAY (c : ℕ) : RY c →ₐ[ℂ] RY 0 :=
  { toRingHom := MvPolynomial.eval₂Hom MvPolynomial.C fun
      | none => fY 0
      | some _ => 0
    commutes' := fun a => MvPolynomial.eval₂_C _ _ (algebraMap ℂ SL2Ring a) }

lemma killAY_surjective (c : ℕ) : Function.Surjective (killAY c) := fun p => by
  let sec : RY 0 →+* RY c := MvPolynomial.eval₂Hom MvPolynomial.C fun
    | none => fY c
    | some k => Fin.elim0 k
  refine ⟨sec p, ?_⟩
  induction p using MvPolynomial.induction_on with
  | C r =>
    change MvPolynomial.eval₂ _ _ (MvPolynomial.eval₂ _ _ (MvPolynomial.C r)) = _
    rw [MvPolynomial.eval₂_C, MvPolynomial.eval₂_C]
  | add p₁ p₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  | mul_X p v hp =>
    cases v
    · simp only [map_mul, hp]; congr 1
      change MvPolynomial.eval₂ _ _ (MvPolynomial.eval₂ _ _ (MvPolynomial.X none)) = _
      rw [MvPolynomial.eval₂_X]; exact MvPolynomial.eval₂_X _ _ none
    · rename_i k; exact Fin.elim0 k

lemma killAY_fY (c : ℕ) : killAY c (fY c) = fY 0 := MvPolynomial.eval₂_X _ _ none

lemma killAY_intertwine (c : ℕ) (r : RY c) :
    τY 0 (algebraMap (RY 0) (Localization.Away (fY 0)) (killAY c r)) =
      awayLiftAlg (fY c) ((IsScalarTower.toAlgHom ℂ (RY 0) (Localization.Away (fY 0))).comp (killAY
        c))
        (by
          change IsUnit (algebraMap (RY 0) (Localization.Away (fY 0)) (killAY c (fY c)))
          rw [killAY_fY]; exact IsLocalization.Away.algebraMap_isUnit (fY 0))
        (τY c (algebraMap (RY c) (Localization.Away (fY c)) r)) := by
  let locK := awayLiftAlg (fY c)
    ((IsScalarTower.toAlgHom ℂ (RY 0) (Localization.Away (fY 0))).comp (killAY c)) (by
      change IsUnit (algebraMap (RY 0) (Localization.Away (fY 0)) (killAY c (fY c)))
      rw [killAY_fY]; exact IsLocalization.Away.algebraMap_isUnit (fY 0))
  have hlocK_inv : locK (IsLocalization.Away.invSelf (fY c)) =
      IsLocalization.Away.invSelf (fY 0) := by
    have hmul : algebraMap (RY 0) _ (fY 0) * locK (IsLocalization.Away.invSelf (fY c)) = 1 := by
      have : algebraMap (RY 0) _ (fY 0) = locK (algebraMap (RY c) _ (fY c)) := by
        dsimp only [locK]; rw [awayLiftAlg_map]; simp [killAY_fY]
      rw [this, ← map_mul, IsLocalization.Away.mul_invSelf, map_one]
    calc
      locK (IsLocalization.Away.invSelf (fY c))
        = (IsLocalization.Away.invSelf (fY 0) * algebraMap (RY 0) _ (fY 0)) *
            locK (IsLocalization.Away.invSelf (fY c)) := by
            rw [mul_comm (IsLocalization.Away.invSelf _), IsLocalization.Away.mul_invSelf, one_mul]
      _ = IsLocalization.Away.invSelf (fY 0) := by rw [mul_assoc, hmul, mul_one]
  have hC : ∀ s : SL2Ring,
      τYHom 0 (algebraMap (RY 0) _ (MvPolynomial.C s)) =
        locK (τYHom c (algebraMap (RY c) _ (MvPolynomial.C s))) := by
    let lhs : SL2Ring →ₐ[ℂ] Localization.Away (fY 0) :=
      (τYHom 0).comp ((IsScalarTower.toAlgHom ℂ (RY 0) _).comp
      (IsScalarTower.toAlgHom ℂ SL2Ring (RY 0)))
    let rhs : SL2Ring →ₐ[ℂ] Localization.Away (fY 0) :=
      locK.comp ((τYHom c).comp
        ((IsScalarTower.toAlgHom ℂ (RY c) _).comp (IsScalarTower.toAlgHom ℂ SL2Ring (RY c))))
    suffices lhs = rhs from AlgHom.congr_fun this
    apply (sl2AlgHomEquiv _).injective; ext i j
    change τYHom 0 (algebraMap (RY 0) _ (MvPolynomial.C (sl2Coord (i, j)))) =
      locK (τYHom c (algebraMap (RY c) _ (MvPolynomial.C (sl2Coord (i, j)))))
    have hkC : ∀ s : SL2Ring, killAY c (MvPolynomial.C s) = MvPolynomial.C s :=
      fun s => MvPolynomial.eval₂_C _ _ s
    fin_cases i
    · simp only [Fin.zero_eta]
      rw [τYHom_coord0, τYHom_coord0]
      refine ((awayLiftAlg_map (fY c) _ _ _).trans ?_).symm
      simp only [AlgHom.comp_apply, IsScalarTower.toAlgHom_apply ℂ, map_mul, killAY_fY, hkC]
    · simp only [Fin.mk_one]
      rw [τYHom_coord1, τYHom_coord1, map_mul, hlocK_inv]; congr 1
      refine ((awayLiftAlg_map (fY c) _ _ _).trans ?_).symm
      simp only [AlgHom.comp_apply, IsScalarTower.toAlgHom_apply ℂ, hkC]
  induction r using MvPolynomial.induction_on with
  | C s =>
    have hk : killAY c (MvPolynomial.C s) = MvPolynomial.C s := MvPolynomial.eval₂_C _ _ s
    rw [hk]; exact hC s
  | add r₁ r₂ h₁ h₂ => simp only [map_add] at h₁ h₂ ⊢; rw [h₁, h₂]
  | mul_X r v hr =>
    change τYHom 0 _ = locK (τYHom c _) at hr ⊢
    simp only [map_mul, hr]; congr 1
    cases v
    · change τYHom 0 (algebraMap (RY 0) _ (killAY c (fY c))) =
        locK (τYHom c (algebraMap (RY c) _ (fY c)))
      rw [killAY_fY, τYHom_fY, τYHom_fY, hlocK_inv]
    · rename_i k
      have hk : killAY c (MvPolynomial.X (some k)) = 0 := MvPolynomial.eval₂_X _ _ (some k)
      rw [hk, τYHom_some]; dsimp only [locK]; rw [awayLiftAlg_map]
      simp [hk]

noncomputable def iWOver (c : ℕ) : YOver 0 ⟶ YOver c :=
  invGlueOverMap (fY c) (fY 0) (τY c) (τYHom_invol c) (τY 0) (τYHom_invol 0)
    (killAY c) (killAY_fY c) (killAY_intertwine c)

lemma iWOver_isClosedImmersion (c : ℕ) : IsClosedImmersion (iWOver c).left :=
  invGlueOverMap_isClosedImmersion (fY c) (fY 0) (τY c) (τYHom_invol c) (τY 0) (τYHom_invol 0)
    (killAY c) (killAY_fY c) (killAY_intertwine c) (killAY_surjective c)

lemma iWOver_equiv (c : ℕ) :
    (sl2Over ◁ iWOver c) ≫ γ[sl2Over, YOver c] = γ[sl2Over, YOver 0] ≫ iWOver c := by
  ext1
  let 𝒜0 := prodYCover 0 sl2Over
  apply 𝒜0.hom_ext; intro (b : Bool)
  let kChart : uyChart 0 ⟶ uyChart c :=
    Over.homMk (Spec.map (CommRingCat.ofHom (R := RY c) (S := RY 0) (killAY c).toRingHom)) (by
      change Spec.map _ ≫ Spec.map _ = Spec.map _
      rw [← Spec.map_comp]
      exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext (killAY c).commutes)))
  have hk_ι : uyChartι 0 b ≫ iWOver c = kChart ≫ uyChartι c b := by
    ext1
    exact ι_invGlueOverMap (fY c) (fY 0) (τY c) (τYHom_invol c) (τY 0) (τYHom_invol 0)
      (killAY c) (killAY_fY c) (killAY_intertwine c) b
  have hk_act : (sl2Over ◁ kChart) ≫ uyChartAct c = uyChartAct 0 ≫ kChart := by
    apply uyChart_hom_ext
    · intro v
      have hL : ((sl2Over ◁ kChart) ≫ uyChartAct c).left.appTop.hom
          ((Scheme.ΓSpecIso (.of (RY c))).inv.hom (MvPolynomial.X v)) =
          (snd sl2Over (uyChart 0)).left.appTop.hom
            ((Scheme.ΓSpecIso (.of (RY 0))).inv.hom (killAY c (MvPolynomial.X v))) :=
        (over_appTop_comp (sl2Over ◁ kChart) (uyChartAct c) _).trans
          ((congrArg _ (uyChartAct_appTop_X c v)).trans
            ((over_appTop_comp (sl2Over ◁ kChart) (snd sl2Over (uyChart c)) _).symm.trans
              ((congrArg (fun m : sl2Over ⊗ uyChart 0 ⟶ uyChart c =>
                  m.left.appTop.hom ((Scheme.ΓSpecIso (.of (RY c))).inv.hom (MvPolynomial.X v)))
                  (whiskerLeft_snd sl2Over kChart)).trans
                ((over_appTop_comp (snd sl2Over (uyChart 0)) kChart _).trans
                  (congrArg (snd sl2Over (uyChart 0)).left.appTop.hom
                    (spec_appTop_inv'
                      (CommRingCat.ofHom (R := RY c) (S := RY 0) (killAY c).toRingHom)
                      (MvPolynomial.X v)))))))
      have hR : (uyChartAct 0 ≫ kChart).left.appTop.hom
          ((Scheme.ΓSpecIso (.of (RY c))).inv.hom (MvPolynomial.X v)) =
          (uyChartAct 0).left.appTop.hom
            ((Scheme.ΓSpecIso (.of (RY 0))).inv.hom (killAY c (MvPolynomial.X v))) :=
        (over_appTop_comp (uyChartAct 0) kChart _).trans
          (congrArg (uyChartAct 0).left.appTop.hom
            (spec_appTop_inv' (CommRingCat.ofHom (R := RY c) (S := RY 0) (killAY c).toRingHom)
              (MvPolynomial.X v)))
      refine hL.trans (Eq.trans ?_ hR.symm)
      cases v
      · exact (congrArg (fun r => (snd sl2Over (uyChart 0)).left.appTop.hom
            ((Scheme.ΓSpecIso (.of (RY 0))).inv.hom r)) (killAY_fY c)).trans
          ((uyChartAct_appTop_X 0 none).symm.trans
            (congrArg (fun r => (uyChartAct 0).left.appTop.hom
              ((Scheme.ΓSpecIso (.of (RY 0))).inv.hom r)) (killAY_fY c).symm))
      · rename_i k
        have hk0 : killAY c (MvPolynomial.X (some k)) = 0 := MvPolynomial.eval₂_X _ _ (some k)
        rw [hk0, map_zero]; exact (RingHom.map_zero _).trans (RingHom.map_zero _).symm
    · have hksnd : kChart ≫ (uyChartIso c).hom ≫ snd (uxChart c) sl2Over =
          (uyChartIso 0).hom ≫ snd (uxChart 0) sl2Over := by
        ext1
        rw [Over.comp_left, uyChartIso_hom_snd, uyChartIso_hom_snd]
        let f1 : CommRingCat.of SL2Ring ⟶ CommRingCat.of (RY c) :=
          CommRingCat.ofHom (R := SL2Ring) (S := RY c)
            (MvPolynomial.C (R := SL2Ring) (σ := Option (Fin c)))
        let f2 : CommRingCat.of (RY c) ⟶ CommRingCat.of (RY 0) :=
          CommRingCat.ofHom (R := RY c) (S := RY 0) (killAY c).toRingHom
        exact (Spec.map_comp f1 f2).symm.trans
          (congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun s =>
            MvPolynomial.eval₂_C _ _ s)))
      have hwh : sl2Over ◁ kChart =
          lift (fst sl2Over (uyChart 0)) (snd sl2Over (uyChart 0) ≫ kChart) := by
        apply CartesianMonoidalCategory.hom_ext <;> simp
      have hid : lift (fst sl2Over (uyChart 0)) (snd sl2Over (uyChart 0)) = 𝟙 _ := by
        apply CartesianMonoidalCategory.hom_ext <;> simp
      simp only [Category.assoc]
      have hksnd' : kChart ≫ (uyChartIso c).hom ≫ snd (uxChart c) sl2Over =
          (uyChartIso 0).hom ≫ snd (uxChart 0) sl2Over := hksnd
      rw [hwh, uyChartAct_sl2, Category.assoc (snd _ _), hksnd',
        show uyChartAct 0 ≫ (uyChartIso 0).hom ≫ snd (uxChart 0) sl2Over =
          lift (fst sl2Over (uyChart 0)) (snd sl2Over (uyChart 0)) ≫
            uyChartAct 0 ≫ (uyChartIso 0).hom ≫ snd (uxChart 0) sl2Over by
          rw [hid, Category.id_comp],
        uyChartAct_sl2]
  change ((sl2Over ◁ uyChartι 0 b) ≫ (sl2Over ◁ iWOver c) ≫ γ[sl2Over, YOver c]).left =
    ((sl2Over ◁ uyChartι 0 b) ≫ γ[sl2Over, YOver 0] ≫ iWOver c).left
  congr 1
  have hw0 : (sl2Over ◁ uyChartι 0 b) ≫ γ[sl2Over, YOver 0] = uyChartAct 0 ≫ uyChartι 0 b :=
    whisker_actYOver 0 b
  have hwc : (sl2Over ◁ uyChartι c b) ≫ γ[sl2Over, YOver c] = uyChartAct c ≫ uyChartι c b :=
    whisker_actYOver c b
  rw [← whiskerLeft_comp_assoc, hk_ι, whiskerLeft_comp_assoc, hwc,
    ← Category.assoc, hk_act, Category.assoc, ← hk_ι, ← Category.assoc, ← hw0, Category.assoc]

/-- Polymorphic localization isomorphism `(MvPolynomial (Option (Fin c)) A)[1 / C a]`
`≃ₐ[ℂ] (MvPolynomial (Fin (c + 4)) ℂ)[1 / X 0]` from `A[1 / a] ≃ₐ[ℂ] ℂ[x₀, x₁, x₂][1 / x₀]`. -/
private noncomputable def mvPolyAwayCoeffEquiv {A : Type} [CommRing A] [Algebra ℂ A]
    (a0 : A)
    (eA : Localization.Away a0 ≃ₐ[ℂ]
      Localization.Away (MvPolynomial.X (0 : Fin 3) : MvPolynomial (Fin 3) ℂ))
    (c : ℕ) (a : A) (swap0 : MvPolynomial (Option (Fin c)) A ≃ₐ[ℂ] MvPolynomial (Option (Fin c)) A)
    (hswap0 : swap0 (MvPolynomial.C a0) = MvPolynomial.C a) :
    Localization.Away (MvPolynomial.C a : MvPolynomial (Option (Fin c)) A) ≃ₐ[ℂ]
      Localization.Away (MvPolynomial.X (0 : Fin (c + 4)) : MvPolynomial (Fin (c + 4)) ℂ) := by
  let PA := MvPolynomial (Option (Fin c)) A
  let L0 := Localization.Away a0
  let P3 := MvPolynomial (Fin 3) ℂ
  let L3 := Localization.Away (MvPolynomial.X (0 : Fin 3) : P3)
  let Pc := MvPolynomial (Fin (c + 4)) ℂ
  let Lc := Localization.Away (MvPolynomial.X (0 : Fin (c + 4)) : Pc)
  let Lry := Localization.Away (MvPolynomial.C a : PA)
  let idxE : Fin 3 ⊕ Option (Fin c) ≃ Fin (c + 4) :=
    ((Equiv.sumCongr (Equiv.refl (Fin 3)) (Equiv.optionEquivSumPUnit (Fin c))).trans
      ((Equiv.sumAssoc (Fin 3) (Fin c) PUnit).symm.trans
        (Equiv.sumCongr finSumFinEquiv (finOneEquiv.symm)))).trans
      (finSumFinEquiv.trans (finCongr (by omega)))
  have hidx0 : idxE (Sum.inl 0) = 0 := by ext; simp [idxE]
  let inl3 : P3 →ₐ[ℂ] Pc := MvPolynomial.rename (R := ℂ) (idxE ∘ Sum.inl)
  have hinl3_0 : inl3 (MvPolynomial.X 0) = MvPolynomial.X 0 :=
    (MvPolynomial.rename_X (R := ℂ) (idxE ∘ Sum.inl) 0).trans (congrArg MvPolynomial.X hidx0)
  let l3ToLc : L3 →ₐ[ℂ] Lc :=
    awayLiftAlg (MvPolynomial.X (0 : Fin 3) : P3)
      ((IsScalarTower.toAlgHom ℂ Pc Lc).comp inl3) (by
        change IsUnit (algebraMap Pc Lc (inl3 (MvPolynomial.X 0)))
        rw [hinl3_0]; exact IsLocalization.Away.algebraMap_isUnit _)
  let aToLc : A →ₐ[ℂ] Lc :=
    l3ToLc.comp (eA.toAlgHom.comp (IsScalarTower.toAlgHom ℂ A L0))
  let pa0ToLc : PA →ₐ[ℂ] Lc :=
    { toRingHom := MvPolynomial.eval₂Hom aToLc.toRingHom
        (fun v => algebraMap Pc Lc (MvPolynomial.X (idxE (Sum.inr v))))
      commutes' := fun z => by
        change MvPolynomial.eval₂ _ _ (MvPolynomial.C (algebraMap ℂ A z)) = _
        rw [MvPolynomial.eval₂_C]; exact aToLc.commutes z }
  have hpa0_unit : IsUnit (pa0ToLc (MvPolynomial.C a0)) := by
    have : pa0ToLc (MvPolynomial.C a0) = l3ToLc (eA (algebraMap A L0 a0)) :=
      MvPolynomial.eval₂_C _ _ _
    rw [this]
    exact ((IsLocalization.Away.algebraMap_isUnit (S := L0) a0).map eA.toAlgHom).map l3ToLc
  let fwd : Lry →ₐ[ℂ] Lc :=
    awayLiftAlg (MvPolynomial.C a : PA) (pa0ToLc.comp swap0.symm.toAlgHom) (by
      change IsUnit (pa0ToLc (swap0.symm (MvPolynomial.C a)))
      rw [← hswap0, AlgEquiv.symm_apply_apply]; exact hpa0_unit)
  let l0ToLry : L0 →ₐ[ℂ] Lry :=
    awayLiftAlg a0
      ((IsScalarTower.toAlgHom ℂ PA Lry).comp
        (swap0.toAlgHom.comp (IsScalarTower.toAlgHom ℂ A PA))) (by
        change IsUnit (algebraMap PA Lry (swap0 (MvPolynomial.C a0)))
        rw [hswap0]; exact IsLocalization.Away.algebraMap_isUnit _)
  let l3ToLry : L3 →ₐ[ℂ] Lry := l0ToLry.comp eA.symm.toAlgHom
  let pcToLry : Pc →ₐ[ℂ] Lry :=
    MvPolynomial.aeval fun i : Fin (c + 4) =>
      match idxE.symm i with
      | Sum.inl k => l3ToLry (algebraMap P3 L3 (MvPolynomial.X k))
      | Sum.inr v => algebraMap PA Lry (swap0 (MvPolynomial.X v))
  have hpc_0 : pcToLry (MvPolynomial.X 0) = l3ToLry (algebraMap P3 L3 (MvPolynomial.X 0)) := by
    dsimp only [pcToLry]; rw [MvPolynomial.aeval_X, ← hidx0, Equiv.symm_apply_apply]
  let bwd : Lc →ₐ[ℂ] Lry :=
    awayLiftAlg (MvPolynomial.X (0 : Fin (c + 4)) : Pc) pcToLry (by
      rw [hpc_0]
      exact (IsLocalization.Away.algebraMap_isUnit (S := L3) (MvPolynomial.X 0)).map l3ToLry)
  have hbwd_l3 : bwd.comp l3ToLc = l3ToLry := by
    apply away_algHom_ext (MvPolynomial.X (0 : Fin 3) : P3); intro q
    have hext : (bwd.comp l3ToLc).comp (IsScalarTower.toAlgHom ℂ P3 L3) =
        l3ToLry.comp (IsScalarTower.toAlgHom ℂ P3 L3) := by
      apply MvPolynomial.algHom_ext; intro k
      change bwd (l3ToLc (algebraMap P3 L3 (MvPolynomial.X k))) =
        l3ToLry (algebraMap P3 L3 (MvPolynomial.X k))
      have h1 : l3ToLc (algebraMap P3 L3 (MvPolynomial.X k)) =
          algebraMap Pc Lc (MvPolynomial.X (idxE (Sum.inl k))) :=
        (awayLiftAlg_map (MvPolynomial.X (0 : Fin 3) : P3) _ _ (MvPolynomial.X k)).trans
          (congrArg (algebraMap Pc Lc) (MvPolynomial.rename_X _ k))
      rw [h1]
      exact (awayLiftAlg_map (MvPolynomial.X (0 : Fin (c + 4)) : Pc) _ _ _).trans
        (by dsimp only [pcToLry]; rw [MvPolynomial.aeval_X, Equiv.symm_apply_apply])
    exact AlgHom.congr_fun hext q
  have hfwd_l0 : fwd.comp l0ToLry = l3ToLc.comp eA.toAlgHom := by
    apply away_algHom_ext a0; intro s
    change fwd (l0ToLry (algebraMap A L0 s)) = l3ToLc (eA (algebraMap A L0 s))
    rw [show l0ToLry (algebraMap A L0 s) = algebraMap PA Lry (swap0 (MvPolynomial.C s)) from
      awayLiftAlg_map a0 _ _ s]
    refine (awayLiftAlg_map (MvPolynomial.C a : PA) _ _ _).trans ?_
    change pa0ToLc (swap0.symm (swap0 (MvPolynomial.C s))) = _
    rw [AlgEquiv.symm_apply_apply]; exact MvPolynomial.eval₂_C _ _ s
  refine AlgEquiv.ofAlgHom fwd bwd ?_ ?_
  · apply away_algHom_ext (MvPolynomial.X (0 : Fin (c + 4)) : Pc); intro q
    have hext : (fwd.comp bwd).comp (IsScalarTower.toAlgHom ℂ Pc Lc) =
        IsScalarTower.toAlgHom ℂ Pc Lc := by
      apply MvPolynomial.algHom_ext; intro i
      obtain ⟨w, rfl⟩ := idxE.surjective i
      change fwd (bwd (algebraMap Pc Lc (MvPolynomial.X (idxE w)))) =
        algebraMap Pc Lc (MvPolynomial.X (idxE w))
      rw [show bwd (algebraMap Pc Lc (MvPolynomial.X (idxE w))) = pcToLry (MvPolynomial.X (idxE w))
        from awayLiftAlg_map (MvPolynomial.X (0 : Fin (c + 4)) : Pc) _ _ _]
      dsimp only [pcToLry]; rw [MvPolynomial.aeval_X, Equiv.symm_apply_apply]
      cases w with
      | inl k =>
        change (fwd.comp l0ToLry) (eA.symm (algebraMap P3 L3 (MvPolynomial.X k))) = _
        rw [hfwd_l0, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.apply_symm_apply]
        exact (awayLiftAlg_map (MvPolynomial.X (0 : Fin 3) : P3) _ _ _).trans
          (congrArg (algebraMap Pc Lc) (MvPolynomial.rename_X _ k))
      | inr v =>
        refine (awayLiftAlg_map (MvPolynomial.C a : PA) _ _ _).trans ?_
        change pa0ToLc (swap0.symm (swap0 (MvPolynomial.X v))) = _
        rw [AlgEquiv.symm_apply_apply]; exact MvPolynomial.eval₂_X _ _ v
    exact AlgHom.congr_fun hext q
  · apply away_algHom_ext (MvPolynomial.C a : PA); intro p
    obtain ⟨q, rfl⟩ := swap0.surjective p
    change bwd (fwd (algebraMap PA Lry (swap0 q))) = algebraMap PA Lry (swap0 q)
    have hf : fwd (algebraMap PA Lry (swap0 q)) = pa0ToLc q :=
      (awayLiftAlg_map (MvPolynomial.C a : PA) _ _ _).trans
        (by change pa0ToLc (swap0.symm (swap0 q)) = _; rw [AlgEquiv.symm_apply_apply])
    rw [hf]
    have hind : ∀ q : PA, bwd (pa0ToLc q) = algebraMap PA Lry (swap0 q) := fun q => by
      induction q using MvPolynomial.induction_on with
      | C s =>
        rw [show pa0ToLc (MvPolynomial.C s) = l3ToLc (eA (algebraMap A L0 s)) from
          MvPolynomial.eval₂_C _ _ s]
        change (bwd.comp l3ToLc) (eA (algebraMap A L0 s)) = _
        rw [hbwd_l3]
        change l0ToLry (eA.symm (eA (algebraMap A L0 s))) = _
        rw [AlgEquiv.symm_apply_apply]
        exact awayLiftAlg_map a0 _ _ s
      | add q₁ q₂ h₁ h₂ => simp only [map_add, h₁, h₂]
      | mul_X q v hq =>
        have he : pa0ToLc (MvPolynomial.X v) =
            algebraMap Pc Lc (MvPolynomial.X (idxE (Sum.inr v))) := MvPolynomial.eval₂_X _ _ v
        simp only [map_mul, hq, he]; congr 1
        refine (awayLiftAlg_map (MvPolynomial.X (0 : Fin (c + 4)) : Pc) _ _ _).trans ?_
        dsimp only [pcToLry]; rw [MvPolynomial.aeval_X, Equiv.symm_apply_apply]
    exact hind q

/-- Localization of `RY c` away from `C (sl2Coord (0, j))` is isomorphic to
`Localization.Away (X 0) (MvPolynomial (Fin (c + 4)) ℂ)`. -/
noncomputable def ryAwayCoordEquiv (c : ℕ) (j : Fin 2) :
    Localization.Away (MvPolynomial.C (sl2Coord (0, j)) : RY c) ≃ₐ[ℂ]
      Localization.Away (MvPolynomial.X (0 : Fin (c + 4)) : MvPolynomial (Fin (c + 4)) ℂ) := by
  let swap1 : RY c ≃ₐ[ℂ] RY c :=
    { toRingEquiv := MvPolynomial.mapEquiv (Option (Fin c)) sl2ColSwap.toRingEquiv
      commutes' := fun a => by
        change MvPolynomial.map sl2ColSwap.toRingHom
          (MvPolynomial.C (algebraMap ℂ SL2Ring a)) = _
        rw [MvPolynomial.map_C]; exact congrArg MvPolynomial.C (sl2ColSwap.commutes a) }
  let swap0 : RY c ≃ₐ[ℂ] RY c := if j = 0 then AlgEquiv.refl else swap1
  have hswap0 : swap0 (MvPolynomial.C (sl2Coord (0, 0))) =
      MvPolynomial.C (sl2Coord (0, j)) := by
    fin_cases j
    · rfl
    · have h1 : swap0 (MvPolynomial.C (sl2Coord (0, 0))) =
          MvPolynomial.map sl2ColSwap.toRingHom (MvPolynomial.C (sl2Coord (0, 0))) := rfl
      rw [h1, MvPolynomial.map_C]
      exact congrArg MvPolynomial.C (sl2AlgHomEquiv_symm_coord _ 0 0)
  exact mvPolyAwayCoeffEquiv (sl2Coord (0, 0)) sl2Away00Equiv c (sl2Coord (0, j)) swap0 hswap0

lemma locAway_isOpenImmersion {A : Type} [CommRing A] (x : A) :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom (R := A) (S := Localization.Away x)
      (algebraMap A (Localization.Away x)))) :=
  IsOpenImmersion.of_isLocalization x

lemma YOver_codim (c : ℕ) :
    (c : WithBot ℕ∞) + topologicalKrullDim (YOver 0).left ≤ topologicalKrullDim (YOver c).left := by
  have hW_le : topologicalKrullDim (YOver 0).left ≤ (4 : WithBot ℕ∞) := by
    refine topologicalKrullDim_le_of_open_cover
      (fun p : Bool × Fin 2 => (YOver 0).left.basicOpen (secY 0 p)) (secY_iSup_eq_top 0) 4 ?_
    rintro ⟨b, j⟩
    let r : RY 0 := MvPolynomial.C (sl2Coord (0, j))
    let fLoc : Spec (.of (Localization.Away r)) ⟶ Spec (.of (RY 0)) :=
      Spec.map (CommRingCat.ofHom (R := RY 0) (S := Localization.Away r)
        (algebraMap (RY 0) (Localization.Away r)))
    let ιb := invGlueι (RY 0) (fY 0) (τY 0) (hτ := τYHom_invol 0) b
    have : IsOpenImmersion fLoc := locAway_isOpenImmersion r
    have : IsOpenImmersion ιb := invGlueι_isOpenImmersion (RY 0) (fY 0) (τY 0) b
    let locToY : Spec (.of (Localization.Away r)) ⟶ (YOver 0).left := fLoc ≫ ιb
    have hloc_open : IsOpenImmersion locToY := IsOpenImmersion.comp fLoc ιb
    have hloc_range : locToY.opensRange = (YOver 0).left.basicOpen (secY 0 (b, j)) := by
      rw [(secY_basicOpen_eq 0 b j).1]
      have hpr : Set.range fLoc = (PrimeSpectrum.basicOpen r).1 :=
        PrimeSpectrum.localization_away_comap_range (Localization.Away r) r
      ext y; constructor
      · rintro ⟨z, rfl⟩
        have hz : fLoc z ∈ Set.range fLoc := ⟨z, rfl⟩
        rw [hpr] at hz; exact ⟨fLoc z, hz, rfl⟩
      · rintro ⟨q, hq, rfl⟩
        have hq' : q ∈ Set.range fLoc := by rw [hpr]; exact hq
        obtain ⟨z, rfl⟩ := hq'; exact ⟨z, rfl⟩
    let x4 : MvPolynomial (Fin 4) ℂ := MvPolynomial.X 0
    let eOpen : ((YOver 0).left.basicOpen (secY 0 (b, j))).toScheme ≅
        Spec (.of (Localization.Away x4)) :=
      ((YOver 0).left.isoOfEq hloc_range).symm ≪≫ locToY.isoOpensRange.symm ≪≫
        specIsoOfRingEquiv (ryAwayCoordEquiv 0 j).symm.toRingEquiv
    let fLoc4 : Spec (.of (Localization.Away x4)) ⟶ Spec (.of (MvPolynomial (Fin 4) ℂ)) :=
      Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial (Fin 4) ℂ) (Localization.Away x4)))
    have : IsOpenImmersion fLoc4 := locAway_isOpenImmersion x4
    let toPoly4 := eOpen.hom ≫ fLoc4
    have : IsOpenImmersion toPoly4 := IsOpenImmersion.comp eOpen.hom fLoc4
    exact (Topology.IsInducing.topologicalKrullDim_le toPoly4.isOpenEmbedding.isInducing).trans
      topologicalKrullDim_spec_mvPoly4_le
  have hY_ge : ((c + 4 : ℕ) : WithBot ℕ∞) ≤ topologicalKrullDim (YOver c).left := by
    let r : RY c := MvPolynomial.C (sl2Coord (0, 0))
    let fLoc : Spec (.of (Localization.Away r)) ⟶ Spec (.of (RY c)) :=
      Spec.map (CommRingCat.ofHom (R := RY c) (S := Localization.Away r)
        (algebraMap (RY c) (Localization.Away r)))
    let ι0 := invGlueι (RY c) (fY c) (τY c) (hτ := τYHom_invol c) false
    have : IsOpenImmersion fLoc := locAway_isOpenImmersion r
    have : IsOpenImmersion ι0 := invGlueι_isOpenImmersion (RY c) (fY c) (τY c) false
    have : IsOpenImmersion (fLoc ≫ ι0) := IsOpenImmersion.comp fLoc ι0
    let emb : Spec (.of (Localization.Away
        (MvPolynomial.X (0 : Fin (c + 3 + 1)) : MvPolynomial (Fin (c + 3 + 1)) ℂ))) ⟶
        (YOver c).left :=
      (specIsoOfRingEquiv (ryAwayCoordEquiv c 0).toRingEquiv).hom ≫ (fLoc ≫ ι0)
    have : IsOpenImmersion emb := IsOpenImmersion.comp _ (fLoc ≫ ι0)
    exact (topologicalKrullDim_spec_locAway_ge (c + 3)).trans
      (Topology.IsInducing.topologicalKrullDim_le emb.isOpenEmbedding.isInducing)
  calc
    (c : WithBot ℕ∞) + topologicalKrullDim (YOver 0).left
      ≤ (c : WithBot ℕ∞) + (4 : WithBot ℕ∞) := add_le_add_right hW_le _
    _ = ((c + 4 : ℕ) : WithBot ℕ∞) := by norm_cast
    _ ≤ topologicalKrullDim (YOver c).left := hY_ge

lemma iWOver_closedGStable (c : ℕ) :
    IsClosedGStableSubvarietyOfCodim sl2Over (YOver c) (YOver 0) (iWOver c) c :=
  ⟨YOver_isComplexVariety 0, iWOver_isClosedImmersion c,
   ⟨γ[sl2Over, YOver 0], iWOver_equiv c⟩, YOver_codim c⟩

/-! #### 6. The open complement `U c = Y c \ W c` and its restricted `SL₂`-torsor `πU c` -/

noncomputable def UOver (c : ℕ) : Over baseC :=
  Over.mk (((πOver c).left ⁻¹ᵁ uxOpen c).ι ≫ (YOver c).hom)

noncomputable def jUOver (c : ℕ) : UOver c ⟶ YOver c :=
  Over.homMk ((πOver c).left ⁻¹ᵁ uxOpen c).ι rfl

noncomputable def πUOver (c : ℕ) : UOver c ⟶ UXOver c :=
  Over.homMk ((πOver c).left ∣_ uxOpen c) (by
    change ((πOver c).left ∣_ uxOpen c) ≫ (uxOpen c).ι ≫ (XOver c).hom =
      ((πOver c).left ⁻¹ᵁ uxOpen c).ι ≫ (YOver c).hom
    rw [morphismRestrict_ι_assoc, (πOver c).w])

lemma πUOver_comm (c : ℕ) : πUOver c ≫ jUXOver c = jUOver c ≫ πOver c := by
  ext1; exact morphismRestrict_ι (πOver c).left (uxOpen c)

lemma jUOver_range_eq_compl (c : ℕ) :
    Set.range (jUOver c).left = (Set.range (iWOver c).left)ᶜ := by
  have hker_range : ∀ q : Spec (.of (RY c)),
      (∃ q0 : Spec (.of (RY 0)),
        Spec.map (CommRingCat.ofHom (R := RY c) (S := RY 0) (killAY c).toRingHom) q0 = q) ↔
        ∀ k : Fin c, MvPolynomial.X (some k) ∈ q.asIdeal := fun q => by
    constructor
    · rintro ⟨q0, rfl⟩ k
      change killAY c (MvPolynomial.X (some k)) ∈ q0.asIdeal
      rw [show killAY c (MvPolynomial.X (some k)) = 0 from MvPolynomial.eval₂_X _ _ _]
      exact q0.asIdeal.zero_mem
    · intro hall
      let sec : RY 0 →+* RY c := MvPolynomial.eval₂Hom MvPolynomial.C fun
        | none => fY c
        | some k => Fin.elim0 k
      have hmod : ∀ p : RY c, p - sec (killAY c p) ∈ q.asIdeal := fun p => by
        induction p using MvPolynomial.induction_on with
        | C s =>
          have : sec (killAY c (MvPolynomial.C s)) = MvPolynomial.C s := by
            change MvPolynomial.eval₂ _ _ (MvPolynomial.eval₂ _ _ (MvPolynomial.C s)) = _
            rw [MvPolynomial.eval₂_C, MvPolynomial.eval₂_C]
          rw [this, sub_self]; exact q.asIdeal.zero_mem
        | add p₁ p₂ h₁ h₂ =>
          have : p₁ + p₂ - sec (killAY c (p₁ + p₂)) =
              (p₁ - sec (killAY c p₁)) + (p₂ - sec (killAY c p₂)) := by
            simp only [map_add]; ring
          rw [this]; exact q.asIdeal.add_mem h₁ h₂
        | mul_X p v hp' =>
          cases v
          · have hv : sec (killAY c (MvPolynomial.X none)) = MvPolynomial.X none := by
              change MvPolynomial.eval₂ _ _ (MvPolynomial.eval₂ _ _ (MvPolynomial.X none)) = _
              rw [MvPolynomial.eval₂_X]; exact MvPolynomial.eval₂_X _ _ none
            have : p * MvPolynomial.X none - sec (killAY c (p * MvPolynomial.X none)) =
                (p - sec (killAY c p)) * MvPolynomial.X none := by
              rw [map_mul, map_mul, hv]; ring
            rw [this]; exact q.asIdeal.mul_mem_right _ hp'
          · rename_i k
            have hv : killAY c (MvPolynomial.X (some k)) = 0 := MvPolynomial.eval₂_X _ _ (some k)
            have h0 : p * MvPolynomial.X (some k) -
                sec (killAY c (p * MvPolynomial.X (some k))) = p * MvPolynomial.X (some k) := by
              rw [map_mul, hv, mul_zero, map_zero]; ring
            rw [h0]; exact q.asIdeal.mul_mem_left p (hall k)
      have hker_le : ∀ p : RY c, killAY c p = 0 → p ∈ q.asIdeal := fun p hp => by
        have hm := hmod p
        have h0 : p - sec (killAY c p) = p := by rw [hp, map_zero]; ring
        rwa [h0] at hm
      let I0 : Ideal (RY 0) := Ideal.map (killAY c).toRingHom q.asIdeal
      have hcomap : Ideal.comap (killAY c).toRingHom I0 = q.asIdeal := by
        refine le_antisymm ?_ Ideal.le_comap_map
        intro p hp
        obtain ⟨p', hp', hpeq⟩ :=
          (Ideal.mem_map_iff_of_surjective (killAY c).toRingHom (killAY_surjective c)).mp hp
        have hdiff : p - p' ∈ q.asIdeal := hker_le (p - p') (by
          rw [map_sub, sub_eq_zero]; exact hpeq.symm)
        simpa only [sub_add_cancel] using q.asIdeal.add_mem hdiff hp'
      have hI0_prime : I0.IsPrime := by
        refine ⟨fun htop => q.isPrime.ne_top ?_, fun {a b} hab => ?_⟩
        · rw [← hcomap, htop]; rfl
        · obtain ⟨pa, rfl⟩ := killAY_surjective c a
          obtain ⟨pb, rfl⟩ := killAY_surjective c b
          have hmem : pa * pb ∈ q.asIdeal := by
            rw [← hcomap]; change killAY c (pa * pb) ∈ I0; rwa [map_mul]
          rcases q.isPrime.mem_or_mem hmem with ha | hb
          · exact Or.inl (Ideal.mem_map_of_mem (killAY c).toRingHom ha)
          · exact Or.inr (Ideal.mem_map_of_mem (killAY c).toRingHom hb)
      exact ⟨⟨I0, hI0_prime⟩, PrimeSpectrum.ext hcomap⟩
  ext y
  change y ∈ Set.range ((πOver c).left ⁻¹ᵁ uxOpen c).ι ↔ y ∉ Set.range (iWOver c).left
  rw [Scheme.Opens.range_ι]
  change (πOver c).left y ∈ uxOpen c ↔ ¬ ∃ w : (YOver 0).left, (iWOver c).left w = y
  obtain ⟨b, q, rfl⟩ := (invGlueData (RY c) (fY c) (τY c) (τYHom_invol c)).ι_jointly_surjective y
  have hπy : (πOver c).left (invGlueι (RY c) (fY c) (τY c) (hτ := τYHom_invol c) b q) =
      invGlueι (RX c) (fX c) (τX c) (hτ := τXHom_invol c) b
        (Spec.map (CommRingCat.ofHom (inlXY c).toRingHom) q) :=
    congrArg (fun h : Spec (.of (RY c)) ⟶ _ => h q)
      (ι_invGlueOverMap (fX c) (fY c) (τX c) (τXHom_invol c) (τY c) (τYHom_invol c)
        (inlXY c) (inlXY_fX c) (inlXY_intertwine c) b)
  have : IsOpenImmersion (invGlueι (RY c) (fY c) (τY c) (hτ := τYHom_invol c) b) :=
    invGlueι_isOpenImmersion (RY c) (fY c) (τY c) b
  have : IsOpenImmersion (invGlueι (RX c) (fX c) (τX c) (hτ := τXHom_invol c) b) :=
    invGlueι_isOpenImmersion (RX c) (fX c) (τX c) b
  have hmem_ux : (πOver c).left (invGlueι (RY c) (fY c) (τY c) (hτ := τYHom_invol c) b q) ∈
      uxOpen c ↔ ∃ k : Fin c, MvPolynomial.X (some k) ∉ q.asIdeal := by
    rw [hπy]
    refine TopologicalSpace.Opens.mem_iSup.trans ?_
    constructor
    · rintro ⟨⟨b', k⟩, hbk⟩
      refine ⟨k, ?_⟩
      by_cases hbb : b' = b
      · subst hbb
        rw [(secX_basicOpen_eq c b' k).1] at hbk
        obtain ⟨px, hpx, hpxeq⟩ := hbk
        cases (invGlueι (RX c) (fX c) (τX c) (hτ := τXHom_invol c) b').isOpenEmbedding.injective
          hpxeq
        change inlXY c (MvPolynomial.X (some k)) ∉ q.asIdeal at hpx
        rwa [show inlXY c (MvPolynomial.X (some k)) = MvPolynomial.X (some k) from
          MvPolynomial.map_X _ _] at hpx
      · have hpre_eq := Scheme.preimage_basicOpen_top
          (invGlueι (RX c) (fX c) (τX c) (hτ := τXHom_invol c) b) (secX c (b', k))
        let qx : Spec (.of (RX c)) :=
          Spec.map (CommRingCat.ofHom (R := RX c) (S := RY c) (inlXY c).toRingHom) q
        have hpre : qx ∈ (Spec (.of (RX c))).basicOpen
            ((invGlueι (RX c) (fX c) (τX c) (hτ := τXHom_invol c) b).appTop
              (secX c (b', k))) := by
          rw [← hpre_eq]; exact hbk
        cases b <;> cases b'
        · exact False.elim (hbb rfl)
        · have hr : (invGlueι (RX c) (fX c) (τX c) (hτ := τXHom_invol c) false).appTop
              (secX c (true, k)) =
              (Scheme.ΓSpecIso (.of (RX c))).inv (fX c * MvPolynomial.X (some k)) :=
            invGlueSection_restrict_false (RX c) (fX c) (τX c) (τXHom_invol c)
              (fX c * MvPolynomial.X (some k)) (MvPolynomial.X (some k)) (τXHom_some c k)
          rw [hr, spec_basicOpen_inv, PrimeSpectrum.basicOpen_mul] at hpre
          have h2 : inlXY c (MvPolynomial.X (some k)) ∉ q.asIdeal := hpre.2
          rwa [show inlXY c (MvPolynomial.X (some k)) = MvPolynomial.X (some k) from
            MvPolynomial.map_X _ _] at h2
        · have hck : τX c (algebraMap (RX c) _ (fX c * MvPolynomial.X (some k))) =
              algebraMap (RX c) _ (MvPolynomial.X (some k)) := by
            change τXHom c (algebraMap (RX c) _ (fX c * MvPolynomial.X (some k))) = _
            rw [map_mul, map_mul, τXHom_fX, τXHom_some, map_mul, ← mul_assoc,
              mul_comm (IsLocalization.Away.invSelf (fX c)),
              IsLocalization.Away.mul_invSelf, one_mul]
          have hr : (invGlueι (RX c) (fX c) (τX c) (hτ := τXHom_invol c) true).appTop
              (secX c (false, k)) =
              (Scheme.ΓSpecIso (.of (RX c))).inv (fX c * MvPolynomial.X (some k)) :=
            invGlueSection_restrict_true (RX c) (fX c) (τX c) (τXHom_invol c)
              (MvPolynomial.X (some k)) (fX c * MvPolynomial.X (some k)) hck
          rw [hr, spec_basicOpen_inv, PrimeSpectrum.basicOpen_mul] at hpre
          have h2 : inlXY c (MvPolynomial.X (some k)) ∉ q.asIdeal := hpre.2
          rwa [show inlXY c (MvPolynomial.X (some k)) = MvPolynomial.X (some k) from
            MvPolynomial.map_X _ _] at h2
        · exact False.elim (hbb rfl)
    · rintro ⟨k, hk⟩
      refine ⟨(b, k), ?_⟩
      rw [(secX_basicOpen_eq c b k).1]
      let qx : Spec (.of (RX c)) :=
        Spec.map (CommRingCat.ofHom (R := RX c) (S := RY c) (inlXY c).toRingHom) q
      have hqx : qx ∈ PrimeSpectrum.basicOpen (MvPolynomial.X (some k)) := by
        change inlXY c (MvPolynomial.X (some k)) ∉ q.asIdeal
        rwa [show inlXY c (MvPolynomial.X (some k)) = MvPolynomial.X (some k) from
          MvPolynomial.map_X _ _]
      exact ⟨qx, hqx, rfl⟩
  have hmem_iW : (∃ w : (YOver 0).left,
      (iWOver c).left w = invGlueι (RY c) (fY c) (τY c) (hτ := τYHom_invol c) b q) ↔
      ∀ k : Fin c, MvPolynomial.X (some k) ∈ q.asIdeal := by
    rw [← hker_range q]
    constructor
    · rintro ⟨w, hw⟩
      have : IsOpenImmersion (invGlueι (RY 0) (fY 0) (τY 0) (hτ := τYHom_invol 0) b) :=
        invGlueι_isOpenImmersion (RY 0) (fY 0) (τY 0) b
      have hw_pre : w ∈ (iWOver c).left ⁻¹ᵁ
          (invGlueι (RY c) (fY c) (τY c) (hτ := τYHom_invol c) b).opensRange := ⟨q, hw.symm⟩
      have hpreW : (iWOver c).left ⁻¹ᵁ
          (invGlueι (RY c) (fY c) (τY c) (hτ := τYHom_invol c) b).opensRange =
          (invGlueι (RY 0) (fY 0) (τY 0) (hτ := τYHom_invol 0) b).opensRange :=
        invGlueOverMap_preimage_chart (fY c) (fY 0) (τY c) (τYHom_invol c) (τY 0) (τYHom_invol 0)
          (killAY c) (killAY_fY c) (killAY_intertwine c) b
      rw [hpreW] at hw_pre
      obtain ⟨q0, rfl⟩ := hw_pre
      refine ⟨q0,
        (invGlueι (RY c) (fY c) (τY c) (hτ := τYHom_invol c) b).isOpenEmbedding.injective ?_⟩
      have := congrArg (fun h : Spec (.of (RY 0)) ⟶ _ => h q0)
        (ι_invGlueOverMap (fY c) (fY 0) (τY c) (τYHom_invol c) (τY 0) (τYHom_invol 0)
          (killAY c) (killAY_fY c) (killAY_intertwine c) b)
      exact this.symm.trans hw
    · rintro ⟨q0, rfl⟩
      refine ⟨invGlueι (RY 0) (fY 0) (τY 0) (hτ := τYHom_invol 0) b q0, ?_⟩
      exact congrArg (fun h : Spec (.of (RY 0)) ⟶ _ => h q0)
        (ι_invGlueOverMap (fY c) (fY 0) (τY c) (τYHom_invol c) (τY 0) (τYHom_invol 0)
          (killAY c) (killAY_fY c) (killAY_intertwine c) b)
  exact hmem_ux.trans (not_forall.symm.trans (not_congr hmem_iW.symm))

instance jUOver_isOpenImmersion (c : ℕ) : IsOpenImmersion (jUOver c).left :=
  inferInstanceAs (IsOpenImmersion ((πOver c).left ⁻¹ᵁ uxOpen c).ι)

/-- Restricted left `sl2Over`-action on `UOver c = (πOver c)⁻¹(uxOpen c)`. -/
noncomputable def actUOver (c : ℕ) : sl2Over ⊗ UOver c ⟶ UOver c := by
  have hrange : Set.range ((sl2Over ◁ jUOver c) ≫ γ[sl2Over, YOver c]).left ⊆
      Set.range (jUOver c).left := by
    rintro _ ⟨z, rfl⟩
    rw [show Set.range (jUOver c).left = ((πOver c).left ⁻¹ᵁ uxOpen c : Set (YOver c).left) from
      Scheme.Opens.range_ι _]
    change (((sl2Over ◁ jUOver c) ≫ γ[sl2Over, YOver c]) ≫ πOver c).left z ∈ uxOpen c
    rw [Category.assoc, πOver_inv, whiskerLeft_snd_assoc]
    exact ((snd sl2Over (UOver c)).left z).2
  exact Over.homMk
    (IsOpenImmersion.lift (jUOver c).left ((sl2Over ◁ jUOver c) ≫ γ[sl2Over, YOver c]).left hrange)
    (by
      rw [← Over.w (jUOver c), ← Category.assoc, IsOpenImmersion.lift_fac]
      exact ((sl2Over ◁ jUOver c) ≫ γ[sl2Over, YOver c]).w)

lemma actUOver_fac (c : ℕ) :
    (sl2Over ◁ jUOver c) ≫ γ[sl2Over, YOver c] = actUOver c ≫ jUOver c := by
  ext1; exact (IsOpenImmersion.lift_fac _ _ _).symm

private lemma modObj_mono_laws {G U Y : Over baseC} [MonObj G] [ModObj G Y]
    (j : U ⟶ Y) (_ : Mono j) (a : G ⊗ U ⟶ U) (hfac : (G ◁ j) ≫ γ[G, Y] = a ≫ j) :
    ((η[G] ▷ U) ≫ a = (λ_ U).hom) ∧
      ((μ[G] ▷ U) ≫ a = (α_ G G U).hom ≫ (G ◁ a) ≫ a) := by
  have hone : (η[G] ▷ Y) ≫ γ[G, Y] = (λ_ Y).hom := ModObj.one_smul Y
  have hmul : (μ[G] ▷ Y) ≫ γ[G, Y] = (α_ G G Y).hom ≫ (G ◁ γ[G, Y]) ≫ γ[G, Y] := ModObj.mul_smul Y
  refine ⟨?_, ?_⟩
  · apply (cancel_mono j).mp
    rw [Category.assoc, ← hfac, ← Category.assoc]
    have h1 : (η[G] ▷ U) ≫ (G ◁ j) = (𝟙_ (Over baseC) ◁ j) ≫ (η[G] ▷ Y) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp only [Category.assoc, whiskerRight_fst, whiskerLeft_fst]
        rw [← Category.assoc _ _ η[G]]
        exact congrArg (· ≫ η[G]) (toUnit_unique _ _)
      · simp only [Category.assoc, whiskerLeft_snd, whiskerRight_snd, whiskerRight_snd_assoc]
    rw [h1, Category.assoc, hone, ← leftUnitor_naturality]
  · apply (cancel_mono j).mp
    rw [Category.assoc, ← hfac, ← Category.assoc]
    have h1 : (μ[G] ▷ U) ≫ (G ◁ j) = ((G ⊗ G) ◁ j) ≫ (μ[G] ▷ Y) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp only [Category.assoc, whiskerRight_fst, whiskerLeft_fst, whiskerLeft_fst_assoc]
      · simp only [Category.assoc, whiskerLeft_snd, whiskerRight_snd, whiskerRight_snd_assoc]
    have h2 : (G ◁ (G ◁ j)) ≫ (G ◁ γ[G, Y]) = (G ◁ a) ≫ (G ◁ j) := by
      rw [← whiskerLeft_comp, hfac, whiskerLeft_comp]
    have h3 : ((G ⊗ G) ◁ j) ≫ (α_ G G Y).hom = (α_ G G U).hom ≫ (G ◁ (G ◁ j)) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [h1, Category.assoc, hmul, ← Category.assoc, h3]
    simp only [Category.assoc]
    rw [← Category.assoc (G ◁ (G ◁ j)), h2, Category.assoc, hfac]

noncomputable instance instModObjUOver (c : ℕ) : ModObj sl2Over (UOver c) where
  smul := actUOver c
  one_smul := (modObj_mono_laws (jUOver c)
    ⟨fun _ _ h => Over.OverMorphism.ext ((cancel_mono (jUOver c).left).mp (congrArg Over.Hom.left
      h))⟩
    (actUOver c) (actUOver_fac c)).1
  mul_smul := (modObj_mono_laws (jUOver c)
    ⟨fun _ _ h => Over.OverMorphism.ext ((cancel_mono (jUOver c).left).mp (congrArg Over.Hom.left
      h))⟩
    (actUOver c) (actUOver_fac c)).2

lemma jUOver_equivComplement (c : ℕ) :
    IsEquivariantComplementOpen sl2Over (YOver c) (YOver 0) (UOver c) (iWOver c) (jUOver c) :=
  ⟨jUOver_isOpenImmersion c, jUOver_range_eq_compl c, actUOver_fac c⟩

lemma πUOver_torsor_quotient (c : ℕ) (hc : 2 ≤ c) :
    IsGTorsor sl2Over (UOver c) (UXOver c) (πUOver c) ∧
      IsGeometricQuotient sl2Over (UOver c) (UXOver c) (πUOver c) := by
  have : (UXOver c).left.IsSeparated := (UXOver_props c hc).1.2.1
  have hinvU : γ[sl2Over, UOver c] ≫ πUOver c = snd sl2Over (UOver c) ≫ πUOver c := by
    have : Mono (jUXOver c) := ⟨fun a b h => by
      ext1; exact (cancel_mono (uxOpen c).ι).mp (congrArg Over.Hom.left h)⟩
    change actUOver c ≫ πUOver c = snd sl2Over (UOver c) ≫ πUOver c
    rw [← cancel_mono (jUXOver c), Category.assoc, Category.assoc, πUOver_comm,
      ← Category.assoc, ← actUOver_fac, Category.assoc, πOver_inv, whiskerLeft_snd_assoc]
  let V : Bool → (UXOver c).left.Opens := fun b => (uxOpen c).ι ⁻¹ᵁ xChartOpen c b
  have hcov : ⨆ b : Bool, V b = ⊤ := by
    rw [eq_top_iff]; intro x _; rw [TopologicalSpace.Opens.mem_iSup]
    obtain ⟨b, p, hp⟩ :=
      (invGlueData (RX c) (fX c) (τX c) (τXHom_invol c)).ι_jointly_surjective x.1
    exact ⟨b, ⟨p, hp⟩⟩
  have htr : ∀ b : Bool, LocalTriv sl2Over (πUOver c) (V b) := fun b =>
    @LocalTriv.restrictOpen sl2Over (YOver c) (XOver c) _ _ (πOver c) (xChartOpen c b)
      (πOverLocalTriv c b) (uxOpen c) (instModObjUOver c) (actUOver_fac c)
  have hres := torsor_quotient_free_of_localTriv sl2Over (πUOver c) hinvU V hcov htr
  exact ⟨hres.1, hres.2.1⟩

end ConcreteCounterexample

end Mo244333

/-- Disproof of MathOverflow 244333: for every codimension threshold `c ≥ 2`, the connected
semisimple complex algebraic group `G = SL₂(ℂ)` acts scheme-theoretically freely on the smooth
quasi-affine complex variety `Y = Tot(𝒪_{ℙ¹}(-1)^{⊕ c}) ×_{ℙ¹} Isom_{det=1}(𝒪², 𝒪(1) ⊕ 𝒪(-1))`,
with fpqc `G`-torsor and geometric quotient `π : Y ⟶ X = Tot(𝒪_{ℙ¹}(-1)^{⊕ c})` restricting away
from the closed `G`-stable codimension-`c` subvariety `W = Isom_{det=1}(𝒪², 𝒪(1) ⊕ 𝒪(-1))` (over
the zero section of `X`) to an fpqc `G`-torsor geometric quotient onto the smooth quasi-affine open
variety `X \ ℙ¹`, whereas the smooth complex variety `X` itself is not quasi-affine. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_244333.main) := by
  rintro ⟨c, hc, H⟩
  have ⟨hYvar, hYsm, hYqa⟩ :
      OMA.S_mo_244333.IsComplexVariety (Mo244333.YOver c) ∧
        Smooth (Mo244333.YOver c).hom ∧ (Mo244333.YOver c).left.IsQuasiAffine :=
    ⟨Mo244333.YOver_isComplexVariety c, Mo244333.YOver_smooth c, Mo244333.YOver_isQuasiAffine c⟩
  have ⟨hπTors, hπQuot, hYfree⟩ := Mo244333.πOver_torsor_quotient_free c
  have ⟨hUXvar, hUXsm, hUXqa⟩ := Mo244333.UXOver_props c hc
  have ⟨hπUTors, hπUQuot⟩ := Mo244333.πUOver_torsor_quotient c hc
  have hjUX : IsOpenImmersion (Mo244333.jUXOver c).left :=
    inferInstanceAs (IsOpenImmersion (Mo244333.uxOpen c).ι)
  exact Mo244333.XOver_not_isQuasiAffine c
    (H Mo244333.sl2Over (Mo244333.YOver c) (Mo244333.XOver c)
      (Mo244333.YOver 0) (Mo244333.UOver c) (Mo244333.UXOver c)
      (Mo244333.πOver c) (Mo244333.iWOver c) (Mo244333.jUOver c)
      (Mo244333.jUXOver c) (Mo244333.πUOver c)
      Mo244333.isConnectedSemisimpleAlgGroup_sl2Over
      hYvar hYsm hYqa hYfree
      (Mo244333.XOver_isComplexVariety c) (Mo244333.XOver_smooth c)
      hπQuot hπTors
      (Mo244333.iWOver_closedGStable c)
      (Mo244333.jUOver_equivComplement c)
      hjUX
      (Mo244333.πUOver_comm c)
      hUXvar hUXsm hUXqa
      hπUQuot hπUTors)
