import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Abelian
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Submodule
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# MathOverflow 156888

Let `X` be a smooth projective surface in `ℙ³` containing a line `l`, and let `C` be the curve
corresponding to the divisor `2l`. Let `p ∈ C` be a closed point, `U := C \ {p}`, and
`i : U ↪ C` the natural open immersion. Letting `ℐ_C` be the ideal sheaf of `C` in `ℙ³` and
`i_!` the extension by zero (Hartshorne, *Algebraic Geometry*, Ex. II.1.19), there is a natural
injective morphism

  `π : ℋom_C(ℐ_C / ℐ_C², i_!(𝒪_C|_U)) ⟶ i_*(ℋom_U(i*(ℐ_C / ℐ_C²), 𝒪_U))`

given by restriction of morphisms from `C` to `U`. The question asks whether the induced morphism
on global sections `H⁰(i_*(ℋom_U(i*(ℐ_C / ℐ_C²), 𝒪_U))) → H⁰(coker π)` is surjective.

Source: https://mathoverflow.net/questions/156888
-/

namespace OMA.S_mo_156888

open scoped AlgebraicGeometry
open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace

/-- The homogeneous coordinate ring `ℂ[x₀, x₁, x₂, x₃]` of `ℙ³_ℂ`. -/
abbrev Poly3 : Type := MvPolynomial (Fin 4) ℂ

/-- Standard degree grading on `ℂ[x₀, x₁, x₂, x₃]`. -/
noncomputable abbrev poly3Grading : ℕ → Submodule ℂ Poly3 :=
  MvPolynomial.homogeneousSubmodule (Fin 4) ℂ

noncomputable instance : GradedAlgebra poly3Grading := MvPolynomial.gradedAlgebra

/-- Complex projective 3-space `ℙ³_ℂ = Proj ℂ[x₀, x₁, x₂, x₃]`. -/
noncomputable abbrev projSpace3 : Scheme := Proj poly3Grading

/-- The `k`-th standard affine open `D_+(x_k) ⊆ ℙ³_ℂ`. -/
noncomputable def projStdAffineOpen (k : Fin 4) : projSpace3.affineOpens :=
  ⟨Proj.basicOpen poly3Grading (MvPolynomial.X k),
    Proj.isAffineOpen_basicOpen poly3Grading (MvPolynomial.X k)
      (MvPolynomial.isHomogeneous_X ℂ k) Nat.one_pos⟩

/-- The dehomogenization `L / x_k ∈ Γ(ℙ³_ℂ, D_+(x_k))` of a homogeneous linear form `L`. -/
noncomputable def dehomogLinear (k : Fin 4) (L : Poly3) (hL : L ∈ poly3Grading 1) :
    Γ(projSpace3, (projStdAffineOpen k).1) :=
  (Proj.basicOpenIsoAway poly3Grading (MvPolynomial.X k)
    (MvPolynomial.isHomogeneous_X ℂ k) Nat.one_pos).hom
    (HomogeneousLocalization.Away.mk poly3Grading
      (MvPolynomial.isHomogeneous_X ℂ k) 1 L ((one_mul 1).symm ▸ hL))

/-- An ideal sheaf `IX` cuts out a smooth projective surface `X ⊆ ℙ³_ℂ` over `ℂ`. -/
def IsSmoothProjectiveSurface (IX : projSpace3.IdealSheafData) : Prop :=
  Nonempty IX.subscheme ∧
    IrreducibleSpace IX.subscheme ∧
    SmoothOfRelativeDimension 2 (IX.subschemeι ≫ Proj.toSpecZero poly3Grading)

/-- An ideal sheaf `Il` cuts out a projective line `l = V_+(L₁, L₂) ⊆ ℙ³_ℂ` defined by two
`ℂ`-linearly independent homogeneous linear forms `L₁, L₂`. -/
def IsProjectiveLine (Il : projSpace3.IdealSheafData) : Prop :=
  ∃ (L₁ L₂ : Poly3) (h₁ : L₁ ∈ poly3Grading 1) (h₂ : L₂ ∈ poly3Grading 1),
    LinearIndependent ℂ ![L₁, L₂] ∧
      ∀ k : Fin 4, Il.ideal (projStdAffineOpen k) =
        Ideal.span {dehomogLinear k L₁ h₁, dehomogLinear k L₂ h₂}

/-- The ideal sheaf `ℐ_C = ℐ_X + ℐ_l²` in `ℙ³_ℂ` of the curve `C` corresponding to the effective
Cartier divisor `2l` on a smooth projective surface `X ⊆ ℙ³_ℂ` containing `l` (`IX ≤ Il`). -/
noncomputable def doubleLineIdeal (IX Il : projSpace3.IdealSheafData) :
    projSpace3.IdealSheafData :=
  IX ⊔ Il ^ 2

/-- Submodule presheaf of `𝒪_Y` associated to an ideal sheaf `I` on a scheme `Y`. -/
noncomputable def idealPresheafSubmodule {Y : Scheme} (I : Y.IdealSheafData) :
    (PresheafOfModules.unit Y.ringCatSheaf.obj).Submodule where
  obj W :=
    { carrier := {s : Γ(Y, W.unop) | ∀ (V : Y.affineOpens) (h : V.1 ≤ W.unop),
        Y.presheaf.map (homOfLE h).op s ∈ I.ideal V}
      add_mem' := fun ha hb V h =>
        (map_add (Y.presheaf.map (homOfLE h).op).hom _ _).symm ▸ add_mem (ha V h) (hb V h)
      zero_mem' := fun V h =>
        (map_zero (Y.presheaf.map (homOfLE h).op).hom).symm ▸ (I.ideal V).zero_mem
      smul_mem' := fun r _ ha V h =>
        (map_mul (Y.presheaf.map (homOfLE h).op).hom r _).symm ▸
          (I.ideal V).mul_mem_left _ (ha V h) }
  map {W₁ _} f s hs V h :=
    have h' : V.1 ≤ W₁.unop := h.trans (leOfHom f.unop)
    have hcomp : Y.presheaf.map (homOfLE h).op (Y.presheaf.map f s) =
        Y.presheaf.map (homOfLE h').op s :=
      RingHom.ext_iff.mp (CommRingCat.hom_ext_iff.mp
        ((Y.presheaf.map_comp f (homOfLE h).op).symm.trans
          (congrArg Y.presheaf.map (Subsingleton.elim (f ≫ (homOfLE h).op) (homOfLE h').op)))) s
    hcomp.symm ▸ hs V h'

/-- The conormal sheaf `ℐ / ℐ²` as an `𝒪_Z`-module on the closed subscheme `Z = V(ℐ) ⊆ Y`. -/
noncomputable def conormalModule {Y : Scheme} (I : Y.IdealSheafData) :
    I.subscheme.Modules :=
  have hle : idealPresheafSubmodule (I ^ 2) ≤ idealPresheafSubmodule I :=
    fun _ _ hs V h => Ideal.pow_le_self (Nat.succ_ne_zero 1) (hs V h)
  (Scheme.Modules.pullback I.subschemeι).obj
    ((PresheafOfModules.sheafification (𝟙 Y.ringCatSheaf.obj)).obj
      (Limits.cokernel (PresheafOfModules.Submodule.homOfLE hle)))

/-- The complementary open `U = C \ {p}` of a closed point `p ∈ C`. -/
def puncturedOpen (C : Scheme) (p : C) (hp : IsClosed ({p} : Set C)) : C.Opens :=
  ⟨{p}ᶜ, hp.isOpen_compl⟩

/-- The Hartshorne Ex. II.1.19 submodule presheaf of `𝒪_C` for `i : U ↪ C`, assigning `𝒪_C(V)`
(`⊤`) when `V ≤ U` and `0` (`⊥`) otherwise. -/
noncomputable def extByZeroSubmodule {C : Scheme} (U : C.Opens) :
    (PresheafOfModules.unit C.ringCatSheaf.obj).Submodule where
  obj V := @ite _ (V.unop ≤ U) (Classical.propDecidable _) ⊤ ⊥
  map {V₁ _} f s hs :=
    @dite _ (V₁.unop ≤ U) (Classical.propDecidable _)
      (fun h₁ => (if_pos ((leOfHom f.unop).trans h₁)).symm ▸ Submodule.mem_top)
      (fun h₁ =>
        have hs0 : s = 0 := (Submodule.mem_bot _).mp (if_neg h₁ ▸ hs)
        hs0.symm ▸ zero_mem _)

/-- The extension by zero `i_!(𝒪_C|_U)` (Hartshorne Ex. II.1.19) as an `𝒪_C`-module. -/
noncomputable def extByZeroModule {C : Scheme} (U : C.Opens) : C.Modules :=
  (PresheafOfModules.sheafification (𝟙 C.ringCatSheaf.obj)).obj
    (extByZeroSubmodule U).toPresheafOfModules

/-- The structure sheaf `𝒪_Y` viewed as an object of `Y.Modules`. -/
noncomputable def structureModule (Y : Scheme) : Y.Modules :=
  SheafOfModules.unit Y.ringCatSheaf

/-- The canonical `𝒪_C`-module inclusion `i_!(𝒪_C|_U) ⟶ i_* 𝒪_U` restricting to the identity on
opens `V ≤ U`. -/
noncomputable def extByZeroInclusion {C : Scheme} (U : C.Opens) :
    extByZeroModule U ⟶ (Scheme.Modules.pushforward U.ι).obj (structureModule U.toScheme) :=
  let toOC : extByZeroModule U ⟶ structureModule C :=
    ((PresheafOfModules.sheafificationAdjunction (𝟙 C.ringCatSheaf.obj)).homEquiv
      (extByZeroSubmodule U).toPresheafOfModules (structureModule C)).symm
      (extByZeroSubmodule U).ι
  toOC ≫
    (Scheme.Modules.restrictAdjunction U.ι).unit.app (structureModule C) ≫
    (Scheme.Modules.pushforward U.ι).map (Scheme.Modules.restrictUnitIso U.ι).hom

/-- A morphism `M|_V ⟶ N|_V` of `𝒪_Y|_V`-modules over an open subset `V ⊆ Y`: a natural family
of `Γ(Y, W)`-linear maps `Γ(M, W) →ₗ[Γ(Y, W)] Γ(N, W)` indexed by all opens `W ≤ V`. -/
structure LocalModuleHom {Y : Scheme} (M N : Y.Modules) (V : Y.Opens) where
  app : ∀ (W : Y.Opens), W ≤ V → (Γ(M, W) →ₗ[Γ(Y, W)] Γ(N, W))
  naturality : ∀ {W₁ W₂ : Y.Opens} (h₁ : W₁ ≤ V) (h₂ : W₂ ≤ W₁) (m : Γ(M, W₁)),
    app W₂ (h₂.trans h₁) (M.presheaf.map (homOfLE h₂).op m) =
      N.presheaf.map (homOfLE h₂).op (app W₁ h₁ m)

noncomputable instance {Y : Scheme} (M N : Y.Modules) (V : Y.Opens) :
    Zero (LocalModuleHom M N V) :=
  ⟨⟨fun _ _ => 0, fun _ _ _ => (map_zero _).symm⟩⟩

noncomputable instance {Y : Scheme} (M N : Y.Modules) (V : Y.Opens) :
    Add (LocalModuleHom M N V) :=
  ⟨fun φ ψ => ⟨fun W h => φ.app W h + ψ.app W h, fun h₁ h₂ m =>
    (congrArg₂ (· + ·) (φ.naturality h₁ h₂ m) (ψ.naturality h₁ h₂ m)).trans
      (map_add _ _ _).symm⟩⟩

noncomputable instance {Y : Scheme} (M N : Y.Modules) (V : Y.Opens) :
    Neg (LocalModuleHom M N V) :=
  ⟨fun φ => ⟨fun W h => -φ.app W h, fun h₁ h₂ m =>
    (congrArg Neg.neg (φ.naturality h₁ h₂ m)).trans (map_neg _ _).symm⟩⟩

noncomputable instance {Y : Scheme} (M N : Y.Modules) (V : Y.Opens) :
    Sub (LocalModuleHom M N V) :=
  ⟨fun φ ψ => ⟨fun W h => φ.app W h - ψ.app W h, fun h₁ h₂ m =>
    (congrArg₂ (· - ·) (φ.naturality h₁ h₂ m) (ψ.naturality h₁ h₂ m)).trans
      (map_sub _ _ _).symm⟩⟩

noncomputable instance {Y : Scheme} (M N : Y.Modules) (V : Y.Opens) :
    SMul ℕ (LocalModuleHom M N V) :=
  ⟨fun n φ => ⟨fun W h => n • φ.app W h, fun h₁ h₂ m =>
    (congrArg (n • ·) (φ.naturality h₁ h₂ m)).trans (map_nsmul _ n _).symm⟩⟩

noncomputable instance {Y : Scheme} (M N : Y.Modules) (V : Y.Opens) :
    SMul ℤ (LocalModuleHom M N V) :=
  ⟨fun n φ => ⟨fun W h => n • φ.app W h, fun h₁ h₂ m =>
    (congrArg (n • ·) (φ.naturality h₁ h₂ m)).trans (map_zsmul _ n _).symm⟩⟩

/-- Canonical equivalence packing `LocalModuleHom M N V` as a subtype of natural linear maps. -/
def localModuleHomEquiv {Y : Scheme} (M N : Y.Modules) (V : Y.Opens) :
    LocalModuleHom M N V ≃
      {a : ∀ (W : Y.Opens), W ≤ V → (Γ(M, W) →ₗ[Γ(Y, W)] Γ(N, W)) //
        ∀ {W₁ W₂ : Y.Opens} (h₁ : W₁ ≤ V) (h₂ : W₂ ≤ W₁) (m : Γ(M, W₁)),
          a W₂ (h₂.trans h₁) (M.presheaf.map (homOfLE h₂).op m) =
            N.presheaf.map (homOfLE h₂).op (a W₁ h₁ m)} where
  toFun φ := ⟨φ.app, φ.naturality⟩
  invFun s := ⟨s.1, s.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable instance {Y : Scheme} (M N : Y.Modules) (V : Y.Opens) :
    AddCommGroup (LocalModuleHom M N V) where
  add_assoc _ _ _ := (localModuleHomEquiv M N V).injective
    (Subtype.ext (funext fun _ => funext fun _ => add_assoc _ _ _))
  zero_add _ := (localModuleHomEquiv M N V).injective
    (Subtype.ext (funext fun _ => funext fun _ => zero_add _))
  add_zero _ := (localModuleHomEquiv M N V).injective
    (Subtype.ext (funext fun _ => funext fun _ => add_zero _))
  nsmul := (· • ·)
  nsmul_zero _ := (localModuleHomEquiv M N V).injective
    (Subtype.ext (funext fun _ => funext fun _ => zero_smul _ _))
  nsmul_succ n _ := (localModuleHomEquiv M N V).injective
    (Subtype.ext (funext fun _ => funext fun _ => succ_nsmul _ n))
  sub_eq_add_neg _ _ := (localModuleHomEquiv M N V).injective
    (Subtype.ext (funext fun _ => funext fun _ => sub_eq_add_neg _ _))
  zsmul := (· • ·)
  zsmul_zero' _ := (localModuleHomEquiv M N V).injective
    (Subtype.ext (funext fun _ => funext fun _ => zero_smul _ _))
  zsmul_succ' n _ := (localModuleHomEquiv M N V).injective
    (Subtype.ext (funext fun _ => funext fun _ => SubNegMonoid.zsmul_succ' n _))
  zsmul_neg' n _ := (localModuleHomEquiv M N V).injective
    (Subtype.ext (funext fun _ => funext fun _ => SubNegMonoid.zsmul_neg' n _))
  neg_add_cancel _ := (localModuleHomEquiv M N V).injective
    (Subtype.ext (funext fun _ => funext fun _ => neg_add_cancel _))
  add_comm _ _ := (localModuleHomEquiv M N V).injective
    (Subtype.ext (funext fun _ => funext fun _ => add_comm _ _))

noncomputable instance localModuleHomModule {Y : Scheme} (M N : Y.Modules) (V : Y.Opensᵒᵖ) :
    Module (Y.ringCatSheaf.obj.obj V) (LocalModuleHom M N V.unop) where
  smul r φ :=
    { app := fun W h => (Y.presheaf.map (homOfLE h).op r) • φ.app W h
      naturality := fun {W₁ _} h₁ h₂ m =>
        have hcomp : Y.presheaf.map (homOfLE h₂).op (Y.presheaf.map (homOfLE h₁).op r) =
            Y.presheaf.map (homOfLE (h₂.trans h₁)).op r :=
          RingHom.ext_iff.mp (CommRingCat.hom_ext_iff.mp
            ((Y.presheaf.map_comp (homOfLE h₁).op (homOfLE h₂).op).symm.trans
              (congrArg Y.presheaf.map (Subsingleton.elim _ _)))) r
        (congrArg ((Y.presheaf.map (homOfLE (h₂.trans h₁)).op r) • ·)
          (φ.naturality h₁ h₂ m)).trans
          (hcomp ▸ (N.map_smul (homOfLE h₂) (Y.presheaf.map (homOfLE h₁).op r)
            (φ.app W₁ h₁ m)).symm) }
  one_smul φ := (localModuleHomEquiv M N V.unop).injective (Subtype.ext
    (funext fun _ => funext fun h => (congrArg (· • φ.app _ h)
      (map_one (Y.presheaf.map (homOfLE h).op).hom)).trans (one_smul _ _)))
  mul_smul r s φ := (localModuleHomEquiv M N V.unop).injective (Subtype.ext
    (funext fun _ => funext fun h => (congrArg (· • φ.app _ h)
      (map_mul (Y.presheaf.map (homOfLE h).op).hom r s)).trans (mul_smul _ _ _)))
  smul_zero _ := (localModuleHomEquiv M N V.unop).injective
    (Subtype.ext (funext fun _ => funext fun _ => smul_zero _))
  smul_add _ _ _ := (localModuleHomEquiv M N V.unop).injective
    (Subtype.ext (funext fun _ => funext fun _ => smul_add _ _ _))
  add_smul r s φ := (localModuleHomEquiv M N V.unop).injective (Subtype.ext
    (funext fun _ => funext fun h => (congrArg (· • φ.app _ h)
      (map_add (Y.presheaf.map (homOfLE h).op).hom r s)).trans (add_smul _ _ _)))
  zero_smul φ := (localModuleHomEquiv M N V.unop).injective (Subtype.ext
    (funext fun _ => funext fun h => (congrArg (· • φ.app _ h)
      (map_zero (Y.presheaf.map (homOfLE h).op).hom)).trans (zero_smul _ _)))

/-- Restriction of a local `𝒪_Y`-module morphism from `V₁` to `V₂ ≤ V₁`. -/
def LocalModuleHom.res {Y : Scheme} {M N : Y.Modules} {V₁ V₂ : Y.Opens} (h : V₂ ≤ V₁)
    (φ : LocalModuleHom M N V₁) : LocalModuleHom M N V₂ where
  app W hW := φ.app W (hW.trans h)
  naturality h₁ h₂ m := φ.naturality (h₁.trans h) h₂ m

/-- The internal sheaf Hom presheaf `V ↦ Hom_{𝒪_Y|_V}(M|_V, N|_V)` of `𝒪_Y`-modules. -/
noncomputable def sheafHomPresheaf {Y : Scheme} (M N : Y.Modules) : Y.PresheafOfModules where
  obj V := ModuleCat.of (Y.ringCatSheaf.obj.obj V) (LocalModuleHom M N V.unop)
  map {_ V₂} f :=
    ModuleCat.ofHom
      (Y := (ModuleCat.restrictScalars (Y.ringCatSheaf.obj.map f).hom).obj
        (ModuleCat.of (Y.ringCatSheaf.obj.obj V₂) (LocalModuleHom M N V₂.unop)))
      { toFun := LocalModuleHom.res (leOfHom f.unop)
        map_add' := fun _ _ => rfl
        map_smul' := fun r φ =>
          (localModuleHomEquiv M N V₂.unop).injective (Subtype.ext
            (funext fun _ => funext fun hW =>
              congrArg (· • φ.app _ (hW.trans (leOfHom f.unop)))
                (RingHom.ext_iff.mp (CommRingCat.hom_ext_iff.mp
                  ((Y.presheaf.map_comp f (homOfLE hW).op).symm.trans
                    (congrArg Y.presheaf.map (Subsingleton.elim _ _)))) r).symm)) }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The internal sheaf Hom `ℋom_Y(M, N)` as an `𝒪_Y`-module. -/
noncomputable def sheafHom {Y : Scheme} (M N : Y.Modules) : Y.Modules :=
  (PresheafOfModules.sheafification (𝟙 Y.ringCatSheaf.obj)).obj (sheafHomPresheaf M N)

/-- Restriction of a local `𝒪_C`-module morphism `φ : E|_V ⟶ (i_!(𝒪_C|_U))|_V` along `i = U.ι`
to a local `𝒪_U`-module morphism `(i* E)|_{i⁻¹(V)} ⟶ 𝒪_U|_{i⁻¹(V)}`. -/
noncomputable def restrictLocalHom {C : Scheme} (U : C.Opens) (E : C.Modules) (V : C.Opens)
    (φ : LocalModuleHom E (extByZeroModule U) V) :
    LocalModuleHom (E.restrict U.ι) (structureModule U.toScheme) (U.ι ⁻¹ᵁ V) where
  app W hW :=
    have hWV : U.ι ''ᵁ W ≤ V :=
      (Scheme.Hom.image_mono U.ι hW).trans (U.ι.image_preimage_le V)
    have hpre : W ≤ U.ι ⁻¹ᵁ (U.ι ''ᵁ W) := (U.ι.preimage_image_eq W).ge
    { toFun := fun m =>
        U.toScheme.presheaf.map (homOfLE hpre).op
          ((extByZeroInclusion U).app (U.ι ''ᵁ W) (φ.app (U.ι ''ᵁ W) hWV m))
      map_add' := fun a b =>
        (congrArg (U.toScheme.presheaf.map (homOfLE hpre).op)
          ((congrArg ((extByZeroInclusion U).app (U.ι ''ᵁ W)) (map_add _ a b)).trans
            (map_add _ _ _))).trans (map_add _ _ _)
      map_smul' := fun r m =>
        let r' : Γ(C, U.ι ''ᵁ W) := (U.ι.appIso W).inv r
        let m' : Γ(E, U.ι ''ᵁ W) := m
        have h1 : φ.app (U.ι ''ᵁ W) hWV (r' • m') = r' • φ.app (U.ι ''ᵁ W) hWV m' :=
          (φ.app (U.ι ''ᵁ W) hWV).map_smul r' m'
        let y : Γ(U.toScheme, U.ι ⁻¹ᵁ (U.ι ''ᵁ W)) :=
          (extByZeroInclusion U).app (U.ι ''ᵁ W) (φ.app (U.ι ''ᵁ W) hWV m')
        have h2 : (extByZeroInclusion U).app (U.ι ''ᵁ W) (r' • φ.app (U.ι ''ᵁ W) hWV m') =
            U.ι.app (U.ι ''ᵁ W) r' * y :=
          Scheme.Modules.Hom.app_smul (extByZeroInclusion U) r' _
        have hr : U.toScheme.presheaf.map (homOfLE hpre).op (U.ι.app (U.ι ''ᵁ W) r') = r :=
          (RingHom.ext_iff.mp (CommRingCat.hom_ext_iff.mp (U.ι.appIso_hom' W).symm) r').trans
            (RingHom.ext_iff.mp (CommRingCat.hom_ext_iff.mp (U.ι.appIso W).inv_hom_id) r)
        (congrArg (U.toScheme.presheaf.map (homOfLE hpre).op)
          ((congrArg ((extByZeroInclusion U).app (U.ι ''ᵁ W)) h1).trans h2)).trans
          ((map_mul (U.toScheme.presheaf.map (homOfLE hpre).op).hom _ y).trans
            (congrArg (· * U.toScheme.presheaf.map (homOfLE hpre).op y) hr)) }
  naturality {W₁ W₂} h₁ h₂ m :=
    have h₁' : U.ι ''ᵁ W₁ ≤ V := (Scheme.Hom.image_mono U.ι h₁).trans (U.ι.image_preimage_le V)
    have h₂₁ : U.ι ''ᵁ W₂ ≤ U.ι ''ᵁ W₁ := Scheme.Hom.image_mono U.ι h₂
    have hp₁ : W₁ ≤ U.ι ⁻¹ᵁ (U.ι ''ᵁ W₁) := (U.ι.preimage_image_eq W₁).ge
    have hp₂ : W₂ ≤ U.ι ⁻¹ᵁ (U.ι ''ᵁ W₂) := (U.ι.preimage_image_eq W₂).ge
    have hnatι := congrFun (congrArg DFunLike.coe (congrArg AddCommGrpCat.Hom.hom
      ((extByZeroInclusion U).mapPresheaf.naturality (homOfLE h₂₁).op)))
      (φ.app (U.ι ''ᵁ W₁) h₁' m)
    have hsq : ((Opens.map U.ι.base).map (homOfLE h₂₁)).op ≫ (homOfLE hp₂).op =
        (homOfLE hp₁).op ≫ (homOfLE h₂).op := Subsingleton.elim _ _
    (congrArg (U.toScheme.presheaf.map (homOfLE hp₂).op)
      ((congrArg ((extByZeroInclusion U).app (U.ι ''ᵁ W₂)) (φ.naturality h₁' h₂₁ m)).trans
        hnatι)).trans
      (RingHom.ext_iff.mp (CommRingCat.hom_ext_iff.mp
        ((U.toScheme.presheaf.map_comp
            ((Opens.map U.ι.base).map (homOfLE h₂₁)).op (homOfLE hp₂).op).symm.trans
          ((congrArg U.toScheme.presheaf.map hsq).trans
            (U.toScheme.presheaf.map_comp (homOfLE hp₁).op (homOfLE h₂).op)))) _)

/-- The natural injective restriction morphism
`π : ℋom_C(E, i_!(𝒪_C|_U)) ⟶ i_*(ℋom_U(i* E, 𝒪_U))` of `𝒪_C`-modules. -/
noncomputable def restrictionHom {C : Scheme} (U : C.Opens) (E : C.Modules) :
    sheafHom E (extByZeroModule U) ⟶
      (Scheme.Modules.pushforward U.ι).obj
        (sheafHom (E.restrict U.ι) (structureModule U.toScheme)) :=
  let P₁ := sheafHomPresheaf E (extByZeroModule U)
  let P₂ := sheafHomPresheaf (E.restrict U.ι) (structureModule U.toScheme)
  let S₂ := sheafHom (E.restrict U.ι) (structureModule U.toScheme)
  let toSh : P₂ ⟶ S₂.val :=
    (PresheafOfModules.sheafificationAdjunction (𝟙 U.toScheme.ringCatSheaf.obj)).unit.app P₂
  ((PresheafOfModules.sheafificationAdjunction (𝟙 C.ringCatSheaf.obj)).homEquiv
    P₁ ((Scheme.Modules.pushforward U.ι).obj S₂)).symm
    (PresheafOfModules.homMk
      { app := fun V =>
          AddCommGrpCat.ofHom
            ((toSh.app (op (U.ι ⁻¹ᵁ V.unop))).hom.toAddMonoidHom.comp
              { toFun := fun φ : LocalModuleHom E (extByZeroModule U) V.unop =>
                  (restrictLocalHom U E V.unop φ : P₂.obj (op (U.ι ⁻¹ᵁ V.unop)))
                map_zero' := (localModuleHomEquiv _ _ _).injective (Subtype.ext
                  (funext fun W => funext fun _ => LinearMap.ext fun _ =>
                    (congrArg (U.toScheme.presheaf.map (homOfLE (U.ι.preimage_image_eq W).ge).op)
                      (map_zero ((extByZeroInclusion U).app (U.ι ''ᵁ W)).hom)).trans
                      (map_zero (U.toScheme.presheaf.map
                        (homOfLE (U.ι.preimage_image_eq W).ge).op).hom)))
                map_add' := fun φ ψ => (localModuleHomEquiv _ _ _).injective (Subtype.ext
                  (funext fun W => funext fun hW =>
                    have hWV : U.ι ''ᵁ W ≤ V.unop :=
                      (Scheme.Hom.image_mono U.ι hW).trans (U.ι.image_preimage_le V.unop)
                    have hpre : W ≤ U.ι ⁻¹ᵁ (U.ι ''ᵁ W) := (U.ι.preimage_image_eq W).ge
                    LinearMap.ext fun m =>
                      (congrArg (U.toScheme.presheaf.map (homOfLE hpre).op)
                        (map_add ((extByZeroInclusion U).app (U.ι ''ᵁ W)).hom
                          (φ.app (U.ι ''ᵁ W) hWV m) (ψ.app (U.ι ''ᵁ W) hWV m))).trans
                        (map_add (U.toScheme.presheaf.map (homOfLE hpre).op).hom _ _))) })
        naturality := fun {V₁ _} f =>
          AddCommGrpCat.ext fun φ : LocalModuleHom E (extByZeroModule U) V₁.unop =>
            congrFun (congrArg DFunLike.coe (congrArg ModuleCat.Hom.hom
              (toSh.naturality ((Opens.map U.ι.base).map f.unop).op)))
              (restrictLocalHom U E V₁.unop φ) }
      (fun V r (φ : LocalModuleHom E (extByZeroModule U) V.unop) =>
        let rU : U.toScheme.ringCatSheaf.obj.obj (op (U.ι ⁻¹ᵁ V.unop)) := U.ι.app V.unop r
        let sm := (localModuleHomModule (E.restrict U.ι)
          (structureModule U.toScheme) (op (U.ι ⁻¹ᵁ V.unop))).toSMul
        have hsm : restrictLocalHom U E V.unop (r • φ) =
            @SMul.smul _ _ sm rU (restrictLocalHom U E V.unop φ) :=
          (localModuleHomEquiv _ _ _).injective (Subtype.ext (funext fun W => funext fun hW =>
            have hWV : U.ι ''ᵁ W ≤ V.unop :=
              (Scheme.Hom.image_mono U.ι hW).trans (U.ι.image_preimage_le V.unop)
            have hpre : W ≤ U.ι ⁻¹ᵁ (U.ι ''ᵁ W) := (U.ι.preimage_image_eq W).ge
            have hsq : ((Opens.map U.ι.base).map (homOfLE hWV)).op ≫ (homOfLE hpre).op =
                (homOfLE hW).op := Subsingleton.elim _ _
            LinearMap.ext fun m =>
              let y : Γ(U.toScheme, U.ι ⁻¹ᵁ (U.ι ''ᵁ W)) :=
                (extByZeroInclusion U).app (U.ι ''ᵁ W) (φ.app (U.ι ''ᵁ W) hWV m)
              (congrArg (U.toScheme.presheaf.map (homOfLE hpre).op)
                (Scheme.Modules.Hom.app_smul (extByZeroInclusion U)
                  (C.presheaf.map (homOfLE hWV).op r) (φ.app (U.ι ''ᵁ W) hWV m))).trans
                ((map_mul (U.toScheme.presheaf.map (homOfLE hpre).op).hom _ y).trans
                  (congrArg (· * U.toScheme.presheaf.map (homOfLE hpre).op y)
                    ((congrArg (U.toScheme.presheaf.map (homOfLE hpre).op)
                      (RingHom.ext_iff.mp (CommRingCat.hom_ext_iff.mp
                        (U.ι.naturality (homOfLE hWV).op)) r)).trans
                      (RingHom.ext_iff.mp (CommRingCat.hom_ext_iff.mp
                        ((U.toScheme.presheaf.map_comp
                          ((Opens.map U.ι.base).map (homOfLE hWV)).op
                          (homOfLE hpre).op).symm.trans
                          (congrArg U.toScheme.presheaf.map hsq))) rU))))))
        (congrArg (toSh.app (op (U.ι ⁻¹ᵁ V.unop))) hsm).trans
          ((toSh.app (op (U.ι ⁻¹ᵁ V.unop))).hom.map_smul rU (restrictLocalHom U E V.unop φ))))

/-- **MathOverflow 156888**: For every smooth projective surface `X ⊆ ℙ³_ℂ` containing a line `l`,
with `C` the curve corresponding to the divisor `2l`, `ℐ_C` the ideal sheaf of `C` in `ℙ³_ℂ`,
`p ∈ C` a closed point, `U = C \ {p}`, `i : U ↪ C` the natural open immersion, and
`π : ℋom_C(ℐ_C / ℐ_C², i_!(𝒪_C|_U)) ⟶ i_*(ℋom_U(i*(ℐ_C / ℐ_C²), 𝒪_U))` the restriction morphism,
is the induced map `H⁰(i_*(ℋom_U(i*(ℐ_C / ℐ_C²), 𝒪_U))) → H⁰(coker π)` surjective? -/
theorem main :
    ∀ (IX Il : projSpace3.IdealSheafData),
      IsSmoothProjectiveSurface IX →
      IsProjectiveLine Il →
      IX ≤ Il →
      let IC := doubleLineIdeal IX Il
      let C := IC.subscheme
      ∀ (p : C) (hp : IsClosed ({p} : Set C)),
        let U := puncturedOpen C p hp
        let π := restrictionHom U (conormalModule IC)
        Function.Surjective ((Limits.cokernel.π π).app ⊤) := by
  sorry

end OMA.S_mo_156888
