import Mathlib.AlgebraicGeometry.Limits
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.QuasiAffine
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
import Mathlib.CategoryTheory.Monoidal.Mod
import Mathlib.Data.Complex.Basic
import Mathlib.Topology.KrullDimension

/-!
# Smooth quotients of algebraic spaces that are varieties away from a high-codimension subset

Source: https://mathoverflow.net/questions/244333 (Tom Hawes, CC BY-SA 4.0)

Let `G` be a connected semisimple complex algebraic group acting scheme-theoretically freely on a
smooth quasi-affine complex algebraic variety `Y`, with geometric quotient `X = Y / G`, and suppose
there is a high-codimension closed `G`-stable subvariety `W ⊆ Y` whose open complement `U = Y \ W`
admits a geometric quotient `U → U / G` (a `G`-torsor) onto a smooth quasi-affine complex variety.
Must `X = Y / G` also be a quasi-affine complex algebraic variety?

Reading notes:
* Complex schemes are objects of `Over baseC` where `baseC = Spec ℂ` in universe `0`, endowed with
  their Cartesian monoidal fiber product `X ⊗ Y = X ×_{Spec ℂ} Y`.
* A complex algebraic variety is an integral, separated, quasi-compact scheme locally of finite
  type over `Spec ℂ`; smoothness and quasi-affineness are `AlgebraicGeometry.Smooth` and
  `AlgebraicGeometry.Scheme.IsQuasiAffine`.
* A connected linear algebraic group over `ℂ` is a group object `G` in `Over baseC` whose
  underlying scheme is affine, reduced, connected, and locally of finite type over `ℂ` (hence
  automatically smooth by Cartier's theorem). It is connected semisimple when it is nontrivial
  (`¬ IsIso G.hom`) and has trivial radical, equivalently admits no nontrivial connected
  commutative normal closed algebraic subgroup.
* A left `G`-action `ModObj G Y` is scheme-theoretically free (in Mumford's sense, GIT Def. 0.8)
  when `(g, y) ↦ (g • y, y) : G ×_ℂ Y ⟶ Y ×_ℂ Y` is a closed immersion (hence a monomorphism).
* Geometric quotients follow Mumford's conditions (invariance, surjectivity, quotient topology,
  single `G`-orbit geometric fibers, and `𝒪_X(V) ≅ 𝒪_Y(π⁻¹(V))^G`), and `G`-torsors are fpqc
  coverings `π : Y ⟶ X` with `G ×_ℂ Y ≅ Y ×_X Y` (making `X` the universal geometric quotient
  `Y / G` in separated algebraic spaces as well as in schemes).
* High codimension is quantified as existence of a threshold `c ≥ 2` such that every closed
  `G`-stable subvariety `W ⊆ Y` with `c + dim W ≤ dim Y` forces `X` to be quasi-affine.
-/

open AlgebraicGeometry CategoryTheory Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped MonObj GrpObj ModObj

namespace OMA.S_mo_244333

/-- The base scheme `Spec ℂ`. -/
noncomputable abbrev baseC : Scheme.{0} := Spec (.of ℂ)

/-- `V` is a complex algebraic variety: an integral, separated scheme of finite type over `ℂ`. -/
def IsComplexVariety (V : Over baseC) : Prop :=
  IsIntegral V.left ∧ V.left.IsSeparated ∧ CompactSpace V.left ∧ LocallyOfFiniteType V.hom

/-- `G` is a connected linear algebraic group over `ℂ`. -/
def IsConnectedLinearAlgGroup (G : Over baseC) [GrpObj G] : Prop :=
  IsAffine G.left ∧ IsReduced G.left ∧ ConnectedSpace G.left ∧ LocallyOfFiniteType G.hom

/-- The conjugation morphism `(g, n) ↦ (g * j(n)) * g⁻¹ : G ×_ℂ N ⟶ G`. -/
noncomputable def conjugateHom {G N : Over baseC} [GrpObj G] (j : N ⟶ G) : G ⊗ N ⟶ G :=
  lift (lift (fst G N) (snd G N ≫ j) ≫ μ[G]) (fst G N ≫ ι[G]) ≫ μ[G]

/-- `G` is a connected semisimple complex algebraic group: a nontrivial connected linear algebraic
group over `ℂ` having no nontrivial connected commutative normal closed algebraic subgroup. -/
def IsConnectedSemisimpleAlgGroup (G : Over baseC) [GrpObj G] : Prop :=
  IsConnectedLinearAlgGroup G ∧
    ¬ IsIso G.hom ∧
    ∀ (N : Over baseC) [GrpObj N] [IsCommMonObj N] (j : N ⟶ G) [IsMonHom j],
      IsConnectedLinearAlgGroup N →
      IsClosedImmersion j.left →
      (∃ conj : G ⊗ N ⟶ N, conj ≫ j = conjugateHom j) →
      IsIso N.hom

/-- Scheme-theoretic freeness of a left `G`-action on `Y` (Mumford, GIT, Def. 0.8): the graph
morphism `(g, y) ↦ (g • y, y) : G ×_ℂ Y ⟶ Y ×_ℂ Y` is a closed immersion (hence a monomorphism). -/
def IsFreeAction (G Y : Over baseC) [GrpObj G] [ModObj G Y] : Prop :=
  IsClosedImmersion (lift γ[G, Y] (snd G Y)).left

/-- A section `s ∈ Γ(Y, π⁻¹(V))` is `G`-invariant if its pullbacks along the action
`γ : G ×_ℂ Y ⟶ Y` and the second projection `pr₂ : G ×_ℂ Y ⟶ Y` agree. -/
def IsGInvariantSection {G Y X : Over baseC} [GrpObj G] [ModObj G Y] {π : Y ⟶ X}
    (hinv : γ[G, Y] ≫ π = snd G Y ≫ π) (V : X.left.Opens)
    (s : Γ(Y.left, π.left ⁻¹ᵁ V)) : Prop :=
  γ[G, Y].left.appLE (π.left ⁻¹ᵁ V) ((snd G Y).left ⁻¹ᵁ (π.left ⁻¹ᵁ V))
      (fun _ hz => show (γ[G, Y] ≫ π).left _ ∈ V from hinv.symm ▸ hz) s =
    (snd G Y).left.app (π.left ⁻¹ᵁ V) s

/-- `π : Y ⟶ X` is a geometric quotient for the action of `G` on `Y` (Mumford, GIT, Def. 0.6). -/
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

/-- `π : Y ⟶ X` is an fpqc `G`-torsor: a flat, surjective, quasi-compact `G`-invariant morphism
whose relative shear morphism `G ×_ℂ Y ⟶ Y ×_X Y` is an isomorphism. -/
def IsGTorsor (G Y X : Over baseC) [GrpObj G] [ModObj G Y] (π : Y ⟶ X) : Prop :=
  Flat π.left ∧
    Surjective π.left ∧
    QuasiCompact π.left ∧
    ∃ hinv : γ[G, Y] ≫ π = snd G Y ≫ π,
      IsIso (pullback.lift γ[G, Y] (snd G Y) hinv)

/-- `iW : W ⟶ Y` is a closed `G`-stable subvariety of `Y` of codimension at least `c`. -/
def IsClosedGStableSubvarietyOfCodim (G Y W : Over baseC) [GrpObj G] [ModObj G Y]
    (iW : W ⟶ Y) (c : ℕ) : Prop :=
  IsComplexVariety W ∧
    IsClosedImmersion iW.left ∧
    (∃ actW : G ⊗ W ⟶ W, (G ◁ iW) ≫ γ[G, Y] = actW ≫ iW) ∧
    (c : WithBot ℕ∞) + topologicalKrullDim W.left ≤ topologicalKrullDim Y.left

/-- `jU : U ⟶ Y` is the open complement `Y \ W` equipped with the restricted `G`-action. -/
def IsEquivariantComplementOpen (G Y W U : Over baseC) [GrpObj G] [ModObj G Y] [ModObj G U]
    (iW : W ⟶ Y) (jU : U ⟶ Y) : Prop :=
  IsOpenImmersion jU.left ∧
    Set.range jU.left = (Set.range iW.left)ᶜ ∧
    (G ◁ jU) ≫ γ[G, Y] = γ[G, U] ≫ jU

/-- Must the smooth quotient `X = Y / G` of a smooth quasi-affine complex variety `Y` by a free
action of a connected semisimple complex algebraic group `G` be quasi-affine whenever its
restriction to the complement `U = Y \ W` of a sufficiently high-codimension closed `G`-stable
subvariety `W ⊆ Y` yields a `G`-torsor geometric quotient onto a smooth quasi-affine variety? -/
theorem main :
    ∃ c : ℕ, 2 ≤ c ∧
      ∀ (G Y X W U UX : Over baseC) [GrpObj G] [ModObj G Y] [ModObj G U]
        (π : Y ⟶ X) (iW : W ⟶ Y) (jU : U ⟶ Y) (jUX : UX ⟶ X) (πU : U ⟶ UX),
        IsConnectedSemisimpleAlgGroup G →
        IsComplexVariety Y → Smooth Y.hom → Y.left.IsQuasiAffine →
        IsFreeAction G Y →
        IsComplexVariety X → Smooth X.hom →
        IsGeometricQuotient G Y X π → IsGTorsor G Y X π →
        IsClosedGStableSubvarietyOfCodim G Y W iW c →
        IsEquivariantComplementOpen G Y W U iW jU →
        IsOpenImmersion jUX.left →
        πU ≫ jUX = jU ≫ π →
        IsComplexVariety UX → Smooth UX.hom → UX.left.IsQuasiAffine →
        IsGeometricQuotient G U UX πU → IsGTorsor G U UX πU →
        X.left.IsQuasiAffine := by
  sorry

end OMA.S_mo_244333
