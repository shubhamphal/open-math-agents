import OMAStatements.S_mo_156888
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.CategoryTheory.Sites.LocallyInjective
import Mathlib.CategoryTheory.Sites.LocallySurjective
import Mathlib.RingTheory.Extension.Presentation.Submersive
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Smooth.StandardSmooth

/-!
# Disproof of MathOverflow 156888

We answer MathOverflow 156888 in the negative by proving that the global-sections morphism

  `H⁰(C, i_*(ℋom_U(i*(ℐ_C / ℐ_C²), 𝒪_U))) → H⁰(C, coker π)`

fails to be surjective for the smooth projective quadric surface
`X = V_+(x₀ x₃ - x₁ x₂) ⊆ ℙ³_ℂ`, the line `l = V_+(x₂, x₃) ⊆ X`, the double-line curve `C = 2l`
with ideal sheaf `ℐ_C = ℐ_X + ℐ_l²` in `ℙ³_ℂ`, and the closed point `p = [0 : 1 : 0 : 0] ∈ C`.

On the two standard affine charts `D_+(x₀)` (with coordinates `t = x₁/x₀, u = x₂/x₀, v = x₃/x₀`)
and `D_+(x₁)` (with coordinates `s = x₀/x₁, u' = x₂/x₁, v' = x₃/x₁`), the ideal `ℐ_C` is generated
by the length-2 regular sequences `(v - t u, u²)` and `(s v' - u', v'²)` respectively, with
`s v' - u' = t⁻² (v - t u)` on `D_+(x₀ x₁)`. The punctured curve `U = C \ {p}` equals
`C ∩ D_+(x₀) ≅ Spec(ℂ[t][u]/(u²))`, while `W = C ∩ D_+(x₁) ≅ Spec(ℂ[s][v']/(v'²))` contains `p`
at `(s, v')`, and `{U, W}` is an open cover of `C`.

Over `U`, `ℐ_C / ℐ_C²` is free of rank `2` on `e₁ = [v - t u]` and `e₂ = [u²]`, while over `W` it
contains `e₁' = [s v' - u']` restricting to `t⁻² e₁` on `U ∩ W`. The local section
`ψ ∈ Γ(W, i_* ℋom_U(i*(ℐ_C / ℐ_C²), 𝒪_U))` sending `e₁ ↦ t⁻¹` and `e₂ ↦ 0` maps into the image of
`π` on `U ∩ W ≤ U`, hence glues with `0` on `U` to a global section `γ ∈ H⁰(C, coker π)`. For
every open neighborhood `V ⊆ W` of `p`, any section of `i_!(𝒪_C|_U)` over `V` vanishes near `p`
and therefore on all of `V` because nonzero polynomials in `t` are non-zerodivisors in
`ℂ[t][u]/(u²)`. Consequently, if `γ` lifted to a global section `Φ` with `Φ(e₁) = a ∈ ℂ[t][u]/(u²)`
and reduced part `a₀(t) ∈ ℂ[t]`, evaluating a local preimage of `Φ - ψ` at `e₁'` near `p` would
force `t⁻² (a - t⁻¹)` to vanish on a nonempty basic open `D(t · h(t))` (`0 ≠ h ∈ ℂ[t]`), yielding
`t · a₀(t) = 1` in `ℂ[t]`, a contradiction at `t = 0`.
-/

namespace Mo156888

open scoped AlgebraicGeometry
open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace

/-! ### Section 1: Standard affine charts of `ℙ³_ℂ = Proj ℂ[x₀, x₁, x₂, x₃]` -/

private abbrev Poly3 := MvPolynomial (Fin 4) ℂ

private noncomputable abbrev 𝒜 : ℕ → Submodule ℂ Poly3 :=
  MvPolynomial.homogeneousSubmodule (Fin 4) ℂ

private noncomputable instance : GradedAlgebra 𝒜 := MvPolynomial.gradedAlgebra

private noncomputable abbrev P3 : Scheme := Proj 𝒜

private noncomputable abbrev stdOpen (k : Fin 4) : P3.affineOpens :=
  ⟨Proj.basicOpen 𝒜 (MvPolynomial.X k),
    Proj.isAffineOpen_basicOpen 𝒜 (MvPolynomial.X k)
      (MvPolynomial.isHomogeneous_X ℂ k) Nat.one_pos⟩

private noncomputable def dehomog (d : ℕ) (k : Fin 4) (g : Poly3) (hg : g ∈ 𝒜 d) :
    Γ(P3, (stdOpen k).1) :=
  (Proj.basicOpenIsoAway 𝒜 (MvPolynomial.X k)
    (MvPolynomial.isHomogeneous_X ℂ k) Nat.one_pos).hom
    (HomogeneousLocalization.Away.mk 𝒜 (MvPolynomial.isHomogeneous_X ℂ k) d g
      (by simpa using hg))

private def powMem {R : Type*} [Monoid R] (f : R) (n : ℕ) : Submonoid.powers f :=
  ⟨f ^ n, n, rfl⟩

private theorem exists_mk'_pow {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] (f : R)
    [IsLocalization.Away f S] (y : S) :
    ∃ (a : R) (n : ℕ), y = IsLocalization.mk' S a (powMem f n) := by
  obtain ⟨p, h⟩ := IsLocalization.surj (Submonoid.powers f) y
  rcases p with ⟨a, s⟩
  dsimp only at h
  obtain ⟨n, hn⟩ := s.2
  have hs : s = powMem f n := Subtype.ext hn.symm
  subst hs
  exact ⟨a, n, IsLocalization.eq_mk'_iff_mul_eq.mpr h⟩

private theorem algMap_mul_mk' {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] (f : R)
    [IsLocalization.Away f S] (c a : R) (n : ℕ) :
    algebraMap R S c * IsLocalization.mk' S a (powMem f n) =
      IsLocalization.mk' S (c * a) (powMem f n) := by
  symm
  rw [IsLocalization.mk'_eq_iff_eq_mul, mul_assoc, IsLocalization.mk'_spec, map_mul]

private theorem mk'_zero_pow {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] (f : R)
    [IsLocalization.Away f S] (n : ℕ) :
    IsLocalization.mk' S (0 : R) (powMem f n) = 0 :=
  IsLocalization.mk'_eq_iff_eq_mul.mpr (by rw [map_zero, zero_mul])

private theorem mk'_pow_one {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] (f : R)
    [IsLocalization.Away f S] (x : R) (n : ℕ) :
    IsLocalization.mk' S x (powMem f 1) ^ n = IsLocalization.mk' S (x ^ n) (powMem f n) := by
  induction n with
  | zero =>
    simp only [pow_zero]
    exact (IsLocalization.mk'_eq_iff_eq_mul.mpr (by
      dsimp [powMem]; rw [pow_zero, map_one, one_mul])).symm
  | succ n ih =>
    rw [pow_succ, ih, ← IsLocalization.mk'_mul, ← pow_succ]
    congr 1; ext; simp [powMem, pow_succ]

private theorem mk'_mul_pow {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] (f : R)
    [IsLocalization.Away f S] (a b : R) (m n : ℕ) :
    IsLocalization.mk' S a (powMem f m) * IsLocalization.mk' S b (powMem f n) =
      IsLocalization.mk' S (a * b) (powMem f (m + n)) := by
  rw [← IsLocalization.mk'_mul]; congr 1; ext; simp [powMem, pow_add]

private theorem mem_ideal_of_add_pow {R : Type*} [CommRing R] (I : Ideal R) {u v z : R}
    (huv : u + v = 1) {k₁ k₂ : ℕ} (h1 : u ^ k₁ * z ∈ I) (h2 : v ^ k₂ * z ∈ I) : z ∈ I := by
  have h1N : (u + v) ^ (k₁ + k₂) * z = z := by rw [huv, one_pow, one_mul]
  rw [← h1N, add_pow, Finset.sum_mul]
  refine Ideal.sum_mem I fun i _ => ?_
  by_cases hi : k₁ ≤ i
  · have hd : u ^ i = u ^ (i - k₁) * u ^ k₁ := by rw [← pow_add, Nat.sub_add_cancel hi]
    rw [show u ^ i * v ^ (k₁ + k₂ - i) * ↑((k₁ + k₂).choose i) * z =
      (u ^ (i - k₁) * v ^ (k₁ + k₂ - i) * ↑((k₁ + k₂).choose i)) * (u ^ k₁ * z) by
        rw [hd]; ring]
    exact Ideal.mul_mem_left I _ h1
  · have hj : k₂ ≤ k₁ + k₂ - i := by omega
    have hd : v ^ (k₁ + k₂ - i) = v ^ (k₁ + k₂ - i - k₂) * v ^ k₂ := by
      rw [← pow_add, Nat.sub_add_cancel hj]
    rw [show u ^ i * v ^ (k₁ + k₂ - i) * ↑((k₁ + k₂).choose i) * z =
      (u ^ i * v ^ (k₁ + k₂ - i - k₂) * ↑((k₁ + k₂).choose i)) * (v ^ k₂ * z) by
        rw [hd]; ring]
    exact Ideal.mul_mem_left I _ h2

private theorem mem_ideal_of_span_top_pow {R α : Type*} [CommRing R] (I : Ideal R)
    (t : Finset α) (g : α → R) (hspan : Ideal.span (g '' (t : Set α)) = ⊤) (z : R)
    (hpow : ∀ x ∈ t, ∃ k : ℕ, g x ^ k * z ∈ I) : z ∈ I := by
  classical
  have h1 : (1 : R) ∈ Ideal.span (g '' (t : Set α)) := hspan.symm ▸ Submodule.mem_top
  rw [Finsupp.mem_span_image_iff_linearCombination] at h1
  obtain ⟨l, hl_supp, hl_eq⟩ := h1
  have hsum1 : ∑ x ∈ t, l x * g x = 1 := by
    rw [Finsupp.linearCombination_apply] at hl_eq
    rw [← hl_eq]
    refine (Finset.sum_subset (fun x hx => hl_supp hx)
      (fun x _ hx => by simp [Finsupp.notMem_support_iff.mp hx])).symm.trans
      (Finset.sum_congr rfl fun _ _ => smul_eq_mul _ _)
  suffices hgen : ∀ (s : Finset α), (∀ x ∈ s, ∃ k : ℕ, g x ^ k * z ∈ I) →
      ∃ K : ℕ, (∑ x ∈ s, l x * g x) ^ K * z ∈ I by
    obtain ⟨K, hK⟩ := hgen t hpow
    rwa [hsum1, one_pow, one_mul] at hK
  intro s
  refine Finset.induction_on s (fun _ => ⟨1, by simp⟩) fun a s ha ih hs => ?_
  obtain ⟨k₁, hk₁⟩ := hs a (Finset.mem_insert_self a s)
  obtain ⟨k₂, hk₂⟩ := ih fun x hx => hs x (Finset.mem_insert_of_mem hx)
  refine ⟨k₁ + k₂, ?_⟩
  rw [Finset.sum_insert ha, add_pow, Finset.sum_mul]
  refine Ideal.sum_mem I fun i _ => ?_
  by_cases hi : k₁ ≤ i
  · have hd : (l a * g a) ^ i = l a ^ i * g a ^ (i - k₁) * g a ^ k₁ := by
      rw [mul_pow, mul_assoc, ← pow_add, Nat.sub_add_cancel hi]
    rw [show (l a * g a) ^ i * (∑ x ∈ s, l x * g x) ^ (k₁ + k₂ - i) *
        ↑((k₁ + k₂).choose i) * z =
      (l a ^ i * g a ^ (i - k₁) * (∑ x ∈ s, l x * g x) ^ (k₁ + k₂ - i) *
        ↑((k₁ + k₂).choose i)) * (g a ^ k₁ * z) by rw [hd]; ring]
    exact Ideal.mul_mem_left I _ hk₁
  · have hj : k₂ ≤ k₁ + k₂ - i := by omega
    have hd : (∑ x ∈ s, l x * g x) ^ (k₁ + k₂ - i) =
        (∑ x ∈ s, l x * g x) ^ (k₁ + k₂ - i - k₂) * (∑ x ∈ s, l x * g x) ^ k₂ := by
      rw [← pow_add, Nat.sub_add_cancel hj]
    rw [show (l a * g a) ^ i * (∑ x ∈ s, l x * g x) ^ (k₁ + k₂ - i) *
        ↑((k₁ + k₂).choose i) * z =
      ((l a * g a) ^ i * (∑ x ∈ s, l x * g x) ^ (k₁ + k₂ - i - k₂) *
        ↑((k₁ + k₂).choose i)) * ((∑ x ∈ s, l x * g x) ^ k₂ * z) by rw [hd]; ring]
    exact Ideal.mul_mem_left I _ hk₂

private theorem sheaf_section_ext {X : TopCat.{0}} {C : Type 1} [Category.{0} C]
    {FC : C → C → Type 0} {CC : C → Type 0} [∀ a b, FunLike (FC a b) (CC a) (CC b)]
    [ConcreteCategory.{0} C FC] [Limits.HasLimits C] [Limits.PreservesLimits (forget C)]
    [(forget C).ReflectsIsomorphisms]
    {P : TopCat.Presheaf C X} (hP : TopCat.Presheaf.IsSheaf P) (U : Opens X)
    (s t : ToType (P.obj (op U)))
    (h : ∀ x ∈ U, ∃ (W : Opens X) (hW : W ≤ U), x ∈ W ∧
      P.map (homOfLE hW).op s = P.map (homOfLE hW).op t) : s = t :=
  TopCat.Sheaf.eq_of_locally_eq' ⟨P, hP⟩ (fun x : U => (h x.1 x.2).choose) U
    (fun x => homOfLE (h x.1 x.2).choose_spec.choose)
    (fun y hy => Opens.mem_iSup.mpr ⟨⟨y, hy⟩, (h y hy).choose_spec.choose_spec.1⟩)
    s t (fun x => (h x.1 x.2).choose_spec.choose_spec.2)

private theorem pair_mem_left {R : Type*} [CommSemiring R] (u v : R) :
    u ∈ Ideal.span ({u, v} : Set R) :=
  Ideal.subset_span (Set.mem_insert u {v})

private theorem pair_mem_right {R : Type*} [CommSemiring R] (u v : R) :
    v ∈ Ideal.span ({u, v} : Set R) :=
  Ideal.subset_span (Set.mem_insert_iff.mpr (Or.inr rfl))

private def mkRingEquiv {R S : Type*} [Semiring R] [Semiring S]
    (f : R →+* S) (g : S →+* R) (h1 : g.comp f = RingHom.id R) (h2 : f.comp g = RingHom.id S) :
    R ≃+* S :=
  RingEquiv.ofRingHom f g h2 h1

private theorem mem_opens_grothendieck_iff {X : TopCat} {V : Opens X} {S : Sieve V} :
    S ∈ Opens.grothendieckTopology X V ↔
      (⨆ (W : Opens X) (_ : ∃ h : W ⟶ V, S.arrows h), W) = V := by
  refine ⟨fun hS => le_antisymm (iSup_le fun W => iSup_le fun ⟨h, _⟩ => leOfHom h) fun x hx => ?_,
    fun hcov x hx => ?_⟩
  · obtain ⟨W, h, hSh, hxW⟩ := hS x hx
    exact Opens.mem_iSup.mpr ⟨W, Opens.mem_iSup.mpr ⟨⟨h, hSh⟩, hxW⟩⟩
  · rw [← hcov] at hx
    obtain ⟨W, hxW⟩ := Opens.mem_iSup.mp hx
    obtain ⟨⟨h, hSh⟩, hxW⟩ := Opens.mem_iSup.mp hxW
    exact ⟨W, h, hSh, hxW⟩

private theorem stdOpen_iSup_eq_top : (⨆ k : Fin 4, (stdOpen k).1) = ⊤ := by
  ext p
  simp only [Opens.coe_top, Set.mem_univ, iff_true]
  by_contra hall
  have hx : ∀ k : Fin 4, MvPolynomial.X k ∈ p.asHomogeneousIdeal.toIdeal := fun k => by
    by_contra hxk
    exact hall (Opens.mem_iSup.mpr ⟨k, hxk⟩)
  apply p.not_irrelevant_le
  intro f hf
  rw [HomogeneousIdeal.mem_irrelevant_iff] at hf
  have h0 : MvPolynomial.coeff 0 f = 0 := by
    have hsum : ∑ i ∈ (DirectSum.decompose 𝒜 f).support, (GradedRing.proj 𝒜 i f) = f :=
      DirectSum.sum_support_decompose 𝒜 f
    rw [← hsum, MvPolynomial.coeff_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hi : i = 0
    · subst hi; rw [hf, MvPolynomial.coeff_zero]
    · by_contra hne
      have hhom : MvPolynomial.IsHomogeneous (GradedRing.proj 𝒜 i f) i :=
        ((DirectSum.decompose 𝒜 f) i).2
      exact hi (by simpa using hhom hne : 0 = i).symm
  rw [f.as_sum]
  refine Ideal.sum_mem _ fun m hm => ?_
  have hmne : m ≠ 0 := by rintro rfl; exact (Finsupp.mem_support_iff.mp hm) h0
  obtain ⟨k, hk⟩ : ∃ k : Fin 4, m k ≠ 0 := by
    by_contra h
    exact hmne (Finsupp.ext fun k => Classical.not_not.mp fun hk => h ⟨k, hk⟩)
  have hdvd : MvPolynomial.X k ∣ MvPolynomial.monomial m (MvPolynomial.coeff m f) := by
    refine ⟨MvPolynomial.monomial (m - Finsupp.single k 1) (MvPolynomial.coeff m f), ?_⟩
    rw [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul,
      add_tsub_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero hk))]
  exact Ideal.mem_of_dvd _ hdvd (hx k)

/-- Dehomogenization specialization `ℂ[x₀, x₁, x₂, x₃] →ₐ[ℂ] ℂ[y₀, y₁, y₂]` setting `x_k = 1` and
the remaining three variables `x_{k.succAbove j} = y_j`. -/
private noncomputable def dehomogVar (k : Fin 4) (i : Fin 4) : MvPolynomial (Fin 3) ℂ :=
  if h : i = k then 1
  else
    let j : Fin 3 :=
      if hi : i.1 < k.1 then ⟨i.1, by omega⟩ else ⟨i.1 - 1, by omega⟩
    MvPolynomial.X j

private theorem dehomogVar_self (k : Fin 4) : dehomogVar k k = 1 := dif_pos rfl

private theorem dehomogVar_succAbove (k : Fin 4) (j : Fin 3) :
    dehomogVar k (k.succAbove j) = MvPolynomial.X j := by
  have hne : k.succAbove j ≠ k := Fin.succAbove_ne k j
  simp only [dehomogVar, dif_neg hne]
  by_cases hj : j.castSucc < k
  · have hlt : (k.succAbove j).1 < k.1 := by
      rw [Fin.succAbove_of_castSucc_lt k j hj]; exact hj
    rw [dif_pos hlt]; congr 1; ext
    simp [Fin.succAbove_of_castSucc_lt k j hj]
  · have hge : ¬ (k.succAbove j).1 < k.1 := by
      rw [Fin.succAbove_of_le_castSucc k j (not_lt.mp hj)]
      have : k.1 ≤ j.1 := not_lt.mp hj
      simp; omega
    rw [dif_neg hge]; congr 1; ext
    simp [Fin.succAbove_of_le_castSucc k j (not_lt.mp hj)]

private theorem exists_succAbove_of_ne (k i : Fin 4) (h : i ≠ k) :
    ∃ j : Fin 3, k.succAbove j = i := by
  by_cases hlt : i.1 < k.1
  · refine ⟨⟨i.1, by omega⟩, ?_⟩
    have hc : (⟨i.1, by omega⟩ : Fin 3).castSucc < k := hlt
    ext; simp [Fin.succAbove_of_castSucc_lt k _ hc]
  · have hgt : k.1 < i.1 := lt_of_le_of_ne (not_lt.mp hlt) (fun e => h (Fin.ext e.symm))
    refine ⟨⟨i.1 - 1, by omega⟩, ?_⟩
    have hc : k ≤ (⟨i.1 - 1, by omega⟩ : Fin 3).castSucc := by
      change k.1 ≤ i.1 - 1; omega
    ext; simp [Fin.succAbove_of_le_castSucc k _ hc]; omega

/-- Ring isomorphism `Away 𝒜 (X k) ≃+* MvPolynomial (Fin 3) ℂ`. -/
private noncomputable def awayEquiv (k : Fin 4) :
    HomogeneousLocalization.Away 𝒜 (MvPolynomial.X k) ≃+* MvPolynomial (Fin 3) ℂ := by
  let ev : Poly3 →+* MvPolynomial (Fin 3) ℂ :=
    (MvPolynomial.aeval (dehomogVar k)).toRingHom
  have hunit : IsUnit (ev (MvPolynomial.X k)) := by
    change IsUnit (MvPolynomial.aeval (dehomogVar k) (MvPolynomial.X k))
    simp [dehomogVar_self]
  let liftLoc : Localization.Away (MvPolynomial.X k) →+* MvPolynomial (Fin 3) ℂ :=
    Localization.awayLift ev (MvPolynomial.X k) hunit
  let toF : HomogeneousLocalization.Away 𝒜 (MvPolynomial.X k) →+* MvPolynomial (Fin 3) ℂ :=
    liftLoc.comp (algebraMap (HomogeneousLocalization.Away 𝒜 (MvPolynomial.X k))
      (Localization.Away (MvPolynomial.X k)))
  let invF : MvPolynomial (Fin 3) ℂ →+* HomogeneousLocalization.Away 𝒜 (MvPolynomial.X k) :=
    (MvPolynomial.eval₂Hom
      ((HomogeneousLocalization.fromZeroRingHom 𝒜 _).comp
        { toFun := fun c => ⟨MvPolynomial.C c, MvPolynomial.isHomogeneous_C _ c⟩
          map_one' := Subtype.ext (map_one _)
          map_mul' := fun a b => Subtype.ext (map_mul _ a b)
          map_zero' := Subtype.ext (map_zero _)
          map_add' := fun a b => Subtype.ext (map_add _ a b) })
      (fun j : Fin 3 =>
        HomogeneousLocalization.Away.mk 𝒜 (MvPolynomial.isHomogeneous_X ℂ k) 1
          (MvPolynomial.X (k.succAbove j))
          (by simpa using MvPolynomial.isHomogeneous_X ℂ (k.succAbove j))))
  have htoF_mk : ∀ (d : ℕ) (g : Poly3) (hg : g ∈ 𝒜 (d • 1)),
      toF (HomogeneousLocalization.Away.mk 𝒜 (MvPolynomial.isHomogeneous_X ℂ k) d g hg) =
        MvPolynomial.aeval (dehomogVar k) g := fun d g hg => by
    change IsLocalization.Away.lift (MvPolynomial.X k) hunit
      (Localization.mk g (⟨MvPolynomial.X k ^ d, d, rfl⟩ :
        Submonoid.powers (MvPolynomial.X k))) = _
    rw [Localization.mk_eq_mk', IsLocalization.Away.lift, IsLocalization.lift_mk'_spec]
    change MvPolynomial.aeval (dehomogVar k) g =
      MvPolynomial.aeval (dehomogVar k) (MvPolynomial.X k ^ d) *
        MvPolynomial.aeval (dehomogVar k) g
    simp [dehomogVar_self]
  refine mkRingEquiv toF invF ?_ ?_
  · ext z
    obtain ⟨d, g, hg, rfl⟩ :=
      HomogeneousLocalization.Away.mk_surjective 𝒜 (MvPolynomial.isHomogeneous_X ℂ k) z
    simp only [RingHom.coe_comp, Function.comp_apply, RingHom.id_apply, htoF_mk]
    have hgd : MvPolynomial.IsHomogeneous g d := by simpa using hg
    conv_lhs => rw [g.as_sum, map_sum, map_sum]
    have hval_s : ∀ (s : Finset (Fin 4 →₀ ℕ))
        (F : (Fin 4 →₀ ℕ) → HomogeneousLocalization.Away 𝒜 (MvPolynomial.X k)),
        (∑ m ∈ s, F m).val = ∑ m ∈ s, (F m).val := fun s F => by
      induction s using Finset.induction_on with
      | empty => exact HomogeneousLocalization.val_zero
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, HomogeneousLocalization.val_add, ih]
    have hmk_sum : ∀ (s : Finset (Fin 4 →₀ ℕ)) (F : (Fin 4 →₀ ℕ) → Poly3),
        (∑ m ∈ s, IsLocalization.mk' (Localization.Away (MvPolynomial.X k))
          (F m) (powMem (MvPolynomial.X k) d)) =
        IsLocalization.mk' (Localization.Away (MvPolynomial.X k))
          (∑ m ∈ s, F m) (powMem (MvPolynomial.X k) d) := fun s F => by
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        let xk : Poly3 := MvPolynomial.X k
        exact (@mk'_zero_pow Poly3 (Localization.Away xk) _ _ _ xk _ d).symm
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, ih, Finset.sum_insert ha]
        refine (IsLocalization.mk'_add (M := Submonoid.powers (MvPolynomial.X k))
          (S := Localization.Away (MvPolynomial.X k))
          (F a) (∑ m ∈ s, F m) (powMem (MvPolynomial.X k) d)
          (powMem (MvPolynomial.X k) d)).symm.trans ?_
        rw [IsLocalization.mk'_eq_iff_eq]
        exact congrArg (algebraMap Poly3 _) (by simp only [Submonoid.coe_mul]; ring)
    have hval_rhs : (HomogeneousLocalization.Away.mk 𝒜
        (show MvPolynomial.X k ∈ 𝒜 1 from MvPolynomial.isHomogeneous_X ℂ k) d g hg).val =
        IsLocalization.mk' (Localization.Away (MvPolynomial.X k))
          (∑ m ∈ g.support, MvPolynomial.monomial m (MvPolynomial.coeff m g))
          (powMem (MvPolynomial.X k) d) := by
      change Localization.mk g (powMem (MvPolynomial.X k) d) = _
      rw [Localization.mk_eq_mk']
      exact congrArg (fun p => IsLocalization.mk' (Localization.Away (MvPolynomial.X k)) p
        (powMem (MvPolynomial.X k) d)) g.as_sum
    refine (hval_s g.support _).trans ((Finset.sum_congr rfl fun m hm => ?_).trans
      ((hmk_sum g.support _).trans hval_rhs.symm))
    have hdeg : ∑ i : Fin 4, m i = d := by
      have := hgd (Finsupp.mem_support_iff.mp hm)
      simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
    rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq,
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_mul, map_prod,
      HomogeneousLocalization.val_mul]
    have hval_c : (invF (MvPolynomial.C (MvPolynomial.coeff m g))).val =
        algebraMap Poly3 (Localization.Away (MvPolynomial.X k))
          (MvPolynomial.C (MvPolynomial.coeff m g)) := by
      have hc : invF (MvPolynomial.C (MvPolynomial.coeff m g)) =
          HomogeneousLocalization.fromZeroRingHom 𝒜 _
            ⟨MvPolynomial.C (MvPolynomial.coeff m g), MvPolynomial.isHomogeneous_C _ _⟩ :=
        MvPolynomial.eval₂Hom_C _ _ _
      rw [hc]
      change Localization.mk (MvPolynomial.C (MvPolynomial.coeff m g)) 1 = _
      rfl
    have hval_p : ∀ (s : Finset (Fin 4))
        (F : Fin 4 → HomogeneousLocalization.Away 𝒜 (MvPolynomial.X k)),
        (∏ i ∈ s, F i).val = ∏ i ∈ s, (F i).val := fun s F => by
      induction s using Finset.induction_on with
      | empty => simp [HomogeneousLocalization.val_one]
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha, HomogeneousLocalization.val_mul, ih]
    have hfac : ∀ i : Fin 4,
        (invF (dehomogVar k i ^ m i)).val =
          IsLocalization.mk' (Localization.Away (MvPolynomial.X k))
            (MvPolynomial.X i ^ m i) (powMem (MvPolynomial.X k) (m i)) := fun i => by
      by_cases hik : i = k
      · subst hik
        rw [dehomogVar_self, one_pow, map_one, HomogeneousLocalization.val_one]
        exact (IsLocalization.mk'_self (Localization.Away (MvPolynomial.X i : Poly3))
          (powMem (MvPolynomial.X i : Poly3) (m i)).2).symm
      · obtain ⟨j, rfl⟩ := exists_succAbove_of_ne k i hik
        rw [dehomogVar_succAbove, map_pow, HomogeneousLocalization.val_pow]
        have hj : (invF (MvPolynomial.X j)).val =
            IsLocalization.mk' (Localization.Away (MvPolynomial.X k : Poly3))
              (MvPolynomial.X (k.succAbove j) : Poly3) (powMem (MvPolynomial.X k : Poly3) 1) := by
          rw [show invF (MvPolynomial.X j) = _ from MvPolynomial.eval₂Hom_X' _ _ j]
          change Localization.mk _ _ = _; rw [Localization.mk_eq_mk']; rfl
        rw [hj]
        let xk : Poly3 := MvPolynomial.X k
        exact @mk'_pow_one Poly3 (Localization.Away xk) _ _ _ xk _
          (MvPolynomial.X (k.succAbove j)) (m (k.succAbove j))
    have hprod_mk : ∀ (s : Finset (Fin 4)),
        (∏ i ∈ s, IsLocalization.mk' (Localization.Away (MvPolynomial.X k : Poly3))
          (MvPolynomial.X i ^ m i : Poly3) (powMem (MvPolynomial.X k : Poly3) (m i))) =
        IsLocalization.mk' (Localization.Away (MvPolynomial.X k : Poly3))
          (∏ i ∈ s, (MvPolynomial.X i : Poly3) ^ m i)
          (powMem (MvPolynomial.X k : Poly3) (∑ i ∈ s, m i)) := fun s => by
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.prod_empty, Finset.sum_empty]
        exact (IsLocalization.mk'_self (Localization.Away (MvPolynomial.X k : Poly3))
          (powMem (MvPolynomial.X k : Poly3) 0).2).symm
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, ih, Finset.prod_insert ha, Finset.sum_insert ha,
          ← IsLocalization.mk'_mul]
        congr 1; ext; simp [powMem, pow_add]
    let xk : Poly3 := MvPolynomial.X k
    rw [hval_c, hval_p, Finset.prod_congr rfl fun i _ => hfac i, hprod_mk Finset.univ, hdeg,
      @algMap_mul_mk' Poly3 (Localization.Away xk) _ _ _ xk _ _ _ d,
      MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  · apply MvPolynomial.ringHom_ext
    · intro c
      simp only [RingHom.coe_comp, Function.comp_apply, RingHom.id_apply, invF,
        MvPolynomial.eval₂Hom_C, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
      change Localization.awayLift ev (MvPolynomial.X k) hunit
        (algebraMap Poly3 _ (MvPolynomial.C c)) = MvPolynomial.C c
      rw [IsLocalization.Away.lift_eq]
      change MvPolynomial.aeval (dehomogVar k) (MvPolynomial.C c) = MvPolynomial.C c
      simp
    · intro j
      simp only [RingHom.coe_comp, Function.comp_apply, RingHom.id_apply, invF,
        MvPolynomial.eval₂Hom_X', htoF_mk]
      rw [MvPolynomial.aeval_X, dehomogVar_succAbove]

private noncomputable def chartEquiv (k : Fin 4) :
    Γ(P3, (stdOpen k).1) ≃+* MvPolynomial (Fin 3) ℂ :=
  (Proj.basicOpenIsoAway 𝒜 (MvPolynomial.X k)
    (MvPolynomial.isHomogeneous_X ℂ k) Nat.one_pos).symm.commRingCatIsoToRingEquiv.trans
    (awayEquiv k)

private theorem awayEquiv_mk (k : Fin 4) (d : ℕ) (g : Poly3) (hg : g ∈ 𝒜 (d • 1)) :
    awayEquiv k (HomogeneousLocalization.Away.mk 𝒜 (MvPolynomial.isHomogeneous_X ℂ k) d g hg) =
      MvPolynomial.aeval (dehomogVar k) g := by
  let ev : Poly3 →+* MvPolynomial (Fin 3) ℂ := (MvPolynomial.aeval (dehomogVar k)).toRingHom
  have hunit : IsUnit (ev (MvPolynomial.X k)) := by
    change IsUnit (MvPolynomial.aeval (dehomogVar k) (MvPolynomial.X k)); simp [dehomogVar_self]
  dsimp only [awayEquiv, mkRingEquiv, RingEquiv.ofRingHom, RingEquiv.coe_mk, Equiv.coe_fn_mk,
    RingHom.coe_comp, Function.comp_apply, Localization.awayLift]
  change IsLocalization.Away.lift (MvPolynomial.X k) hunit
    (Localization.mk g (⟨MvPolynomial.X k ^ d, d, rfl⟩ :
      Submonoid.powers (MvPolynomial.X k))) = _
  rw [Localization.mk_eq_mk', IsLocalization.Away.lift, IsLocalization.lift_mk'_spec]
  change MvPolynomial.aeval (dehomogVar k) g =
    MvPolynomial.aeval (dehomogVar k) (MvPolynomial.X k ^ d) *
      MvPolynomial.aeval (dehomogVar k) g
  simp [dehomogVar_self]

private theorem chartEquiv_dehomog (d : ℕ) (k : Fin 4) (g : Poly3) (hg : g ∈ 𝒜 d) :
    chartEquiv k (dehomog d k g hg) = MvPolynomial.aeval (dehomogVar k) g := by
  have hiso : (Proj.basicOpenIsoAway 𝒜 (MvPolynomial.X k)
      (MvPolynomial.isHomogeneous_X ℂ k) Nat.one_pos).inv
      ((Proj.basicOpenIsoAway 𝒜 (MvPolynomial.X k)
        (MvPolynomial.isHomogeneous_X ℂ k) Nat.one_pos).hom
        (HomogeneousLocalization.Away.mk 𝒜 (MvPolynomial.isHomogeneous_X ℂ k) d g
          (by simpa using hg))) =
      HomogeneousLocalization.Away.mk 𝒜 (MvPolynomial.isHomogeneous_X ℂ k) d g
        (by simpa using hg) := Iso.hom_inv_id_apply _ _
  change awayEquiv k ((Proj.basicOpenIsoAway 𝒜 (MvPolynomial.X k)
    (MvPolynomial.isHomogeneous_X ℂ k) Nat.one_pos).inv (dehomog d k g hg)) = _
  unfold dehomog
  rw [hiso, awayEquiv_mk]

private theorem chartEquiv_dehomogLinear (k : Fin 4) (L : Poly3) (hL : L ∈ 𝒜 1) :
    chartEquiv k (OMA.S_mo_156888.dehomogLinear k L hL) =
      MvPolynomial.aeval (dehomogVar k) L :=
  chartEquiv_dehomog 1 k L hL

private theorem chartEquiv_C (k : Fin 4) (c : ℂ) :
    chartEquiv k
      ((Proj.basicOpenIsoAway 𝒜 (MvPolynomial.X k)
        (MvPolynomial.isHomogeneous_X ℂ k) Nat.one_pos).hom
        (HomogeneousLocalization.fromZeroRingHom 𝒜 _
          ⟨MvPolynomial.C c, MvPolynomial.isHomogeneous_C _ c⟩)) =
      MvPolynomial.C c := by
  have heq : HomogeneousLocalization.fromZeroRingHom 𝒜
      (Submonoid.powers (MvPolynomial.X k))
      ⟨MvPolynomial.C c, MvPolynomial.isHomogeneous_C _ c⟩ =
      HomogeneousLocalization.Away.mk 𝒜 (MvPolynomial.isHomogeneous_X ℂ k) 0
        (MvPolynomial.C c) (by simp) :=
    HomogeneousLocalization.val_injective _ rfl
  rw [heq]
  exact (chartEquiv_dehomog 0 k (MvPolynomial.C c) (MvPolynomial.isHomogeneous_C _ c)).trans
    (MvPolynomial.aeval_C _ c)

/-- Multiplicative transition identity `res(g / x_k^d) = res(x_{k'} / x_k)^d * res(g / x_{k'}^d)`
on any open `W ≤ D_+(x_k) ⊓ D_+(x_{k'})`. -/
private theorem dehomog_transition (d : ℕ) (k k' : Fin 4) (g : Poly3) (hg : g ∈ 𝒜 d)
    {W : P3.Opens} (hk : W ≤ (stdOpen k).1) (hk' : W ≤ (stdOpen k').1) :
    P3.presheaf.map (homOfLE hk).op (dehomog d k g hg) =
      P3.presheaf.map (homOfLE hk).op
        (dehomog 1 k (MvPolynomial.X k') (MvPolynomial.isHomogeneous_X ℂ k')) ^ d *
      P3.presheaf.map (homOfLE hk').op (dehomog d k' g hg) := by
  set U₁₂ : P3.Opens := Proj.basicOpen 𝒜 (MvPolynomial.X k * MvPolynomial.X k')
  have h12 : U₁₂ = (stdOpen k).1 ⊓ (stdOpen k').1 :=
    ProjectiveSpectrum.basicOpen_mul 𝒜 (MvPolynomial.X k) (MvPolynomial.X k')
  have hW12 : W ≤ U₁₂ := h12.symm ▸ le_inf hk hk'
  have hk12 : U₁₂ ≤ (stdOpen k).1 := h12.symm ▸ inf_le_left
  have hk'12 : U₁₂ ≤ (stdOpen k').1 := h12.symm ▸ inf_le_right
  suffices heq : P3.presheaf.map (homOfLE hk12).op (dehomog d k g hg) =
      P3.presheaf.map (homOfLE hk12).op
        (dehomog 1 k (MvPolynomial.X k') (MvPolynomial.isHomogeneous_X ℂ k')) ^ d *
      P3.presheaf.map (homOfLE hk'12).op (dehomog d k' g hg) by
    have hlk : P3.presheaf.map (homOfLE hk).op =
        P3.presheaf.map (homOfLE hk12).op ≫ P3.presheaf.map (homOfLE hW12).op := by
      rw [← P3.presheaf.map_comp]; rfl
    have hlk' : P3.presheaf.map (homOfLE hk').op =
        P3.presheaf.map (homOfLE hk'12).op ≫ P3.presheaf.map (homOfLE hW12).op := by
      rw [← P3.presheaf.map_comp]; rfl
    have := congrArg (P3.presheaf.map (homOfLE hW12).op) heq
    simpa only [hlk, hlk', CommRingCat.comp_apply, map_mul, map_pow] using this
  have hres_k := Proj.awayMap_awayToSection 𝒜
    (f := MvPolynomial.X k) (x := MvPolynomial.X k * MvPolynomial.X k')
    (MvPolynomial.isHomogeneous_X ℂ k') (rfl : _ = MvPolynomial.X k * MvPolynomial.X k')
  have hres_k' := Proj.awayMap_awayToSection 𝒜
    (f := MvPolynomial.X k') (x := MvPolynomial.X k * MvPolynomial.X k')
    (MvPolynomial.isHomogeneous_X ℂ k) (mul_comm _ _)
  have hiso : ∀ (s : Poly3) (m : ℕ) (hs : s ∈ 𝒜 m) (hm : 0 < m),
      (Proj.basicOpenIsoAway 𝒜 s hs hm).hom = Proj.awayToSection 𝒜 s := fun _ _ _ _ => rfl
  have hmap_k : ∀ z, P3.presheaf.map (homOfLE hk12).op
      ((Proj.awayToSection 𝒜 (MvPolynomial.X k)) z) =
      (Proj.awayToSection 𝒜 (MvPolynomial.X k * MvPolynomial.X k'))
        (HomogeneousLocalization.awayMap 𝒜 (MvPolynomial.isHomogeneous_X ℂ k')
          (rfl : _ = MvPolynomial.X k * MvPolynomial.X k') z) := fun z =>
    (RingHom.ext_iff.mp (CommRingCat.hom_ext_iff.mp hres_k) z).symm
  have hmap_k' : ∀ z, P3.presheaf.map (homOfLE hk'12).op
      ((Proj.awayToSection 𝒜 (MvPolynomial.X k')) z) =
      (Proj.awayToSection 𝒜 (MvPolynomial.X k * MvPolynomial.X k'))
        (HomogeneousLocalization.awayMap 𝒜 (MvPolynomial.isHomogeneous_X ℂ k)
          (mul_comm _ _) z) := fun z =>
    (RingHom.ext_iff.mp (CommRingCat.hom_ext_iff.mp hres_k') z).symm
  change P3.presheaf.map (homOfLE hk12).op ((Proj.awayToSection 𝒜 (MvPolynomial.X k)) _) =
    P3.presheaf.map (homOfLE hk12).op ((Proj.awayToSection 𝒜 (MvPolynomial.X k)) _) ^ d *
      P3.presheaf.map (homOfLE hk'12).op ((Proj.awayToSection 𝒜 (MvPolynomial.X k')) _)
  rw [hmap_k, hmap_k, hmap_k', ← map_pow, ← map_mul]
  congr 1
  apply HomogeneousLocalization.val_injective _
  have hval_mk : ∀ (s : Poly3) (hs : s ∈ 𝒜 1) (f : Poly3)
      (hx : f * s = MvPolynomial.X k * MvPolynomial.X k') (hf : f ∈ 𝒜 1)
      (e : ℕ) (p : Poly3) (hp : p ∈ 𝒜 (e • 1)),
      (HomogeneousLocalization.awayMap 𝒜 hs hx.symm
        (HomogeneousLocalization.Away.mk 𝒜 hf e p hp)).val =
        IsLocalization.mk' (Localization.Away (MvPolynomial.X k * MvPolynomial.X k'))
          (p * s ^ e) (powMem (MvPolynomial.X k * MvPolynomial.X k') e) :=
    fun s hs f hx hf e p hp => by
      dsimp only [HomogeneousLocalization.Away.mk]
      rw [HomogeneousLocalization.val_awayMap_mk, Localization.mk_eq_mk']; rfl
  have h1 : (HomogeneousLocalization.awayMap 𝒜
        (show (MvPolynomial.X k' : Poly3) ∈ 𝒜 1 from MvPolynomial.isHomogeneous_X ℂ k') rfl
        (HomogeneousLocalization.Away.mk 𝒜 (MvPolynomial.isHomogeneous_X ℂ k) d g
          (by simpa using hg))).val =
      IsLocalization.mk' (Localization.Away (MvPolynomial.X k * MvPolynomial.X k'))
        (g * MvPolynomial.X k' ^ d) (powMem (MvPolynomial.X k * MvPolynomial.X k') d) :=
    hval_mk _ _ _ rfl _ d g _
  have h2 : (HomogeneousLocalization.awayMap 𝒜
        (show (MvPolynomial.X k' : Poly3) ∈ 𝒜 1 from MvPolynomial.isHomogeneous_X ℂ k') rfl
        (HomogeneousLocalization.Away.mk 𝒜 (MvPolynomial.isHomogeneous_X ℂ k) 1 (MvPolynomial.X k')
          (by simpa using MvPolynomial.isHomogeneous_X ℂ k'))).val =
      IsLocalization.mk' (Localization.Away (MvPolynomial.X k * MvPolynomial.X k'))
        (MvPolynomial.X k' * MvPolynomial.X k' ^ 1)
        (powMem (MvPolynomial.X k * MvPolynomial.X k') 1) :=
    hval_mk _ _ _ rfl _ 1 _ _
  have h3 : (HomogeneousLocalization.awayMap 𝒜
        (show (MvPolynomial.X k : Poly3) ∈ 𝒜 1 from MvPolynomial.isHomogeneous_X ℂ k)
        (mul_comm (MvPolynomial.X k) (MvPolynomial.X k'))
        (HomogeneousLocalization.Away.mk 𝒜 (MvPolynomial.isHomogeneous_X ℂ k') d g
          (by simpa using hg))).val =
      IsLocalization.mk' (Localization.Away (MvPolynomial.X k * MvPolynomial.X k'))
        (g * MvPolynomial.X k ^ d) (powMem (MvPolynomial.X k * MvPolynomial.X k') d) :=
    hval_mk _ _ _ (mul_comm _ _) _ d g _
  rw [HomogeneousLocalization.val_mul, HomogeneousLocalization.val_pow]
  refine h1.trans ((congrArg₂ (fun u v => u ^ d * v) h2 h3).trans ?_).symm
  rw [mk'_pow_one (S := Localization.Away (MvPolynomial.X k * MvPolynomial.X k'))
      (MvPolynomial.X k * MvPolynomial.X k'),
    mk'_mul_pow (S := Localization.Away (MvPolynomial.X k * MvPolynomial.X k'))
      (MvPolynomial.X k * MvPolynomial.X k'),
    IsLocalization.mk'_eq_iff_eq]
  dsimp only [powMem]
  exact congrArg (algebraMap Poly3 _) (by simp only [pow_add]; ring)

/-! ### Section 2: Gluing homogeneous ideal sheaves; smooth quadric `X`, line `l`, curve `C = 2l` -/

/-- Ideal sheaf on a scheme `Y` glued from compatible ideals on a finite affine open cover. -/
private noncomputable def glueIdealSheaf {Y : Scheme} {ι : Type*} [Fintype ι]
    (U : ι → Y.affineOpens) (hcov : (⨆ i, (U i).1) = ⊤)
    (J : ∀ i : ι, Ideal Γ(Y, (U i).1))
    (hcompat : ∀ (i j : ι) (W : Y.affineOpens) (hi : W.1 ≤ (U i).1) (hj : W.1 ≤ (U j).1),
      (J i).map (Y.presheaf.map (homOfLE hi).op).hom =
        (J j).map (Y.presheaf.map (homOfLE hj).op).hom) :
    Y.IdealSheafData where
  ideal V :=
    ⨅ (i : ι) (W : Y.affineOpens) (hV : W.1 ≤ V.1) (hi : W.1 ≤ (U i).1),
      ((J i).map (Y.presheaf.map (homOfLE hi).op).hom).comap
        (Y.presheaf.map (homOfLE hV).op).hom
  map_ideal_basicOpen V f := by
    have hle_map : ∀ {A B : Y.affineOpens} (h : A.1 ≤ B.1),
        (⨅ (i : ι) (W : Y.affineOpens) (hB : W.1 ≤ B.1) (hi : W.1 ≤ (U i).1),
          ((J i).map (Y.presheaf.map (homOfLE hi).op).hom).comap
            (Y.presheaf.map (homOfLE hB).op).hom).map
          (Y.presheaf.map (homOfLE h).op).hom ≤
        ⨅ (i : ι) (W : Y.affineOpens) (hA : W.1 ≤ A.1) (hi : W.1 ≤ (U i).1),
          ((J i).map (Y.presheaf.map (homOfLE hi).op).hom).comap
            (Y.presheaf.map (homOfLE hA).op).hom := fun {A B} h => by
      rw [Ideal.map_le_iff_le_comap]
      intro x hx
      refine Ideal.mem_iInf.mpr fun i => Ideal.mem_iInf.mpr fun W =>
        Ideal.mem_iInf.mpr fun hA => Ideal.mem_iInf.mpr fun hi => ?_
      change Y.presheaf.map (homOfLE hA).op (Y.presheaf.map (homOfLE h).op x) ∈
        (J i).map (Y.presheaf.map (homOfLE hi).op).hom
      rw [← CommRingCat.comp_apply, ← Y.presheaf.map_comp]
      exact Ideal.mem_iInf.mp (Ideal.mem_iInf.mp (Ideal.mem_iInf.mp
        (Ideal.mem_iInf.mp hx i) W) (hA.trans h)) hi
    apply le_antisymm (hle_map (A := Y.affineBasicOpen f) (B := V) (Y.basicOpen_le f))
    -- Use local-to-global on `V.2` via basic open cover refining `{U i}`!
    set IV := ⨅ (i : ι) (W : Y.affineOpens) (hV : W.1 ≤ V.1) (hi : W.1 ≤ (U i).1),
      ((J i).map (Y.presheaf.map (homOfLE hi).op).hom).comap
        (Y.presheaf.map (homOfLE hV).op).hom
    set Vf := Y.affineBasicOpen f
    set IVf := ⨅ (i : ι) (W : Y.affineOpens) (hV : W.1 ≤ Vf.1) (hi : W.1 ≤ (U i).1),
      ((J i).map (Y.presheaf.map (homOfLE hi).op).hom).comap
        (Y.presheaf.map (homOfLE hV).op).hom
    have hbasis : ∀ x : V.1, ∃ (i : ι) (r : Γ(Y, V.1)),
        x.1 ∈ Y.basicOpen r ∧ Y.basicOpen r ≤ (U i).1 := fun ⟨x, hxV⟩ => by
      obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (hcov.ge (Set.mem_univ x))
      obtain ⟨r, rU, hrr, hxr⟩ := exists_basicOpen_le_affine_inter V.2 (U i).2 x ⟨hxV, hi⟩
      exact ⟨i, r, hxr, hrr.trans_le (Y.basicOpen_le rU)⟩
    choose idx r hxr hrU using hbasis
    have hspan : Ideal.span (Set.range r) = ⊤ := by
      rw [← V.2.self_le_iSup_basicOpen_iff]
      exact fun x hxV => Opens.mem_iSup.mpr ⟨⟨r ⟨x, hxV⟩, ⟨x, hxV⟩, rfl⟩, hxr ⟨x, hxV⟩⟩
    have hspan_f : Ideal.span (Set.range fun x : V.1 =>
        (Y.presheaf.map (homOfLE (Y.basicOpen_le f)).op).hom (r x)) = ⊤ := by
      have hrng : (Set.range fun x : V.1 =>
          (Y.presheaf.map (homOfLE (Y.basicOpen_le f)).op).hom (r x)) =
          (Y.presheaf.map (homOfLE (Y.basicOpen_le f)).op).hom '' Set.range r :=
        Set.range_comp _ r
      rw [hrng, ← Ideal.map_span, hspan, Ideal.map_top]
    let _ : Algebra Γ(Y, V.1) Γ(Y, Vf.1) :=
      (Y.presheaf.map (homOfLE (Y.basicOpen_le f)).op).hom.toAlgebra
    have _ : IsLocalization.Away f Γ(Y, Vf.1) := V.2.isLocalization_basicOpen f
    intro y hy
    obtain ⟨a, N, rfl⟩ := exists_mk'_pow f y
    change IsLocalization.mk' Γ(Y, Vf.1) a (powMem f N) ∈
      Ideal.map (algebraMap Γ(Y, V.1) Γ(Y, Vf.1)) IV
    rw [IsLocalization.mk'_mem_map_algebraMap_iff]
    -- On each `D(r x)`, `a|_{D(r x)}` lands in `IV(D(r x))` after multiplying by `f^{n_x}`.
    have hloc : ∀ x : V.1, ∃ m : ℕ,
        Y.presheaf.map (homOfLE (Y.basicOpen_le (r x))).op (f ^ m * a) ∈
          (J (idx x)).map (Y.presheaf.map (homOfLE (hrU x)).op).hom := fun x => by
      set rx := r x
      set Vrx := Y.affineBasicOpen rx
      set fx : Γ(Y, Vrx.1) := Y.presheaf.map (homOfLE (Y.basicOpen_le rx)).op f
      set Vfrx := Y.affineBasicOpen fx
      have hVfrx_Vf : Vfrx.1 ≤ Vf.1 := by
        change Y.basicOpen (Y.presheaf.map (homOfLE (Y.basicOpen_le rx)).op f) ≤ Y.basicOpen f
        rw [Scheme.basicOpen_res]; exact inf_le_right
      have hVfrx_Vrx : Vfrx.1 ≤ Vrx.1 := Y.basicOpen_le fx
      have hVfrx_U : Vfrx.1 ≤ (U (idx x)).1 := hVfrx_Vrx.trans (hrU x)
      have hy_loc : Y.presheaf.map (homOfLE hVfrx_Vf).op
          (IsLocalization.mk' Γ(Y, Vf.1) a (powMem f N)) ∈
          (J (idx x)).map (Y.presheaf.map (homOfLE hVfrx_U).op).hom :=
        Ideal.mem_iInf.mp (Ideal.mem_iInf.mp (Ideal.mem_iInf.mp
          (Ideal.mem_iInf.mp hy (idx x)) Vfrx) hVfrx_Vf) hVfrx_U
      have hmap_J : (J (idx x)).map (Y.presheaf.map (homOfLE hVfrx_U).op).hom =
          ((J (idx x)).map (Y.presheaf.map (homOfLE (hrU x)).op).hom).map
            (Y.presheaf.map (homOfLE hVfrx_Vrx).op).hom := by
        have hcomp_hom : (Y.presheaf.map (homOfLE hVfrx_Vrx).op).hom.comp
            (Y.presheaf.map (homOfLE (hrU x)).op).hom =
            (Y.presheaf.map (homOfLE hVfrx_U).op).hom :=
          CommRingCat.hom_ext_iff.mp (Y.presheaf.map_comp _ _).symm
        exact (congrArg (fun φ => (J (idx x)).map φ) hcomp_hom).symm.trans
          (Ideal.map_map (Y.presheaf.map (homOfLE (hrU x)).op).hom
            (Y.presheaf.map (homOfLE hVfrx_Vrx).op).hom).symm
      rw [hmap_J] at hy_loc
      set ax : Γ(Y, Vrx.1) := Y.presheaf.map (homOfLE (Y.basicOpen_le rx)).op a
      have hmul : Y.presheaf.map (homOfLE hVfrx_Vrx).op ax ∈
          ((J (idx x)).map (Y.presheaf.map (homOfLE (hrU x)).op).hom).map
            (Y.presheaf.map (homOfLE hVfrx_Vrx).op).hom := by
        have hcancel : algebraMap Γ(Y, V.1) Γ(Y, Vf.1) (f ^ N) *
            IsLocalization.mk' Γ(Y, Vf.1) a (powMem f N) =
            algebraMap Γ(Y, V.1) Γ(Y, Vf.1) a :=
          IsLocalization.mk'_spec' Γ(Y, Vf.1) a (powMem f N)
        have h1 : Y.presheaf.map (homOfLE hVfrx_Vf).op
            (algebraMap Γ(Y, V.1) Γ(Y, Vf.1) (f ^ N) *
              IsLocalization.mk' Γ(Y, Vf.1) a (powMem f N)) =
            Y.presheaf.map (homOfLE hVfrx_Vrx).op ax := by
          rw [hcancel]
          have hc1 : Y.presheaf.map (homOfLE (Y.basicOpen_le f)).op ≫
              Y.presheaf.map (homOfLE hVfrx_Vf).op =
              Y.presheaf.map (homOfLE (Y.basicOpen_le rx)).op ≫
              Y.presheaf.map (homOfLE hVfrx_Vrx).op :=
            (Y.presheaf.map_comp _ _).symm.trans
              ((congrArg Y.presheaf.map (Subsingleton.elim _ _)).trans (Y.presheaf.map_comp _ _))
          exact RingHom.ext_iff.mp (CommRingCat.hom_ext_iff.mp hc1) a
        rw [← h1, map_mul]
        exact Ideal.mul_mem_left _ _ hy_loc
      let _ : Algebra Γ(Y, Vrx.1) Γ(Y, Vfrx.1) :=
        (Y.presheaf.map (homOfLE hVfrx_Vrx).op).hom.toAlgebra
      have _ : IsLocalization.Away fx Γ(Y, Vfrx.1) := Vrx.2.isLocalization_basicOpen fx
      obtain ⟨⟨⟨b, hb⟩, ⟨_, m, rfl⟩⟩, hbm⟩ :=
        (IsLocalization.mem_map_algebraMap_iff (Submonoid.powers fx) Γ(Y, Vfrx.1)).mp hmul
      dsimp only at hbm
      let resRx : Γ(Y, V.1) →+* Γ(Y, Vrx.1) := (Y.presheaf.map (homOfLE (Y.basicOpen_le rx)).op).hom
      have hcomm : fx ^ m * ax = resRx (f ^ m * a) := by
        change resRx f ^ m * resRx a = resRx (f ^ m * a)
        rw [map_mul, map_pow]
      have heq_loc : algebraMap Γ(Y, Vrx.1) Γ(Y, Vfrx.1) b =
          algebraMap Γ(Y, Vrx.1) Γ(Y, Vfrx.1) (resRx (f ^ m * a)) := by
        rw [← hcomm, map_mul]
        exact hbm.symm.trans (mul_comm _ _)
      obtain ⟨⟨_, m', rfl⟩, hmm⟩ :=
        (IsLocalization.eq_iff_exists (Submonoid.powers fx) _).mp heq_loc
      refine ⟨m' + m, ?_⟩
      have hres_eq : resRx (f ^ (m' + m) * a) = fx ^ m' * b := by
        have h2 : fx ^ m' * resRx (f ^ m * a) = resRx (f ^ (m' + m) * a) := by
          change resRx f ^ m' * resRx (f ^ m * a) = resRx (f ^ (m' + m) * a)
          rw [map_mul, map_pow, ← mul_assoc, ← pow_add, ← map_pow, ← map_mul]
        exact h2.symm.trans hmm.symm
      change resRx (f ^ (m' + m) * a) ∈ _
      rw [hres_eq]; exact Ideal.mul_mem_left _ _ hb
    choose m hm using hloc
    obtain ⟨s, hs⟩ := (Ideal.span_eq_top_iff_finite _).mp hspan
    have hs' : ∃ t : Finset V.1, Ideal.span (r '' (t : Set V.1)) = ⊤ := by
      let decV : DecidableEq V.1 := Classical.decEq V.1
      have hsub : ∀ z ∈ s, ∃ x : V.1, r x = z := fun z hz => hs.1 hz
      choose g hg using hsub
      refine ⟨@Finset.image _ _ decV (fun z => g z.1 z.2) s.attach, top_unique ?_⟩
      rw [← hs.2]; refine Ideal.span_mono fun z hz => ?_
      refine ⟨g z hz, ?_, hg z hz⟩
      exact Finset.mem_coe.mpr
        ((@Finset.mem_image _ _ decV _ _ _).mpr ⟨⟨z, hz⟩, Finset.mem_attach _ _, rfl⟩)
    obtain ⟨t, ht⟩ := hs'
    set M : ℕ := t.sup m
    refine ⟨f ^ M, ⟨M, rfl⟩, ?_⟩
    have hmem_rx : ∀ x ∈ t,
        Y.presheaf.map (homOfLE (Y.basicOpen_le (r x))).op (f ^ M * a) ∈
          (J (idx x)).map (Y.presheaf.map (homOfLE (hrU x)).op).hom := fun x hx => by
      have hleM : m x ≤ M := Finset.le_sup hx
      have : f ^ M * a = f ^ (M - m x) * (f ^ m x * a) := by
        rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hleM]
      rw [this, map_mul]
      exact Ideal.mul_mem_left _ _ (hm x)
    refine Ideal.mem_iInf.mpr fun i => Ideal.mem_iInf.mpr fun W =>
      Ideal.mem_iInf.mpr fun hV => Ideal.mem_iInf.mpr fun hi => ?_
    set JW : Ideal Γ(Y, W.1) := (J i).map (Y.presheaf.map (homOfLE hi).op).hom
    set z : Γ(Y, W.1) := Y.presheaf.map (homOfLE hV).op (f ^ M * a)
    change z ∈ JW
    let resW : Γ(Y, V.1) →+* Γ(Y, W.1) := (Y.presheaf.map (homOfLE hV).op).hom
    have hspanW : Ideal.span ((fun x => resW (r x)) '' (t : Set V.1)) = ⊤ := by
      have himg : (fun x => resW (r x)) '' (t : Set V.1) = resW '' (r '' (t : Set V.1)) :=
        (Set.image_image resW r _).symm
      rw [himg, ← Ideal.map_span, ht, Ideal.map_top]
    have hpow_mem : ∀ x ∈ t, ∃ k : ℕ, (resW (r x)) ^ k * z ∈ JW := fun x hx => by
      set Wx := Y.affineBasicOpen (resW (r x))
      have hWxW : Wx.1 ≤ W.1 := Y.basicOpen_le _
      have hWxRx : Wx.1 ≤ Y.basicOpen (r x) := by
        change Y.basicOpen (Y.presheaf.map (homOfLE hV).op (r x)) ≤ Y.basicOpen (r x)
        rw [Scheme.basicOpen_res]; exact inf_le_right
      have hWxU : Wx.1 ≤ (U (idx x)).1 := hWxRx.trans (hrU x)
      have hz_loc : Y.presheaf.map (homOfLE hWxW).op z ∈ JW.map
          (Y.presheaf.map (homOfLE hWxW).op).hom := by
        have hJeq : JW.map (Y.presheaf.map (homOfLE hWxW).op).hom =
            ((J (idx x)).map (Y.presheaf.map (homOfLE (hrU x)).op).hom).map
              (Y.presheaf.map (homOfLE hWxRx).op).hom := by
          have h1 : JW.map (Y.presheaf.map (homOfLE hWxW).op).hom =
              (J i).map (Y.presheaf.map (homOfLE (hWxW.trans hi)).op).hom := by
            dsimp only [JW]; rw [Ideal.map_map]; congr 1
            exact (CommRingCat.hom_ext_iff.mp (Y.presheaf.map_comp _ _)).symm
          have h2 : ((J (idx x)).map (Y.presheaf.map (homOfLE (hrU x)).op).hom).map
              (Y.presheaf.map (homOfLE hWxRx).op).hom =
              (J (idx x)).map (Y.presheaf.map (homOfLE hWxU).op).hom := by
            rw [Ideal.map_map]; congr 1
            exact (CommRingCat.hom_ext_iff.mp (Y.presheaf.map_comp _ _)).symm
          rw [h1, h2]; exact hcompat i (idx x) Wx (hWxW.trans hi) hWxU
        rw [hJeq]
        have hzeq : Y.presheaf.map (homOfLE hWxW).op z =
            Y.presheaf.map (homOfLE hWxRx).op
              (Y.presheaf.map (homOfLE (Y.basicOpen_le (r x))).op (f ^ M * a)) := by
          simp only [z]
          have hc : Y.presheaf.map (homOfLE hV).op ≫ Y.presheaf.map (homOfLE hWxW).op =
              Y.presheaf.map (homOfLE (Y.basicOpen_le (r x))).op ≫
              Y.presheaf.map (homOfLE hWxRx).op := by
            rw [← Y.presheaf.map_comp, ← Y.presheaf.map_comp]; rfl
          exact RingHom.ext_iff.mp (CommRingCat.hom_ext_iff.mp hc) _
        rw [hzeq]
        exact Ideal.mem_map_of_mem _ (hmem_rx x hx)
      let _ : Algebra Γ(Y, W.1) Γ(Y, Wx.1) := (Y.presheaf.map (homOfLE hWxW).op).hom.toAlgebra
      have _ : IsLocalization.Away (resW (r x)) Γ(Y, Wx.1) := W.2.isLocalization_basicOpen _
      obtain ⟨⟨⟨b, hb⟩, ⟨_, k₁, rfl⟩⟩, hbk⟩ :=
        (IsLocalization.mem_map_algebraMap_iff (Submonoid.powers (resW (r x))) Γ(Y, Wx.1)).mp hz_loc
      dsimp only at hbk
      have heq_w : algebraMap Γ(Y, W.1) Γ(Y, Wx.1) b =
          algebraMap Γ(Y, W.1) Γ(Y, Wx.1) (resW (r x) ^ k₁ * z) := by
        rw [map_mul]; exact hbk.symm.trans (mul_comm _ _)
      obtain ⟨⟨_, k₂, rfl⟩, hkk⟩ :=
        (IsLocalization.eq_iff_exists (Submonoid.powers (resW (r x))) _).mp heq_w
      refine ⟨k₂ + k₁, ?_⟩
      rw [pow_add, mul_assoc, ← hkk]
      exact Ideal.mul_mem_left _ _ hb
    exact mem_ideal_of_span_top_pow JW t (fun x => resW (r x)) hspanW z hpow_mem

private theorem glueIdealSheaf_apply {Y : Scheme} {ι : Type*} [Fintype ι]
    (U : ι → Y.affineOpens) (hcov : (⨆ i, (U i).1) = ⊤)
    (J : ∀ i : ι, Ideal Γ(Y, (U i).1))
    (hcompat : ∀ (i j : ι) (W : Y.affineOpens) (hi : W.1 ≤ (U i).1) (hj : W.1 ≤ (U j).1),
      (J i).map (Y.presheaf.map (homOfLE hi).op).hom =
        (J j).map (Y.presheaf.map (homOfLE hj).op).hom)
    (i₀ : ι) :
    (glueIdealSheaf U hcov J hcompat).ideal (U i₀) = J i₀ := by
  change (⨅ (i : ι) (W : Y.affineOpens) (hV : W.1 ≤ (U i₀).1) (hi : W.1 ≤ (U i).1), _) = J i₀
  refine le_antisymm ?_ ?_
  · intro x hx
    have h := Ideal.mem_iInf.mp (Ideal.mem_iInf.mp (Ideal.mem_iInf.mp
      (Ideal.mem_iInf.mp hx i₀) (U i₀)) le_rfl) le_rfl
    simpa [Y.presheaf.map_id] using h
  · refine le_iInf fun i => le_iInf fun W => le_iInf fun hV => le_iInf fun hi => ?_
    rw [← hcompat i₀ i W hV hi, ← Ideal.map_le_iff_le_comap]

/-- Ideal sheaf on `ℙ³_ℂ` cut out by finitely many homogeneous polynomials of degree `d`. -/
private noncomputable def homogIdealSheaf (d : ℕ) (S : Set Poly3) (hS : ∀ g ∈ S, g ∈ 𝒜 d) :
    P3.IdealSheafData :=
  glueIdealSheaf stdOpen stdOpen_iSup_eq_top
    (fun k => Ideal.span {s | ∃ (g : Poly3) (hg : g ∈ S), s = dehomog d k g (hS g hg)})
    (by
      have hle : ∀ (i j : Fin 4) (W : P3.affineOpens) (hi : W.1 ≤ (stdOpen i).1)
          (hj : W.1 ≤ (stdOpen j).1),
          (Ideal.span {s | ∃ (g : Poly3) (hg : g ∈ S), s = dehomog d i g (hS g hg)}).map
            (P3.presheaf.map (homOfLE hi).op).hom ≤
          (Ideal.span {s | ∃ (g : Poly3) (hg : g ∈ S), s = dehomog d j g (hS g hg)}).map
            (P3.presheaf.map (homOfLE hj).op).hom := fun i j W hi hj => by
        rw [Ideal.map_span, Ideal.span_le]
        rintro _ ⟨_, ⟨g, hg, rfl⟩, rfl⟩
        change P3.presheaf.map (homOfLE hi).op (dehomog d i g (hS g hg)) ∈ _
        rw [dehomog_transition d i j g (hS g hg) hi hj]
        exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨g, hg, rfl⟩))
      exact fun i j W hi hj => le_antisymm (hle i j W hi hj) (hle j i W hj hi))

private theorem homogIdealSheaf_stdOpen (d : ℕ) (S : Set Poly3) (hS : ∀ g ∈ S, g ∈ 𝒜 d)
    (k : Fin 4) :
    (homogIdealSheaf d S hS).ideal (stdOpen k) =
      Ideal.span {s | ∃ (g : Poly3) (hg : g ∈ S), s = dehomog d k g (hS g hg)} :=
  glueIdealSheaf_apply _ _ _ _ k

/-- The smooth projective quadric `F = x₀ x₃ - x₁ x₂ ∈ ℂ[x₀, x₁, x₂, x₃]₂`. -/
private noncomputable def quadricPoly : Poly3 :=
  MvPolynomial.X 0 * MvPolynomial.X 3 - MvPolynomial.X 1 * MvPolynomial.X 2

private theorem quadricPoly_homog : quadricPoly ∈ 𝒜 2 :=
  sub_mem
    (show MvPolynomial.X 0 * MvPolynomial.X 3 ∈ 𝒜 (1 + 1) from
      SetLike.mul_mem_graded (MvPolynomial.isHomogeneous_X ℂ 0) (MvPolynomial.isHomogeneous_X ℂ 3))
    (show MvPolynomial.X 1 * MvPolynomial.X 2 ∈ 𝒜 (1 + 1) from
      SetLike.mul_mem_graded (MvPolynomial.isHomogeneous_X ℂ 1) (MvPolynomial.isHomogeneous_X ℂ 2))

/-- Ideal sheaf `ℐ_X` of the smooth quadric surface `X = V_+(x₀ x₃ - x₁ x₂) ⊆ ℙ³_ℂ`. -/
private noncomputable def quadricIdeal : P3.IdealSheafData :=
  homogIdealSheaf 2 {quadricPoly} (by rintro _ rfl; exact quadricPoly_homog)

/-- Ideal sheaf `ℐ_l` of the projective line `l = V_+(x₂, x₃) ⊆ X ⊆ ℙ³_ℂ`. -/
private noncomputable def lineIdeal : P3.IdealSheafData :=
  homogIdealSheaf 1 {MvPolynomial.X 2, MvPolynomial.X 3} (by
    rintro _ (rfl | rfl)
    · exact MvPolynomial.isHomogeneous_X ℂ 2
    · exact MvPolynomial.isHomogeneous_X ℂ 3)

/-- Ideal sheaf `ℐ_C = ℐ_X ⊔ ℐ_l²` of the double-line curve `C = 2l` in `ℙ³_ℂ`. -/
private noncomputable abbrev curveIdeal : P3.IdealSheafData :=
  OMA.S_mo_156888.doubleLineIdeal quadricIdeal lineIdeal

private theorem quadricIdeal_stdOpen (k : Fin 4) :
    quadricIdeal.ideal (stdOpen k) =
      Ideal.span {dehomog 2 k quadricPoly quadricPoly_homog} := by
  rw [quadricIdeal, homogIdealSheaf_stdOpen]
  congr 1; ext s; simp

private theorem lineIdeal_stdOpen (k : Fin 4) :
    lineIdeal.ideal (stdOpen k) =
      Ideal.span
        {OMA.S_mo_156888.dehomogLinear k (MvPolynomial.X 2) (MvPolynomial.isHomogeneous_X ℂ 2),
          OMA.S_mo_156888.dehomogLinear k (MvPolynomial.X 3)
            (MvPolynomial.isHomogeneous_X ℂ 3)} := by
  rw [lineIdeal, homogIdealSheaf_stdOpen]
  congr 1; ext s
  simp only [Set.mem_ofPred, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨g, rfl | rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨MvPolynomial.X 2, Or.inl rfl, rfl⟩
    · exact ⟨MvPolynomial.X 3, Or.inr rfl, rfl⟩

private theorem lineIdeal_isProjectiveLine : OMA.S_mo_156888.IsProjectiveLine lineIdeal := by
  refine ⟨MvPolynomial.X 2, MvPolynomial.X 3, MvPolynomial.isHomogeneous_X ℂ 2,
    MvPolynomial.isHomogeneous_X ℂ 3, ?_, lineIdeal_stdOpen⟩
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  fin_cases i
  · have h := congrArg (MvPolynomial.coeff (Finsupp.single (2 : Fin 4) 1)) hc
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      MvPolynomial.coeff_add, MvPolynomial.coeff_smul, smul_eq_mul, MvPolynomial.coeff_zero,
      MvPolynomial.coeff_X] at h
    have hne : Finsupp.single (3 : Fin 4) 1 ≠ Finsupp.single (2 : Fin 4) 1 := fun e => by
      have := Finsupp.ext_iff.mp e 2; simp at this
    simpa [hne] using h
  · have h := congrArg (MvPolynomial.coeff (Finsupp.single (3 : Fin 4) 1)) hc
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      MvPolynomial.coeff_add, MvPolynomial.coeff_smul, smul_eq_mul, MvPolynomial.coeff_zero,
      MvPolynomial.coeff_X] at h
    have hne : Finsupp.single (2 : Fin 4) 1 ≠ Finsupp.single (3 : Fin 4) 1 := fun e => by
      have := Finsupp.ext_iff.mp e 2; simp at this
    simpa [hne] using h

private theorem dehomogVar_table :
    dehomogVar 0 0 = 1 ∧ dehomogVar 0 1 = MvPolynomial.X 0 ∧
      dehomogVar 0 2 = MvPolynomial.X 1 ∧ dehomogVar 0 3 = MvPolynomial.X 2 ∧
    dehomogVar 1 0 = MvPolynomial.X 0 ∧ dehomogVar 1 1 = 1 ∧
      dehomogVar 1 2 = MvPolynomial.X 1 ∧ dehomogVar 1 3 = MvPolynomial.X 2 ∧
    dehomogVar 2 0 = MvPolynomial.X 0 ∧ dehomogVar 2 1 = MvPolynomial.X 1 ∧
      dehomogVar 2 2 = 1 ∧ dehomogVar 2 3 = MvPolynomial.X 2 ∧
    dehomogVar 3 0 = MvPolynomial.X 0 ∧ dehomogVar 3 1 = MvPolynomial.X 1 ∧
      dehomogVar 3 2 = MvPolynomial.X 2 ∧ dehomogVar 3 3 = 1 := by
  refine ⟨dehomogVar_self 0, dehomogVar_succAbove 0 0, dehomogVar_succAbove 0 1,
    dehomogVar_succAbove 0 2, dehomogVar_succAbove 1 0, dehomogVar_self 1,
    dehomogVar_succAbove 1 1, dehomogVar_succAbove 1 2, dehomogVar_succAbove 2 0,
    dehomogVar_succAbove 2 1, dehomogVar_self 2, dehomogVar_succAbove 2 2,
    dehomogVar_succAbove 3 0, dehomogVar_succAbove 3 1, dehomogVar_succAbove 3 2,
    dehomogVar_self 3⟩

private theorem chartEquiv_quadric (k : Fin 4) :
    chartEquiv k (dehomog 2 k quadricPoly quadricPoly_homog) =
      match k with
      | 0 => MvPolynomial.X 2 - MvPolynomial.X 0 * MvPolynomial.X 1
      | 1 => MvPolynomial.X 0 * MvPolynomial.X 2 - MvPolynomial.X 1
      | 2 => MvPolynomial.X 0 * MvPolynomial.X 2 - MvPolynomial.X 1
      | 3 => MvPolynomial.X 0 - MvPolynomial.X 1 * MvPolynomial.X 2 := by
  obtain ⟨h00, h01, h02, h03, h10, h11, h12, h13, h20, h21, h22, h23, h30, h31, h32, h33⟩ :=
    dehomogVar_table
  rw [chartEquiv_dehomog, quadricPoly]
  fin_cases k <;> simp [h00, h01, h02, h03, h10, h11, h12, h13, h20, h21, h22, h23,
    h30, h31, h32, h33]

private theorem map_lineIdeal_stdOpen (k : Fin 4) :
    (lineIdeal.ideal (stdOpen k)).map (chartEquiv k).toRingHom =
      Ideal.span {dehomogVar k 2, dehomogVar k 3} := by
  let a2 : Γ(P3, (stdOpen k).1) :=
    OMA.S_mo_156888.dehomogLinear k (MvPolynomial.X 2) (MvPolynomial.isHomogeneous_X ℂ 2)
  let a3 : Γ(P3, (stdOpen k).1) :=
    OMA.S_mo_156888.dehomogLinear k (MvPolynomial.X 3) (MvPolynomial.isHomogeneous_X ℂ 3)
  have hl : lineIdeal.ideal (stdOpen k) = Ideal.span {a2, a3} := lineIdeal_stdOpen k
  rw [hl, Ideal.map_span, Set.image_pair]
  have h2 : (chartEquiv k).toRingHom a2 = dehomogVar k 2 :=
    (chartEquiv_dehomogLinear k _ _).trans (MvPolynomial.aeval_X _ 2)
  have h3 : (chartEquiv k).toRingHom a3 = dehomogVar k 3 :=
    (chartEquiv_dehomogLinear k _ _).trans (MvPolynomial.aeval_X _ 3)
  rw [h2, h3]

private theorem quadricIdeal_le_lineIdeal : quadricIdeal ≤ lineIdeal := by
  refine Scheme.IdealSheafData.le_of_iSup_eq_top stdOpen stdOpen_iSup_eq_top fun k s hs => ?_
  have hm : (chartEquiv k).toRingHom s ∈
      (lineIdeal.ideal (stdOpen k)).map (chartEquiv k).toRingHom := by
    have hq : s ∈ Ideal.span {dehomog 2 k quadricPoly quadricPoly_homog} :=
      quadricIdeal_stdOpen k ▸ hs
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hq
    rw [map_lineIdeal_stdOpen k, map_mul]
    refine Ideal.mul_mem_right _ _ ?_
    change chartEquiv k (dehomog 2 k quadricPoly quadricPoly_homog) ∈ _
    obtain ⟨_, _, h02, h03, _, _, h12, h13, _, _, h22, h23, _, _, h32, h33⟩ := dehomogVar_table
    fin_cases k
    · change chartEquiv 0 (dehomog 2 0 quadricPoly quadricPoly_homog) ∈
        Ideal.span {dehomogVar 0 2, dehomogVar 0 3}
      rw [chartEquiv_quadric 0, h02, h03]
      exact sub_mem (pair_mem_right _ _) (Ideal.mul_mem_left _ _ (pair_mem_left _ _))
    · change chartEquiv 1 (dehomog 2 1 quadricPoly quadricPoly_homog) ∈
        Ideal.span {dehomogVar 1 2, dehomogVar 1 3}
      rw [chartEquiv_quadric 1, h12, h13]
      exact sub_mem (Ideal.mul_mem_left _ _ (pair_mem_right _ _)) (pair_mem_left _ _)
    · change _ ∈ Ideal.span {dehomogVar 2 2, dehomogVar 2 3}
      rw [h22, h23, (Ideal.eq_top_iff_one _).mpr (pair_mem_left _ _)]; trivial
    · change _ ∈ Ideal.span {dehomogVar 3 2, dehomogVar 3 3}
      rw [h32, h33, (Ideal.eq_top_iff_one _).mpr (pair_mem_right _ _)]; trivial
  obtain ⟨y, hy, hye⟩ := (Ideal.mem_map_iff_of_surjective _ (chartEquiv k).surjective).mp hm
  exact (chartEquiv k).injective hye ▸ hy

/-- Elimination equivalence `ℂ[y₀, y₁, y₂] ⧸ (y_a - P) ≃+* ℂ[z₀, z₁]` when `P` does not involve
`y_a`. -/
private noncomputable def elimVarEquiv (f : MvPolynomial (Fin 3) ℂ)
    (spec : Fin 3 → MvPolynomial (Fin 2) ℂ) (incl : Fin 2 → Fin 3)
    (hf0 : MvPolynomial.eval₂Hom MvPolynomial.C spec f = 0)
    (hincl : ∀ j : Fin 2, spec (incl j) = MvPolynomial.X j)
    (hmod : ∀ i : Fin 3,
      MvPolynomial.eval₂Hom MvPolynomial.C (fun j => MvPolynomial.X (incl j)) (spec i) -
        MvPolynomial.X i ∈ Ideal.span {f}) :
    (MvPolynomial (Fin 3) ℂ ⧸ Ideal.span {f}) ≃+* MvPolynomial (Fin 2) ℂ := by
  let If : Ideal (MvPolynomial (Fin 3) ℂ) := Ideal.span {f}
  let evS : MvPolynomial (Fin 3) ℂ →+* MvPolynomial (Fin 2) ℂ :=
    MvPolynomial.eval₂Hom MvPolynomial.C spec
  let evI : MvPolynomial (Fin 2) ℂ →+* MvPolynomial (Fin 3) ℂ :=
    MvPolynomial.eval₂Hom MvPolynomial.C (fun j => MvPolynomial.X (incl j))
  let toR : (MvPolynomial (Fin 3) ℂ ⧸ If) →+* MvPolynomial (Fin 2) ℂ :=
    Ideal.Quotient.lift If evS fun g hg => by
      obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hg
      rw [map_mul, hf0, zero_mul]
  let invR : MvPolynomial (Fin 2) ℂ →+* (MvPolynomial (Fin 3) ℂ ⧸ If) :=
    (Ideal.Quotient.mk If).comp evI
  have h1 : ∀ p : MvPolynomial (Fin 3) ℂ,
      invR (evS p) = Ideal.Quotient.mk If p := fun p => by
    induction p using MvPolynomial.induction_on with
    | C c => simp [invR, evS, evI]
    | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
    | mul_X p i hp =>
      rw [map_mul, map_mul, hp, map_mul]
      refine congrArg (Ideal.Quotient.mk If p * ·) ?_
      have hXi : evS (MvPolynomial.X i) = spec i := MvPolynomial.eval₂Hom_X' _ spec i
      rw [hXi]; exact Ideal.Quotient.eq.mpr (hmod i)
  have h2 : ∀ p : MvPolynomial (Fin 2) ℂ, evS (evI p) = p := fun p => by
    induction p using MvPolynomial.induction_on with
    | C c => simp [evS, evI]
    | add p q hp hq => rw [map_add, map_add, hp, hq]
    | mul_X p j hp =>
      rw [map_mul, map_mul, hp]
      refine congrArg (p * ·) ?_
      simp [evS, evI, hincl j]
  refine mkRingEquiv toR invR (RingHom.ext fun z => ?_) (RingHom.ext h2)
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
  exact h1 p

private theorem elimVarEquiv_mk_C (f : MvPolynomial (Fin 3) ℂ)
    (spec : Fin 3 → MvPolynomial (Fin 2) ℂ) (incl : Fin 2 → Fin 3)
    (hf0 : MvPolynomial.eval₂Hom MvPolynomial.C spec f = 0)
    (hincl : ∀ j : Fin 2, spec (incl j) = MvPolynomial.X j)
    (hmod : ∀ i : Fin 3,
      MvPolynomial.eval₂Hom MvPolynomial.C (fun j => MvPolynomial.X (incl j)) (spec i) -
        MvPolynomial.X i ∈ Ideal.span {f}) (c : ℂ) :
    elimVarEquiv f spec incl hf0 hincl hmod (Ideal.Quotient.mk _ (MvPolynomial.C c)) =
      MvPolynomial.C c := by
  change MvPolynomial.eval₂Hom MvPolynomial.C spec (MvPolynomial.C c) = MvPolynomial.C c
  exact MvPolynomial.eval₂Hom_C MvPolynomial.C spec c

private theorem elimVar_hmod_0 (i : Fin 3) :
    MvPolynomial.eval₂Hom MvPolynomial.C
      (fun j : Fin 2 => MvPolynomial.X (![(0 : Fin 3), 1] j))
      (![MvPolynomial.X 0, MvPolynomial.X 1,
        (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) ℂ)] i) -
      MvPolynomial.X i ∈
      Ideal.span {MvPolynomial.X 2 - MvPolynomial.X 0 * MvPolynomial.X 1} := by
  fin_cases i
  · simp
  · simp
  · simp only [Fin.reduceFinMk, Matrix.cons_val, map_mul, MvPolynomial.eval₂Hom_X']
    exact Ideal.mem_span_singleton.mpr ⟨-1, by simp⟩

private theorem elimVar_hmod_12 (i : Fin 3) :
    MvPolynomial.eval₂Hom MvPolynomial.C
      (fun j : Fin 2 => MvPolynomial.X (![(0 : Fin 3), 2] j))
      (![MvPolynomial.X 0, (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) ℂ),
        MvPolynomial.X 1] i) -
      MvPolynomial.X i ∈
      Ideal.span {MvPolynomial.X 0 * MvPolynomial.X 2 - MvPolynomial.X 1} := by
  fin_cases i
  · simp
  · simp
  · simp

private theorem elimVar_hmod_3 (i : Fin 3) :
    MvPolynomial.eval₂Hom MvPolynomial.C
      (fun j : Fin 2 => MvPolynomial.X (![(1 : Fin 3), 2] j))
      (![(MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) ℂ),
        MvPolynomial.X 0, MvPolynomial.X 1] i) -
      MvPolynomial.X i ∈
      Ideal.span {MvPolynomial.X 0 - MvPolynomial.X 1 * MvPolynomial.X 2} := by
  fin_cases i
  · simp only [Fin.zero_eta, Matrix.cons_val_zero, map_mul, MvPolynomial.eval₂Hom_X']
    exact Ideal.mem_span_singleton.mpr ⟨-1, by simp⟩
  · simp
  · simp

/-- Each affine chart `X ∩ D_+(x_k)` of the quadric `X` has coordinate ring `≅ ℂ[z₀, z₁]`. -/
private noncomputable def quadricModelEquiv : ∀ k : Fin 4,
    (MvPolynomial (Fin 3) ℂ ⧸
      Ideal.span {chartEquiv k (dehomog 2 k quadricPoly quadricPoly_homog)}) ≃+*
      MvPolynomial (Fin 2) ℂ
  | ⟨0, _⟩ =>
    (Ideal.quotEquivOfEq (congrArg (fun p => Ideal.span {p}) (chartEquiv_quadric 0))).trans
      (elimVarEquiv (MvPolynomial.X 2 - MvPolynomial.X 0 * MvPolynomial.X 1)
        ![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 0 * MvPolynomial.X 1]
        ![0, 1] (by simp) (fun j => by fin_cases j <;> rfl) elimVar_hmod_0)
  | ⟨1, _⟩ =>
    (Ideal.quotEquivOfEq (congrArg (fun p => Ideal.span {p}) (chartEquiv_quadric 1))).trans
      (elimVarEquiv (MvPolynomial.X 0 * MvPolynomial.X 2 - MvPolynomial.X 1)
        ![MvPolynomial.X 0, MvPolynomial.X 0 * MvPolynomial.X 1, MvPolynomial.X 1]
        ![0, 2] (by simp) (fun j => by fin_cases j <;> rfl) elimVar_hmod_12)
  | ⟨2, _⟩ =>
    (Ideal.quotEquivOfEq (congrArg (fun p => Ideal.span {p}) (chartEquiv_quadric 2))).trans
      (elimVarEquiv (MvPolynomial.X 0 * MvPolynomial.X 2 - MvPolynomial.X 1)
        ![MvPolynomial.X 0, MvPolynomial.X 0 * MvPolynomial.X 1, MvPolynomial.X 1]
        ![0, 2] (by simp) (fun j => by fin_cases j <;> rfl) elimVar_hmod_12)
  | ⟨3, _⟩ =>
    (Ideal.quotEquivOfEq (congrArg (fun p => Ideal.span {p}) (chartEquiv_quadric 3))).trans
      (elimVarEquiv (MvPolynomial.X 0 - MvPolynomial.X 1 * MvPolynomial.X 2)
        ![MvPolynomial.X 0 * MvPolynomial.X 1, MvPolynomial.X 0, MvPolynomial.X 1]
        ![1, 2] (by simp) (fun j => by fin_cases j <;> rfl) elimVar_hmod_3)

private noncomputable def quadricChartQuotEquiv (k : Fin 4) :
    (Γ(P3, (stdOpen k).1) ⧸ quadricIdeal.ideal (stdOpen k)) ≃+* MvPolynomial (Fin 2) ℂ :=
  ((Ideal.quotEquivOfEq (quadricIdeal_stdOpen k)).trans
    (Ideal.quotientEquiv (Ideal.span {dehomog 2 k quadricPoly quadricPoly_homog})
      (Ideal.span {chartEquiv k (dehomog 2 k quadricPoly quadricPoly_homog)}) (chartEquiv k)
      (by rw [Ideal.map_span, Set.image_singleton]; rfl))).trans
    (quadricModelEquiv k)

private noncomputable def zeroGradeEquiv : (𝒜 0) ≃+* ℂ where
  toFun a := MvPolynomial.constantCoeff a.1
  invFun c := ⟨MvPolynomial.C c, MvPolynomial.isHomogeneous_C _ c⟩
  left_inv a := Subtype.ext (by
    have ha : MvPolynomial.IsHomogeneous a.1 0 := a.2
    ext m
    change MvPolynomial.coeff m (MvPolynomial.C (MvPolynomial.coeff 0 a.1)) =
      MvPolynomial.coeff m a.1
    by_cases hm : m = 0
    · subst hm; simp [MvPolynomial.coeff_C]
    · rw [MvPolynomial.coeff_C, if_neg (Ne.symm hm)]
      symm; by_contra hne
      have hdeg : ∑ j : Fin 4, m j = 0 := by
        simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using ha hne
      exact hm (Finsupp.ext fun i => (Finset.sum_eq_zero_iff.mp hdeg) i (Finset.mem_univ i)))
  right_inv c := MvPolynomial.constantCoeff_C (σ := Fin 4) c
  map_mul' a b := map_mul MvPolynomial.constantCoeff a.1 b.1
  map_add' a b := map_add MvPolynomial.constantCoeff a.1 b.1

private theorem mvPoly2_standardSmooth :
    Algebra.IsStandardSmoothOfRelativeDimension 2 ℂ (MvPolynomial (Fin 2) ℂ) := by
  let G : Algebra.Generators ℂ (MvPolynomial (Fin 2) ℂ) (Fin 2) :=
    { val := MvPolynomial.X
      σ' := id
      aeval_val_σ' := MvPolynomial.aeval_X_left_apply }
  let preP : Algebra.PreSubmersivePresentation ℂ (MvPolynomial (Fin 2) ℂ) (Fin 2) Empty :=
    { toGenerators := G
      relation := Empty.elim
      span_range_relation_eq_ker := by
        simp only [Set.range_eq_empty, Ideal.span_empty]
        symm; ext p
        simp only [Submodule.mem_bot, G]
        change MvPolynomial.aeval MvPolynomial.X p = 0 ↔ p = 0
        rw [MvPolynomial.aeval_X_left, AlgHom.id_apply]
      map := Empty.elim
      map_inj := fun x => x.elim }
  let P : Algebra.SubmersivePresentation ℂ (MvPolynomial (Fin 2) ℂ) (Fin 2) Empty :=
    { toPreSubmersivePresentation := preP
      jacobian_isUnit := by
        rw [Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det]
        have : preP.jacobiMatrix = 1 := Matrix.ext fun x => x.elim
        rw [this, Matrix.det_one, map_one]; exact isUnit_one }
  exact ⟨Fin 2, Empty, inferInstance, inferInstance, P, by simp [Algebra.Presentation.dimension]⟩

private theorem exists_basicOpen_le_of_affineOpen {Y : Scheme} {U V : Y.Opens}
    (hU : IsAffineOpen U) (hVU : V ≤ U) {x : Y} (hxV : x ∈ V) :
    ∃ f : Γ(Y, U), x ∈ Y.basicOpen f ∧ Y.basicOpen f ≤ V := by
  have hxU : x ∈ Set.range hU.fromSpec.base := by
    rw [hU.range_fromSpec]; exact hVU hxV
  obtain ⟨q, rfl⟩ := hxU
  have hqV : q ∈ hU.fromSpec ⁻¹ᵁ V := hxV
  obtain ⟨B, hB, hqf, hfV⟩ :=
    TopologicalSpace.Opens.isBasis_iff_nbhd.mp PrimeSpectrum.isBasis_basic_opens hqV
  obtain ⟨f, rfl⟩ := hB
  refine ⟨f, ?_, fun y hy => ?_⟩
  · change q ∈ hU.fromSpec ⁻¹ᵁ Y.basicOpen f
    rwa [hU.fromSpec_preimage_basicOpen]
  · have hyU : y ∈ Set.range hU.fromSpec.base := by
      rw [hU.range_fromSpec]; exact Y.basicOpen_le f hy
    obtain ⟨q', rfl⟩ := hyU
    have hq' : q' ∈ hU.fromSpec ⁻¹ᵁ Y.basicOpen f := hy
    rw [hU.fromSpec_preimage_basicOpen] at hq'
    exact hfV hq'

private theorem isAffineOpen_preimage_subscheme {Y : Scheme} (I : Y.IdealSheafData)
    (U : Y.affineOpens) : IsAffineOpen (I.subschemeι ⁻¹ᵁ U.1) :=
  U.2.preimage I.subschemeι

private theorem stdOpen_inter_eq_basicOpen (k k' : Fin 4) :
    (stdOpen k).1 ⊓ (stdOpen k').1 =
      P3.basicOpen (dehomog 1 k (MvPolynomial.X k') (MvPolynomial.isHomogeneous_X ℂ k')) := by
  symm
  have hpre := Proj.awayι_preimage_basicOpen 𝒜
    (f := MvPolynomial.X k) (g := MvPolynomial.X k')
    (MvPolynomial.isHomogeneous_X ℂ k) Nat.one_pos (MvPolynomial.isHomogeneous_X ℂ k') Nat.one_pos
  let a : HomogeneousLocalization.Away 𝒜 (MvPolynomial.X k) :=
    HomogeneousLocalization.Away.mk 𝒜 (MvPolynomial.isHomogeneous_X ℂ k) 1
      (MvPolynomial.X k') (by simpa using MvPolynomial.isHomogeneous_X ℂ k')
  have ha_eq : HomogeneousLocalization.Away.isLocalizationElem
      (MvPolynomial.isHomogeneous_X ℂ k) (MvPolynomial.isHomogeneous_X ℂ k') = a :=
    HomogeneousLocalization.val_injective _ (by
      change Localization.mk _ _ = Localization.mk _ _; simp [pow_one])
  rw [ha_eq] at hpre
  have hbo : (Proj.awayι 𝒜 (MvPolynomial.X k) (MvPolynomial.isHomogeneous_X ℂ k) Nat.one_pos) ⁻¹ᵁ
      P3.basicOpen (dehomog 1 k (MvPolynomial.X k') (MvPolynomial.isHomogeneous_X ℂ k')) =
      PrimeSpectrum.basicOpen a := by
    let Sk := Spec (.of (HomogeneousLocalization.Away 𝒜 (MvPolynomial.X k)))
    let isoS := Proj.basicOpenIsoSpec 𝒜 (MvPolynomial.X k)
      (MvPolynomial.isHomogeneous_X ℂ k) Nat.one_pos
    have htop : (⊤ : Sk.Opens) ≤
        (Proj.awayι 𝒜 (MvPolynomial.X k)
          (MvPolynomial.isHomogeneous_X ℂ k) Nat.one_pos) ⁻¹ᵁ (stdOpen k).1 :=
      fun q _ => (isoS.inv q).2
    rw [Scheme.Hom.preimage_basicOpen]
    have hbo' := Sk.basicOpen_res
      ((Proj.awayι 𝒜 (MvPolynomial.X k)
        (MvPolynomial.isHomogeneous_X ℂ k) Nat.one_pos).app (stdOpen k).1
        (dehomog 1 k (MvPolynomial.X k') (MvPolynomial.isHomogeneous_X ℂ k')))
      (homOfLE htop).op
    have hres : Sk.presheaf.map (homOfLE htop).op
        ((Proj.awayι 𝒜 (MvPolynomial.X k)
          (MvPolynomial.isHomogeneous_X ℂ k) Nat.one_pos).app (stdOpen k).1
          (dehomog 1 k (MvPolynomial.X k') (MvPolynomial.isHomogeneous_X ℂ k'))) =
        (Scheme.ΓSpecIso (.of (HomogeneousLocalization.Away 𝒜 (MvPolynomial.X k)))).inv a := by
      have hhom : isoS.hom.app ⊤
          ((Scheme.ΓSpecIso (.of (HomogeneousLocalization.Away 𝒜 (MvPolynomial.X k)))).inv a) =
          (stdOpen k).1.topIso.inv (Proj.awayToSection 𝒜 _ a) := by
        change (Proj.basicOpenToSpec 𝒜 (MvPolynomial.X k)).app ⊤ ((Scheme.ΓSpecIso _).inv a) = _
        rw [Proj.basicOpenToSpec_app_top]
        change (stdOpen k).1.topIso.inv (Proj.awayToSection 𝒜 _
          (((Scheme.ΓSpecIso _).inv ≫ (Scheme.ΓSpecIso _).hom) a)) = _
        rw [Iso.inv_hom_id, CommRingCat.id_apply]
      have hl : Sk.presheaf.map (homOfLE htop).op
          ((Proj.awayι 𝒜 (MvPolynomial.X k)
            (MvPolynomial.isHomogeneous_X ℂ k) Nat.one_pos).app (stdOpen k).1
            (dehomog 1 k (MvPolynomial.X k') (MvPolynomial.isHomogeneous_X ℂ k'))) =
          isoS.inv.app ⊤ ((stdOpen k).1.topIso.inv (Proj.awayToSection 𝒜 _ a)) := by
        have hcomp_app : (isoS.inv ≫ (stdOpen k).1.ι).appLE (stdOpen k).1 ⊤ htop =
            (stdOpen k).1.topIso.inv ≫ isoS.inv.app ⊤ := by
          have htop1 : (⊤ : (stdOpen k).1.toScheme.Opens) ≤
              (stdOpen k).1.ι ⁻¹ᵁ (stdOpen k).1 := fun u _ => u.2
          have hi : (stdOpen k).1.ι.app (stdOpen k).1 ≫
              (stdOpen k).1.toScheme.presheaf.map (homOfLE htop1).op =
              (stdOpen k).1.topIso.inv := by
            rw [Scheme.Opens.topIso_inv]
            exact (P3.presheaf.map_comp _ _).symm
          have hnat_inv : isoS.inv.app ((stdOpen k).1.ι ⁻¹ᵁ (stdOpen k).1) ≫
              Sk.presheaf.map (homOfLE htop).op =
              (stdOpen k).1.toScheme.presheaf.map (homOfLE htop1).op ≫ isoS.inv.app ⊤ :=
            (isoS.inv.naturality (homOfLE htop1).op).symm
          exact (Category.assoc _ _ _).trans
            ((congrArg (_ ≫ ·) hnat_inv).trans
              ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ isoS.inv.app ⊤) hi)))
        exact RingHom.ext_iff.mp (CommRingCat.hom_ext_iff.mp hcomp_app) _
      have hhi : isoS.inv.app ⊤ (isoS.hom.app ⊤
          ((Scheme.ΓSpecIso (.of (HomogeneousLocalization.Away 𝒜 (MvPolynomial.X k)))).inv a)) =
          (Scheme.ΓSpecIso (.of (HomogeneousLocalization.Away 𝒜 (MvPolynomial.X k)))).inv a := by
        have h2 := RingHom.ext_iff.mp
          (CommRingCat.hom_ext_iff.mp (Scheme.Hom.congr_app isoS.inv_hom_id ⊤))
          ((Scheme.ΓSpecIso (.of (HomogeneousLocalization.Away 𝒜 (MvPolynomial.X k)))).inv a)
        exact h2
      rw [hl, ← hhom, hhi]
    rw [top_inf_eq, hres, AlgebraicGeometry.basicOpen_eq_of_affine] at hbo'
    exact hbo'.symm
  ext p
  by_cases hpk : p ∈ (stdOpen k).1
  · let isoS := Proj.basicOpenIsoSpec 𝒜 (MvPolynomial.X k)
      (MvPolynomial.isHomogeneous_X ℂ k) Nat.one_pos
    have hrng : p ∈ Set.range
        (Proj.awayι 𝒜 (MvPolynomial.X k) (MvPolynomial.isHomogeneous_X ℂ k) Nat.one_pos).base := by
      refine ⟨isoS.hom ⟨p, hpk⟩, ?_⟩
      change (stdOpen k).1.ι ((isoS.hom ≫ isoS.inv) ⟨p, hpk⟩) = p
      rw [isoS.hom_inv_id]; rfl
    obtain ⟨q, rfl⟩ := hrng
    change q ∈ (Proj.awayι 𝒜 _ _ _) ⁻¹ᵁ P3.basicOpen _ ↔
      (Proj.awayι 𝒜 _ _ _) q ∈ (stdOpen k).1 ∧ q ∈ (Proj.awayι 𝒜 _ _ _) ⁻¹ᵁ (stdOpen k').1
    rw [hbo, hpre]
    exact ⟨fun h => ⟨hpk, h⟩, fun h => h.2⟩
  · exact ⟨fun h => absurd (P3.basicOpen_le _ h) hpk, fun h => absurd h.1 hpk⟩

private theorem quadricModelEquiv_mk_C (k : Fin 4) (c : ℂ) :
    quadricModelEquiv k (Ideal.Quotient.mk _ (MvPolynomial.C c)) = MvPolynomial.C c := by
  rcases k with ⟨_ | _ | _ | _ | n, hn⟩
  · exact MvPolynomial.eval₂Hom_C MvPolynomial.C _ c
  · exact MvPolynomial.eval₂Hom_C MvPolynomial.C _ c
  · exact MvPolynomial.eval₂Hom_C MvPolynomial.C _ c
  · exact MvPolynomial.eval₂Hom_C MvPolynomial.C _ c
  · omega

private theorem opens_ι_appTop {Y : Scheme} (V : Y.Opens) :
    V.ι.appTop = Y.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op ≫ V.topIso.inv :=
  CommRingCat.hom_ext (RingHom.ext fun s =>
    ConcreteCategory.congr_hom ((congrArg Y.presheaf.map (Subsingleton.elim _ _)).trans
      (Y.presheaf.map_comp (homOfLE (le_top : V ≤ ⊤)).op
        (eqToHom (Opens.isOpenEmbedding_obj_top V)).op)) s)

private theorem hom_appLE_top {X Y : Scheme} (g : X ⟶ Y) (V : X.Opens) (a : Γ(Y, ⊤)) :
    g.appLE ⊤ V (fun _ _ => trivial) a =
      X.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op (g.appTop a) := by
  have h : V ≤ g ⁻¹ᵁ ⊤ := fun _ _ => trivial
  exact ConcreteCategory.congr_hom (congrArg X.presheaf.map
    (Subsingleton.elim (homOfLE h).op (homOfLE (le_top : V ≤ ⊤)).op)) (g.appTop a)

private theorem proj_appTop_eq {A : Type} [CommRing A] [Algebra ℂ A]
    (G : ℕ → Submodule ℂ A) [GradedAlgebra G] (f : A) (hf : f ∈ G 1) :
    (Scheme.ΓSpecIso (.of (G 0))).inv ≫ (Proj.toSpecZero G).appTop ≫
        (Proj G).presheaf.map (homOfLE (le_top : Proj.basicOpen G f ≤ ⊤)).op =
      CommRingCat.ofHom (HomogeneousLocalization.fromZeroRingHom G (Submonoid.powers f)) ≫
        Proj.awayToSection G f := by
  let φ0 := CommRingCat.ofHom (HomogeneousLocalization.fromZeroRingHom G (Submonoid.powers f))
  have h1 : (Proj.basicOpen G f).ι ≫ Proj.toSpecZero G =
      (Proj.basicOpenIsoSpec G f hf Nat.one_pos).hom ≫ Spec.map φ0 := by
    have h := Proj.awayι_toSpecZero G f hf Nat.one_pos
    rwa [← Proj.basicOpenIsoSpec_inv_ι, Category.assoc, Iso.inv_comp_eq] at h
  have hbos : (Proj.basicOpenToSpec G f).appTop =
      (Scheme.ΓSpecIso (.of (HomogeneousLocalization.Away G f))).hom ≫
        Proj.awayToSection G f ≫ (Proj.basicOpen G f).topIso.inv :=
    Proj.basicOpenToSpec_app_top G f
  have h2 : (Scheme.ΓSpecIso (.of (G 0))).inv ≫
      ((Proj.toSpecZero G).appTop ≫ (Proj.basicOpen G f).ι.appTop) =
      (Scheme.ΓSpecIso (.of (G 0))).inv ≫
        ((Spec.map φ0).appTop ≫ (Proj.basicOpenToSpec G f).appTop) := by
    have hc := (Scheme.ΓSpecIso (.of (G 0))).inv ≫= congrArg Scheme.Hom.appTop h1
    rwa [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, Proj.basicOpenIsoSpec_hom] at hc
  have hr : (Scheme.ΓSpecIso (.of (G 0))).inv ≫
      ((Spec.map φ0).appTop ≫ (Proj.basicOpenToSpec G f).appTop) =
      (φ0 ≫ Proj.awayToSection G f) ≫ (Proj.basicOpen G f).topIso.inv := by
    rw [← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality φ0, hbos, Category.assoc φ0,
      Iso.inv_hom_id_assoc, Category.assoc]
  rw [opens_ι_appTop (Proj.basicOpen G f), hr, ← Category.assoc, ← Category.assoc,
    Iso.cancel_iso_inv_right, Category.assoc] at h2
  exact h2

private theorem proj_toSpecZero_basicOpen {A : Type} [CommRing A] [Algebra ℂ A]
    (G : ℕ → Submodule ℂ A) [GradedAlgebra G] (f : A) (hf : f ∈ G 1) (a : G 0) :
    (Proj.toSpecZero G).appLE ⊤ (Proj.basicOpen G f) (fun _ _ => trivial)
      ((Scheme.ΓSpecIso (.of (G 0))).inv a) =
      (Proj.basicOpenIsoAway G f hf Nat.one_pos).hom
        (HomogeneousLocalization.fromZeroRingHom G (Submonoid.powers f) a) := by
  rw [hom_appLE_top]
  exact RingHom.ext_iff.mp (CommRingCat.hom_ext_iff.mp (proj_appTop_eq G f hf)) a

private theorem proj_toSpecZero_stdOpen (k : Fin 4) (a : 𝒜 0) :
    (Proj.toSpecZero 𝒜).appLE ⊤ (stdOpen k).1 (fun _ _ => trivial)
      ((Scheme.ΓSpecIso (.of (𝒜 0))).inv a) =
      (Proj.basicOpenIsoAway 𝒜 (MvPolynomial.X k)
        (MvPolynomial.isHomogeneous_X ℂ k) Nat.one_pos).hom
        (HomogeneousLocalization.fromZeroRingHom 𝒜 _ a) :=
  proj_toSpecZero_basicOpen 𝒜 (MvPolynomial.X k) (MvPolynomial.isHomogeneous_X ℂ k) a

private theorem quadric_exists_common_pt :
    ∃ x₀ : quadricIdeal.subscheme,
      ∀ k : Fin 4, x₀ ∈ quadricIdeal.subschemeι ⁻¹ᵁ (stdOpen k).1 := by
  let X := quadricIdeal.subscheme
  let chart0 : X.Opens := quadricIdeal.subschemeι ⁻¹ᵁ (stdOpen 0).1
  have haff0 : IsAffineOpen chart0 := isAffineOpen_preimage_subscheme quadricIdeal (stdOpen 0)
  let e0 : Γ(X, chart0) ≃+* MvPolynomial (Fin 2) ℂ :=
    (quadricIdeal.subschemeObjIso (stdOpen 0)).commRingCatIsoToRingEquiv.trans
      (quadricChartQuotEquiv 0)
  let ev11 : Γ(X, chart0) →+* ℂ :=
    (MvPolynomial.aeval (fun _ : Fin 2 => (1 : ℂ))).toRingHom.comp e0.toRingHom
  let q11 : Spec Γ(X, chart0) := ⟨RingHom.ker ev11, RingHom.ker_isPrime ev11⟩
  refine ⟨haff0.fromSpec q11, fun k => ?_⟩
  suffices h0k : haff0.fromSpec q11 ∈ chart0 ⊓ (quadricIdeal.subschemeι ⁻¹ᵁ (stdOpen k).1) from
    h0k.2
  change quadricIdeal.subschemeι (haff0.fromSpec q11) ∈ (stdOpen 0).1 ⊓ (stdOpen k).1
  rw [stdOpen_inter_eq_basicOpen 0 k]
  set s : Γ(P3, (stdOpen 0).1) :=
    dehomog 1 0 (MvPolynomial.X k) (MvPolynomial.isHomogeneous_X ℂ k)
  change haff0.fromSpec q11 ∈ quadricIdeal.subschemeι ⁻¹ᵁ P3.basicOpen s
  rw [Scheme.Hom.preimage_basicOpen]
  change q11 ∈ haff0.fromSpec ⁻¹ᵁ X.basicOpen (quadricIdeal.subschemeι.app (stdOpen 0).1 s)
  rw [haff0.fromSpec_preimage_basicOpen]
  change (MvPolynomial.aeval (fun _ : Fin 2 => (1 : ℂ)))
    (e0 (quadricIdeal.subschemeι.app (stdOpen 0).1 s)) ≠ 0
  have he0 : e0 (quadricIdeal.subschemeι.app (stdOpen 0).1 s) =
      MvPolynomial.eval₂Hom MvPolynomial.C
        ![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 0 * MvPolynomial.X 1]
        (dehomogVar 0 k) := by
    rw [quadricIdeal.subschemeι_app (stdOpen 0)]
    have h1 : e0 ((quadricIdeal.subschemeObjIso (stdOpen 0)).inv (Ideal.Quotient.mk _ s)) =
        quadricChartQuotEquiv 0 (Ideal.Quotient.mk _ s) := by
      change quadricChartQuotEquiv 0
        (((quadricIdeal.subschemeObjIso (stdOpen 0)).inv ≫
          (quadricIdeal.subschemeObjIso (stdOpen 0)).hom) (Ideal.Quotient.mk _ s)) = _
      rw [Iso.inv_hom_id, CommRingCat.id_apply]
    have hs : chartEquiv 0 s = dehomogVar 0 k :=
      (chartEquiv_dehomog 1 0 (MvPolynomial.X k) (MvPolynomial.isHomogeneous_X ℂ k)).trans
        (MvPolynomial.aeval_X _ k)
    exact h1.trans (congrArg (fun p => quadricModelEquiv 0 (Ideal.Quotient.mk _ p)) hs)
  rw [he0]
  have hdv : dehomogVar 0 k = 1 ∨ dehomogVar 0 k = MvPolynomial.X 0 ∨
      dehomogVar 0 k = MvPolynomial.X 1 ∨ dehomogVar 0 k = MvPolynomial.X 2 := by
    obtain ⟨h00, h01, h02, h03, _⟩ := dehomogVar_table
    fin_cases k
    · exact Or.inl h00
    · exact Or.inr (Or.inl h01)
    · exact Or.inr (Or.inr (Or.inl h02))
    · exact Or.inr (Or.inr (Or.inr h03))
  rcases hdv with h | h | h | h <;> rw [h] <;> simp

private theorem quadricIdeal_isSmoothSurface :
    OMA.S_mo_156888.IsSmoothProjectiveSurface quadricIdeal := by
  let X := quadricIdeal.subscheme
  let chartX : Fin 4 → X.Opens := fun k => quadricIdeal.subschemeι ⁻¹ᵁ (stdOpen k).1
  have hchart_aff : ∀ k : Fin 4, IsAffineOpen (chartX k) := fun k =>
    isAffineOpen_preimage_subscheme quadricIdeal (stdOpen k)
  have hchart_cov : (⨆ k : Fin 4, chartX k) = ⊤ := by
    ext x; simp only [Opens.coe_top, Set.mem_univ, iff_true]
    have hx : quadricIdeal.subschemeι x ∈ (⨆ k : Fin 4, (stdOpen k).1) := by
      rw [stdOpen_iSup_eq_top]; trivial
    obtain ⟨k, hk⟩ := Opens.mem_iSup.mp hx
    exact Opens.mem_iSup.mpr ⟨k, hk⟩
  obtain ⟨x₀, hx₀⟩ := quadric_exists_common_pt
  refine ⟨⟨x₀⟩, ?_, ?_⟩
  · -- Irreducibility of `X`: covered by 4 irreducible opens `chartX k` all containing `x₀`!
    have hirr : ∀ k : Fin 4, IsPreirreducible (chartX k : Set X) := fun k => by
      have _ : IsDomain Γ(X, chartX k) :=
        ((quadricIdeal.subschemeObjIso (stdOpen k)).commRingCatIsoToRingEquiv.trans
          (quadricChartQuotEquiv k)).toMulEquiv.isDomain (MvPolynomial (Fin 2) ℂ)
      have _ : IrreducibleSpace (Spec (.of Γ(X, chartX k))) :=
        PrimeSpectrum.irreducibleSpace (R := Γ(X, chartX k))
      have heq : (chartX k : Set X) = Set.range (hchart_aff k).fromSpec.base :=
        (hchart_aff k).range_fromSpec.symm
      rw [heq, ← Set.image_univ]
      exact IsPreirreducible.image PreirreducibleSpace.isPreirreducible_univ _
        (hchart_aff k).fromSpec.continuous.continuousOn
    refine { toPreirreducibleSpace := ⟨?_⟩, toNonempty := ⟨x₀⟩ }
    intro U₁ U₂ hU₁ hU₂ ⟨x₁, _, hx₁⟩ ⟨x₂, _, hx₂⟩
    obtain ⟨k₁, hk₁⟩ : ∃ k, x₁ ∈ chartX k := Opens.mem_iSup.mp (hchart_cov.ge trivial)
    obtain ⟨k₂, hk₂⟩ : ∃ k, x₂ ∈ chartX k := Opens.mem_iSup.mp (hchart_cov.ge trivial)
    obtain ⟨w, hw₁, hw₂⟩ : ∃ w ∈ U₁, w ∈ chartX k₂ := by
      obtain ⟨y, _, hy₂, hy₁⟩ :=
        hirr k₁ (chartX k₂) U₁ (chartX k₂).2 hU₁ ⟨x₀, hx₀ k₁, hx₀ k₂⟩ ⟨x₁, hk₁, hx₁⟩
      exact ⟨y, hy₁, hy₂⟩
    obtain ⟨z, _, hz₂, hz₁⟩ :=
      hirr k₂ U₂ U₁ hU₂ hU₁ ⟨x₂, hk₂, hx₂⟩ ⟨w, hw₂, hw₁⟩
    exact ⟨z, trivial, hz₁, hz₂⟩
  · -- `SmoothOfRelativeDimension 2 (quadricIdeal.subschemeι ≫ Proj.toSpecZero 𝒜)`!
    refine ⟨fun x => ?_⟩
    obtain ⟨k, hk⟩ : ∃ k : Fin 4, x ∈ chartX k := Opens.mem_iSup.mp (hchart_cov.ge trivial)
    refine ⟨⊤, isAffineOpen_top (Spec (.of (𝒜 0))), chartX k, hchart_aff k, hk,
      fun _ _ => trivial, ?_⟩
    set φ : Γ(Spec (.of (𝒜 0)), ⊤) →+* Γ(X, chartX k) :=
      ((quadricIdeal.subschemeι ≫ Proj.toSpecZero 𝒜).appLE ⊤ (chartX k)
        (fun _ _ => trivial)).hom
    change RingHom.IsStandardSmoothOfRelativeDimension 2 φ
    rw [RingHom.IsStandardSmoothOfRelativeDimension]
    let _ : Algebra Γ(Spec (.of (𝒜 0)), ⊤) Γ(X, chartX k) := φ.toAlgebra
    let eBase : Γ(Spec (.of (𝒜 0)), ⊤) ≃+* ℂ :=
      (Scheme.ΓSpecIso (.of (𝒜 0))).commRingCatIsoToRingEquiv.trans zeroGradeEquiv
    let eTop : Γ(X, chartX k) ≃+* MvPolynomial (Fin 2) ℂ :=
      (quadricIdeal.subschemeObjIso (stdOpen k)).commRingCatIsoToRingEquiv.trans
        (quadricChartQuotEquiv k)
    have hcomp_base : ∀ r : Γ(Spec (.of (𝒜 0)), ⊤),
        eTop (φ r) = MvPolynomial.C (eBase r) := fun r => by
      obtain ⟨a, ha_eq⟩ := (Scheme.ΓSpecIso (.of (𝒜 0))).symm.commRingCatIsoToRingEquiv.surjective r
      have hr : r = (Scheme.ΓSpecIso (.of (𝒜 0))).inv a := ha_eq.symm
      rw [hr]
      have ha : a = ⟨MvPolynomial.C (zeroGradeEquiv a), MvPolynomial.isHomogeneous_C _ _⟩ :=
        (zeroGradeEquiv.left_inv a).symm
      have heB : eBase ((Scheme.ΓSpecIso (.of (𝒜 0))).inv a) = zeroGradeEquiv a := by
        change zeroGradeEquiv
          (((Scheme.ΓSpecIso (.of (𝒜 0))).inv ≫ (Scheme.ΓSpecIso (.of (𝒜 0))).hom) a) = _
        rw [Iso.inv_hom_id, CommRingCat.id_apply]
      rw [heB]
      have hφ_def : φ ((Scheme.ΓSpecIso (.of (𝒜 0))).inv a) =
          quadricIdeal.subschemeι.app (stdOpen k).1
            ((Proj.toSpecZero 𝒜).appLE ⊤ (stdOpen k).1 (fun _ _ => trivial)
              ((Scheme.ΓSpecIso (.of (𝒜 0))).inv a)) :=
        (RingHom.ext_iff.mp (CommRingCat.hom_ext_iff.mp
          (quadricIdeal.subschemeι.naturality (homOfLE (le_top : (stdOpen k).1 ≤ ⊤)).op))
          ((Proj.toSpecZero 𝒜).app ⊤ ((Scheme.ΓSpecIso (.of (𝒜 0))).inv a))).symm
      rw [hφ_def, proj_toSpecZero_stdOpen k a, quadricIdeal.subschemeι_app (stdOpen k)]
      change quadricChartQuotEquiv k
        (((quadricIdeal.subschemeObjIso (stdOpen k)).inv ≫
          (quadricIdeal.subschemeObjIso (stdOpen k)).hom) (Ideal.Quotient.mk _ _)) = _
      rw [Iso.inv_hom_id, CommRingCat.id_apply]
      have hqc : ∀ x : Γ(P3, (stdOpen k).1),
          quadricChartQuotEquiv k (Ideal.Quotient.mk _ x) =
            quadricModelEquiv k (Ideal.Quotient.mk _ (chartEquiv k x)) := fun _ => rfl
      rw [hqc]
      conv_lhs => rw [ha]
      rw [chartEquiv_C, quadricModelEquiv_mk_C]
    let _ : Algebra Γ(Spec (.of (𝒜 0)), ⊤) ℂ := eBase.toRingHom.toAlgebra
    let _ : Algebra Γ(Spec (.of (𝒜 0)), ⊤) (MvPolynomial (Fin 2) ℂ) :=
      ((algebraMap ℂ (MvPolynomial (Fin 2) ℂ)).comp eBase.toRingHom).toAlgebra
    have _ : IsScalarTower Γ(Spec (.of (𝒜 0)), ⊤) ℂ (MvPolynomial (Fin 2) ℂ) :=
      IsScalarTower.of_algebraMap_eq' rfl
    have _ : Algebra.IsStandardSmoothOfRelativeDimension 0 Γ(Spec (.of (𝒜 0)), ⊤) ℂ :=
      Algebra.IsStandardSmoothOfRelativeDimension.of_algebraMap_bijective eBase.bijective
    have _ : Algebra.IsStandardSmoothOfRelativeDimension 2 ℂ (MvPolynomial (Fin 2) ℂ) :=
      mvPoly2_standardSmooth
    have _ : Algebra.IsStandardSmoothOfRelativeDimension (2 + 0)
        Γ(Spec (.of (𝒜 0)), ⊤) (MvPolynomial (Fin 2) ℂ) :=
      Algebra.IsStandardSmoothOfRelativeDimension.trans 0 2
        Γ(Spec (.of (𝒜 0)), ⊤) ℂ (MvPolynomial (Fin 2) ℂ)
    let eAlg : (MvPolynomial (Fin 2) ℂ) ≃ₐ[Γ(Spec (.of (𝒜 0)), ⊤)] Γ(X, chartX k) :=
      AlgEquiv.ofRingEquiv (f := eTop.symm) fun r => eTop.injective (by
        rw [eTop.apply_symm_apply]; exact (hcomp_base r).symm)
    exact Algebra.IsStandardSmoothOfRelativeDimension.of_algEquiv (n := 2) eAlg


/-! ### Section 3: Double-line curve `C = 2l`, charts `C₀, C₁`, dual numbers, closed point `p` -/

private noncomputable def f0Sec : Γ(P3, (stdOpen 0).1) :=
  dehomog 2 0 quadricPoly quadricPoly_homog

private noncomputable def g0Sec : Γ(P3, (stdOpen 0).1) :=
  dehomog 2 0 (MvPolynomial.X 2 ^ 2)
    (by
      have h1 : (MvPolynomial.X 2 : Poly3) ∈ 𝒜 1 := MvPolynomial.isHomogeneous_X ℂ 2
      simpa using SetLike.pow_mem_graded 2 h1)

private noncomputable def f1Sec : Γ(P3, (stdOpen 1).1) :=
  dehomog 2 1 quadricPoly quadricPoly_homog

private noncomputable def g1Sec : Γ(P3, (stdOpen 1).1) :=
  dehomog 2 1 (MvPolynomial.X 3 ^ 2)
    (by
      have h1 : (MvPolynomial.X 3 : Poly3) ∈ 𝒜 1 := MvPolynomial.isHomogeneous_X ℂ 3
      simpa using SetLike.pow_mem_graded 2 h1)

private theorem chartEquiv_f0 :
    chartEquiv 0 f0Sec = MvPolynomial.X 2 - MvPolynomial.X 0 * MvPolynomial.X 1 :=
  chartEquiv_quadric 0

private theorem chartEquiv_g0 : chartEquiv 0 g0Sec = MvPolynomial.X 1 ^ 2 := by
  rw [g0Sec, chartEquiv_dehomog, map_pow, MvPolynomial.aeval_X, dehomogVar_table.2.2.1]

private theorem chartEquiv_f1 :
    chartEquiv 1 f1Sec = MvPolynomial.X 0 * MvPolynomial.X 2 - MvPolynomial.X 1 :=
  chartEquiv_quadric 1

private theorem chartEquiv_g1 : chartEquiv 1 g1Sec = MvPolynomial.X 2 ^ 2 := by
  rw [g1Sec, chartEquiv_dehomog, map_pow, MvPolynomial.aeval_X,
    dehomogVar_table.2.2.2.2.2.2.2.1]

private theorem ideal_eq_of_ringEquiv {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S)
    {I J : Ideal R} (h : I.map e.toRingHom = J.map e.toRingHom) : I = J := by
  have hmem : ∀ (K : Ideal R) (x : R), e x ∈ K.map e.toRingHom ↔ x ∈ K := fun K x =>
    ⟨fun hx => by
      obtain ⟨y, hy, hye⟩ := (Ideal.mem_map_iff_of_surjective _ e.surjective).mp hx
      exact e.injective hye ▸ hy,
     fun hx => Ideal.mem_map_of_mem e.toRingHom hx⟩
  ext x
  rw [← hmem I x, ← hmem J x, h]

private theorem curveIdeal_stdOpen_zero :
    curveIdeal.ideal (stdOpen 0) = Ideal.span {f0Sec, g0Sec} := by
  apply ideal_eq_of_ringEquiv (chartEquiv 0)
  have hlhs : (curveIdeal.ideal (stdOpen 0)).map (chartEquiv 0).toRingHom =
      (quadricIdeal.ideal (stdOpen 0)).map (chartEquiv 0).toRingHom ⊔
        (lineIdeal.ideal (stdOpen 0)).map (chartEquiv 0).toRingHom ^ 2 := by
    rw [← Ideal.map_pow, ← Ideal.map_sup]; rfl
  rw [hlhs, quadricIdeal_stdOpen, map_lineIdeal_stdOpen 0]
  set f : MvPolynomial (Fin 3) ℂ := MvPolynomial.X 2 - MvPolynomial.X 0 * MvPolynomial.X 1
  set g : MvPolynomial (Fin 3) ℂ := MvPolynomial.X 1 ^ 2
  have hQ : (Ideal.span {dehomog 2 0 quadricPoly quadricPoly_homog}).map (chartEquiv 0).toRingHom =
      Ideal.span {f} := by
    rw [Ideal.map_span, Set.image_singleton]
    exact congrArg (fun z => Ideal.span {z}) (chartEquiv_quadric 0)
  have hR : (Ideal.span {f0Sec, g0Sec}).map (chartEquiv 0).toRingHom = Ideal.span {f, g} := by
    rw [Ideal.map_span, Set.image_pair]
    exact congrArg₂ (fun u v => Ideal.span {u, v}) chartEquiv_f0 chartEquiv_g0
  rw [hQ, dehomogVar_table.2.2.1, dehomogVar_table.2.2.2.1, hR]
  have hf_mem : f ∈ Ideal.span ({f, g} : Set (MvPolynomial (Fin 3) ℂ)) := pair_mem_left f g
  have hg_mem : g ∈ Ideal.span ({f, g} : Set (MvPolynomial (Fin 3) ℂ)) := pair_mem_right f g
  refine le_antisymm ?_ ?_
  · refine sup_le (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hf_mem)) ?_
    let x1 : MvPolynomial (Fin 3) ℂ := MvPolynomial.X 1
    let x2 : MvPolynomial (Fin 3) ℂ := MvPolynomial.X 2
    change Ideal.span {x1, x2} ^ 2 ≤ Ideal.span {f, g}
    rw [sq, Ideal.span_mul_span', Ideal.span_le]
    rintro _ ⟨a, rfl | rfl, b, rfl | rfl, rfl⟩ <;> dsimp only
    · exact (sq x1).symm ▸ hg_mem
    · have h : x1 * x2 = MvPolynomial.X 1 * f + MvPolynomial.X 0 * g := by
        simp only [x1, x2, f, g]; ring
      rw [h]; exact add_mem (Ideal.mul_mem_left _ _ hf_mem) (Ideal.mul_mem_left _ _ hg_mem)
    · have h : x2 * x1 = MvPolynomial.X 1 * f + MvPolynomial.X 0 * g := by
        simp only [x1, x2, f, g]; ring
      rw [h]; exact add_mem (Ideal.mul_mem_left _ _ hf_mem) (Ideal.mul_mem_left _ _ hg_mem)
    · have h : x2 * x2 =
          (MvPolynomial.X 2 + MvPolynomial.X 0 * MvPolynomial.X 1) * f +
            MvPolynomial.X 0 ^ 2 * g := by
        simp only [x2, f, g]; ring
      rw [h]; exact add_mem (Ideal.mul_mem_left _ _ hf_mem) (Ideal.mul_mem_left _ _ hg_mem)
  · rw [Ideal.span_le]
    rintro _ (rfl | rfl)
    · exact Ideal.mem_sup_left (Ideal.subset_span rfl)
    · exact Ideal.mem_sup_right (Ideal.pow_mem_pow (pair_mem_left _ _) 2)

private theorem curveIdeal_stdOpen_one :
    curveIdeal.ideal (stdOpen 1) = Ideal.span {f1Sec, g1Sec} := by
  apply ideal_eq_of_ringEquiv (chartEquiv 1)
  have hlhs : (curveIdeal.ideal (stdOpen 1)).map (chartEquiv 1).toRingHom =
      (quadricIdeal.ideal (stdOpen 1)).map (chartEquiv 1).toRingHom ⊔
        (lineIdeal.ideal (stdOpen 1)).map (chartEquiv 1).toRingHom ^ 2 := by
    rw [← Ideal.map_pow, ← Ideal.map_sup]; rfl
  rw [hlhs, quadricIdeal_stdOpen, map_lineIdeal_stdOpen 1]
  set f : MvPolynomial (Fin 3) ℂ := MvPolynomial.X 0 * MvPolynomial.X 2 - MvPolynomial.X 1
  set g : MvPolynomial (Fin 3) ℂ := MvPolynomial.X 2 ^ 2
  have hQ : (Ideal.span {dehomog 2 1 quadricPoly quadricPoly_homog}).map (chartEquiv 1).toRingHom =
      Ideal.span {f} := by
    rw [Ideal.map_span, Set.image_singleton]
    exact congrArg (fun z => Ideal.span {z}) (chartEquiv_quadric 1)
  have hR : (Ideal.span {f1Sec, g1Sec}).map (chartEquiv 1).toRingHom = Ideal.span {f, g} := by
    rw [Ideal.map_span, Set.image_pair]
    exact congrArg₂ (fun u v => Ideal.span {u, v}) chartEquiv_f1 chartEquiv_g1
  rw [hQ, dehomogVar_table.2.2.2.2.2.2.1, dehomogVar_table.2.2.2.2.2.2.2.1, hR]
  have hf_mem : f ∈ Ideal.span ({f, g} : Set (MvPolynomial (Fin 3) ℂ)) := pair_mem_left f g
  have hg_mem : g ∈ Ideal.span ({f, g} : Set (MvPolynomial (Fin 3) ℂ)) := pair_mem_right f g
  refine le_antisymm ?_ ?_
  · refine sup_le (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hf_mem)) ?_
    let x1 : MvPolynomial (Fin 3) ℂ := MvPolynomial.X 1
    let x2 : MvPolynomial (Fin 3) ℂ := MvPolynomial.X 2
    change Ideal.span {x1, x2} ^ 2 ≤ Ideal.span {f, g}
    rw [sq, Ideal.span_mul_span', Ideal.span_le]
    rintro _ ⟨a, rfl | rfl, b, rfl | rfl, rfl⟩ <;> dsimp only
    · have h : x1 * x1 = -(MvPolynomial.X 0 * MvPolynomial.X 2 + MvPolynomial.X 1) * f +
          MvPolynomial.X 0 ^ 2 * g := by simp only [x1, f, g]; ring
      rw [h]; exact add_mem (Ideal.mul_mem_left _ _ hf_mem) (Ideal.mul_mem_left _ _ hg_mem)
    · have h : x1 * x2 = -MvPolynomial.X 2 * f + MvPolynomial.X 0 * g := by
        simp only [x1, x2, f, g]; ring
      rw [h]; exact add_mem (Ideal.mul_mem_left _ _ hf_mem) (Ideal.mul_mem_left _ _ hg_mem)
    · have h : x2 * x1 = -MvPolynomial.X 2 * f + MvPolynomial.X 0 * g := by
        simp only [x1, x2, f, g]; ring
      rw [h]; exact add_mem (Ideal.mul_mem_left _ _ hf_mem) (Ideal.mul_mem_left _ _ hg_mem)
    · exact (sq x2).symm ▸ hg_mem
  · rw [Ideal.span_le]
    rintro _ (rfl | rfl)
    · exact Ideal.mem_sup_left (Ideal.subset_span rfl)
    · exact Ideal.mem_sup_right (Ideal.pow_mem_pow (pair_mem_right _ _) 2)

private theorem curveIdeal_stdOpen_two : curveIdeal.ideal (stdOpen 2) = ⊤ := by
  have hl : lineIdeal.ideal (stdOpen 2) = ⊤ := by
    apply ideal_eq_of_ringEquiv (chartEquiv 2)
    rw [map_lineIdeal_stdOpen 2, Ideal.map_top, dehomogVar_table.2.2.2.2.2.2.2.2.2.2.1]
    exact Ideal.eq_top_of_isUnit_mem _ (pair_mem_left _ _) isUnit_one
  have hle : lineIdeal.ideal (stdOpen 2) ^ 2 ≤ curveIdeal.ideal (stdOpen 2) := le_sup_right
  rw [hl, Ideal.top_pow] at hle
  exact top_le_iff.mp hle

private theorem curveIdeal_stdOpen_three : curveIdeal.ideal (stdOpen 3) = ⊤ := by
  have hl : lineIdeal.ideal (stdOpen 3) = ⊤ := by
    apply ideal_eq_of_ringEquiv (chartEquiv 3)
    rw [map_lineIdeal_stdOpen 3, Ideal.map_top, dehomogVar_table.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
    exact Ideal.eq_top_of_isUnit_mem _ (pair_mem_right _ _) isUnit_one
  have hle : lineIdeal.ideal (stdOpen 3) ^ 2 ≤ curveIdeal.ideal (stdOpen 3) := le_sup_right
  rw [hl, Ideal.top_pow] at hle
  exact top_le_iff.mp hle

/-- The dual-number polynomial ring `ℂ[t][ε] / (ε²)`, coordinate ring of both `C₀` and `C₁`. -/
private abbrev DualPoly : Type :=
  Polynomial (Polynomial ℂ) ⧸ Ideal.span {(Polynomial.X : Polynomial (Polynomial ℂ)) ^ 2}

private noncomputable def dualC : Polynomial ℂ →+* DualPoly :=
  (Ideal.Quotient.mk _).comp Polynomial.C

private noncomputable def dualEps : DualPoly :=
  Ideal.Quotient.mk _ Polynomial.X

private theorem dualEps_sq : dualEps ^ 2 = 0 := by
  rw [dualEps, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span rfl

private noncomputable def dualMod : DualPoly →+* Polynomial ℂ :=
  Ideal.Quotient.lift _ (Polynomial.evalRingHom 0) fun _ hp => by
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hp
    simp

private noncomputable def dualDeriv (z : DualPoly) : Polynomial ℂ :=
  Quotient.liftOn' z (fun p => p.coeff 1) fun a b hab => by
    have hmem : a - b ∈ Ideal.span {(Polynomial.X : Polynomial (Polynomial ℂ)) ^ 2} :=
      (Submodule.quotientRel_def _).mp hab
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hmem
    have hc : (a - b).coeff 1 = 0 := by
      rw [hq, mul_comm, Polynomial.coeff_mul_X_pow']; simp
    exact sub_eq_zero.mp (by simpa [Polynomial.coeff_sub] using hc)

private theorem dualMod_dualC (p : Polynomial ℂ) : dualMod (dualC p) = p := by
  simp [dualMod, dualC]

private theorem dualMod_dualEps : dualMod dualEps = 0 := by
  simp [dualMod, dualEps]

private theorem dualPoly_decomp (z : DualPoly) :
    z = dualC (dualMod z) + dualC (dualDeriv z) * dualEps := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
  change Ideal.Quotient.mk _ p =
    Ideal.Quotient.mk _ (Polynomial.C (p.eval 0) + Polynomial.C (p.coeff 1) * Polynomial.X)
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
  have hev : p.eval 0 = p.coeff 0 := Polynomial.coeff_zero_eq_eval_zero p |>.symm
  rw [hev]
  refine ⟨∑ n ∈ p.support.filter (fun k => 2 ≤ k),
      Polynomial.C (p.coeff n) * Polynomial.X ^ (n - 2), Polynomial.ext fun k => ?_⟩
  simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C,
    Polynomial.coeff_C_mul, Polynomial.coeff_X, mul_ite, mul_one, mul_zero,
    Finset.mul_sum, Polynomial.finsetSum_coeff]
  have hrhs : (∑ x ∈ p.support.filter (fun n => 2 ≤ n),
      (Polynomial.X ^ 2 * (Polynomial.C (p.coeff x) * Polynomial.X ^ (x - 2))).coeff k) =
      if 2 ≤ k then p.coeff k else 0 := by
    have hterm : ∀ x ∈ p.support.filter (fun n => 2 ≤ n),
        (Polynomial.X ^ 2 * (Polynomial.C (p.coeff x) * Polynomial.X ^ (x - 2))).coeff k =
          if x = k then p.coeff x else 0 := fun x hx => by
      have hx2 : 2 ≤ x := (Finset.mem_filter.mp hx).2
      have hmul : Polynomial.X ^ 2 * (Polynomial.C (p.coeff x) * Polynomial.X ^ (x - 2)) =
          Polynomial.C (p.coeff x) * Polynomial.X ^ x := by
        rw [← mul_assoc, mul_comm (Polynomial.X ^ 2), mul_assoc, ← pow_add,
          Nat.add_sub_of_le hx2]
      rw [hmul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      by_cases hxk : k = x
      · subst hxk; simp
      · rw [if_neg hxk, if_neg (Ne.symm hxk), mul_zero]
    rw [Finset.sum_congr rfl hterm]
    by_cases hk2 : 2 ≤ k
    · rw [if_pos hk2]
      by_cases hks : k ∈ p.support
      · rw [Finset.sum_eq_single k (fun b _ hb => if_neg hb)
          (fun h => absurd (Finset.mem_filter.mpr ⟨hks, hk2⟩) h), if_pos rfl]
      · rw [Finset.sum_eq_zero fun b hb => if_neg fun (e : b = k) =>
          hks (e ▸ (Finset.mem_filter.mp hb).1)]
        exact (Polynomial.notMem_support_iff.mp hks).symm
    · rw [if_neg hk2]
      exact Finset.sum_eq_zero fun b hb => if_neg fun (e : b = k) =>
        hk2 (e ▸ (Finset.mem_filter.mp hb).2)
  rw [hrhs]
  rcases k with _ | _ | k <;> simp

private theorem dualDeriv_dualC_mul (h : Polynomial ℂ) (z : DualPoly) :
    dualDeriv (dualC h * z) = h * dualDeriv z := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
  change (Polynomial.C h * p).coeff 1 = h * p.coeff 1
  exact Polynomial.coeff_C_mul p

private theorem dualC_mul_eq_zero {h : Polynomial ℂ} (hh : h ≠ 0) {z : DualPoly}
    (hz : dualC h * z = 0) : z = 0 := by
  have h0 : dualMod z = 0 := by
    have := congrArg dualMod hz
    rw [map_mul, dualMod_dualC, map_zero] at this
    exact (mul_eq_zero.mp this).resolve_left hh
  have h1 : dualDeriv z = 0 := by
    have := congrArg dualDeriv hz
    rw [dualDeriv_dualC_mul] at this
    have h0' : dualDeriv 0 = 0 := Polynomial.coeff_zero 1
    rw [h0'] at this
    exact (mul_eq_zero.mp this).resolve_left hh
  rw [dualPoly_decomp z, h0, h1, map_zero]; ring

private theorem loc_mul_eq_zero {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    {c : R} (hc : ∀ x : R, c * x = 0 → x = 0) (f : R) [IsLocalization.Away f S] {z : S}
    (hz : algebraMap R S c * z = 0) : z = 0 := by
  obtain ⟨a, n, rfl⟩ := exists_mk'_pow f z
  rw [algMap_mul_mk' f c a n, IsLocalization.mk'_eq_zero_iff] at hz
  obtain ⟨⟨_, m, rfl⟩, hm⟩ := hz
  refine (IsLocalization.mk'_eq_zero_iff a (powMem f n)).mpr ⟨⟨f ^ m, m, rfl⟩, hc _ ?_⟩
  simpa [mul_left_comm] using hm

/-- Ring isomorphism `ℂ[t, u, v] ⧸ (v - t u, u²) ≃+* DualPoly`. -/
private noncomputable def quot0DualEquiv :
    (MvPolynomial (Fin 3) ℂ ⧸
      Ideal.span {MvPolynomial.X 2 - MvPolynomial.X 0 * MvPolynomial.X 1,
        (MvPolynomial.X 1 : MvPolynomial (Fin 3) ℂ) ^ 2}) ≃+* DualPoly := by
  let ev : MvPolynomial (Fin 3) ℂ →+* DualPoly :=
    MvPolynomial.eval₂Hom (dualC.comp Polynomial.C)
      ![dualC Polynomial.X, dualEps, dualC Polynomial.X * dualEps]
  let I0 : Ideal (MvPolynomial (Fin 3) ℂ) :=
    Ideal.span {MvPolynomial.X 2 - MvPolynomial.X 0 * MvPolynomial.X 1,
      (MvPolynomial.X 1 : MvPolynomial (Fin 3) ℂ) ^ 2}
  let toF : (MvPolynomial (Fin 3) ℂ ⧸ I0) →+* DualPoly := Ideal.Quotient.lift I0 ev (fun g hg =>
    Submodule.span_induction (fun _ h => by
      rcases h with rfl | rfl
      · simp [ev, map_sub, map_mul]
      · simp [ev, map_pow, dualEps_sq])
      (map_zero ev) (fun a b _ _ ha hb => by rw [map_add, ha, hb, add_zero])
      (fun r a _ ha => by rw [smul_eq_mul, map_mul, ha, mul_zero]) hg)
  let liftP : Polynomial ℂ →+* (MvPolynomial (Fin 3) ℂ ⧸ I0) :=
    Polynomial.eval₂RingHom ((Ideal.Quotient.mk I0).comp MvPolynomial.C)
      (Ideal.Quotient.mk I0 (MvPolynomial.X 0))
  let invF : DualPoly →+* (MvPolynomial (Fin 3) ℂ ⧸ I0) :=
    Ideal.Quotient.lift _
      (Polynomial.eval₂RingHom liftP (Ideal.Quotient.mk I0 (MvPolynomial.X 1)))
      (fun g hg => by
        obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hg
        simp only [map_mul, map_pow, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
        have h0 : (Ideal.Quotient.mk I0 (MvPolynomial.X 1)) ^ 2 = 0 := by
          rw [← map_pow]; exact Ideal.Quotient.eq_zero_iff_mem.mpr (pair_mem_right _ _)
        rw [h0, zero_mul])
  refine mkRingEquiv toF invF ?_ ?_
  · apply Ideal.Quotient.ringHom_ext
    apply MvPolynomial.ringHom_ext
    · intro c
      change invF (ev (MvPolynomial.C c)) = Ideal.Quotient.mk I0 (MvPolynomial.C c)
      simp [invF, ev, dualC, liftP]
    · intro i
      change invF (ev (MvPolynomial.X i)) = Ideal.Quotient.mk I0 (MvPolynomial.X i)
      rcases i with ⟨_ | _ | _ | n, hn⟩
      · simp [invF, ev, dualC, liftP]
      · simp [invF, ev, dualEps]
      · have hev2 : ev (MvPolynomial.X 2) = dualC Polynomial.X * dualEps :=
          MvPolynomial.eval₂Hom_X' _ _ 2
        change invF (ev (MvPolynomial.X 2)) = Ideal.Quotient.mk I0 (MvPolynomial.X 2)
        rw [hev2, map_mul]
        have hX0 : invF (dualC Polynomial.X) = Ideal.Quotient.mk I0 (MvPolynomial.X 0) := by
          simp [invF, dualC, liftP]
        have hX1 : invF dualEps = Ideal.Quotient.mk I0 (MvPolynomial.X 1) := by
          simp [invF, dualEps]
        rw [hX0, hX1, ← map_mul, Ideal.Quotient.eq]
        have hneg : (MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.X 2 :
            MvPolynomial (Fin 3) ℂ) =
            -(MvPolynomial.X 2 - MvPolynomial.X 0 * MvPolynomial.X 1) := (neg_sub _ _).symm
        exact hneg ▸ neg_mem (pair_mem_left _ _)
      · omega
  · refine RingHom.ext fun z => ?_
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective z
    change toF (invF (Ideal.Quotient.mk _ P)) = Ideal.Quotient.mk _ P
    have hcoeff : ∀ p : Polynomial ℂ, toF (liftP p) = dualC p := fun p => by
      induction p using Polynomial.induction_on' with
      | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
      | monomial n c =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial]
        simp [liftP, toF, ev, dualC, map_mul, map_pow]
    induction P using Polynomial.induction_on' with
    | add P Q hP hQ => simp only [map_add, hP, hQ]
    | monomial n p =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial]
      simp only [map_mul, map_pow]
      have hCp : invF (Ideal.Quotient.mk _ (Polynomial.C p)) = liftP p := by simp [invF]
      have hX : toF (invF (Ideal.Quotient.mk _ Polynomial.X)) = dualEps := by
        simp [invF, toF, ev, dualEps]
      rw [hCp, hcoeff p, hX]; rfl

/-- Ring isomorphism `ℂ[s, u', v'] ⧸ (s v' - u', v'²) ≃+* DualPoly`. -/
private noncomputable def quot1DualEquiv :
    (MvPolynomial (Fin 3) ℂ ⧸
      Ideal.span {MvPolynomial.X 0 * MvPolynomial.X 2 - MvPolynomial.X 1,
        (MvPolynomial.X 2 : MvPolynomial (Fin 3) ℂ) ^ 2}) ≃+* DualPoly := by
  let ev : MvPolynomial (Fin 3) ℂ →+* DualPoly :=
    MvPolynomial.eval₂Hom (dualC.comp Polynomial.C)
      ![dualC Polynomial.X, dualC Polynomial.X * dualEps, dualEps]
  let I1 : Ideal (MvPolynomial (Fin 3) ℂ) :=
    Ideal.span {MvPolynomial.X 0 * MvPolynomial.X 2 - MvPolynomial.X 1,
      (MvPolynomial.X 2 : MvPolynomial (Fin 3) ℂ) ^ 2}
  let toF : (MvPolynomial (Fin 3) ℂ ⧸ I1) →+* DualPoly := Ideal.Quotient.lift I1 ev (fun g hg =>
    Submodule.span_induction (fun _ h => by
      rcases h with rfl | rfl
      · simp [ev, map_sub, map_mul]
      · simp [ev, map_pow, dualEps_sq])
      (map_zero ev) (fun a b _ _ ha hb => by rw [map_add, ha, hb, add_zero])
      (fun r a _ ha => by rw [smul_eq_mul, map_mul, ha, mul_zero]) hg)
  let liftP : Polynomial ℂ →+* (MvPolynomial (Fin 3) ℂ ⧸ I1) :=
    Polynomial.eval₂RingHom ((Ideal.Quotient.mk I1).comp MvPolynomial.C)
      (Ideal.Quotient.mk I1 (MvPolynomial.X 0))
  let invF : DualPoly →+* (MvPolynomial (Fin 3) ℂ ⧸ I1) :=
    Ideal.Quotient.lift _
      (Polynomial.eval₂RingHom liftP (Ideal.Quotient.mk I1 (MvPolynomial.X 2)))
      (fun g hg => by
        obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hg
        simp only [map_mul, map_pow, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
        have h0 : (Ideal.Quotient.mk I1 (MvPolynomial.X 2)) ^ 2 = 0 := by
          rw [← map_pow]; exact Ideal.Quotient.eq_zero_iff_mem.mpr (pair_mem_right _ _)
        rw [h0, zero_mul])
  refine mkRingEquiv toF invF ?_ ?_
  · apply Ideal.Quotient.ringHom_ext
    apply MvPolynomial.ringHom_ext
    · intro c
      change invF (ev (MvPolynomial.C c)) = Ideal.Quotient.mk I1 (MvPolynomial.C c)
      simp [invF, ev, dualC, liftP]
    · intro i
      change invF (ev (MvPolynomial.X i)) = Ideal.Quotient.mk I1 (MvPolynomial.X i)
      rcases i with ⟨_ | _ | _ | n, hn⟩
      · simp [invF, ev, dualC, liftP]
      · have hev1 : ev (MvPolynomial.X 1) = dualC Polynomial.X * dualEps :=
          MvPolynomial.eval₂Hom_X' _ _ 1
        change invF (ev (MvPolynomial.X 1)) = Ideal.Quotient.mk I1 (MvPolynomial.X 1)
        rw [hev1, map_mul]
        have hX0 : invF (dualC Polynomial.X) = Ideal.Quotient.mk I1 (MvPolynomial.X 0) := by
          simp [invF, dualC, liftP]
        have hX2 : invF dualEps = Ideal.Quotient.mk I1 (MvPolynomial.X 2) := by
          simp [invF, dualEps]
        rw [hX0, hX2, ← map_mul, Ideal.Quotient.eq]
        exact pair_mem_left _ _
      · simp [invF, ev, dualEps]
      · omega
  · refine RingHom.ext fun z => ?_
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective z
    change toF (invF (Ideal.Quotient.mk _ P)) = Ideal.Quotient.mk _ P
    have hcoeff : ∀ p : Polynomial ℂ, toF (liftP p) = dualC p := fun p => by
      induction p using Polynomial.induction_on' with
      | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
      | monomial n c =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial]
        simp [liftP, toF, ev, dualC, map_mul, map_pow]
    induction P using Polynomial.induction_on' with
    | add P Q hP hQ => simp only [map_add, hP, hQ]
    | monomial n p =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial]
      simp only [map_mul, map_pow]
      have hCp : invF (Ideal.Quotient.mk _ (Polynomial.C p)) = liftP p := by simp [invF]
      have hX : toF (invF (Ideal.Quotient.mk _ Polynomial.X)) = dualEps := by
        simp [invF, toF, ev, dualEps]
      rw [hCp, hcoeff p, hX]; rfl

private theorem quot0DualEquiv_mk_C (c : ℂ) :
    quot0DualEquiv (Ideal.Quotient.mk _ (MvPolynomial.C c)) = dualC (Polynomial.C c) := by
  simp [quot0DualEquiv, mkRingEquiv, RingEquiv.ofRingHom, dualC]

private theorem quot1DualEquiv_mk_C (c : ℂ) :
    quot1DualEquiv (Ideal.Quotient.mk _ (MvPolynomial.C c)) = dualC (Polynomial.C c) := by
  simp [quot1DualEquiv, mkRingEquiv, RingEquiv.ofRingHom, dualC]

private theorem quot0DualEquiv_mk_X0 :
    quot0DualEquiv (Ideal.Quotient.mk _ (MvPolynomial.X 0)) = dualC Polynomial.X := by
  simp [quot0DualEquiv, mkRingEquiv, RingEquiv.ofRingHom]

private theorem quot1DualEquiv_mk_X0 :
    quot1DualEquiv (Ideal.Quotient.mk _ (MvPolynomial.X 0)) = dualC Polynomial.X := by
  simp [quot1DualEquiv, mkRingEquiv, RingEquiv.ofRingHom]

private noncomputable abbrev curveC : Scheme := curveIdeal.subscheme

private noncomputable def C0 : curveC.Opens := curveIdeal.subschemeι ⁻¹ᵁ (stdOpen 0).1

private noncomputable def C1 : curveC.Opens := curveIdeal.subschemeι ⁻¹ᵁ (stdOpen 1).1

private theorem isAffineOpen_C0 : IsAffineOpen C0 :=
  isAffineOpen_preimage_subscheme curveIdeal (stdOpen 0)

private theorem isAffineOpen_C1 : IsAffineOpen C1 :=
  isAffineOpen_preimage_subscheme curveIdeal (stdOpen 1)

private theorem C0_sup_C1 : C0 ⊔ C1 = ⊤ := by
  ext x
  simp only [Opens.coe_sup, Set.mem_union, SetLike.mem_coe, Opens.coe_top, Set.mem_univ, iff_true]
  have hx : curveIdeal.subschemeι x ∈ (⨆ k : Fin 4, (stdOpen k).1) := by
    rw [stdOpen_iSup_eq_top]; trivial
  obtain ⟨k, hk⟩ := Opens.mem_iSup.mp hx
  fin_cases k
  · exact Or.inl hk
  · exact Or.inr hk
  · exfalso
    have _ : Subsingleton (Γ(P3, (stdOpen 2).1) ⧸ curveIdeal.ideal (stdOpen 2)) := by
      rw [curveIdeal_stdOpen_two]; infer_instance
    have _ : Subsingleton Γ(curveC, curveIdeal.subschemeι ⁻¹ᵁ (stdOpen 2).1) :=
      (curveIdeal.subschemeObjIso (stdOpen 2)).commRingCatIsoToRingEquiv.subsingleton
    have haff := isAffineOpen_preimage_subscheme curveIdeal (stdOpen 2)
    have : x ∈ Set.range haff.fromSpec.base := by rw [haff.range_fromSpec]; exact hk
    obtain ⟨q, _⟩ := this
    exact q.isPrime.ne_top (Subsingleton.elim _ _)
  · exfalso
    have _ : Subsingleton (Γ(P3, (stdOpen 3).1) ⧸ curveIdeal.ideal (stdOpen 3)) := by
      rw [curveIdeal_stdOpen_three]; infer_instance
    have _ : Subsingleton Γ(curveC, curveIdeal.subschemeι ⁻¹ᵁ (stdOpen 3).1) :=
      (curveIdeal.subschemeObjIso (stdOpen 3)).commRingCatIsoToRingEquiv.subsingleton
    have haff := isAffineOpen_preimage_subscheme curveIdeal (stdOpen 3)
    have : x ∈ Set.range haff.fromSpec.base := by rw [haff.range_fromSpec]; exact hk
    obtain ⟨q, _⟩ := this
    exact q.isPrime.ne_top (Subsingleton.elim _ _)

private theorem map_curveSpan_zero :
    (Ideal.span ({f0Sec, g0Sec} : Set Γ(P3, (stdOpen 0).1))).map (chartEquiv 0) =
      Ideal.span {MvPolynomial.X 2 - MvPolynomial.X 0 * MvPolynomial.X 1,
        (MvPolynomial.X 1 : MvPolynomial (Fin 3) ℂ) ^ 2} := by
  rw [Ideal.map_span, Set.image_pair]
  rw [chartEquiv_f0, chartEquiv_g0]

private theorem map_curveSpan_one :
    (Ideal.span ({f1Sec, g1Sec} : Set Γ(P3, (stdOpen 1).1))).map (chartEquiv 1) =
      Ideal.span {MvPolynomial.X 0 * MvPolynomial.X 2 - MvPolynomial.X 1,
        (MvPolynomial.X 2 : MvPolynomial (Fin 3) ℂ) ^ 2} := by
  rw [Ideal.map_span, Set.image_pair]
  rw [chartEquiv_f1, chartEquiv_g1]

private noncomputable def ringC0Equiv : Γ(curveC, C0) ≃+* DualPoly :=
  (curveIdeal.subschemeObjIso (stdOpen 0)).commRingCatIsoToRingEquiv.trans
    ((Ideal.quotEquivOfEq curveIdeal_stdOpen_zero).trans
      ((Ideal.quotientEquiv (Ideal.span {f0Sec, g0Sec}) _ (chartEquiv 0)
        map_curveSpan_zero.symm).trans quot0DualEquiv))

private noncomputable def ringC1Equiv : Γ(curveC, C1) ≃+* DualPoly :=
  (curveIdeal.subschemeObjIso (stdOpen 1)).commRingCatIsoToRingEquiv.trans
    ((Ideal.quotEquivOfEq curveIdeal_stdOpen_one).trans
      ((Ideal.quotientEquiv (Ideal.span {f1Sec, g1Sec}) _ (chartEquiv 1)
        map_curveSpan_one.symm).trans quot1DualEquiv))

private noncomputable def tP3 : Γ(P3, (stdOpen 0).1) :=
  dehomog 1 0 (MvPolynomial.X 1) (MvPolynomial.isHomogeneous_X ℂ 1)

private noncomputable def sP3 : Γ(P3, (stdOpen 1).1) :=
  dehomog 1 1 (MvPolynomial.X 0) (MvPolynomial.isHomogeneous_X ℂ 0)

private noncomputable def tSec : Γ(curveC, C0) :=
  curveIdeal.subschemeι.app (stdOpen 0).1 tP3

private noncomputable def sSec : Γ(curveC, C1) :=
  curveIdeal.subschemeι.app (stdOpen 1).1 sP3

private theorem ringC0Equiv_subschemeι (x : Γ(P3, (stdOpen 0).1)) :
    ringC0Equiv (curveIdeal.subschemeι.app (stdOpen 0).1 x) =
      quot0DualEquiv (Ideal.Quotient.mk _ (chartEquiv 0 x)) := by
  rw [curveIdeal.subschemeι_app (stdOpen 0)]
  change quot0DualEquiv (Ideal.quotientEquiv (Ideal.span {f0Sec, g0Sec}) _ (chartEquiv 0)
    map_curveSpan_zero.symm (Ideal.quotEquivOfEq curveIdeal_stdOpen_zero
      (((curveIdeal.subschemeObjIso (stdOpen 0)).inv ≫
        (curveIdeal.subschemeObjIso (stdOpen 0)).hom) (Ideal.Quotient.mk _ x)))) = _
  rw [Iso.inv_hom_id, CommRingCat.id_apply]; rfl

private theorem ringC1Equiv_subschemeι (x : Γ(P3, (stdOpen 1).1)) :
    ringC1Equiv (curveIdeal.subschemeι.app (stdOpen 1).1 x) =
      quot1DualEquiv (Ideal.Quotient.mk _ (chartEquiv 1 x)) := by
  rw [curveIdeal.subschemeι_app (stdOpen 1)]
  change quot1DualEquiv (Ideal.quotientEquiv (Ideal.span {f1Sec, g1Sec}) _ (chartEquiv 1)
    map_curveSpan_one.symm (Ideal.quotEquivOfEq curveIdeal_stdOpen_one
      (((curveIdeal.subschemeObjIso (stdOpen 1)).inv ≫
        (curveIdeal.subschemeObjIso (stdOpen 1)).hom) (Ideal.Quotient.mk _ x)))) = _
  rw [Iso.inv_hom_id, CommRingCat.id_apply]; rfl

private theorem ringC0Equiv_tSec : ringC0Equiv tSec = dualC Polynomial.X := by
  rw [tSec, ringC0Equiv_subschemeι]
  have ht : chartEquiv 0 tP3 = MvPolynomial.X 0 :=
    (chartEquiv_dehomog 1 0 (MvPolynomial.X 1) (MvPolynomial.isHomogeneous_X ℂ 1)).trans
      ((MvPolynomial.aeval_X _ 1).trans dehomogVar_table.2.1)
  rw [ht, quot0DualEquiv_mk_X0]

private theorem ringC1Equiv_sSec : ringC1Equiv sSec = dualC Polynomial.X := by
  rw [sSec, ringC1Equiv_subschemeι]
  have hs : chartEquiv 1 sP3 = MvPolynomial.X 0 :=
    (chartEquiv_dehomog 1 1 (MvPolynomial.X 0) (MvPolynomial.isHomogeneous_X ℂ 0)).trans
      ((MvPolynomial.aeval_X _ 0).trans dehomogVar_table.2.2.2.2.1)
  rw [hs, quot1DualEquiv_mk_X0]

private theorem ringC0Equiv_C (c : ℂ) :
    ringC0Equiv (curveIdeal.subschemeι.app (stdOpen 0).1
      ((Proj.basicOpenIsoAway 𝒜 (MvPolynomial.X 0)
        (MvPolynomial.isHomogeneous_X ℂ 0) Nat.one_pos).hom
        (HomogeneousLocalization.fromZeroRingHom 𝒜 _
          ⟨MvPolynomial.C c, MvPolynomial.isHomogeneous_C _ c⟩))) =
      dualC (Polynomial.C c) := by
  rw [ringC0Equiv_subschemeι, chartEquiv_C, quot0DualEquiv_mk_C]

private theorem ringC1Equiv_C (c : ℂ) :
    ringC1Equiv (curveIdeal.subschemeι.app (stdOpen 1).1
      ((Proj.basicOpenIsoAway 𝒜 (MvPolynomial.X 1)
        (MvPolynomial.isHomogeneous_X ℂ 1) Nat.one_pos).hom
        (HomogeneousLocalization.fromZeroRingHom 𝒜 _
          ⟨MvPolynomial.C c, MvPolynomial.isHomogeneous_C _ c⟩))) =
      dualC (Polynomial.C c) := by
  rw [ringC1Equiv_subschemeι, chartEquiv_C, quot1DualEquiv_mk_C]

private theorem stdOpen_zero_inf_one_eq_basicOpen :
    (stdOpen 0).1 ⊓ (stdOpen 1).1 = P3.basicOpen tP3 ∧
      (stdOpen 0).1 ⊓ (stdOpen 1).1 = P3.basicOpen sP3 :=
  ⟨stdOpen_inter_eq_basicOpen 0 1, (inf_comm _ _).trans (stdOpen_inter_eq_basicOpen 1 0)⟩

private theorem C0_inf_C1_eq_basicOpen :
    C0 ⊓ C1 = curveC.basicOpen tSec ∧ C0 ⊓ C1 = curveC.basicOpen sSec := by
  have h0 : curveC.basicOpen tSec = curveIdeal.subschemeι ⁻¹ᵁ P3.basicOpen tP3 :=
    (Scheme.Hom.preimage_basicOpen curveIdeal.subschemeι tP3).symm
  have h1 : curveC.basicOpen sSec = curveIdeal.subschemeι ⁻¹ᵁ P3.basicOpen sP3 :=
    (Scheme.Hom.preimage_basicOpen curveIdeal.subschemeι sP3).symm
  rw [h0, h1, ← stdOpen_zero_inf_one_eq_basicOpen.1, ← stdOpen_zero_inf_one_eq_basicOpen.2]
  exact ⟨rfl, rfl⟩

private theorem tP3_mul_sP3 {W : P3.Opens} (h0 : W ≤ (stdOpen 0).1) (h1 : W ≤ (stdOpen 1).1) :
    P3.presheaf.map (homOfLE h0).op tP3 * P3.presheaf.map (homOfLE h1).op sP3 = 1 := by
  have htr := dehomog_transition 1 1 0 (MvPolynomial.X 1) (MvPolynomial.isHomogeneous_X ℂ 1) h1 h0
  have hself : dehomog 1 1 (MvPolynomial.X 1) (MvPolynomial.isHomogeneous_X ℂ 1) = 1 :=
    (chartEquiv 1).injective
      ((chartEquiv_dehomog 1 1 (MvPolynomial.X 1) (MvPolynomial.isHomogeneous_X ℂ 1)).trans
        ((MvPolynomial.aeval_X _ 1).trans (dehomogVar_self 1 |>.trans (map_one _).symm)))
  rw [hself, map_one, pow_one] at htr
  rw [mul_comm]; exact htr.symm

private theorem tSec_mul_sSec {W : curveC.Opens} (h0 : W ≤ C0) (h1 : W ≤ C1) :
    curveC.presheaf.map (homOfLE h0).op tSec * curveC.presheaf.map (homOfLE h1).op sSec = 1 := by
  have hnat_app : ∀ {A B : P3.Opens} (h : A ≤ B) (x : Γ(P3, B)),
      curveC.presheaf.map (homOfLE ((Opens.map curveIdeal.subschemeι.base).monotone h)).op
        (curveIdeal.subschemeι.app B x) =
        curveIdeal.subschemeι.app A (P3.presheaf.map (homOfLE h).op x) := fun h x =>
    (RingHom.ext_iff.mp (CommRingCat.hom_ext_iff.mp
      (curveIdeal.subschemeι.naturality (homOfLE h).op)) x).symm
  have h10 : curveC.presheaf.map (homOfLE (inf_le_left : C0 ⊓ C1 ≤ C0)).op tSec *
      curveC.presheaf.map (homOfLE (inf_le_right : C0 ⊓ C1 ≤ C1)).op sSec = 1 := by
    have h0' := hnat_app (inf_le_left : (stdOpen 0).1 ⊓ (stdOpen 1).1 ≤ (stdOpen 0).1) tP3
    have h1' := hnat_app (inf_le_right : (stdOpen 0).1 ⊓ (stdOpen 1).1 ≤ (stdOpen 1).1) sP3
    exact (congrArg₂ (· * ·) h0' h1').trans
      ((map_mul _ _ _).symm.trans
        (by rw [tP3_mul_sP3 (inf_le_left : (stdOpen 0).1 ⊓ (stdOpen 1).1 ≤ _) inf_le_right];
            exact map_one (curveIdeal.subschemeι.app _).hom))
  have hW : W ≤ C0 ⊓ C1 := le_inf h0 h1
  have := congrArg (curveC.presheaf.map (homOfLE hW).op) h10
  rw [map_mul, map_one, ← CommRingCat.comp_apply, ← CommRingCat.comp_apply,
    ← curveC.presheaf.map_comp, ← curveC.presheaf.map_comp] at this
  exact this

private theorem const_C0_eq_C1 (c : ℂ) {W : curveC.Opens} (h0 : W ≤ C0) (h1 : W ≤ C1) :
    curveC.presheaf.map (homOfLE h0).op (ringC0Equiv.symm (dualC (Polynomial.C c))) =
      curveC.presheaf.map (homOfLE h1).op (ringC1Equiv.symm (dualC (Polynomial.C c))) := by
  have hCc : (MvPolynomial.C c : Poly3) ∈ 𝒜 0 := MvPolynomial.isHomogeneous_C (Fin 4) c
  let c0 : Γ(P3, (stdOpen 0).1) := dehomog 0 0 (MvPolynomial.C c) hCc
  let c1 : Γ(P3, (stdOpen 1).1) := dehomog 0 1 (MvPolynomial.C c) hCc
  have heq_p3 : P3.presheaf.map (homOfLE (inf_le_left : (stdOpen 0).1 ⊓ (stdOpen 1).1 ≤ _)).op c0 =
      P3.presheaf.map (homOfLE (inf_le_right : (stdOpen 0).1 ⊓ (stdOpen 1).1 ≤ _)).op c1 := by
    simpa only [c0, c1, pow_zero, one_mul] using
      dehomog_transition 0 0 1 (MvPolynomial.C c) hCc inf_le_left inf_le_right
  have hs0 : ringC0Equiv.symm (dualC (Polynomial.C c)) =
      curveIdeal.subschemeι.app (stdOpen 0).1 c0 :=
    ringC0Equiv.injective (by
      rw [ringC0Equiv.apply_symm_apply, ringC0Equiv_subschemeι]
      have : chartEquiv 0 c0 = MvPolynomial.C c :=
        (chartEquiv_dehomog 0 0 (MvPolynomial.C c) hCc).trans (MvPolynomial.aeval_C _ c)
      rw [this, quot0DualEquiv_mk_C])
  have hs1 : ringC1Equiv.symm (dualC (Polynomial.C c)) =
      curveIdeal.subschemeι.app (stdOpen 1).1 c1 :=
    ringC1Equiv.injective (by
      rw [ringC1Equiv.apply_symm_apply, ringC1Equiv_subschemeι]
      have : chartEquiv 1 c1 = MvPolynomial.C c :=
        (chartEquiv_dehomog 0 1 (MvPolynomial.C c) hCc).trans (MvPolynomial.aeval_C _ c)
      rw [this, quot1DualEquiv_mk_C])
  have hnat_app : ∀ {A B : P3.Opens} (h : A ≤ B) (x : Γ(P3, B)),
      curveC.presheaf.map (homOfLE ((Opens.map curveIdeal.subschemeι.base).monotone h)).op
        (curveIdeal.subschemeι.app B x) =
        curveIdeal.subschemeι.app A (P3.presheaf.map (homOfLE h).op x) := fun h x =>
    (RingHom.ext_iff.mp (CommRingCat.hom_ext_iff.mp
      (curveIdeal.subschemeι.naturality (homOfLE h).op)) x).symm
  have hW : W ≤ C0 ⊓ C1 := le_inf h0 h1
  have h10 : curveC.presheaf.map (homOfLE (inf_le_left : C0 ⊓ C1 ≤ C0)).op
      (ringC0Equiv.symm (dualC (Polynomial.C c))) =
      curveC.presheaf.map (homOfLE (inf_le_right : C0 ⊓ C1 ≤ C1)).op
      (ringC1Equiv.symm (dualC (Polynomial.C c))) := by
    rw [hs0, hs1]
    exact (hnat_app (inf_le_left : (stdOpen 0).1 ⊓ (stdOpen 1).1 ≤ _) c0).trans
      ((congrArg _ heq_p3).trans
        (hnat_app (inf_le_right : (stdOpen 0).1 ⊓ (stdOpen 1).1 ≤ _) c1).symm)
  have := congrArg (curveC.presheaf.map (homOfLE hW).op) h10
  rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply,
    ← curveC.presheaf.map_comp, ← curveC.presheaf.map_comp] at this
  exact this

/-- The closed point `p = [0 : 1 : 0 : 0] ∈ C`, defined by `(s, v')` on `C₁`. -/
private noncomputable def evalAtP : Γ(curveC, C1) →+* ℂ :=
  ((Polynomial.evalRingHom 0).comp dualMod).comp ringC1Equiv.toRingHom

private theorem evalAtP_surjective : Function.Surjective evalAtP := fun c =>
  ⟨ringC1Equiv.symm (dualC (Polynomial.C c)), by simp [evalAtP, dualMod_dualC]⟩

private noncomputable def pPrime : Spec Γ(curveC, C1) :=
  ⟨RingHom.ker evalAtP, RingHom.ker_isPrime evalAtP⟩

private noncomputable def pPt : curveC :=
  isAffineOpen_C1.fromSpec pPrime

private theorem pPt_mem_C1 : pPt ∈ C1 := by
  change pPt ∈ (C1 : Set curveC)
  rw [← isAffineOpen_C1.range_fromSpec]
  exact ⟨pPrime, rfl⟩

private theorem mem_basicOpen_pPt_iff (g : Γ(curveC, C1)) :
    pPt ∈ curveC.basicOpen g ↔ evalAtP g ≠ 0 := by
  change isAffineOpen_C1.fromSpec pPrime ∈ curveC.basicOpen g ↔ _
  change pPrime ∈ isAffineOpen_C1.fromSpec ⁻¹ᵁ curveC.basicOpen g ↔ _
  rw [IsAffineOpen.fromSpec_preimage_basicOpen]
  exact Iff.rfl

private theorem pPt_not_mem_C0 : pPt ∉ C0 := fun h0 => by
  have h01 : pPt ∈ C0 ⊓ C1 := ⟨h0, pPt_mem_C1⟩
  rw [C0_inf_C1_eq_basicOpen.2, mem_basicOpen_pPt_iff] at h01
  apply h01
  simp [evalAtP, ringC1Equiv_sSec, dualMod_dualC]

private theorem ringC1_decomp_of_eval_zero {R : Type*} [CommRing R] (e : R ≃+* DualPoly)
    (s : R) (hs : e s = dualC Polynomial.X) (g : R) (hg : (dualMod (e g)).eval 0 = 0) :
    ∃ b d1 : Polynomial ℂ, g = s * e.symm (dualC b) + e.symm (dualC d1) * e.symm dualEps := by
  obtain ⟨b, hb⟩ := Polynomial.dvd_iff_isRoot.mpr hg
  simp only [Polynomial.C_0, sub_zero] at hb
  refine ⟨b, dualDeriv (e g), e.injective ?_⟩
  rw [map_add, map_mul, map_mul, hs, e.apply_symm_apply, e.apply_symm_apply, e.apply_symm_apply,
    ← map_mul, ← hb, ← dualPoly_decomp (e g)]

private theorem ringC1_sq_fac {R : Type*} [CommRing R] (e : R ≃+* DualPoly) (g : R) :
    e.symm (dualC (dualMod (e g))) ^ 2 =
      g * e.symm (dualC (dualMod (e g)) - dualC (dualDeriv (e g)) * dualEps) :=
  e.injective (by
    rw [map_pow, map_mul, e.apply_symm_apply, e.apply_symm_apply]
    conv_rhs => arg 1; rw [dualPoly_decomp (e g)]
    have hring : ∀ x y : DualPoly, (x + y * dualEps) * (x - y * dualEps) =
        x ^ 2 - y ^ 2 * dualEps ^ 2 := fun x y => by ring
    rw [hring, dualEps_sq]; ring)

private theorem mem_C0_iff_ne_pPt (q : curveC) : q ∈ C0 ↔ q ≠ pPt := by
  refine ⟨fun h e => pPt_not_mem_C0 (e ▸ h), fun hne => ?_⟩
  by_contra h0
  have h1 : q ∈ C1 := by
    have : q ∈ C0 ⊔ C1 := by rw [C0_sup_C1]; trivial
    exact this.resolve_left h0
  have hq_range : q ∈ Set.range isAffineOpen_C1.fromSpec.base := by
    rw [isAffineOpen_C1.range_fromSpec]; exact h1
  obtain ⟨P, rfl⟩ := hq_range
  apply hne
  congr 1
  have hsP : sSec ∈ P.asIdeal := by
    by_contra hs
    have : isAffineOpen_C1.fromSpec P ∈ curveC.basicOpen sSec := by
      change P ∈ isAffineOpen_C1.fromSpec ⁻¹ᵁ curveC.basicOpen sSec
      rw [IsAffineOpen.fromSpec_preimage_basicOpen]; exact hs
    rw [← C0_inf_C1_eq_basicOpen.2] at this
    exact h0 this.1
  have hepsP : ringC1Equiv.symm dualEps ∈ P.asIdeal := by
    refine P.isPrime.mem_of_pow_mem 2 ?_
    rw [← map_pow, dualEps_sq, map_zero]; exact P.asIdeal.zero_mem
  have hmax : (RingHom.ker evalAtP).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective evalAtP evalAtP_surjective
  have hle : RingHom.ker evalAtP ≤ P.asIdeal := by
    intro g (hg : (dualMod (ringC1Equiv g)).eval 0 = 0)
    obtain ⟨b, d1, hdec⟩ := ringC1_decomp_of_eval_zero ringC1Equiv sSec ringC1Equiv_sSec g hg
    rw [hdec]
    exact add_mem (P.asIdeal.mul_mem_right _ hsP) (P.asIdeal.mul_mem_left _ hepsP)
  exact PrimeSpectrum.ext (hmax.eq_of_le P.isPrime.ne_top hle).symm

private theorem isClosed_pPt : IsClosed ({pPt} : Set curveC) := by
  rw [← isOpen_compl_iff]
  have : ({pPt} : Set curveC)ᶜ = (C0 : Set curveC) := by
    ext q; simp [mem_C0_iff_ne_pPt]
  rw [this]; exact C0.2

private noncomputable abbrev Uopen : curveC.Opens :=
  OMA.S_mo_156888.puncturedOpen curveC pPt isClosed_pPt

private theorem Uopen_eq_C0 : Uopen = C0 := by
  ext q; change q ≠ pPt ↔ q ∈ C0; exact (mem_C0_iff_ne_pPt q).symm

private theorem exists_nonzero_poly_basicOpen_le {V : curveC.Opens} (hV1 : V ≤ C1)
    (hpV : pPt ∈ V) :
    ∃ h : Polynomial ℂ, h ≠ 0 ∧
      curveC.basicOpen (ringC0Equiv.symm (dualC (Polynomial.X * h))) ≤ V ⊓ Uopen := by
  obtain ⟨g, hpg, hgV⟩ := exists_basicOpen_le_of_affineOpen isAffineOpen_C1 hV1 hpV
  have hg0 : (dualMod (ringC1Equiv g)).eval 0 ≠ 0 := (mem_basicOpen_pPt_iff g).mp hpg
  set g₀ : Polynomial ℂ := dualMod (ringC1Equiv g)
  set d : ℕ := g₀.natDegree
  set h : Polynomial ℂ :=
    ∑ i ∈ Finset.range (d + 1), Polynomial.C (g₀.coeff i) * Polynomial.X ^ (d - i)
  have hhne : h ≠ 0 := fun h0 => by
    have hc := congrArg (fun p : Polynomial ℂ => p.coeff d) h0
    simp only [h, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      mul_ite, mul_one, mul_zero, Polynomial.coeff_zero] at hc
    rw [Finset.sum_eq_single 0
      (fun b hb hb0 => if_neg (by have := Finset.mem_range.mp hb; omega))
      (fun h => absurd (Finset.mem_range.mpr (Nat.succ_pos d)) h),
      Nat.sub_zero, if_pos rfl] at hc
    exact hg0 ((Polynomial.coeff_zero_eq_eval_zero g₀).symm.trans hc)
  refine ⟨h, hhne, fun x hx => ?_⟩
  have hxh : ringC0Equiv.symm (dualC (Polynomial.X * h)) =
      tSec * ringC0Equiv.symm (dualC h) :=
    ringC0Equiv.injective (by simp [map_mul, ringC0Equiv_tSec])
  rw [hxh, Scheme.basicOpen_mul] at hx
  have hx01 : x ∈ C0 ⊓ C1 := C0_inf_C1_eq_basicOpen.1.symm ▸ hx.1
  refine ⟨hgV ?_, Uopen_eq_C0.symm ▸ hx01.1⟩
  -- Compare `sSec ^ d * dualC h` and `dualC g₀` on `C0 ⊓ C1`!
  have hpoly_rel : curveC.presheaf.map (homOfLE (inf_le_right : C0 ⊓ C1 ≤ C1)).op sSec ^ d *
      curveC.presheaf.map (homOfLE (inf_le_left : C0 ⊓ C1 ≤ C0)).op
        (ringC0Equiv.symm (dualC h)) =
      curveC.presheaf.map (homOfLE (inf_le_right : C0 ⊓ C1 ≤ C1)).op
        (ringC1Equiv.symm (dualC g₀)) := by
    have hh_expand : ringC0Equiv.symm (dualC h) =
        ∑ i ∈ Finset.range (d + 1),
          ringC0Equiv.symm (dualC (Polynomial.C (g₀.coeff i))) * tSec ^ (d - i) :=
      ringC0Equiv.injective (by simp [h, map_sum, map_mul, map_pow, ringC0Equiv_tSec])
    have hg_expand : ringC1Equiv.symm (dualC g₀) =
        ∑ i ∈ Finset.range (d + 1),
          ringC1Equiv.symm (dualC (Polynomial.C (g₀.coeff i))) * sSec ^ i :=
      ringC1Equiv.injective (by
        have hsum : g₀ = ∑ i ∈ Finset.range (d + 1), Polynomial.C (g₀.coeff i) * Polynomial.X ^ i :=
          Polynomial.as_sum_range_C_mul_X_pow g₀
        rw [ringC1Equiv.apply_symm_apply, map_sum]
        conv_lhs => rw [hsum, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_mul, map_mul, map_pow, map_pow, ringC1Equiv.apply_symm_apply, ringC1Equiv_sSec])
    rw [hh_expand, hg_expand, map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hid : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    simp only [map_mul, map_pow, const_C0_eq_C1 (g₀.coeff i) inf_le_left inf_le_right]
    have hst : curveC.presheaf.map (homOfLE (inf_le_right : C0 ⊓ C1 ≤ C1)).op sSec ^ d *
        curveC.presheaf.map (homOfLE (inf_le_left : C0 ⊓ C1 ≤ C0)).op tSec ^ (d - i) =
        curveC.presheaf.map (homOfLE (inf_le_right : C0 ⊓ C1 ≤ C1)).op sSec ^ i := by
      have hd_eq : d = i + (d - i) := (Nat.add_sub_of_le hid).symm
      conv_lhs => arg 1; rw [hd_eq, pow_add]
      rw [mul_assoc, ← mul_pow, mul_comm _ (curveC.presheaf.map _ tSec),
        tSec_mul_sSec inf_le_left inf_le_right, one_pow, mul_one]
    rw [← mul_assoc, mul_comm _ (curveC.presheaf.map _ (ringC1Equiv.symm _)), mul_assoc, hst]
  have hx_g0 : x ∈ curveC.basicOpen (ringC1Equiv.symm (dualC g₀)) := by
    have hx_res : x ∈ curveC.basicOpen
        (curveC.presheaf.map (homOfLE (inf_le_right : C0 ⊓ C1 ≤ C1)).op
          (ringC1Equiv.symm (dualC g₀))) := by
      rw [← hpoly_rel, Scheme.basicOpen_mul, Scheme.basicOpen_res]
      refine ⟨?_, ⟨hx01, hx.2⟩⟩
      rcases Nat.eq_zero_or_pos d with hd0 | hdp
      · rw [hd0, pow_zero, Scheme.basicOpen_of_isUnit _ isUnit_one]; exact hx01
      · rw [Scheme.basicOpen_pow _ _ hdp, Scheme.basicOpen_res, ← C0_inf_C1_eq_basicOpen.2]
        exact ⟨hx01, hx01⟩
    rw [Scheme.basicOpen_res] at hx_res; exact hx_res.2
  -- Since `g - dualC g₀` is nilpotent (`^ 2 = 0`), `basicOpen (dualC g₀) = basicOpen g`!
  have hrad : (ringC1Equiv.symm (dualC g₀)) ^ 2 =
      g * (ringC1Equiv.symm (dualC g₀ - dualC (dualDeriv (ringC1Equiv g)) * dualEps)) :=
    ringC1_sq_fac ringC1Equiv g
  have hx_sq : x ∈ curveC.basicOpen (ringC1Equiv.symm (dualC g₀) ^ 2) := by
    rw [Scheme.basicOpen_pow _ _ (by norm_num)]; exact hx_g0
  rw [hrad, Scheme.basicOpen_mul] at hx_sq
  exact hx_sq.1

/-! ### Section 4: Extension by zero `extByZeroModule U` — iso on `V ≤ U`, zero when `p ∈ V` -/

/-- If a morphism `ι : P ⟶ F` from a presheaf to a sheaf of abelian groups on a topological space
is bijective on every open `W ≤ V`, then both `toSheafify` and the induced map `sheafify P ⟶ F`
are bijective on `op V`. -/
private theorem toSheafify_and_lift_bijective_of_le {X : TopCat}
    {P : TopCat.Presheaf Ab X} {F : TopCat.Sheaf Ab X} (ι : P ⟶ F.obj)
    (V : Opens X) (hbij : ∀ W : Opens X, W ≤ V → Function.Bijective (ι.app (op W))) :
    let J := Opens.grothendieckTopology X
    let lift : (presheafToSheaf J Ab).obj P ⟶ F :=
      ((CategoryTheory.sheafificationAdjunction J Ab).homEquiv P F).symm ι
    Function.Bijective (lift.hom.app (op V)) ∧
      Function.Bijective ((CategoryTheory.toSheafify J P).app (op V)) := by
  intro J lift
  have hfac : ∀ W : Opens X,
      (CategoryTheory.toSheafify J P).app (op W) ≫ lift.hom.app (op W) = ι.app (op W) := fun W =>
    NatTrans.congr_app (CategoryTheory.toSheafify_sheafifyLift J ι F.property) (op W)
  have hlift_bij : Function.Bijective (lift.hom.app (op V)) := by
    refine ⟨?_, fun z => ?_⟩
    · rw [← AddMonoidHom.ker_eq_bot_iff, AddSubgroup.eq_bot_iff_forall]
      intro x (hx : lift.hom.app (op V) x = 0)
      have hS := Presheaf.imageSieve_mem J (CategoryTheory.toSheafify J P) x
      let Sh : TopCat.Sheaf Ab X := (presheafToSheaf J Ab).obj P
      refine sheaf_section_ext Sh.property V x 0 fun y hyV => ?_
      obtain ⟨W, f, ⟨a, ha⟩, hyW⟩ := hS y hyV
      refine ⟨W, leOfHom f, hyW, ?_⟩
      change Sh.obj.map f.op x = Sh.obj.map f.op 0
      rw [map_zero, ← ha]
      have hιa : ι.app (op W) a = 0 := by
        rw [← hfac W, ConcreteCategory.comp_apply, ha]
        have hnat := ConcreteCategory.congr_hom (lift.hom.naturality f.op) x
        change lift.hom.app (op W) (Sh.obj.map f.op x) = F.obj.map f.op (lift.hom.app (op V) x)
          at hnat
        rw [hnat, hx, map_zero]
      have ha0 : a = 0 := (hbij W (leOfHom f)).1 (hιa.trans (map_zero _).symm)
      rw [ha0, map_zero]
    · obtain ⟨a, ha⟩ := (hbij V le_rfl).2 z
      exact ⟨(CategoryTheory.toSheafify J P).app (op V) a, by
        rw [← ConcreteCategory.comp_apply, hfac V, ha]⟩
  refine ⟨hlift_bij, ?_⟩
  have hcomp : Function.Bijective (lift.hom.app (op V) ∘
      (CategoryTheory.toSheafify J P).app (op V)) := by
    have : (lift.hom.app (op V) ∘ (CategoryTheory.toSheafify J P).app (op V)) =
        ι.app (op V) := funext fun a => by
      rw [Function.comp_apply, ← ConcreteCategory.comp_apply, hfac V]
    rw [this]; exact hbij V le_rfl
  exact ⟨hcomp.1.of_comp, fun b => by
    obtain ⟨a, ha⟩ := hcomp.2 (lift.hom.app (op V) b)
    exact ⟨a, hlift_bij.1 ha⟩⟩

private theorem extByZeroInclusion_bijective_of_le {V : curveC.Opens} (hV : V ≤ Uopen) :
    Function.Bijective ((OMA.S_mo_156888.extByZeroInclusion Uopen).app V) := by
  let sub := OMA.S_mo_156888.extByZeroSubmodule Uopen
  let toOC : OMA.S_mo_156888.extByZeroModule Uopen ⟶ OMA.S_mo_156888.structureModule curveC :=
    ((PresheafOfModules.sheafificationAdjunction (𝟙 curveC.ringCatSheaf.obj)).homEquiv
      sub.toPresheafOfModules (OMA.S_mo_156888.structureModule curveC)).symm sub.ι
  have htoOC : Function.Bijective (toOC.app V) := by
    have hbij : ∀ W : curveC.Opens, W ≤ V →
        Function.Bijective (((PresheafOfModules.toPresheaf _).map sub.ι).app (op W)) :=
      fun W hW => by
        have hWU : W ≤ Uopen := hW.trans hV
        refine ⟨fun a b h => Subtype.ext h, fun r => ?_⟩
        refine ⟨⟨r, ?_⟩, rfl⟩
        have htop_mem : r ∈ (OMA.S_mo_156888.extByZeroSubmodule Uopen).obj (op W) := by
          dsimp [OMA.S_mo_156888.extByZeroSubmodule]
          rw [if_pos hWU]; trivial
        exact htop_mem
    let J := Opens.grothendieckTopology curveC.carrier
    let Fsh := (SheafOfModules.toSheaf curveC.ringCatSheaf).obj
      (OMA.S_mo_156888.structureModule curveC)
    let ιP := (PresheafOfModules.toPresheaf _).map sub.ι
    have h1 := (toSheafify_and_lift_bijective_of_le (X := curveC.carrier)
      (P := sub.toPresheafOfModules.presheaf) (F := Fsh) ιP V hbij).1
    have heq_hom : ((PresheafOfModules.toPresheaf _).map toOC.val) =
        (((CategoryTheory.sheafificationAdjunction J Ab).homEquiv
          sub.toPresheafOfModules.presheaf Fsh).symm ιP).hom := by
      let adjM := PresheafOfModules.sheafificationAdjunction (𝟙 curveC.ringCatSheaf.obj)
      have hfacM : adjM.unit.app sub.toPresheafOfModules ≫ toOC.val = sub.ι :=
        (Adjunction.homEquiv_unit adjM _ _ _).symm.trans ((adjM.homEquiv _ _).apply_symm_apply _)
      have hfacP : CategoryTheory.toSheafify J sub.toPresheafOfModules.presheaf ≫
          (PresheafOfModules.toPresheaf curveC.ringCatSheaf.obj).map toOC.val = ιP :=
        ((PresheafOfModules.toPresheaf curveC.ringCatSheaf.obj).map_comp
          (adjM.unit.app sub.toPresheafOfModules) toOC.val).symm.trans
          (congrArg (PresheafOfModules.toPresheaf curveC.ringCatSheaf.obj).map hfacM)
      exact CategoryTheory.sheafify_hom_ext J _ _ Fsh.property
        (hfacP.trans (CategoryTheory.toSheafify_sheafifyLift J ιP Fsh.property).symm)
    have happ : (toOC.app V : _ → _) =
        ((((CategoryTheory.sheafificationAdjunction J Ab).homEquiv
          sub.toPresheafOfModules.presheaf Fsh).symm ιP).hom.app (op V) : _ → _) :=
      funext fun x => ConcreteCategory.congr_hom (NatTrans.congr_app heq_hom (op V)) x
    exact happ.symm ▸ h1
  let tail : OMA.S_mo_156888.structureModule curveC ⟶
      (Scheme.Modules.pushforward Uopen.ι).obj (OMA.S_mo_156888.structureModule Uopen.toScheme) :=
    (Scheme.Modules.restrictAdjunction Uopen.ι).unit.app (OMA.S_mo_156888.structureModule curveC) ≫
      (Scheme.Modules.pushforward Uopen.ι).map (Scheme.Modules.restrictUnitIso Uopen.ι).hom
  have htail : Function.Bijective (tail.app V) := by
    have htail_eq : ∀ r : Γ(curveC, V), tail.app V r = Uopen.ι.app V r := fun r => by
      change (Uopen.ι.appIso (Uopen.ι ⁻¹ᵁ V)).hom
        (curveC.presheaf.map (homOfLE (Uopen.ι.image_preimage_le V)).op r) = Uopen.ι.app V r
      rw [Scheme.Hom.appIso_hom']
      have hnat : Uopen.ι.app (Uopen.ι ''ᵁ Uopen.ι ⁻¹ᵁ V)
          (curveC.presheaf.map (homOfLE (Uopen.ι.image_preimage_le V)).op r) =
          Uopen.toScheme.presheaf.map
            ((Opens.map Uopen.ι.base).map (homOfLE (Uopen.ι.image_preimage_le V))).op
            (Uopen.ι.app V r) :=
        (RingHom.ext_iff.mp (CommRingCat.hom_ext_iff.mp
          (Uopen.ι.naturality (homOfLE (Uopen.ι.image_preimage_le V)).op)) r).symm
      change Uopen.toScheme.presheaf.map _
        (Uopen.ι.app _ (curveC.presheaf.map (homOfLE (Uopen.ι.image_preimage_le V)).op r)) = _
      rw [hnat, ← CommRingCat.comp_apply, ← Uopen.toScheme.presheaf.map_comp,
        show ((Opens.map Uopen.ι.base).map (homOfLE (Uopen.ι.image_preimage_le V))).op ≫ _ =
          𝟙 (op (Uopen.ι ⁻¹ᵁ V)) from Subsingleton.elim _ _,
        Uopen.toScheme.presheaf.map_id]; rfl
    have _ : IsIso (Uopen.ι.app V) :=
      Scheme.Hom.isIso_app Uopen.ι V (by simpa only [Scheme.Opens.opensRange_ι] using hV)
    have hbijU : Function.Bijective (Uopen.ι.app V) :=
      (asIso (Uopen.ι.app V)).commRingCatIsoToRingEquiv.bijective
    exact (show (tail.app V : Γ(curveC, V) → _) = Uopen.ι.app V from funext htail_eq) ▸ hbijU
  exact htail.comp htoOC

private theorem extByZeroModule_eq_zero_of_mem {V : curveC.Opens} (hpV : pPt ∈ V)
    (ξ : Γ(OMA.S_mo_156888.extByZeroModule Uopen, V)) : ξ = 0 := by
  let J := Opens.grothendieckTopology curveC.carrier
  let sub := OMA.S_mo_156888.extByZeroSubmodule Uopen
  let M := OMA.S_mo_156888.extByZeroModule Uopen
  -- Step 1: `ξ` vanishes on some open neighborhood `V₀ ≤ V` of `pPt`.
  have hS :=
    Presheaf.imageSieve_mem J (CategoryTheory.toSheafify J sub.toPresheafOfModules.presheaf) ξ
  obtain ⟨V₀, f₀, ⟨a₀, ha₀⟩, hpV₀⟩ := hS pPt hpV
  have hV₀_le : V₀ ≤ V := leOfHom f₀
  have ha₀_zero : a₀ = 0 := by
    apply Subtype.ext
    have hnot : ¬ V₀ ≤ Uopen := fun h => (h hpV₀) rfl
    classical
    have hmem : a₀.1 ∈ (if V₀ ≤ Uopen then
        (⊤ : Submodule (curveC.ringCatSheaf.obj.obj (op V₀))
          ((PresheafOfModules.unit curveC.ringCatSheaf.obj).obj (op V₀))) else ⊥) := a₀.2
    rw [if_neg hnot] at hmem
    exact (Submodule.mem_bot _).mp hmem
  have hξ_V₀ : M.presheaf.map (homOfLE hV₀_le).op ξ = 0 := by
    have ha₀' : (CategoryTheory.toSheafify J sub.toPresheafOfModules.presheaf).app (op V₀) a₀ =
        M.presheaf.map (homOfLE hV₀_le).op ξ := by
      have hf₀ : f₀ = homOfLE hV₀_le := Subsingleton.elim _ _
      exact hf₀ ▸ ha₀
    rw [← ha₀', ha₀_zero, map_zero]; rfl
  -- Step 2: `ξ|_{V ⊓ Uopen} = 0` using `exists_nonzero_poly_basicOpen_le` on `V₀ ⊓ C1`.
  obtain ⟨h, hhne, hbo_le⟩ :=
    exists_nonzero_poly_basicOpen_le (inf_le_right : V₀ ⊓ C1 ≤ C1) ⟨hpV₀, pPt_mem_C1⟩
  have hξ_VU : M.presheaf.map (homOfLE (inf_le_left : V ⊓ Uopen ≤ V)).op ξ = 0 := by
    apply (extByZeroInclusion_bijective_of_le (inf_le_right : V ⊓ Uopen ≤ Uopen)).1
    rw [map_zero]
    set ι := OMA.S_mo_156888.extByZeroInclusion Uopen
    let toOC : M ⟶ OMA.S_mo_156888.structureModule curveC :=
      ((PresheafOfModules.sheafificationAdjunction (𝟙 curveC.ringCatSheaf.obj)).homEquiv
        sub.toPresheafOfModules (OMA.S_mo_156888.structureModule curveC)).symm sub.ι
    have hbij_toOC : ∀ {W : curveC.Opens} (_ : W ≤ Uopen) (y : Γ(M, W)),
        ι.app W y = Uopen.ι.app W (toOC.app W y) := fun {W} _ y => by
      set r : Γ(curveC, W) := toOC.app W y
      change (Uopen.ι.appIso (Uopen.ι ⁻¹ᵁ W)).hom
        (curveC.presheaf.map (homOfLE (Uopen.ι.image_preimage_le W)).op r) = Uopen.ι.app W r
      rw [Scheme.Hom.appIso_hom']
      have hnat : Uopen.ι.app (Uopen.ι ''ᵁ Uopen.ι ⁻¹ᵁ W)
          (curveC.presheaf.map (homOfLE (Uopen.ι.image_preimage_le W)).op r) =
          Uopen.toScheme.presheaf.map
            ((Opens.map Uopen.ι.base).map (homOfLE (Uopen.ι.image_preimage_le W))).op
            (Uopen.ι.app W r) :=
        (RingHom.ext_iff.mp (CommRingCat.hom_ext_iff.mp
          (Uopen.ι.naturality (homOfLE (Uopen.ι.image_preimage_le W)).op)) r).symm
      change Uopen.toScheme.presheaf.map _
        (Uopen.ι.app _ (curveC.presheaf.map (homOfLE (Uopen.ι.image_preimage_le W)).op r)) = _
      rw [hnat, ← CommRingCat.comp_apply, ← Uopen.toScheme.presheaf.map_comp,
        show ((Opens.map Uopen.ι.base).map (homOfLE (Uopen.ι.image_preimage_le W))).op ≫ _ =
          𝟙 (op (Uopen.ι ⁻¹ᵁ W)) from Subsingleton.elim _ _,
        Uopen.toScheme.presheaf.map_id]; rfl
    rw [hbij_toOC (inf_le_right : V ⊓ Uopen ≤ Uopen)]
    suffices hz0 : toOC.app (V ⊓ Uopen) (M.presheaf.map (homOfLE inf_le_left).op ξ) = 0 by
      rw [hz0]; exact map_zero (Uopen.ι.app (V ⊓ Uopen)).hom
    set z : Γ(curveC, V ⊓ Uopen) :=
      toOC.app (V ⊓ Uopen) (M.presheaf.map (homOfLE inf_le_left).op ξ)
    have hz_V0 : curveC.presheaf.map
        (homOfLE (inf_le_inf_right Uopen hV₀_le : V₀ ⊓ Uopen ≤ V ⊓ Uopen)).op z = 0 := by
      have hnat : toOC.app (V₀ ⊓ Uopen)
          (M.presheaf.map (homOfLE (inf_le_inf_right Uopen hV₀_le)).op
            (M.presheaf.map (homOfLE (inf_le_left : V ⊓ Uopen ≤ V)).op ξ)) =
          curveC.presheaf.map (homOfLE (inf_le_inf_right Uopen hV₀_le)).op z :=
        ConcreteCategory.congr_hom
          (toOC.mapPresheaf.naturality (homOfLE (inf_le_inf_right Uopen hV₀_le)).op)
          (M.presheaf.map (homOfLE inf_le_left).op ξ)
      rw [← hnat]
      have hm : M.presheaf.map (homOfLE (inf_le_inf_right Uopen hV₀_le)).op
          (M.presheaf.map (homOfLE (inf_le_left : V ⊓ Uopen ≤ V)).op ξ) = 0 := by
        rw [← ConcreteCategory.comp_apply, ← M.presheaf.map_comp,
          show (homOfLE (inf_le_left : V ⊓ Uopen ≤ V)).op ≫
            (homOfLE (inf_le_inf_right Uopen hV₀_le)).op =
            (homOfLE hV₀_le).op ≫ (homOfLE (inf_le_left : V₀ ⊓ Uopen ≤ V₀)).op from
            Subsingleton.elim _ _,
          M.presheaf.map_comp, ConcreteCategory.comp_apply, hξ_V₀, map_zero]
      rw [hm, map_zero]; rfl
    refine sheaf_section_ext curveC.sheaf.property (V ⊓ Uopen) z 0 fun x hx => ?_
    obtain ⟨f, hxf, hfVU⟩ := exists_basicOpen_le_of_affineOpen isAffineOpen_C0
      (inf_le_right.trans Uopen_eq_C0.le) hx
    refine ⟨curveC.basicOpen f, hfVU, hxf, ?_⟩
    rw [map_zero]
    set zf : Γ(curveC, curveC.basicOpen f) := curveC.presheaf.map (homOfLE hfVU).op z
    set k0 : Γ(curveC, C0) := ringC0Equiv.symm (dualC (Polynomial.X * h))
    have hk0_ne : Polynomial.X * h ≠ 0 := mul_ne_zero Polynomial.X_ne_zero hhne
    set k0f : Γ(curveC, curveC.basicOpen f) :=
      curveC.presheaf.map (homOfLE (curveC.basicOpen_le f)).op k0
    have hbo_sub : curveC.basicOpen k0f ≤ V₀ ⊓ Uopen := by
      rw [Scheme.basicOpen_res]
      exact inf_le_right.trans (hbo_le.trans (inf_le_inf_right Uopen inf_le_left))
    have hzf_loc : curveC.presheaf.map (homOfLE (curveC.basicOpen_le k0f)).op zf = 0 := by
      change ((curveC.presheaf.map (homOfLE hfVU).op ≫
        curveC.presheaf.map (homOfLE (curveC.basicOpen_le k0f)).op) z) = 0
      rw [← curveC.presheaf.map_comp,
        show (homOfLE hfVU).op ≫ (homOfLE (curveC.basicOpen_le k0f)).op =
          (homOfLE (inf_le_inf_right Uopen hV₀_le)).op ≫ (homOfLE hbo_sub).op from
          Subsingleton.elim _ _,
        curveC.presheaf.map_comp, CommRingCat.comp_apply, hz_V0, map_zero]
    let _ := (curveC.presheaf.map (homOfLE (curveC.basicOpen_le k0f)).op).hom.toAlgebra
    have _ : IsLocalization.Away k0f Γ(curveC, curveC.basicOpen k0f) :=
      (isAffineOpen_C0.basicOpen f).isLocalization_basicOpen k0f
    obtain ⟨⟨_, N, rfl⟩, hN0⟩ :=
      (IsLocalization.eq_iff_exists (Submonoid.powers k0f) Γ(curveC, curveC.basicOpen k0f)).mp
        (hzf_loc.trans (map_zero _).symm)
    have hN : k0f ^ N * zf = 0 := by simpa only [mul_zero] using hN0
    have hk0_pow : k0f ^ N = (curveC.presheaf.map (homOfLE (curveC.basicOpen_le f)).op).hom
        (ringC0Equiv.symm (dualC ((Polynomial.X * h) ^ N))) := by
      rw [map_pow, map_pow, map_pow]
    rw [hk0_pow] at hN
    have hkill : ∀ b : Γ(curveC, C0),
        ringC0Equiv.symm (dualC ((Polynomial.X * h) ^ N)) * b = 0 → b = 0 := fun b hb => by
      have hb' := congrArg ringC0Equiv hb
      rw [map_mul, map_zero, RingEquiv.apply_symm_apply] at hb'
      exact ringC0Equiv.injective
        ((dualC_mul_eq_zero (pow_ne_zero N hk0_ne) hb').trans (map_zero _).symm)
    let _ : Algebra Γ(curveC, C0) Γ(curveC, curveC.basicOpen f) :=
      (curveC.presheaf.map (homOfLE (curveC.basicOpen_le f)).op).hom.toAlgebra
    have _ : IsLocalization.Away f Γ(curveC, curveC.basicOpen f) :=
      isAffineOpen_C0.isLocalization_basicOpen f
    exact loc_mul_eq_zero hkill f (z := zf) hN
  -- Step 3: Glue vanishing on `{V₀, V ⊓ Uopen}` (which covers `V`!).
  refine sheaf_section_ext M.isSheaf V ξ 0 fun x hxV => ?_
  by_cases hxp : x = pPt
  · subst hxp; exact ⟨V₀, hV₀_le, hpV₀, by rw [map_zero]; exact hξ_V₀⟩
  · exact ⟨V ⊓ Uopen, inf_le_left, ⟨hxV, hxp⟩, by rw [map_zero]; exact hξ_VU⟩

/-! ### Section 5: Length-2 regular sequence & conormal sheaf `conormalModule curveIdeal` -/

private theorem regSeq_first_unique {R : Type*} [CommRing R] {f g : R}
    (hf : ∀ x : R, x * f = 0 → x = 0)
    (hg : ∀ x : R, x * g ∈ Ideal.span {f} → x ∈ Ideal.span {f})
    {a b : R} (hab : a * f + b * g ∈ (Ideal.span {f, g}) ^ 2) :
    a ∈ Ideal.span {f, g} := by
  have hsq : (Ideal.span ({f, g} : Set R)) ^ 2 = Ideal.span {f * f, f * g, g * g} := by
    rw [sq, Ideal.span_mul_span']
    apply le_antisymm <;> rw [Ideal.span_le]
    · rintro _ ⟨u, rfl | rfl, v, rfl | rfl, rfl⟩
      · exact Ideal.subset_span (by simp)
      · exact Ideal.subset_span (by simp)
      · exact Ideal.subset_span (by simp [mul_comm])
      · exact Ideal.subset_span (by simp)
    · rintro _ (rfl | rfl | rfl)
      · exact Ideal.subset_span ⟨f, Or.inl rfl, f, Or.inl rfl, rfl⟩
      · exact Ideal.subset_span ⟨f, Or.inl rfl, g, Or.inr rfl, rfl⟩
      · exact Ideal.subset_span ⟨g, Or.inr rfl, g, Or.inr rfl, rfl⟩
  rw [hsq, Submodule.mem_span_insert] at hab
  obtain ⟨c₁, z₁, hz₁, hc₁⟩ := hab
  rw [Submodule.mem_span_pair] at hz₁
  obtain ⟨c₂, c₃, hc₂⟩ := hz₁
  have hc : a * f + b * g = c₁ * (f * f) + c₂ * (f * g) + c₃ * (g * g) := by
    rw [hc₁, ← hc₂]; simp only [smul_eq_mul]; ring
  have hbg : (b - c₃ * g) * g ∈ Ideal.span {f} := by
    rw [Ideal.mem_span_singleton]
    exact ⟨c₁ * f + c₂ * g - a, by linear_combination hc⟩
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton.mp (hg _ hbg)
  have haf : (a + d * g - c₁ * f - c₂ * g) * f = 0 := by
    linear_combination hc - g * hd
  have ha0 : a = c₁ * f + (c₂ - d) * g := by linear_combination hf _ haf
  rw [ha0]
  exact add_mem (Ideal.mul_mem_left _ _ (pair_mem_left f g))
    (Ideal.mul_mem_left _ _ (pair_mem_right f g))

private theorem regSeq_localization {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (r : R) [IsLocalization.Away r S] {f g : R}
    (hf : ∀ x : R, x * f = 0 → x = 0)
    (hg : ∀ x : R, x * g ∈ Ideal.span {f} → x ∈ Ideal.span {f}) :
    (∀ y : S, y * algebraMap R S f = 0 → y = 0) ∧
      (∀ y : S, y * algebraMap R S g ∈ Ideal.span {algebraMap R S f} →
        y ∈ Ideal.span {algebraMap R S f}) := by
  refine ⟨fun y hy => ?_, fun y hy => ?_⟩
  · obtain ⟨a, n, rfl⟩ := exists_mk'_pow r y
    rw [mul_comm, algMap_mul_mk' r f a n, mul_comm f a, IsLocalization.mk'_eq_zero_iff] at hy
    obtain ⟨⟨_, m, rfl⟩, hm⟩ := hy
    rw [← mul_assoc] at hm
    exact (IsLocalization.mk'_eq_zero_iff _ _).mpr ⟨powMem r m, hf _ hm⟩
  · obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp hy
    obtain ⟨a, n, rfl⟩ := exists_mk'_pow r y
    obtain ⟨b, k, rfl⟩ := exists_mk'_pow r z
    have heq : IsLocalization.mk' S (a * g) (powMem r n) =
        IsLocalization.mk' S (f * b) (powMem r k) := by
      have h1 : IsLocalization.mk' S a (powMem r n) * algebraMap R S g =
          IsLocalization.mk' S (a * g) (powMem r n) := by
        rw [mul_comm, algMap_mul_mk' r g a n, mul_comm g a]
      rw [← h1, hz, algMap_mul_mk' (S := S) r f b k]
    rw [IsLocalization.mk'_eq_iff_eq] at heq
    obtain ⟨⟨_, m, rfl⟩, hm⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers r) S).mp heq
    have hmem : (r ^ m * r ^ k * a) * g ∈ Ideal.span {f} :=
      Ideal.mem_span_singleton.mpr ⟨r ^ m * r ^ n * b, by
        dsimp [powMem] at hm; linear_combination hm⟩
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp (hg _ hmem)
    rw [Ideal.mem_span_singleton]
    refine ⟨IsLocalization.mk' S c (powMem r (m + k + n)), ?_⟩
    rw [algMap_mul_mk' (S := S) r f c (m + k + n), IsLocalization.mk'_eq_iff_eq]
    apply congrArg (algebraMap R S)
    dsimp [powMem]; simp only [pow_add]; linear_combination r ^ n * hc

private theorem f0_g0_regSeq :
    (∀ x : Γ(P3, (stdOpen 0).1), x * f0Sec = 0 → x = 0) ∧
      (∀ x : Γ(P3, (stdOpen 0).1), x * g0Sec ∈ Ideal.span {f0Sec} →
        x ∈ Ideal.span {f0Sec}) := by
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · apply (chartEquiv 0).injective
    rw [map_zero]
    have h1 := congrArg (chartEquiv 0) hx
    rw [map_mul, map_zero, chartEquiv_f0] at h1
    refine (mul_eq_zero.mp h1).resolve_right fun hf0 => ?_
    have hc := congrArg (MvPolynomial.coeff (Finsupp.single (2 : Fin 3) 1)) hf0
    rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_zero, MvPolynomial.coeff_X] at hc
    have : MvPolynomial.coeff (Finsupp.single (2 : Fin 3) 1)
        (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 3) ℂ) = 0 := by
      rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul, MvPolynomial.coeff_monomial,
        if_neg]
      intro e; have := Finsupp.ext_iff.mp e 2; simp at this
    rw [this, sub_zero] at hc
    have h10 : (1 : ℂ) = 0 := by simp at hc
    exact one_ne_zero h10
  · obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hx
    let elim := elimVarEquiv (MvPolynomial.X 2 - MvPolynomial.X 0 * MvPolynomial.X 1)
      ![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 0 * MvPolynomial.X 1]
      ![0, 1] (by simp) (fun j => by fin_cases j <;> rfl) elimVar_hmod_0
    let If0 : Ideal (MvPolynomial (Fin 3) ℂ) :=
      Ideal.span {MvPolynomial.X 2 - MvPolynomial.X 0 * MvPolynomial.X 1}
    have hq' := congrArg (fun s => elim (Ideal.Quotient.mk If0 (chartEquiv 0 s))) hq
    simp only [map_mul] at hq'
    rw [chartEquiv_g0, chartEquiv_f0] at hq'
    have hf0 : Ideal.Quotient.mk If0
        (MvPolynomial.X 2 - MvPolynomial.X 0 * MvPolynomial.X 1) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    rw [hf0, map_zero, zero_mul, map_pow, map_pow] at hq'
    have hg_ne : (elim (Ideal.Quotient.mk If0 (MvPolynomial.X 1))) ^ 2 ≠ 0 := by
      have hX1 : elim (Ideal.Quotient.mk If0 (MvPolynomial.X 1)) = MvPolynomial.X 1 :=
        MvPolynomial.eval₂Hom_X' _ _ 1
      rw [hX1]; exact pow_ne_zero 2 (MvPolynomial.X_ne_zero 1)
    have hx0 : elim (Ideal.Quotient.mk _ (chartEquiv 0 x)) = 0 :=
      (mul_eq_zero.mp hq').resolve_right hg_ne
    have hmk0 : Ideal.Quotient.mk
        (Ideal.span {MvPolynomial.X 2 - MvPolynomial.X 0 * MvPolynomial.X 1})
        (chartEquiv 0 x) = 0 := elim.injective (hx0.trans (map_zero _).symm)
    obtain ⟨p, hp⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hmk0)
    exact Ideal.mem_span_singleton.mpr ⟨(chartEquiv 0).symm p, (chartEquiv 0).injective (by
      rw [hp, map_mul, chartEquiv_f0, RingEquiv.apply_symm_apply])⟩

private theorem idealPresheafSubmodule_affine {Y : Scheme} (I : Y.IdealSheafData)
    (V : Y.affineOpens) (s : Γ(Y, V.1)) :
    s ∈ (OMA.S_mo_156888.idealPresheafSubmodule I).obj (op V.1) ↔ s ∈ I.ideal V :=
  ⟨fun hs => by simpa [Y.presheaf.map_id] using hs V le_rfl,
    fun hs W h => I.ideal_le_comap_ideal h hs⟩

/-- Conormal sheaf `E = ℐ_C / ℐ_C²` on `C`, together with local sections `e₀ ∈ Γ(E, U)` and
`e₁' ∈ Γ(E, C₁)` satisfying `e₁'|_{U ⊓ C₁} = sSec² • e₀|_{U ⊓ C₁}` and a global `𝒪_U`-module
morphism `coord₁ : E|_U ⟶ 𝒪_U` with `coord₁(e₀) = 1`. -/
private noncomputable abbrev conormalE : curveC.Modules :=
  OMA.S_mo_156888.conormalModule curveIdeal

/-- Canonical first-coordinate map on `D(r) ≤ D₀` killing `ℐ_C²` and sending `a · f₀ + b · g₀` to
`a mod ℐ_C`. -/
private theorem exists_conormal_basic_map (r : Γ(P3, (stdOpen 0).1)) :
    let sub1 := OMA.S_mo_156888.idealPresheafSubmodule curveIdeal
    let sub2 := OMA.S_mo_156888.idealPresheafSubmodule (curveIdeal ^ 2)
    let hle : sub2 ≤ sub1 := fun _ _ hs V h => Ideal.pow_le_self (Nat.succ_ne_zero 1) (hs V h)
    let ιSub := PresheafOfModules.Submodule.homOfLE hle
    let Fpush : P3.Modules :=
      (Scheme.Modules.pushforward curveIdeal.subschemeι).obj
        (OMA.S_mo_156888.structureModule curveC)
    ∃ ℓ : sub1.toPresheafOfModules.obj (op (P3.basicOpen r)) →+ Γ(Fpush, P3.basicOpen r),
      (∀ (c : Γ(P3, P3.basicOpen r))
        (x : sub1.toPresheafOfModules.obj (op (P3.basicOpen r))),
          ℓ ((show P3.ringCatSheaf.obj.obj (op (P3.basicOpen r)) from c) • x) = c • ℓ x) ∧
      (∀ a b : Γ(P3, P3.basicOpen r),
        ∀ hmem : a * P3.presheaf.map (homOfLE (P3.basicOpen_le r)).op f0Sec +
            b * P3.presheaf.map (homOfLE (P3.basicOpen_le r)).op g0Sec ∈
            sub1.obj (op (P3.basicOpen r)),
          ℓ ⟨_, hmem⟩ = curveIdeal.subschemeι.app (P3.basicOpen r) a) ∧
      (∀ y : sub2.toPresheafOfModules.obj (op (P3.basicOpen r)),
        ℓ (ιSub.app (op (P3.basicOpen r)) y) = 0) := by
  intro sub1 sub2 hle ιSub Fpush
  let Wr : P3.affineOpens := P3.affineBasicOpen r
  let res : Γ(P3, (stdOpen 0).1) →+* Γ(P3, P3.basicOpen r) :=
    (P3.presheaf.map (homOfLE (P3.basicOpen_le r)).op).hom
  let fr : Γ(P3, P3.basicOpen r) := res f0Sec
  let gr : Γ(P3, P3.basicOpen r) := res g0Sec
  have hIWr : curveIdeal.ideal Wr = Ideal.span {fr, gr} := by
    rw [← curveIdeal.map_ideal_basicOpen (stdOpen 0) r, curveIdeal_stdOpen_zero,
      Ideal.map_span, Set.image_pair]
  let valOf : sub1.toPresheafOfModules.obj (op (P3.basicOpen r)) → Γ(P3, P3.basicOpen r) :=
    fun x => x.1
  have hmem_span : ∀ x : sub1.toPresheafOfModules.obj (op (P3.basicOpen r)),
      ∃ a b : Γ(P3, P3.basicOpen r), valOf x = a * fr + b * gr := fun x => by
    have hx : valOf x ∈ Ideal.span {fr, gr} :=
      hIWr ▸ (idealPresheafSubmodule_affine curveIdeal Wr (valOf x)).mp x.2
    obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp hx
    exact ⟨a, b, hab.symm⟩
  let _ : Algebra Γ(P3, (stdOpen 0).1) Γ(P3, P3.basicOpen r) := res.toAlgebra
  have _ : IsLocalization.Away r Γ(P3, P3.basicOpen r) := (stdOpen 0).2.isLocalization_basicOpen r
  obtain ⟨hfr, hgr⟩ :=
    regSeq_localization (S := Γ(P3, P3.basicOpen r)) r f0_g0_regSeq.1 f0_g0_regSeq.2
  have huniq : ∀ {a₁ b₁ a₂ b₂ : Γ(P3, P3.basicOpen r)},
      (a₁ * fr + b₁ * gr) - (a₂ * fr + b₂ * gr) ∈ (Ideal.span {fr, gr}) ^ 2 →
      curveIdeal.subschemeι.app (P3.basicOpen r) a₁ =
        curveIdeal.subschemeι.app (P3.basicOpen r) a₂ :=
    fun {a₁ b₁ a₂ b₂} h => by
      have hsub : (a₁ - a₂) * fr + (b₁ - b₂) * gr ∈ (Ideal.span {fr, gr}) ^ 2 := by
        convert h using 1; ring
      have ha : a₁ - a₂ ∈ curveIdeal.ideal Wr := hIWr.symm ▸ regSeq_first_unique hfr hgr hsub
      rw [← curveIdeal.ker_subschemeι_app Wr] at ha
      exact sub_eq_zero.mp (by rw [← map_sub]; exact ha)
  choose aOf bOf habOf using hmem_span
  refine ⟨{
    toFun := fun x => curveIdeal.subschemeι.app (P3.basicOpen r) (aOf x)
    map_zero' := by
      have h0 := huniq (a₁ := aOf 0) (b₁ := bOf 0) (a₂ := 0) (b₂ := 0) (by
        rw [zero_mul, zero_mul, add_zero, sub_zero, ← habOf 0]; exact zero_mem _)
      rw [map_zero] at h0; exact h0
    map_add' := fun x y => by
      refine (huniq (a₁ := aOf (x + y)) (b₁ := bOf (x + y))
        (a₂ := aOf x + aOf y) (b₂ := bOf x + bOf y) ?_).trans (map_add _ _ _)
      rw [← habOf (x + y)]
      have : valOf (x + y) - ((aOf x + aOf y) * fr + (bOf x + bOf y) * gr) = 0 := by
        change valOf x + valOf y - _ = 0
        rw [habOf x, habOf y]; ring
      rw [this]; exact zero_mem _ },
    fun c x => by
      refine (huniq (a₁ := aOf ((show P3.ringCatSheaf.obj.obj (op (P3.basicOpen r)) from c) • x))
        (b₁ := bOf ((show P3.ringCatSheaf.obj.obj (op (P3.basicOpen r)) from c) • x))
        (a₂ := c * aOf x) (b₂ := c * bOf x) ?_).trans (map_mul _ _ _)
      rw [← habOf]
      have : valOf ((show P3.ringCatSheaf.obj.obj (op (P3.basicOpen r)) from c) • x) -
          ((c * aOf x) * fr + (c * bOf x) * gr) = 0 := by
        change c * valOf x - _ = 0
        rw [habOf x]; ring
      rw [this]; exact zero_mem _, fun a b hmem => ?_, fun y => ?_⟩
  · refine huniq (b₁ := bOf ⟨_, hmem⟩) (b₂ := b) ?_
    have heq := habOf ⟨a * fr + b * gr, hmem⟩
    change a * fr + b * gr = aOf ⟨a * fr + b * gr, hmem⟩ * fr +
      bOf ⟨a * fr + b * gr, hmem⟩ * gr at heq
    rw [← heq, sub_self]; exact zero_mem _
  · have hy2 : (y.1 : Γ(P3, P3.basicOpen r)) ∈ (Ideal.span {fr, gr}) ^ 2 := by
      have h1 : y.1 ∈ (curveIdeal ^ 2).ideal Wr :=
        (idealPresheafSubmodule_affine (curveIdeal ^ 2) Wr y.1).mp y.2
      have h2 : (curveIdeal ^ 2).ideal Wr = curveIdeal.ideal Wr ^ 2 := by
        change (curveIdeal.ideal ^ 2) Wr = _; rw [Pi.pow_apply]
      rwa [h2, hIWr] at h1
    have h0 := huniq (a₁ := aOf (ιSub.app (op (P3.basicOpen r)) y))
      (b₁ := bOf (ιSub.app (op (P3.basicOpen r)) y))
      (a₂ := 0) (b₂ := 0) (by
        rw [zero_mul, zero_mul, add_zero, sub_zero, ← habOf]; exact hy2)
    rw [map_zero] at h0; exact h0

/-- Pointwise universal property of `Limits.cokernel` in `Y.PresheafOfModules`: evaluating at
`op V` yields a cokernel in `ModuleCat (Y.ringCatSheaf.obj.obj (op V))`. -/
private theorem presheafCokernel_desc {Y : Scheme} {A B : Y.PresheafOfModules} (f : A ⟶ B)
    (V : Y.Opens) {M : ModuleCat (Y.ringCatSheaf.obj.obj (op V))}
    (g : B.obj (op V) ⟶ M) (hg : ∀ a : A.obj (op V), g (f.app (op V) a) = 0) :
    ∃! d : (Limits.cokernel f).obj (op V) ⟶ M,
      (Limits.cokernel.π f).app (op V) ≫ d = g := by
  have hpc : Limits.PreservesColimit (Limits.parallelPair f 0)
      (PresheafOfModules.evaluation Y.ringCatSheaf.obj (op V)) := inferInstance
  let isoC := @Limits.PreservesCokernel.iso _ _ _ _ _ _
    (PresheafOfModules.evaluation Y.ringCatSheaf.obj (op V)) _ _ _ f _ _ hpc
  have hπ : (Limits.cokernel.π f).app (op V) ≫ isoC.hom =
      Limits.cokernel.π ((PresheafOfModules.evaluation Y.ringCatSheaf.obj (op V)).map f) := by
    have h1 : Limits.cokernel.π
        ((PresheafOfModules.evaluation Y.ringCatSheaf.obj (op V)).map f) ≫ isoC.inv =
        (PresheafOfModules.evaluation Y.ringCatSheaf.obj (op V)).map (Limits.cokernel.π f) := by
      rw [Limits.PreservesCokernel.iso_inv]
      exact Limits.π_comp_cokernelComparison f
        (PresheafOfModules.evaluation Y.ringCatSheaf.obj (op V))
    have h2 : ((PresheafOfModules.evaluation Y.ringCatSheaf.obj (op V)).map
        (Limits.cokernel.π f)) ≫ isoC.hom =
        (Limits.cokernel.π ((PresheafOfModules.evaluation Y.ringCatSheaf.obj (op V)).map f) ≫
          isoC.inv) ≫ isoC.hom := congrArg (· ≫ isoC.hom) h1.symm
    rwa [Category.assoc, isoC.inv_hom_id, Category.comp_id] at h2
  have hg' : ((PresheafOfModules.evaluation Y.ringCatSheaf.obj (op V)).map f) ≫ g = 0 := by
    ext a; exact hg a
  let desc0 := Limits.cokernel.desc
    ((PresheafOfModules.evaluation Y.ringCatSheaf.obj (op V)).map f) g hg'
  have hfac : (Limits.cokernel.π f).app (op V) ≫ (isoC.hom ≫ desc0) = g :=
    (Category.assoc ((Limits.cokernel.π f).app (op V)) isoC.hom desc0).symm.trans
      ((congrArg (· ≫ desc0) hπ).trans (Limits.cokernel.π_desc _ g hg'))
  refine ⟨isoC.hom ≫ desc0, hfac, fun d' hd' => ?_⟩
  have hpi_eq : Limits.cokernel.π
      ((PresheafOfModules.evaluation Y.ringCatSheaf.obj (op V)).map f) ≫ (isoC.inv ≫ d') =
      Limits.cokernel.π ((PresheafOfModules.evaluation Y.ringCatSheaf.obj (op V)).map f) ≫
        desc0 := by
    have hl : ((Limits.cokernel.π f).app (op V) ≫ isoC.hom) ≫ (isoC.inv ≫ d') = g :=
      (Category.assoc _ _ _).trans ((congrArg _ (Iso.hom_inv_id_assoc isoC d')).trans hd')
    exact (congrArg (· ≫ (isoC.inv ≫ d')) hπ.symm).trans
      (hl.trans (Limits.cokernel.π_desc _ g hg').symm)
  have heq : isoC.inv ≫ d' = desc0 := Limits.coequalizer.hom_ext hpi_eq
  exact (Iso.hom_inv_id_assoc isoC d').symm.trans (congrArg (isoC.hom ≫ ·) heq)

private theorem presheafCokernel_π_surjective {Y : Scheme} {A B : Y.PresheafOfModules}
    (f : A ⟶ B) (V : Y.Opens) :
    Function.Surjective ((Limits.cokernel.π f).app (op V)) := by
  rw [← ModuleCat.epi_iff_surjective]
  exact ⟨fun {Z} u v huv => by
    have hg : ∀ a : A.obj (op V),
        ((Limits.cokernel.π f).app (op V) ≫ u) (f.app (op V) a) = 0 := fun a => by
      change (f.app (op V) ≫ (Limits.cokernel.π f).app (op V) ≫ u) a = 0
      have h0 : f.app (op V) ≫ (Limits.cokernel.π f).app (op V) = 0 :=
        ((PresheafOfModules.evaluation Y.ringCatSheaf.obj (op V)).map_comp _ _).symm.trans
          (((PresheafOfModules.evaluation Y.ringCatSheaf.obj (op V)).congr_map
            (Limits.cokernel.condition f)).trans
            ((PresheafOfModules.evaluation Y.ringCatSheaf.obj (op V)).map_zero A _))
      rw [← Category.assoc, h0, Limits.zero_comp]; rfl
    have hu := (presheafCokernel_desc f V _ hg).unique rfl huv.symm
    exact hu⟩

private theorem psh_map_comp {X : TopCat} (P : TopCat.Presheaf Ab X)
    {U V W : Opens X} (f : V ⟶ U) (g : W ⟶ V) (h : W ⟶ U) (x : P.obj (op U)) :
    P.map g.op (P.map f.op x) = P.map h.op x :=
  (ConcreteCategory.congr_hom (P.map_comp f.op g.op) x).symm.trans
    (ConcreteCategory.congr_hom (congrArg P.map (Subsingleton.elim (f.op ≫ g.op) h.op)) x)

private theorem psh_nat {X : TopCat} {P Q : TopCat.Presheaf Ab X} (η : P ⟶ Q)
    {U V : Opens X} (f : V ⟶ U) (x : P.obj (op U)) :
    η.app (op V) (P.map f.op x) = Q.map f.op (η.app (op U) x) :=
  ConcreteCategory.congr_hom (η.naturality f.op) x

private theorem lift_locallyBijective_existsUnique {X : TopCat.{0}}
    (P Q F : TopCat.Presheaf Ab.{0} X)
    (hF : TopCat.Presheaf.IsSheaf F)
    (ι : P ⟶ Q)
    (hinj : Presheaf.IsLocallyInjective (Opens.grothendieckTopology X) ι)
    (hsurj : Presheaf.IsLocallySurjective (Opens.grothendieckTopology X) ι)
    (α : P ⟶ F) (W : Opens X) (s : Q.obj (op W)) :
    ∃! t : F.obj (op W),
      ∀ (W' : Opens X) (h : W' ≤ W) (z : P.obj (op W')),
        ι.app (op W') z = Q.map (homOfLE h).op s →
        F.map (homOfLE h).op t = α.app (op W') z := by
  let J := Opens.grothendieckTopology X
  let idx := {p : Σ W' : Opens X, P.obj (op W') //
    ∃ h : p.1 ≤ W, ι.app (op p.1) p.2 = Q.map (homOfLE h).op s}
  let Uf : idx → Opens X := fun i => i.1.1
  have hcov : (⨆ i : idx, Uf i) = W := by
    refine le_antisymm (iSup_le fun i => i.2.choose) fun u hu => ?_
    obtain ⟨W', g, ⟨z, hz⟩, huW'⟩ := Presheaf.imageSieve_mem J ι s u hu
    exact Opens.mem_iSup.mpr ⟨⟨⟨W', z⟩, leOfHom g, hz⟩, huW'⟩
  let tf : ∀ i : idx, F.obj (op (Uf i)) := fun i => α.app (op i.1.1) i.1.2
  have hcompat : ∀ i j : idx,
      F.map (homOfLE (inf_le_left : Uf i ⊓ Uf j ≤ Uf i)).op (tf i) =
      F.map (homOfLE (inf_le_right : Uf i ⊓ Uf j ≤ Uf j)).op (tf j) := fun i j => by
    let zi := P.map (homOfLE (inf_le_left : Uf i ⊓ Uf j ≤ Uf i)).op i.1.2
    let zj := P.map (homOfLE (inf_le_right : Uf i ⊓ Uf j ≤ Uf j)).op j.1.2
    have hzij : ι.app (op (Uf i ⊓ Uf j)) zi = ι.app (op (Uf i ⊓ Uf j)) zj := by
      have hside : ∀ (k : idx) (hk : Uf i ⊓ Uf j ≤ Uf k),
          ι.app (op (Uf i ⊓ Uf j)) (P.map (homOfLE hk).op k.1.2) =
            Q.map (homOfLE (hk.trans k.2.choose)).op s := fun k hk =>
        (psh_nat ι (homOfLE hk) k.1.2).trans
          ((congrArg (Q.map (homOfLE hk).op) k.2.choose_spec).trans
            (psh_map_comp Q (homOfLE k.2.choose) (homOfLE hk) (homOfLE (hk.trans k.2.choose)) s))
      exact (hside i inf_le_left).trans (hside j inf_le_right).symm
    refine sheaf_section_ext hF (Uf i ⊓ Uf j) _ _ fun u hu => ?_
    obtain ⟨W'', g, hg, huW''⟩ := Presheaf.equalizerSieve_mem J ι zi zj hzij u hu
    have hg_le : W'' ≤ Uf i ⊓ Uf j := leOfHom g
    refine ⟨W'', hg_le, huW'', ?_⟩
    have hside : ∀ (k : idx) (hk : Uf i ⊓ Uf j ≤ Uf k),
        F.map (homOfLE hg_le).op (F.map (homOfLE hk).op (tf k)) =
          α.app (op W'') (P.map g.op (P.map (homOfLE hk).op k.1.2)) := fun k hk =>
      (psh_map_comp F (homOfLE hk) (homOfLE hg_le) (homOfLE (hg_le.trans hk)) (tf k)).trans
        ((psh_nat α (homOfLE (hg_le.trans hk)) k.1.2).symm.trans (congrArg (α.app (op W''))
          (psh_map_comp P (homOfLE hk) g (homOfLE (hg_le.trans hk)) k.1.2).symm))
    exact (hside i inf_le_left).trans
      ((congrArg (α.app (op W'')) hg).trans (hside j inf_le_right).symm)
  obtain ⟨t, ht, htu⟩ := TopCat.Sheaf.existsUnique_gluing' ⟨F, hF⟩ Uf W
    (fun i => homOfLE i.2.choose) (by rw [hcov]) tf hcompat
  exact ⟨t, fun W' h z hz => ht ⟨⟨W', z⟩, h, hz⟩,
    fun t' ht' => htu t' fun i => ht' i.1.1 i.2.choose i.1.2 i.2.choose_spec⟩

private theorem lift_locallyBijective_natTrans {X : TopCat.{0}}
    (P Q F : TopCat.Presheaf Ab.{0} X)
    (hF : TopCat.Presheaf.IsSheaf F)
    (ι : P ⟶ Q)
    (hinj : Presheaf.IsLocallyInjective (Opens.grothendieckTopology X) ι)
    (hsurj : Presheaf.IsLocallySurjective (Opens.grothendieckTopology X) ι)
    (α : P ⟶ F) :
    ∃ β : Q ⟶ F, ι ≫ β = α := by
  let J := Opens.grothendieckTopology X
  have hu := lift_locallyBijective_existsUnique P Q F hF ι hinj hsurj α
  refine ⟨
    { app := fun W => AddCommGrpCat.ofHom
        { toFun := fun s => (hu W.unop s).choose
          map_zero' := ((hu W.unop 0).choose_spec.2 0 fun W' h z hz => by
            rw [map_zero] at hz ⊢
            refine sheaf_section_ext hF W' 0 (α.app (op W') z) fun u hu' => ?_
            obtain ⟨W'', g, hg, huW''⟩ :=
              Presheaf.equalizerSieve_mem J ι 0 z (by rw [map_zero, hz]) u hu'
            refine ⟨W'', leOfHom g, huW'', ?_⟩
            have hn : α.app (op W'') (P.map (homOfLE (leOfHom g)).op z) =
                F.map (homOfLE (leOfHom g)).op (α.app (op W') z) :=
              psh_nat α (homOfLE (leOfHom g)) z
            have hg' : P.map (homOfLE (leOfHom g)).op z = 0 := by
              rw [show homOfLE (leOfHom g) = g from Subsingleton.elim _ _]
              exact hg.symm.trans (map_zero (P.map g.op).hom)
            exact (map_zero _).trans (((congrArg (α.app (op W'')) hg').trans
              (map_zero _)).symm.trans hn)).symm
          map_add' := fun s₁ s₂ => ((hu W.unop (s₁ + s₂)).choose_spec.2
            ((hu W.unop s₁).choose + (hu W.unop s₂).choose) fun W' h z hz => by
              refine sheaf_section_ext hF W' _ _ fun u hu' => ?_
              obtain ⟨W₁, g₁, ⟨z₁, hz₁⟩, hu₁⟩ :=
                Presheaf.imageSieve_mem J ι (Q.map (homOfLE h).op s₁) u hu'
              obtain ⟨W₂, g₂, ⟨z₂, hz₂⟩, hu₂⟩ :=
                Presheaf.imageSieve_mem J ι (Q.map (homOfLE h).op s₂) u hu'
              let W₀ : Opens X := W₁ ⊓ W₂
              have h01 : W₀ ≤ W₁ := inf_le_left
              have h02 : W₀ ≤ W₂ := inf_le_right
              have h0W' : W₀ ≤ W' := h01.trans (leOfHom g₁)
              let z₁' := P.map (homOfLE h01).op z₁
              let z₂' := P.map (homOfLE h02).op z₂
              let z' := P.map (homOfLE h0W').op z
              have hiz : ∀ (Wk : Opens X) (gk : Wk ⟶ W') (hk : W₀ ≤ Wk) (sk : Q.obj W)
                  (zk : P.obj (op Wk)), ι.app (op Wk) zk = Q.map gk.op (Q.map (homOfLE h).op sk) →
                  ι.app (op W₀) (P.map (homOfLE hk).op zk) =
                    Q.map (homOfLE (h0W'.trans h)).op sk := fun Wk gk hk sk zk hzk =>
                (psh_nat ι (homOfLE hk) zk).trans ((congrArg (Q.map (homOfLE hk).op) hzk).trans
                  ((psh_map_comp Q gk (homOfLE hk) (homOfLE h0W') _).trans
                    (psh_map_comp Q (homOfLE h) (homOfLE h0W') (homOfLE (h0W'.trans h)) sk)))
              have hzeq : ι.app (op W₀) (z₁' + z₂') = ι.app (op W₀) z' := by
                have hn : ι.app (op W₀) z' = Q.map (homOfLE (h0W'.trans h)).op (s₁ + s₂) :=
                  (psh_nat ι (homOfLE h0W') z).trans ((congrArg (Q.map (homOfLE h0W').op) hz).trans
                    (psh_map_comp Q (homOfLE h) (homOfLE h0W') (homOfLE (h0W'.trans h)) (s₁ + s₂)))
                rw [map_add, hiz W₁ g₁ h01 s₁ z₁ hz₁, hiz W₂ g₂ h02 s₂ z₂ hz₂, hn, map_add]
              obtain ⟨W'', g'', hg'', hu''⟩ :=
                Presheaf.equalizerSieve_mem J ι (z₁' + z₂') z' hzeq u ⟨hu₁, hu₂⟩
              have hW'' : W'' ≤ W₀ := leOfHom g''
              refine ⟨W'', hW''.trans h0W', hu'', ?_⟩
              have hg_eq : P.map (homOfLE hW'').op z₁' + P.map (homOfLE hW'').op z₂' =
                  P.map (homOfLE (hW''.trans h0W')).op z := by
                have h1 : P.map (homOfLE hW'').op (z₁' + z₂') = P.map (homOfLE hW'').op z' := by
                  rw [show homOfLE hW'' = g'' from Subsingleton.elim _ _]; exact hg''
                exact (map_add _ z₁' z₂').symm.trans
                  (h1.trans (ConcreteCategory.congr_hom (P.map_comp _ _).symm z))
              have hval : ∀ (sk : Q.obj W) (zk' : P.obj (op W₀)),
                  ι.app (op W₀) zk' = Q.map (homOfLE (h0W'.trans h)).op sk →
                  F.map (homOfLE (hW''.trans h0W')).op
                    (F.map (homOfLE h).op (hu W.unop sk).choose) =
                    α.app (op W'') (P.map (homOfLE hW'').op zk') := fun sk zk' hzk' =>
                (psh_map_comp F (homOfLE h) (homOfLE (hW''.trans h0W'))
                  (homOfLE ((hW''.trans h0W').trans h)) _).trans
                  ((hu W.unop sk).choose_spec.1 W'' ((hW''.trans h0W').trans h) _
                    ((psh_nat ι (homOfLE hW'') zk').trans
                      ((congrArg (Q.map (homOfLE hW'').op) hzk').trans
                        (psh_map_comp Q (homOfLE (h0W'.trans h)) (homOfLE hW'')
                          (homOfLE ((hW''.trans h0W').trans h)) sk))))
              have hn : α.app (op W'') (P.map (homOfLE (hW''.trans h0W')).op z) =
                  F.map (homOfLE (hW''.trans h0W')).op (α.app (op W') z) :=
                psh_nat α (homOfLE (hW''.trans h0W')) z
              rw [map_add, map_add, hval s₁ z₁' (hiz W₁ g₁ h01 s₁ z₁ hz₁),
                hval s₂ z₂' (hiz W₂ g₂ h02 s₂ z₂ hz₂), ← map_add, hg_eq, hn]).symm }
      naturality := fun {W₁ W₂} g => AddCommGrpCat.ext fun s =>
        ((hu W₂.unop (Q.map g s)).choose_spec.2 (F.map g (hu W₁.unop s).choose) fun W' h z hz =>
          (ConcreteCategory.congr_hom (F.map_comp _ _).symm _).trans
            ((hu W₁.unop s).choose_spec.1 W' (h.trans (leOfHom g.unop)) z
              (hz.trans (ConcreteCategory.congr_hom (Q.map_comp _ _).symm s)))).symm },
    NatTrans.ext (funext fun W => AddCommGrpCat.ext fun z => by
      have h1 := (hu W.unop (ι.app W z)).choose_spec.1 W.unop le_rfl z
        (by change _ = Q.map (𝟙 W) _; rw [Q.map_id]; rfl)
      change F.map (𝟙 W) _ = _ at h1; rwa [F.map_id] at h1)⟩

private theorem lift_locallyBijective_smul {X : TopCat.{0}}
    {R : TopCat.Presheaf RingCat.{0} X} {M Q F : PresheafOfModules.{0} R}
    (hF : TopCat.Presheaf.IsSheaf F.presheaf)
    (ι : M ⟶ Q)
    (hinj : Presheaf.IsLocallyInjective (Opens.grothendieckTopology X)
      ((PresheafOfModules.toPresheaf R).map ι))
    (hsurj : Presheaf.IsLocallySurjective (Opens.grothendieckTopology X)
      ((PresheafOfModules.toPresheaf R).map ι))
    (α : M ⟶ F) (β : Q.presheaf ⟶ F.presheaf)
    (hβ : (PresheafOfModules.toPresheaf R).map ι ≫ β = (PresheafOfModules.toPresheaf R).map α)
    (W : (Opens X)ᵒᵖ) (c : R.obj W) (s : Q.obj W) :
    β.app W (c • s) = c • (β.app W s : F.obj W) := by
  let J := Opens.grothendieckTopology X
  let ιP := (PresheafOfModules.toPresheaf R).map ι
  let αP := (PresheafOfModules.toPresheaf R).map α
  let t0 : F.obj W := β.app W s
  refine sheaf_section_ext hF W.unop (β.app W (c • s)) (c • t0) fun u hu => ?_
  obtain ⟨W₁, g₁, ⟨z₁, hz₁⟩, hu₁⟩ := Presheaf.imageSieve_mem J ιP s u hu
  obtain ⟨W₂, g₂, ⟨z₂, hz₂⟩, hu₂⟩ := Presheaf.imageSieve_mem J ιP (c • s) u hu
  let W₀ : Opens X := W₁ ⊓ W₂
  have h01 : W₀ ≤ W₁ := inf_le_left
  have h02 : W₀ ≤ W₂ := inf_le_right
  have h0W : W₀ ≤ W.unop := h01.trans (leOfHom g₁)
  let c₀ : R.obj (op W₀) := R.map (homOfLE h0W).op c
  let z₁' : M.obj (op W₀) := M.map (homOfLE h01).op z₁
  let z₂' : M.obj (op W₀) := M.map (homOfLE h02).op z₂
  have hzeq : ιP.app (op W₀) (c₀ • z₁') = ιP.app (op W₀) z₂' := by
    have h1 : (ι.app (op W₀) z₁' : Q.obj (op W₀)) = Q.map (homOfLE h0W).op s :=
      (psh_nat ιP (homOfLE h01) z₁).trans ((congrArg (Q.presheaf.map (homOfLE h01).op) hz₁).trans
        (psh_map_comp Q.presheaf g₁ (homOfLE h01) (homOfLE h0W) s))
    have h2 : (ι.app (op W₀) z₂' : Q.obj (op W₀)) = Q.map (homOfLE h0W).op (c • s) :=
      (psh_nat ιP (homOfLE h02) z₂).trans ((congrArg (Q.presheaf.map (homOfLE h02).op) hz₂).trans
        (psh_map_comp Q.presheaf g₂ (homOfLE h02) (homOfLE h0W) (c • s)))
    exact ((ι.app (op W₀)).hom.map_smul c₀ z₁').trans
      ((congrArg (fun q : Q.obj (op W₀) => c₀ • q) h1).trans
        ((Q.map_smul (homOfLE h0W).op c s).symm.trans h2.symm))
  have hmem0 : u ∈ W₀ := ⟨hu₁, hu₂⟩
  obtain ⟨W'', g'', hg'', hu''⟩ :=
    Presheaf.equalizerSieve_mem J ιP (c₀ • z₁') z₂' hzeq u hmem0
  have hW'' : W'' ≤ W₀ := leOfHom g''
  have hWW : W'' ≤ W.unop := hW''.trans h0W
  refine ⟨W'', hWW, hu'', ?_⟩
  let c'' : R.obj (op W'') := R.map (homOfLE hWW).op c
  have hiz1 : ιP.app (op W'') (M.map (homOfLE hW'').op z₁') = Q.map (homOfLE hWW).op s :=
    (psh_nat ιP (homOfLE hW'') z₁').trans ((congrArg _ ((psh_nat ιP (homOfLE h01) z₁).trans
      ((congrArg _ hz₁).trans (psh_map_comp Q.presheaf g₁ (homOfLE h01) (homOfLE h0W) s)))).trans
      (psh_map_comp Q.presheaf (homOfLE h0W) (homOfLE hW'') (homOfLE hWW) s))
  have hiz2 : ιP.app (op W'') (M.map (homOfLE hW'').op z₂') = Q.map (homOfLE hWW).op (c • s) :=
    (psh_nat ιP (homOfLE hW'') z₂').trans ((congrArg _ ((psh_nat ιP (homOfLE h02) z₂).trans
      ((congrArg _ hz₂).trans
        (psh_map_comp Q.presheaf g₂ (homOfLE h02) (homOfLE h0W) (c • s))))).trans
      (psh_map_comp Q.presheaf (homOfLE h0W) (homOfLE hW'') (homOfLE hWW) (c • s)))
  have hl : F.presheaf.map (homOfLE hWW).op (β.app W (c • s)) =
      αP.app (op W'') (M.map (homOfLE hW'').op z₂') :=
    (psh_nat β (homOfLE hWW) (c • s)).symm.trans ((congrArg (β.app (op W'')) hiz2.symm).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app hβ (op W'')) _))
  have hr1 : (F.map (homOfLE hWW).op t0 : F.obj (op W'')) =
      α.app (op W'') (M.map (homOfLE hW'').op z₁') :=
    (psh_nat β (homOfLE hWW) s).symm.trans ((congrArg (β.app (op W'')) hiz1.symm).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app hβ (op W'')) _))
  have hsm : c'' • (α.app (op W'') (M.map (homOfLE hW'').op z₁') : F.obj (op W'')) =
      αP.app (op W'') (M.map (homOfLE hW'').op (c₀ • z₁')) := by
    have hc : R.map (homOfLE hW'').op c₀ = c'' :=
      ConcreteCategory.congr_hom (R.map_comp _ _).symm c
    exact ((α.app (op W'')).hom.map_smul c'' _).symm.trans
      (congrArg (αP.app (op W'')) (hc ▸ (M.map_smul (homOfLE hW'').op c₀ z₁').symm))
  have hg' : M.map (homOfLE hW'').op (c₀ • z₁') = M.map (homOfLE hW'').op z₂' :=
    (show homOfLE hW'' = g'' from Subsingleton.elim _ _) ▸ hg''
  have _ := hinj; have _ := hsurj
  exact hl.trans ((congrArg (αP.app (op W'')) hg'.symm).trans
    (hsm.symm.trans ((congrArg (fun x : F.obj (op W'') => c'' • x) hr1.symm).trans
      (F.map_smul (homOfLE hWW).op c t0).symm)))

private theorem lift_sheafification_on_open {Y : Scheme.{0}} (D : Y.Opens)
    (K : Y.PresheafOfModules) (F : Y.Modules) :
    let Q : Y.Modules := (PresheafOfModules.sheafification (𝟙 Y.ringCatSheaf.obj)).obj K
    let toShK : K ⟶ Q.val :=
      (PresheafOfModules.sheafificationAdjunction (𝟙 Y.ringCatSheaf.obj)).unit.app K
    let ρ : D.toScheme.ringCatSheaf.obj ⟶ D.ι.opensFunctor.op ⋙ Y.ringCatSheaf.obj :=
      { app := fun W => (forget₂ CommRingCat RingCat).map (D.ι.appIso W.unop).inv
        naturality := fun {_ _} f =>
          (forget₂ CommRingCat RingCat).congr_map (Scheme.Hom.appIso_inv_naturality D.ι f.unop.op) }
    ∀ αK : (PresheafOfModules.pushforward ρ).obj K ⟶ (F.restrict D.ι).val,
      ∃ αQ : Q.restrict D.ι ⟶ F.restrict D.ι,
        ∀ (W : D.toScheme.Opens) (z : K.obj (op (D.ι ''ᵁ W))),
          αQ.app W (toShK.app (op (D.ι ''ᵁ W)) z) = αK.app (op W) z := by
  intro Q toShK ρ αK
  let JD := Opens.grothendieckTopology D.toScheme.carrier
  let JY := Opens.grothendieckTopology Y.carrier
  let toShM : (PresheafOfModules.pushforward ρ).obj K ⟶ (Q.restrict D.ι).val :=
    PresheafOfModules.homMk
      { app := fun W => (forget₂ _ Ab).map (toShK.app (op (D.ι ''ᵁ W.unop)))
        naturality := fun {_ _} g => AddCommGrpCat.ext fun z =>
          ConcreteCategory.congr_hom (toShK.naturality (D.ι.opensFunctor.map g.unop).op) z }
      (fun W c z => (toShK.app (op (D.ι ''ᵁ W.unop))).hom.map_smul ((D.ι.appIso W.unop).inv c) z)
  let toShD := (PresheafOfModules.toPresheaf D.toScheme.ringCatSheaf.obj).map toShM
  have hinj : Presheaf.IsLocallyInjective JD toShD := ⟨fun {W} x y hxy u hu => by
    obtain ⟨V, g, hg, huV⟩ := Presheaf.equalizerSieve_mem JY
      (CategoryTheory.toSheafify JY K.presheaf) x y hxy (D.ι u) ⟨u, hu, rfl⟩
    let W' : D.toScheme.Opens := W.unop ⊓ D.ι ⁻¹ᵁ V
    have hW'V : D.ι ''ᵁ W' ≤ V := fun _ ⟨u', hu', he⟩ => he ▸ hu'.2
    refine ⟨W', homOfLE inf_le_left, ?_, ⟨hu, huV⟩⟩
    have heq_f : (D.ι.opensFunctor.map (homOfLE (inf_le_left : W' ≤ W.unop))).op =
        g.op ≫ (homOfLE hW'V).op := Subsingleton.elim _ _
    exact (ConcreteCategory.congr_hom
      ((congrArg K.presheaf.map heq_f).trans (K.presheaf.map_comp _ _)) x).trans
      ((congrArg (K.presheaf.map (homOfLE hW'V).op) hg).trans
        (ConcreteCategory.congr_hom
          ((congrArg K.presheaf.map heq_f).trans (K.presheaf.map_comp _ _)) y).symm)⟩
  have hsurj : Presheaf.IsLocallySurjective JD toShD := ⟨fun {W} s u hu => by
    obtain ⟨V, g, ⟨z, hz⟩, huV⟩ := Presheaf.imageSieve_mem JY
      (CategoryTheory.toSheafify JY K.presheaf) s (D.ι u) ⟨u, hu, rfl⟩
    let W' : D.toScheme.Opens := W ⊓ D.ι ⁻¹ᵁ V
    have hW'V : D.ι ''ᵁ W' ≤ V := fun _ ⟨u', hu', he⟩ => he ▸ hu'.2
    refine ⟨W', homOfLE inf_le_left, ⟨K.presheaf.map (homOfLE hW'V).op z, ?_⟩, ⟨hu, huV⟩⟩
    have hnat : toShD.app (op W') (K.presheaf.map (homOfLE hW'V).op z) =
        Q.presheaf.map (homOfLE hW'V).op (toShK.app (op V) z) :=
      ConcreteCategory.congr_hom (toShK.naturality (homOfLE hW'V).op) z
    exact hnat.trans ((congrArg (Q.presheaf.map (homOfLE hW'V).op) hz).trans
      (ConcreteCategory.congr_hom ((Q.presheaf.map_comp g.op (homOfLE hW'V).op).symm.trans
        (congrArg Q.presheaf.map (Subsingleton.elim _ _))) s))⟩
  obtain ⟨β, hβ⟩ := lift_locallyBijective_natTrans _ (Q.restrict D.ι).presheaf
    (F.restrict D.ι).presheaf (F.restrict D.ι).isSheaf toShD hinj hsurj
    ((PresheafOfModules.toPresheaf D.toScheme.ringCatSheaf.obj).map αK)
  let αQval := PresheafOfModules.homMk β
    (lift_locallyBijective_smul (F.restrict D.ι).isSheaf toShM hinj hsurj αK β hβ)
  exact ⟨{ val := αQval },
    fun W z => ConcreteCategory.congr_hom (NatTrans.congr_app hβ (op W)) z⟩

private noncomputable def pushforwardStructureRestrictHom {C Y : Scheme.{0}}
    (ι : C ⟶ Y) (D0 : Y.Opens) (U : C.Opens) (hUD : U ≤ ι ⁻¹ᵁ D0) :
    let ι₀ : U.toScheme ⟶ D0.toScheme := ι.resLE D0 U hUD
    ((Scheme.Modules.pushforward ι).obj (OMA.S_mo_156888.structureModule C)).restrict D0.ι ⟶
      (Scheme.Modules.pushforward ι₀).obj (OMA.S_mo_156888.structureModule U.toScheme) := by
  intro ι₀
  have hsq_ι : U.ι ≫ ι = ι₀ ≫ D0.ι := (Scheme.Hom.resLE_comp_ι ι hUD).symm
  have hpre : ∀ W : D0.toScheme.Opens, ι₀ ⁻¹ᵁ W ≤ U.ι ⁻¹ᵁ (ι ⁻¹ᵁ (D0.ι ''ᵁ W)) :=
    fun W u hu => by change (U.ι ≫ ι) u ∈ D0.ι ''ᵁ W; rw [hsq_ι]; exact ⟨ι₀ u, hu, rfl⟩
  let ringMap : ∀ W : D0.toScheme.Opens,
      Γ(C, ι ⁻¹ᵁ (D0.ι ''ᵁ W)) →+* Γ(U.toScheme, ι₀ ⁻¹ᵁ W) :=
    fun W => (U.toScheme.presheaf.map (homOfLE (hpre W)).op).hom.comp
      (U.ι.app (ι ⁻¹ᵁ (D0.ι ''ᵁ W))).hom
  exact
    { val := PresheafOfModules.homMk
        { app := fun W => AddCommGrpCat.ofHom (ringMap W.unop).toAddMonoidHom
          naturality := fun {W₁ W₂} g => AddCommGrpCat.ext fun
              (r : Γ(C, ι ⁻¹ᵁ (D0.ι ''ᵁ W₁.unop))) => by
            have h12 : ι ⁻¹ᵁ (D0.ι ''ᵁ W₂.unop) ≤ ι ⁻¹ᵁ (D0.ι ''ᵁ W₁.unop) :=
              fun _ h => Scheme.Hom.image_mono D0.ι (leOfHom g.unop) h
            have hnat := U.ι.naturality (homOfLE h12).op
            have hlhs : ringMap W₂.unop (C.presheaf.map (homOfLE h12).op r) =
                (C.presheaf.map (homOfLE h12).op ≫ U.ι.app _ ≫
                  U.toScheme.presheaf.map (homOfLE (hpre W₂.unop)).op) r := rfl
            have hrhs : U.toScheme.presheaf.map ((Opens.map ι₀.base).map g.unop).op
                (ringMap W₁.unop r) =
                (U.ι.app _ ≫ (U.toScheme.presheaf.map (homOfLE (hpre W₁.unop)).op ≫
                  U.toScheme.presheaf.map ((Opens.map ι₀.base).map g.unop).op)) r := rfl
            rw [← Category.assoc, hnat, Category.assoc, ← U.toScheme.presheaf.map_comp] at hlhs
            rw [← U.toScheme.presheaf.map_comp] at hrhs
            exact hlhs.trans (hrhs.symm ▸ congrArg
              (fun k => (U.ι.app _ ≫ U.toScheme.presheaf.map k) r) (Subsingleton.elim _ _)) }
        (fun W c (r : Γ(C, ι ⁻¹ᵁ (D0.ι ''ᵁ W.unop))) => by
          let c0 : Γ(D0.toScheme, W.unop) := c
          let c' : Γ(Y, D0.ι ''ᵁ W.unop) := (D0.ι.appIso W.unop).inv c0
          change ringMap W.unop (ι.app (D0.ι ''ᵁ W.unop) c' * r) =
            ι₀.app W.unop c0 * ringMap W.unop r
          rw [map_mul]
          refine congrArg (· * ringMap W.unop r) ?_
          have hpreD : W.unop ≤ D0.ι ⁻¹ᵁ (D0.ι ''ᵁ W.unop) := (D0.ι.preimage_image_eq W.unop).ge
          have hd0 : D0.toScheme.presheaf.map (homOfLE hpreD).op
              (D0.ι.app (D0.ι ''ᵁ W.unop) c') = c0 :=
            (ConcreteCategory.congr_hom (D0.ι.appIso_hom' W.unop).symm c').trans
              ((D0.ι.appIso W.unop).inv_hom_id_apply c0)
          have h1 : ringMap W.unop (ι.app (D0.ι ''ᵁ W.unop) c') =
              U.toScheme.presheaf.map (homOfLE (hpre W.unop)).op
                ((U.ι ≫ ι).app (D0.ι ''ᵁ W.unop) c') := rfl
          have hopen_eq : (U.ι ≫ ι) ⁻¹ᵁ (D0.ι ''ᵁ W.unop) =
              (ι₀ ≫ D0.ι) ⁻¹ᵁ (D0.ι ''ᵁ W.unop) := by rw [hsq_ι]
          have h2 : (U.ι ≫ ι).app (D0.ι ''ᵁ W.unop) c' =
              U.toScheme.presheaf.map (eqToHom hopen_eq).op
                (ι₀.app (D0.ι ⁻¹ᵁ (D0.ι ''ᵁ W.unop)) (D0.ι.app (D0.ι ''ᵁ W.unop) c')) :=
            ConcreteCategory.congr_hom (Scheme.Hom.congr_app hsq_ι (D0.ι ''ᵁ W.unop)) c'
          have h3 : U.toScheme.presheaf.map ((Opens.map ι₀.base).map (homOfLE hpreD)).op
              (ι₀.app (D0.ι ⁻¹ᵁ (D0.ι ''ᵁ W.unop)) (D0.ι.app (D0.ι ''ᵁ W.unop) c')) =
              ι₀.app W.unop c0 :=
            (ConcreteCategory.congr_hom (ι₀.naturality (homOfLE hpreD).op)
              (D0.ι.app (D0.ι ''ᵁ W.unop) c')).symm.trans (congrArg (ι₀.app W.unop) hd0)
          have hpre2 : ι₀ ⁻¹ᵁ W.unop ≤ (ι₀ ≫ D0.ι) ⁻¹ᵁ (D0.ι ''ᵁ W.unop) :=
            fun u hu => ⟨ι₀ u, hu, rfl⟩
          have hcomp : U.toScheme.presheaf.map (homOfLE (hpre W.unop)).op
              (U.toScheme.presheaf.map (eqToHom hopen_eq).op
                (ι₀.app (D0.ι ⁻¹ᵁ (D0.ι ''ᵁ W.unop)) (D0.ι.app (D0.ι ''ᵁ W.unop) c'))) =
              U.toScheme.presheaf.map ((Opens.map ι₀.base).map (homOfLE hpreD)).op
                (ι₀.app (D0.ι ⁻¹ᵁ (D0.ι ''ᵁ W.unop)) (D0.ι.app (D0.ι ''ᵁ W.unop) c')) :=
            ConcreteCategory.congr_hom ((U.toScheme.presheaf.map_comp
              (eqToHom hopen_eq).op (homOfLE (hpre W.unop)).op).symm.trans
              (congrArg U.toScheme.presheaf.map (Subsingleton.elim _ _))) _
          have _ := hpre2
          exact h1.trans ((congrArg _ h2).trans (hcomp.trans h3))) }

private theorem pullbackComp_unit_apply {X₁ X₂ Y : Scheme} (f : X₁ ⟶ X₂) (g : X₂ ⟶ Y)
    (Q : Y.Modules) (V : Y.Opens) (q : Γ(Q, V)) :
    ((Scheme.Modules.pullbackComp f g).hom.app Q).app ((f ≫ g) ⁻¹ᵁ V)
      (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app
          ((Scheme.Modules.pullback g).obj Q)).app (g ⁻¹ᵁ V)
        (((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app Q).app V q)) =
    ((Scheme.Modules.pullbackPushforwardAdjunction (f ≫ g)).unit.app Q).app V q := by
  have h := unit_conjugateEquiv
    ((Scheme.Modules.pullbackPushforwardAdjunction g).comp
      (Scheme.Modules.pullbackPushforwardAdjunction f))
    (Scheme.Modules.pullbackPushforwardAdjunction (f ≫ g))
    (Scheme.Modules.pullbackComp f g).inv Q
  rw [Scheme.Modules.conjugateEquiv_pullbackComp_inv] at h
  have hq : (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app
        ((Scheme.Modules.pullback g).obj Q)).app (g ⁻¹ᵁ V)
      (((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app Q).app V q)) =
      ((Scheme.Modules.pullbackComp f g).inv.app Q).app ((f ≫ g) ⁻¹ᵁ V)
        (((Scheme.Modules.pullbackPushforwardAdjunction (f ≫ g)).unit.app Q).app V q) :=
    ConcreteCategory.congr_hom (congrArg (fun η => η.app V) h) q
  rw [hq]
  exact ConcreteCategory.congr_hom (congrArg (fun η => η.app ((f ≫ g) ⁻¹ᵁ V))
    (Iso.inv_hom_id_app (Scheme.Modules.pullbackComp f g) Q)) _

private theorem moduleHom_app_eqToHom {Z : Scheme} {M N : Z.Modules} (φ : M ⟶ N)
    {V₁ V₂ : Z.Opens} (h : V₁ = V₂) (x : Γ(M, V₂)) :
    φ.app V₁ (M.presheaf.map (eqToHom h).op x) =
      N.presheaf.map (eqToHom h).op (φ.app V₂ x) := by
  cases h
  change φ.app V₁ (M.presheaf.map (𝟙 _) x) = N.presheaf.map (𝟙 _) (φ.app V₁ x)
  rw [M.presheaf.map_id, N.presheaf.map_id]; rfl

private theorem pullbackCongr_unit_top {Z Y : Scheme} {f g : Z ⟶ Y} (hfg : f = g)
    (Q : Y.Modules) (D0 : Y.Opens) (q₀ : Γ(Q, D0)) (h1 : (⊤ : Z.Opens) = f ⁻¹ᵁ D0) :
    ((Scheme.Modules.pullbackCongr hfg).hom.app Q).app ⊤
      (((Scheme.Modules.pullback f).obj Q).presheaf.map (eqToHom h1).op
        (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app Q).app D0 q₀)) =
    ((Scheme.Modules.pullback g).obj Q).presheaf.map (eqToHom (hfg ▸ h1)).op
      (((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app Q).app D0 q₀) := by
  cases hfg; rfl

private theorem pullback_square_unit_eq {C Y : Scheme.{0}} (ι : C ⟶ Y)
    (D0 : Y.Opens) (U : C.Opens) (hUD : U = ι ⁻¹ᵁ D0)
    (Q : Y.Modules) (q₀ : Γ(Q, D0))
    (hD0_top : D0.ι ''ᵁ (⊤ : D0.toScheme.Opens) = D0)
    (htopU : U.ι ''ᵁ (⊤ : U.toScheme.Opens) = ι ⁻¹ᵁ D0) :
    let E : C.Modules := (Scheme.Modules.pullback ι).obj Q
    let ι₀ : U.toScheme ⟶ D0.toScheme := ι.resLE D0 U hUD.le
    let hsq : U.ι ≫ ι = ι₀ ≫ D0.ι := (Scheme.Hom.resLE_comp_ι ι hUD.le).symm
    let ePull : E.restrict U.ι ≅ (Scheme.Modules.pullback ι₀).obj (Q.restrict D0.ι) :=
      (Scheme.Modules.restrictFunctorIsoPullback U.ι).app E ≪≫
        (Scheme.Modules.pullbackComp U.ι ι).app Q ≪≫
        (Scheme.Modules.pullbackCongr hsq).app Q ≪≫
        (Scheme.Modules.pullbackComp ι₀ D0.ι).symm.app Q ≪≫
        (Scheme.Modules.pullback ι₀).mapIso
          ((Scheme.Modules.restrictFunctorIsoPullback D0.ι).symm.app Q)
    let e₀ : Γ(E.restrict U.ι, ⊤) := E.presheaf.map (homOfLE htopU.le).op
      (((Scheme.Modules.pullbackPushforwardAdjunction ι).unit.app Q).app D0 q₀)
    ePull.hom.app ⊤ e₀ =
      (((Scheme.Modules.pullbackPushforwardAdjunction ι₀).unit.app (Q.restrict D0.ι)).app ⊤
        (Q.presheaf.map (homOfLE hD0_top.le).op q₀) :
        Γ((Scheme.Modules.pullback ι₀).obj (Q.restrict D0.ι), ⊤)) := by
  intro E ι₀ hsq ePull e₀
  let eU := Scheme.Modules.restrictFunctorIsoPullback U.ι
  let eD := Scheme.Modules.restrictFunctorIsoPullback D0.ι
  let adjC := Scheme.Modules.pullbackPushforwardAdjunction ι
  let adj0 := Scheme.Modules.pullbackPushforwardAdjunction ι₀
  let q₀_top : Γ(Q.restrict D0.ι, ⊤) := Q.presheaf.map (homOfLE hD0_top.le).op q₀
  have htop_eq1 : (⊤ : U.toScheme.Opens) = (U.ι ≫ ι) ⁻¹ᵁ D0 := by
    ext u; exact ⟨fun _ => hUD.le u.2, fun _ => trivial⟩
  have htop_eq2 : (⊤ : U.toScheme.Opens) = (ι₀ ≫ D0.ι) ⁻¹ᵁ D0 := hsq ▸ htop_eq1
  have heU : (eU.hom.app E).app (U.ι ⁻¹ᵁ (ι ⁻¹ᵁ D0))
      (E.presheaf.map (homOfLE (U.ι.image_preimage_le (ι ⁻¹ᵁ D0))).op
        ((adjC.unit.app Q).app D0 q₀)) =
      (((Scheme.Modules.pullbackPushforwardAdjunction U.ι).unit.app E).app (ι ⁻¹ᵁ D0)
        ((adjC.unit.app Q).app D0 q₀) :
        Γ((Scheme.Modules.pullback U.ι).obj E, U.ι ⁻¹ᵁ (ι ⁻¹ᵁ D0))) :=
    ConcreteCategory.congr_hom (congrArg (fun η => η.app (ι ⁻¹ᵁ D0))
      (Adjunction.unit_leftAdjointUniq_hom_app (Scheme.Modules.restrictAdjunction U.ι)
        (Scheme.Modules.pullbackPushforwardAdjunction U.ι) E)) _
  have heD : (((Scheme.Modules.pullbackPushforwardAdjunction D0.ι).unit.app Q).app D0 q₀ :
      Γ((Scheme.Modules.pullback D0.ι).obj Q, D0.ι ⁻¹ᵁ D0)) =
      (eD.hom.app Q).app (D0.ι ⁻¹ᵁ D0)
        (Q.presheaf.map (homOfLE (D0.ι.image_preimage_le D0)).op q₀) :=
    ConcreteCategory.congr_hom (congrArg (fun η => η.app D0)
      (Adjunction.unit_leftAdjointUniq_hom_app (Scheme.Modules.restrictAdjunction D0.ι)
        (Scheme.Modules.pullbackPushforwardAdjunction D0.ι) Q).symm) q₀
  have he0_res : e₀ = (E.restrict U.ι).presheaf.map (eqToHom htop_eq1).op
      (E.presheaf.map (homOfLE (U.ι.image_preimage_le (ι ⁻¹ᵁ D0))).op
        ((adjC.unit.app Q).app D0 q₀)) :=
    (psh_map_comp E.presheaf (homOfLE (U.ι.image_preimage_le (ι ⁻¹ᵁ D0)))
      (U.ι.opensFunctor.map (eqToHom htop_eq1)) (homOfLE htopU.le)
      ((adjC.unit.app Q).app D0 q₀)).symm
  have h1a : (eU.hom.app E).app ⊤ e₀ =
      ((Scheme.Modules.pullback U.ι).obj E).presheaf.map (eqToHom htop_eq1).op
        (((Scheme.Modules.pullbackPushforwardAdjunction U.ι).unit.app E).app (ι ⁻¹ᵁ D0)
          ((adjC.unit.app Q).app D0 q₀)) :=
    (congrArg ((eU.hom.app E).app ⊤) he0_res).trans
      ((moduleHom_app_eqToHom (eU.hom.app E) htop_eq1 _).trans (congrArg _ heU))
  have h1b : ((Scheme.Modules.pullbackComp U.ι ι).hom.app Q).app ⊤ ((eU.hom.app E).app ⊤ e₀) =
      ((Scheme.Modules.pullback (U.ι ≫ ι)).obj Q).presheaf.map (eqToHom htop_eq1).op
        (((Scheme.Modules.pullbackPushforwardAdjunction (U.ι ≫ ι)).unit.app Q).app D0 q₀) :=
    (congrArg (((Scheme.Modules.pullbackComp U.ι ι).hom.app Q).app ⊤) h1a).trans
      ((moduleHom_app_eqToHom ((Scheme.Modules.pullbackComp U.ι ι).hom.app Q) htop_eq1 _).trans
        (congrArg _ (pullbackComp_unit_apply U.ι ι Q D0 q₀)))
  have h1 : ((Scheme.Modules.pullbackCongr hsq).hom.app Q).app ⊤
      (((Scheme.Modules.pullbackComp U.ι ι).hom.app Q).app ⊤ ((eU.hom.app E).app ⊤ e₀)) =
      ((Scheme.Modules.pullback (ι₀ ≫ D0.ι)).obj Q).presheaf.map (eqToHom htop_eq2).op
        (((Scheme.Modules.pullbackPushforwardAdjunction (ι₀ ≫ D0.ι)).unit.app Q).app D0 q₀) :=
    (congrArg (((Scheme.Modules.pullbackCongr hsq).hom.app Q).app ⊤) h1b).trans
      (pullbackCongr_unit_top hsq Q D0 q₀ htop_eq1)
  have h2 : ((Scheme.Modules.pullbackComp ι₀ D0.ι).inv.app Q).app ((ι₀ ≫ D0.ι) ⁻¹ᵁ D0)
      (((Scheme.Modules.pullbackPushforwardAdjunction (ι₀ ≫ D0.ι)).unit.app Q).app D0 q₀) =
      ((adj0.unit.app ((Scheme.Modules.pullback D0.ι).obj Q)).app (D0.ι ⁻¹ᵁ D0)
        (((Scheme.Modules.pullbackPushforwardAdjunction D0.ι).unit.app Q).app D0 q₀) :
        Γ((Scheme.Modules.pullback ι₀).obj ((Scheme.Modules.pullback D0.ι).obj Q),
          ι₀ ⁻¹ᵁ (D0.ι ⁻¹ᵁ D0))) := by
    rw [← pullbackComp_unit_apply ι₀ D0.ι Q D0 q₀]
    exact ConcreteCategory.congr_hom (congrArg (fun η => η.app ((ι₀ ≫ D0.ι) ⁻¹ᵁ D0))
      (Iso.hom_inv_id_app (Scheme.Modules.pullbackComp ι₀ D0.ι) Q)) _
  have h3 : ((Scheme.Modules.pullback ι₀).map (eD.inv.app Q)).app (ι₀ ⁻¹ᵁ (D0.ι ⁻¹ᵁ D0))
      ((adj0.unit.app ((Scheme.Modules.pullback D0.ι).obj Q)).app (D0.ι ⁻¹ᵁ D0)
        ((eD.hom.app Q).app (D0.ι ⁻¹ᵁ D0)
          (Q.presheaf.map (homOfLE (D0.ι.image_preimage_le D0)).op q₀))) =
      ((adj0.unit.app (Q.restrict D0.ι)).app (D0.ι ⁻¹ᵁ D0)
        (Q.presheaf.map (homOfLE (D0.ι.image_preimage_le D0)).op q₀) :
        Γ((Scheme.Modules.pullback ι₀).obj (Q.restrict D0.ι), ι₀ ⁻¹ᵁ (D0.ι ⁻¹ᵁ D0))) :=
    (ConcreteCategory.congr_hom
      (congrArg (fun η => η.app (D0.ι ⁻¹ᵁ D0)) (adj0.unit.naturality (eD.inv.app Q))) _).symm.trans
      (congrArg ((adj0.unit.app (Q.restrict D0.ι)).app (D0.ι ⁻¹ᵁ D0))
        (ConcreteCategory.congr_hom (congrArg (fun η => η.app (D0.ι ⁻¹ᵁ D0))
          (Iso.hom_inv_id_app eD Q)) _))
  have h4 : ((adj0.unit.app (Q.restrict D0.ι)).app (D0.ι ⁻¹ᵁ D0)
      (Q.presheaf.map (homOfLE (D0.ι.image_preimage_le D0)).op q₀) :
      Γ((Scheme.Modules.pullback ι₀).obj (Q.restrict D0.ι), ι₀ ⁻¹ᵁ (D0.ι ⁻¹ᵁ D0))) =
      ((Scheme.Modules.pullback ι₀).obj (Q.restrict D0.ι)).presheaf.map
        ((Opens.map ι₀.base).map (homOfLE (le_top : D0.ι ⁻¹ᵁ D0 ≤ ⊤))).op
        ((adj0.unit.app (Q.restrict D0.ι)).app ⊤ q₀_top) :=
    (congrArg ((adj0.unit.app (Q.restrict D0.ι)).app (D0.ι ⁻¹ᵁ D0))
      (psh_map_comp Q.presheaf (homOfLE hD0_top.le)
        (D0.ι.opensFunctor.map (homOfLE (le_top : D0.ι ⁻¹ᵁ D0 ≤ ⊤)))
        (homOfLE (D0.ι.image_preimage_le D0)) q₀).symm).trans
      (psh_nat (adj0.unit.app (Q.restrict D0.ι)).mapPresheaf
        (homOfLE (le_top : D0.ι ⁻¹ᵁ D0 ≤ ⊤)) q₀_top)
  have hunf : ePull.hom.app ⊤ e₀ =
      ((Scheme.Modules.pullback ι₀).map (eD.inv.app Q)).app ⊤
        (((Scheme.Modules.pullbackComp ι₀ D0.ι).inv.app Q).app ⊤
          (((Scheme.Modules.pullbackCongr hsq).hom.app Q).app ⊤
            (((Scheme.Modules.pullbackComp U.ι ι).hom.app Q).app ⊤
              ((eU.hom.app E).app ⊤ e₀)))) := rfl
  have h2' : ((Scheme.Modules.pullbackComp ι₀ D0.ι).inv.app Q).app ⊤
      (((Scheme.Modules.pullbackCongr hsq).hom.app Q).app ⊤
        (((Scheme.Modules.pullbackComp U.ι ι).hom.app Q).app ⊤ ((eU.hom.app E).app ⊤ e₀))) =
      ((Scheme.Modules.pullback ι₀).obj ((Scheme.Modules.pullback D0.ι).obj Q)).presheaf.map
        (eqToHom htop_eq2).op
        ((adj0.unit.app ((Scheme.Modules.pullback D0.ι).obj Q)).app (D0.ι ⁻¹ᵁ D0)
          ((eD.hom.app Q).app (D0.ι ⁻¹ᵁ D0)
            (Q.presheaf.map (homOfLE (D0.ι.image_preimage_le D0)).op q₀))) :=
    (congrArg (((Scheme.Modules.pullbackComp ι₀ D0.ι).inv.app Q).app ⊤) h1).trans
      ((moduleHom_app_eqToHom ((Scheme.Modules.pullbackComp ι₀ D0.ι).inv.app Q) htop_eq2 _).trans
        (congrArg _ (h2.trans (congrArg _ heD))))
  have h3' : ePull.hom.app ⊤ e₀ =
      ((Scheme.Modules.pullback ι₀).obj (Q.restrict D0.ι)).presheaf.map (eqToHom htop_eq2).op
        (((Scheme.Modules.pullback ι₀).obj (Q.restrict D0.ι)).presheaf.map
          ((Opens.map ι₀.base).map (homOfLE (le_top : D0.ι ⁻¹ᵁ D0 ≤ ⊤))).op
          ((adj0.unit.app (Q.restrict D0.ι)).app ⊤ q₀_top)) :=
    hunf.trans ((congrArg (((Scheme.Modules.pullback ι₀).map (eD.inv.app Q)).app ⊤) h2').trans
      ((moduleHom_app_eqToHom ((Scheme.Modules.pullback ι₀).map (eD.inv.app Q)) htop_eq2 _).trans
        (congrArg _ (h3.trans h4))))
  exact h3'.trans ((psh_map_comp ((Scheme.Modules.pullback ι₀).obj (Q.restrict D0.ι)).presheaf
    ((Opens.map ι₀.base).map (homOfLE (le_top : D0.ι ⁻¹ᵁ D0 ≤ ⊤))) (eqToHom htop_eq2)
    (𝟙 (ι₀ ⁻¹ᵁ ⊤)) _).trans (ConcreteCategory.congr_hom
      (((Scheme.Modules.pullback ι₀).obj (Q.restrict D0.ι)).presheaf.map_id _) _))

private theorem exists_coord_from_alphaQ_gen {C Y : Scheme.{0}} (ι : C ⟶ Y)
    (D0 : Y.Opens) (U : C.Opens) (hUD : U = ι ⁻¹ᵁ D0)
    (Q : Y.Modules) (q₀ : Γ(Q, D0))
    (αQ : Q.restrict D0.ι ⟶
      ((Scheme.Modules.pushforward ι).obj
        (OMA.S_mo_156888.structureModule C)).restrict D0.ι)
    (hD0_top : D0.ι ''ᵁ (⊤ : D0.toScheme.Opens) = D0)
    (hαQ1 : (αQ.app ⊤ (Q.presheaf.map (homOfLE hD0_top.le).op q₀) :
      Γ(C, ι ⁻¹ᵁ (D0.ι ''ᵁ ⊤))) = (1 : Γ(C, ι ⁻¹ᵁ (D0.ι ''ᵁ ⊤))))
    (htopU : U.ι ''ᵁ (⊤ : U.toScheme.Opens) = ι ⁻¹ᵁ D0) :
    let E : C.Modules := (Scheme.Modules.pullback ι).obj Q
    let adjC := Scheme.Modules.pullbackPushforwardAdjunction ι
    let e₀ : Γ(E.restrict U.ι, ⊤) :=
      E.presheaf.map (homOfLE htopU.le).op ((adjC.unit.app Q).app D0 q₀)
    ∃ coord₁ : E.restrict U.ι ⟶ OMA.S_mo_156888.structureModule U.toScheme,
      coord₁.app ⊤ e₀ = (1 : Γ(U.toScheme, ⊤)) := by
  intro E adjC e₀
  let ι₀ : U.toScheme ⟶ D0.toScheme := ι.resLE D0 U hUD.le
  let hsq : U.ι ≫ ι = ι₀ ≫ D0.ι := (Scheme.Hom.resLE_comp_ι ι hUD.le).symm
  let β := pushforwardStructureRestrictHom ι D0 U hUD.le
  let adj0 := Scheme.Modules.pullbackPushforwardAdjunction ι₀
  let γ0 : (Scheme.Modules.pullback ι₀).obj (Q.restrict D0.ι) ⟶
      OMA.S_mo_156888.structureModule U.toScheme :=
    (adj0.homEquiv _ _).symm (αQ ≫ β)
  let ePull : E.restrict U.ι ≅ (Scheme.Modules.pullback ι₀).obj (Q.restrict D0.ι) :=
    (Scheme.Modules.restrictFunctorIsoPullback U.ι).app E ≪≫
      (Scheme.Modules.pullbackComp U.ι ι).app Q ≪≫
      (Scheme.Modules.pullbackCongr hsq).app Q ≪≫
      (Scheme.Modules.pullbackComp ι₀ D0.ι).symm.app Q ≪≫
      (Scheme.Modules.pullback ι₀).mapIso
        ((Scheme.Modules.restrictFunctorIsoPullback D0.ι).symm.app Q)
  refine ⟨ePull.hom ≫ γ0, ?_⟩
  let q₀_top : Γ(Q.restrict D0.ι, ⊤) := Q.presheaf.map (homOfLE hD0_top.le).op q₀
  have hαβ : ((αQ ≫ β).app ⊤ q₀_top : Γ(U.toScheme, ι₀ ⁻¹ᵁ ⊤)) =
      (1 : Γ(U.toScheme, ι₀ ⁻¹ᵁ ⊤)) :=
    (congrArg (β.app ⊤) hαQ1).trans (by
      change U.toScheme.presheaf.map _ (U.ι.app _ 1) = 1; rw [map_one, map_one])
  have hadj : adj0.unit.app (Q.restrict D0.ι) ≫ (Scheme.Modules.pushforward ι₀).map γ0 =
      αQ ≫ β := by
    have h := (adj0.homEquiv _ _).apply_symm_apply (αQ ≫ β)
    rwa [Adjunction.homEquiv_unit] at h
  exact (congrArg (γ0.app ⊤)
    (pullback_square_unit_eq ι D0 U hUD Q q₀ hD0_top htopU)).trans
    ((ConcreteCategory.congr_hom (congrArg (fun η => η.app ⊤) hadj) q₀_top).trans hαβ)

private theorem exists_coord_from_alphaQ (Q : P3.Modules) (q₀ : Γ(Q, (stdOpen 0).1))
    (αQ : Q.restrict (stdOpen 0).1.ι ⟶
      ((Scheme.Modules.pushforward curveIdeal.subschemeι).obj
        (OMA.S_mo_156888.structureModule curveC)).restrict (stdOpen 0).1.ι)
    (hD0_top : (stdOpen 0).1.ι ''ᵁ (⊤ : (stdOpen 0).1.toScheme.Opens) = (stdOpen 0).1)
    (hαQ1 : (αQ.app ⊤ (Q.presheaf.map (homOfLE hD0_top.le).op q₀) :
      Γ(curveC, curveIdeal.subschemeι ⁻¹ᵁ ((stdOpen 0).1.ι ''ᵁ ⊤))) =
      (1 : Γ(curveC, curveIdeal.subschemeι ⁻¹ᵁ ((stdOpen 0).1.ι ''ᵁ ⊤))))
    (htopU : Uopen.ι ''ᵁ (⊤ : Uopen.toScheme.Opens) = C0) :
    let E : curveC.Modules := (Scheme.Modules.pullback curveIdeal.subschemeι).obj Q
    let adjC := Scheme.Modules.pullbackPushforwardAdjunction curveIdeal.subschemeι
    let e₀ : Γ(E.restrict Uopen.ι, ⊤) :=
      E.presheaf.map (homOfLE htopU.le).op ((adjC.unit.app Q).app (stdOpen 0).1 q₀)
    ∃ coord₁ : E.restrict Uopen.ι ⟶ OMA.S_mo_156888.structureModule Uopen.toScheme,
      coord₁.app ⊤ e₀ = (1 : Γ(Uopen.toScheme, ⊤)) :=
  exists_coord_from_alphaQ_gen curveIdeal.subschemeι (stdOpen 0).1 Uopen Uopen_eq_C0 Q q₀ αQ
    hD0_top hαQ1 htopU

private theorem exists_glued_first_coord :
    let sub1 := OMA.S_mo_156888.idealPresheafSubmodule curveIdeal
    let sub2 := OMA.S_mo_156888.idealPresheafSubmodule (curveIdeal ^ 2)
    let hle : sub2 ≤ sub1 := fun _ _ hs V h => Ideal.pow_le_self (Nat.succ_ne_zero 1) (hs V h)
    let ιSub := PresheafOfModules.Submodule.homOfLE hle
    let Fpush : P3.Modules := (Scheme.Modules.pushforward curveIdeal.subschemeι).obj
      (OMA.S_mo_156888.structureModule curveC)
    let D0 : P3.Opens := (stdOpen 0).1
    ∃ Lmap : ∀ W : D0.toScheme.Opens,
        sub1.toPresheafOfModules.obj (op (D0.ι ''ᵁ W)) → Γ(Fpush, D0.ι ''ᵁ W),
      (∀ (W : D0.toScheme.Opens), Lmap W 0 = 0) ∧
      (∀ (W : D0.toScheme.Opens) (x y), Lmap W (x + y) = Lmap W x + Lmap W y) ∧
      (∀ {W₁ W₂ : D0.toScheme.Opens} (g : W₂ ⟶ W₁) (x),
        Lmap W₂ (sub1.toPresheafOfModules.map (D0.ι.opensFunctor.map g).op x) =
          Fpush.presheaf.map (D0.ι.opensFunctor.map g).op (Lmap W₁ x)) ∧
      (∀ (W : D0.toScheme.Opens) (c : Γ(P3, D0.ι ''ᵁ W)) (x),
        Lmap W ((show P3.ringCatSheaf.obj.obj (op (D0.ι ''ᵁ W)) from c) • x) =
          c • (Lmap W x : Γ(Fpush, D0.ι ''ᵁ W))) ∧
      (∀ (W : D0.toScheme.Opens) (y : sub2.toPresheafOfModules.obj (op (D0.ι ''ᵁ W))),
        Lmap W (ιSub.app (op (D0.ι ''ᵁ W)) y) = 0) ∧
      (∀ (x : sub1.toPresheafOfModules.obj (op (D0.ι ''ᵁ ⊤))),
        (∀ (r : Γ(P3, D0)) (hr : P3.basicOpen r ≤ D0.ι ''ᵁ ⊤),
          (sub1.toPresheafOfModules.map (homOfLE hr).op x).1 =
            P3.presheaf.map (homOfLE (P3.basicOpen_le r)).op f0Sec) →
        (Lmap ⊤ x : Γ(curveC, curveIdeal.subschemeι ⁻¹ᵁ (D0.ι ''ᵁ ⊤))) =
          (1 : Γ(curveC, curveIdeal.subschemeι ⁻¹ᵁ (D0.ι ''ᵁ ⊤)))) := by
  intro sub1 sub2 hle ιSub Fpush D0
  choose ℓ hℓ_smul hℓ_spec hℓ_sq using exists_conormal_basic_map
  have hℓ_res : ∀ (r₁ r₂ : Γ(P3, D0)) (h12 : P3.basicOpen r₂ ≤ P3.basicOpen r₁)
      (x : sub1.toPresheafOfModules.obj (op (P3.basicOpen r₁))),
      ℓ r₂ (sub1.toPresheafOfModules.map (homOfLE h12).op x) =
        Fpush.presheaf.map (homOfLE h12).op (ℓ r₁ x) := fun r₁ r₂ h12 x => by
    let fr₁ : Γ(P3, P3.basicOpen r₁) := P3.presheaf.map (homOfLE (P3.basicOpen_le r₁)).op f0Sec
    let gr₁ : Γ(P3, P3.basicOpen r₁) := P3.presheaf.map (homOfLE (P3.basicOpen_le r₁)).op g0Sec
    have hIr₁ : curveIdeal.ideal (P3.affineBasicOpen r₁) = Ideal.span {fr₁, gr₁} := by
      rw [← curveIdeal.map_ideal_basicOpen (stdOpen 0) r₁, curveIdeal_stdOpen_zero,
        Ideal.map_span, Set.image_pair]
    let vx : Γ(P3, P3.basicOpen r₁) := x.1
    have hxm : vx ∈ Ideal.span {fr₁, gr₁} :=
      hIr₁ ▸ (idealPresheafSubmodule_affine curveIdeal (P3.affineBasicOpen r₁) vx).mp x.2
    obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp hxm
    change a * fr₁ + b * gr₁ = x.1 at hab
    have hmem₁ : a * fr₁ + b * gr₁ ∈ sub1.obj (op (P3.basicOpen r₁)) := hab.symm ▸ x.2
    rw [show x = ⟨a * fr₁ + b * gr₁, hmem₁⟩ from Subtype.ext hab.symm, hℓ_spec r₁ a b hmem₁]
    have hmap_val : ((sub1.toPresheafOfModules.map (homOfLE h12).op
        ⟨a * fr₁ + b * gr₁, hmem₁⟩).1 : Γ(P3, P3.basicOpen r₂)) =
        P3.presheaf.map (homOfLE h12).op a *
          P3.presheaf.map (homOfLE (P3.basicOpen_le r₂)).op f0Sec +
        P3.presheaf.map (homOfLE h12).op b *
          P3.presheaf.map (homOfLE (P3.basicOpen_le r₂)).op g0Sec := by
      change P3.presheaf.map (homOfLE h12).op (a * fr₁ + b * gr₁) = _
      simp only [fr₁, gr₁, map_add, map_mul, ← CommRingCat.comp_apply,
        ← P3.presheaf.map_comp]; rfl
    have hmem₂ := hmap_val ▸
      (sub1.toPresheafOfModules.map (homOfLE h12).op ⟨a * fr₁ + b * gr₁, hmem₁⟩).2
    rw [show sub1.toPresheafOfModules.map (homOfLE h12).op ⟨a * fr₁ + b * gr₁, hmem₁⟩ =
        ⟨_, hmem₂⟩ from Subtype.ext hmap_val, hℓ_spec r₂ _ _ hmem₂]
    exact RingHom.ext_iff.mp (CommRingCat.hom_ext_iff.mp
      (curveIdeal.subschemeι.naturality (homOfLE h12).op)) a
  have hglue : ∀ (W : D0.toScheme.Opens) (x : sub1.toPresheafOfModules.obj (op (D0.ι ''ᵁ W))),
      ∃! s : Γ(Fpush, D0.ι ''ᵁ W), ∀ (r : Γ(P3, D0)) (hr : P3.basicOpen r ≤ D0.ι ''ᵁ W),
        Fpush.presheaf.map (homOfLE hr).op s =
          ℓ r (sub1.toPresheafOfModules.map (homOfLE hr).op x) := fun W x => by
    have hW : D0.ι ''ᵁ W ≤ D0 := fun _ ⟨u, _, he⟩ => he ▸ u.2
    let idx := {r : Γ(P3, D0) // P3.basicOpen r ≤ D0.ι ''ᵁ W}
    let Uf : idx → P3.Opens := fun i => P3.basicOpen i.1
    have hcovW : (⨆ i : idx, Uf i) = D0.ι ''ᵁ W := by
      refine le_antisymm (iSup_le fun i => i.2) fun y hyW => ?_
      obtain ⟨r, hyr, hrW⟩ := exists_basicOpen_le_of_affineOpen (stdOpen 0).2 hW hyW
      exact Opens.mem_iSup.mpr ⟨⟨r, hrW⟩, hyr⟩
    let sf : ∀ i : idx, Γ(Fpush, Uf i) :=
      fun i => ℓ i.1 (sub1.toPresheafOfModules.map (homOfLE i.2).op x)
    have hcompat : ∀ i j : idx,
        Fpush.presheaf.map (homOfLE (inf_le_left : Uf i ⊓ Uf j ≤ Uf i)).op (sf i) =
        Fpush.presheaf.map (homOfLE (inf_le_right : Uf i ⊓ Uf j ≤ Uf j)).op (sf j) :=
      fun i j => by
        have hij : Uf i ⊓ Uf j = P3.basicOpen (i.1 * j.1) := (P3.basicOpen_mul i.1 j.1).symm
        have hli : P3.basicOpen (i.1 * j.1) ≤ Uf i := hij ▸ inf_le_left
        have hlj : P3.basicOpen (i.1 * j.1) ≤ Uf j := hij ▸ inf_le_right
        have heq_ij : Fpush.presheaf.map (homOfLE hli).op (sf i) =
            Fpush.presheaf.map (homOfLE hlj).op (sf j) := by
          refine (hℓ_res i.1 (i.1 * j.1) hli _).symm.trans
            ((congrArg (ℓ (i.1 * j.1)) (Subtype.ext ?_)).trans
              (hℓ_res j.1 (i.1 * j.1) hlj _))
          change ((P3.presheaf.map (homOfLE i.2).op ≫ P3.presheaf.map (homOfLE hli).op) x.1) =
            ((P3.presheaf.map (homOfLE j.2).op ≫ P3.presheaf.map (homOfLE hlj).op) x.1)
          rw [← P3.presheaf.map_comp, ← P3.presheaf.map_comp]; rfl
        have h := congrArg (Fpush.presheaf.map (homOfLE hij.le).op) heq_ij
        simp only [← ConcreteCategory.comp_apply, ← Fpush.presheaf.map_comp] at h
        exact h
    obtain ⟨s₀, hs₀, huniq₀⟩ :=
      TopCat.Sheaf.existsUnique_gluing' ⟨Fpush.presheaf, Fpush.isSheaf⟩ Uf (D0.ι ''ᵁ W)
        (fun i => homOfLE i.2) (by rw [hcovW]) sf hcompat
    exact ⟨s₀, fun r hr => hs₀ ⟨r, hr⟩, fun s' hs' => huniq₀ s' fun i => hs' i.1 i.2⟩
  let Lmap : ∀ W : D0.toScheme.Opens,
      sub1.toPresheafOfModules.obj (op (D0.ι ''ᵁ W)) → Γ(Fpush, D0.ι ''ᵁ W) :=
    fun W x => (hglue W x).choose
  have hsp : ∀ W x (r : Γ(P3, D0)) (hr : P3.basicOpen r ≤ D0.ι ''ᵁ W),
      Fpush.presheaf.map (homOfLE hr).op (Lmap W x) =
        ℓ r (sub1.toPresheafOfModules.map (homOfLE hr).op x) :=
    fun W x => (hglue W x).choose_spec.1
  have hun : ∀ W x (s : Γ(Fpush, D0.ι ''ᵁ W)),
      (∀ (r : Γ(P3, D0)) (hr : P3.basicOpen r ≤ D0.ι ''ᵁ W),
        Fpush.presheaf.map (homOfLE hr).op s =
          ℓ r (sub1.toPresheafOfModules.map (homOfLE hr).op x)) → s = Lmap W x :=
    fun W x => (hglue W x).choose_spec.2
  refine ⟨Lmap,
    fun W => (hun W 0 0 fun r hr =>
      (map_zero (Fpush.presheaf.map (homOfLE hr).op).hom).trans
        ((ℓ r).map_zero.symm.trans (congrArg (ℓ r)
          (map_zero (sub1.toPresheafOfModules.map (homOfLE hr).op).hom).symm))).symm,
    fun W x y => (hun W (x + y) (Lmap W x + Lmap W y) fun r hr =>
      (map_add (Fpush.presheaf.map (homOfLE hr).op).hom (Lmap W x) (Lmap W y)).trans
        (((congrArg₂ (· + ·) (hsp W x r hr) (hsp W y r hr)).trans ((ℓ r).map_add _ _).symm).trans
          (congrArg (ℓ r)
            (map_add (sub1.toPresheafOfModules.map (homOfLE hr).op).hom x y).symm))).symm,
    fun {W₁ W₂} g x => (hun W₂ _ (Fpush.presheaf.map (D0.ι.opensFunctor.map g).op (Lmap W₁ x))
      fun r hr => by
        have hr1 : P3.basicOpen r ≤ D0.ι ''ᵁ W₁ := hr.trans (Scheme.Hom.image_mono D0.ι (leOfHom g))
        rw [← ConcreteCategory.comp_apply, ← Fpush.presheaf.map_comp,
          show (D0.ι.opensFunctor.map g).op ≫ (homOfLE hr).op = (homOfLE hr1).op from
            Subsingleton.elim _ _, hsp W₁ x r hr1]
        exact congrArg (ℓ r) (Subtype.ext (RingHom.ext_iff.mp (CommRingCat.hom_ext_iff.mp
          (P3.presheaf.map_comp (D0.ι.opensFunctor.map g).op (homOfLE hr).op)) x.1).symm)).symm,
    fun W c x =>
      let cR : P3.ringCatSheaf.obj.obj (op (D0.ι ''ᵁ W)) := c
      let s' : Γ(Fpush, D0.ι ''ᵁ W) := Lmap W x
      (hun W (cR • x) (c • s') fun r hr =>
        ((Fpush.map_smul (homOfLE hr) c s').trans (congrArg _ (hsp W x r hr))).trans
          ((hℓ_smul r (P3.presheaf.map (homOfLE hr).op c) _).symm.trans
            (congrArg (ℓ r) (sub1.toPresheafOfModules.map_smul (homOfLE hr).op cR x).symm))).symm,
    fun W y => (hun W _ 0 fun r hr =>
      (map_zero (Fpush.presheaf.map (homOfLE hr).op).hom).trans
        (hℓ_sq r (sub2.toPresheafOfModules.map (homOfLE hr).op y)).symm).symm,
    fun x hx => (hun ⊤ x (1 : Γ(curveC, curveIdeal.subschemeι ⁻¹ᵁ (D0.ι ''ᵁ ⊤))) fun r hr => by
      let fr : Γ(P3, P3.basicOpen r) := P3.presheaf.map (homOfLE (P3.basicOpen_le r)).op f0Sec
      let gr : Γ(P3, P3.basicOpen r) := P3.presheaf.map (homOfLE (P3.basicOpen_le r)).op g0Sec
      have hval : (sub1.toPresheafOfModules.map (homOfLE hr).op x).1 = 1 * fr + 0 * gr :=
        (hx r hr).trans ((add_zero fr).symm.trans
          (congrArg₂ (· + ·) (one_mul fr).symm (zero_mul gr).symm))
      have hsub : sub1.toPresheafOfModules.map (homOfLE hr).op x =
          ⟨_, hval ▸ (sub1.toPresheafOfModules.map (homOfLE hr).op x).2⟩ := Subtype.ext hval
      exact (map_one (curveC.presheaf.map _).hom).trans
        ((map_one (curveIdeal.subschemeι.app (P3.basicOpen r)).hom).symm.trans
          ((hℓ_spec r 1 0 _).symm.trans (congrArg (ℓ r) hsub.symm)))).symm⟩

private theorem exists_conormal_sections_and_coord :
    ∃ (e₀ : Γ(conormalE.restrict Uopen.ι, ⊤)) (e₁' : Γ(conormalE, C1))
      (coord₁ : conormalE.restrict Uopen.ι ⟶ OMA.S_mo_156888.structureModule Uopen.toScheme),
      coord₁.app ⊤ e₀ = (1 : Γ(Uopen.toScheme, ⊤)) ∧
      ∀ (W : Uopen.toScheme.Opens) (hW1 : Uopen.ι ''ᵁ W ≤ C1),
        (conormalE.presheaf.map (homOfLE hW1).op e₁' : Γ(conormalE.restrict Uopen.ι, W)) =
          ((Uopen.ι.appIso W).hom (curveC.presheaf.map (homOfLE hW1).op sSec) ^ 2) •
            (conormalE.restrict Uopen.ι).presheaf.map W.leTop.op e₀ := by
  have hle : OMA.S_mo_156888.idealPresheafSubmodule (curveIdeal ^ 2) ≤
      OMA.S_mo_156888.idealPresheafSubmodule curveIdeal :=
    fun _ _ hs V h => Ideal.pow_le_self (Nat.succ_ne_zero 1) (hs V h)
  set sub1 := OMA.S_mo_156888.idealPresheafSubmodule curveIdeal
  set sub2 := OMA.S_mo_156888.idealPresheafSubmodule (curveIdeal ^ 2)
  set ιSub := PresheafOfModules.Submodule.homOfLE hle
  set K : P3.PresheafOfModules := Limits.cokernel ιSub
  set Q : P3.Modules := (PresheafOfModules.sheafification (𝟙 P3.ringCatSheaf.obj)).obj K
  have hE : conormalE = (Scheme.Modules.pullback curveIdeal.subschemeι).obj Q := rfl
  let toShK : K ⟶ Q.val :=
    (PresheafOfModules.sheafificationAdjunction (𝟙 P3.ringCatSheaf.obj)).unit.app K
  let adjC := Scheme.Modules.pullbackPushforwardAdjunction curveIdeal.subschemeι
  -- Local sections `q₀ ∈ Γ(Q, D₀)` and `q₁ ∈ Γ(Q, D₁)` from `f0Sec` and `f1Sec`:
  have hf0_mem : f0Sec ∈ sub1.obj (op (stdOpen 0).1) :=
    (idealPresheafSubmodule_affine curveIdeal (stdOpen 0) f0Sec).mpr
      (curveIdeal_stdOpen_zero.symm ▸ Ideal.subset_span (Set.mem_insert _ _))
  have hf1_mem : f1Sec ∈ sub1.obj (op (stdOpen 1).1) :=
    (idealPresheafSubmodule_affine curveIdeal (stdOpen 1) f1Sec).mpr
      (curveIdeal_stdOpen_one.symm ▸ Ideal.subset_span (Set.mem_insert _ _))
  let q₀ : Γ(Q, (stdOpen 0).1) :=
    toShK.app (op (stdOpen 0).1) ((Limits.cokernel.π ιSub).app (op (stdOpen 0).1) ⟨f0Sec, hf0_mem⟩)
  let q₁ : Γ(Q, (stdOpen 1).1) :=
    toShK.app (op (stdOpen 1).1) ((Limits.cokernel.π ιSub).app (op (stdOpen 1).1) ⟨f1Sec, hf1_mem⟩)
  have hq_trans :
      Q.presheaf.map (homOfLE (inf_le_right : (stdOpen 0).1 ⊓ (stdOpen 1).1 ≤ _)).op q₁ =
      (P3.presheaf.map (homOfLE (inf_le_right : (stdOpen 0).1 ⊓ (stdOpen 1).1 ≤ _)).op sP3 ^ 2) •
        Q.presheaf.map (homOfLE (inf_le_left : (stdOpen 0).1 ⊓ (stdOpen 1).1 ≤ _)).op q₀ := by
    have hf_tr : P3.presheaf.map (homOfLE (inf_le_right : (stdOpen 0).1 ⊓ (stdOpen 1).1 ≤ _)).op
        f1Sec =
        P3.presheaf.map (homOfLE inf_le_right).op sP3 ^ 2 *
          P3.presheaf.map (homOfLE inf_le_left).op f0Sec :=
      dehomog_transition 2 1 0 quadricPoly quadricPoly_homog inf_le_right inf_le_left
    let h01 : op (stdOpen 0).1 ⟶ op ((stdOpen 0).1 ⊓ (stdOpen 1).1) := (homOfLE inf_le_left).op
    let h11 : op (stdOpen 1).1 ⟶ op ((stdOpen 0).1 ⊓ (stdOpen 1).1) := (homOfLE inf_le_right).op
    let s2 : P3.ringCatSheaf.obj.obj (op ((stdOpen 0).1 ⊓ (stdOpen 1).1)) :=
      P3.presheaf.map h11 sP3 ^ 2
    have hsub_eq : sub1.toPresheafOfModules.map h11 ⟨f1Sec, hf1_mem⟩ =
        s2 • sub1.toPresheafOfModules.map h01 ⟨f0Sec, hf0_mem⟩ :=
      Subtype.ext hf_tr
    have hnat_toSh : ∀ {A B : P3.Opensᵒᵖ} (g : A ⟶ B) (x : K.obj A),
        Q.presheaf.map g (toShK.app A x) = toShK.app B (K.map g x) := fun g x =>
      (ConcreteCategory.congr_hom (toShK.naturality g) x).symm
    have hnat_pi : ∀ {A B : P3.Opensᵒᵖ} (g : A ⟶ B) (x : sub1.toPresheafOfModules.obj A),
        K.map g ((Limits.cokernel.π ιSub).app A x) =
          (Limits.cokernel.π ιSub).app B (sub1.toPresheafOfModules.map g x) := fun g x =>
      (ConcreteCategory.congr_hom ((Limits.cokernel.π ιSub).naturality g) x).symm
    have hsmul_chain : toShK.app _ ((Limits.cokernel.π ιSub).app _
        (s2 • sub1.toPresheafOfModules.map h01 ⟨f0Sec, hf0_mem⟩)) =
        s2 • toShK.app _ ((Limits.cokernel.π ιSub).app _
          (sub1.toPresheafOfModules.map h01 ⟨f0Sec, hf0_mem⟩)) :=
      (congrArg (toShK.app _) (((Limits.cokernel.π ιSub).app _).hom.map_smul s2 _)).trans
        ((toShK.app _).hom.map_smul s2 _)
    have hrhs_chain : toShK.app _ ((Limits.cokernel.π ιSub).app _
        (sub1.toPresheafOfModules.map h01 ⟨f0Sec, hf0_mem⟩)) =
        Q.presheaf.map h01 q₀ :=
      (congrArg (toShK.app _) (hnat_pi h01 _)).symm.trans (hnat_toSh h01 _).symm
    exact (hnat_toSh h11 _).trans
      ((congrArg (toShK.app _) (hnat_pi h11 _)).trans
        ((congrArg (fun u => toShK.app _ ((Limits.cokernel.π ιSub).app _ u)) hsub_eq).trans
          (hsmul_chain.trans (congrArg (fun z : Q.val.obj _ => s2 • z) hrhs_chain))))
  let e₀_C0 : Γ(conormalE, C0) := (adjC.unit.app Q).app (stdOpen 0).1 q₀
  have htopU : Uopen.ι ''ᵁ (⊤ : Uopen.toScheme.Opens) = C0 := by
    simp [Uopen_eq_C0]
  let e₀ : Γ(conormalE.restrict Uopen.ι, ⊤) :=
    conormalE.presheaf.map (homOfLE htopU.le).op e₀_C0
  let e₁' : Γ(conormalE, C1) := (adjC.unit.app Q).app (stdOpen 1).1 q₁
  let Fpush : P3.Modules :=
    (Scheme.Modules.pushforward curveIdeal.subschemeι).obj (OMA.S_mo_156888.structureModule curveC)
  let D0 : P3.Opens := (stdOpen 0).1
  obtain ⟨Lmap, _, hL_add, hL_nat, hL_smul, hL_kill, hL_one⟩ := exists_glued_first_coord
  let ρD0 : D0.toScheme.ringCatSheaf.obj ⟶ D0.ι.opensFunctor.op ⋙ P3.ringCatSheaf.obj :=
    { app := fun W => (forget₂ CommRingCat RingCat).map (D0.ι.appIso W.unop).inv
      naturality := fun {_ _} f =>
        (forget₂ CommRingCat RingCat).congr_map (Scheme.Hom.appIso_inv_naturality D0.ι f.unop.op) }
  let resPsh : P3.PresheafOfModules ⥤ D0.toScheme.PresheafOfModules :=
    PresheafOfModules.pushforward ρD0
  have hdescW : ∀ (W : D0.toScheme.Opens),
      ∃ d : K.obj (op (D0.ι ''ᵁ W)) ⟶ Fpush.val.obj (op (D0.ι ''ᵁ W)),
        ∀ u : sub1.toPresheafOfModules.obj (op (D0.ι ''ᵁ W)),
          (d ((Limits.cokernel.π ιSub).app (op (D0.ι ''ᵁ W)) u) : Γ(Fpush.restrict D0.ι, W)) =
            Lmap W u := fun W => by
    let fW : sub1.toPresheafOfModules.obj (op (D0.ι ''ᵁ W)) ⟶ Fpush.val.obj (op (D0.ι ''ᵁ W)) :=
      ModuleCat.ofHom (X := sub1.toPresheafOfModules.obj (op (D0.ι ''ᵁ W)))
        (Y := Fpush.val.obj (op (D0.ι ''ᵁ W)))
        { toFun := fun u => (Lmap W u : Fpush.val.obj (op (D0.ι ''ᵁ W)))
          map_add' := hL_add W
          map_smul' := fun c a => hL_smul W c a }
    obtain ⟨d, hd, _⟩ := presheafCokernel_desc ιSub (D0.ι ''ᵁ W) fW (hL_kill W)
    exact ⟨d, fun u => ConcreteCategory.congr_hom hd u⟩
  choose descW hdescW_spec using hdescW
  let αK : resPsh.obj K ⟶ (Fpush.restrict D0.ι).val :=
    PresheafOfModules.homMk
      { app := fun W => (forget₂ _ Ab).map (descW W.unop)
        naturality := fun {W₁ W₂} g => AddCommGrpCat.ext fun z => by
          obtain ⟨x, rfl⟩ := presheafCokernel_π_surjective ιSub (D0.ι ''ᵁ W₁.unop) z
          have hnat_pi : K.map (D0.ι.opensFunctor.map g.unop).op
              ((Limits.cokernel.π ιSub).app (op (D0.ι ''ᵁ W₁.unop)) x) =
              (Limits.cokernel.π ιSub).app (op (D0.ι ''ᵁ W₂.unop))
                (sub1.toPresheafOfModules.map (D0.ι.opensFunctor.map g.unop).op x) :=
            (ConcreteCategory.congr_hom
              ((Limits.cokernel.π ιSub).naturality (D0.ι.opensFunctor.map g.unop).op) x).symm
          exact ((congrArg (descW W₂.unop) hnat_pi).trans (hdescW_spec W₂.unop _)).trans
            ((hL_nat g.unop x).trans
              (congrArg (Fpush.presheaf.map (D0.ι.opensFunctor.map g.unop).op)
                (hdescW_spec W₁.unop x).symm)) }
      (fun W c z => (descW W.unop).hom.map_smul ((D0.ι.appIso W.unop).inv c) z)
  obtain ⟨αQ, hαQ⟩ := lift_sheafification_on_open D0 K Fpush αK
  have hD0_top : D0.ι ''ᵁ (⊤ : D0.toScheme.Opens) = D0 := by simp
  have hαQ1 : (αQ.app ⊤ (Q.presheaf.map (homOfLE hD0_top.le).op q₀) :
      Γ(curveC, curveIdeal.subschemeι ⁻¹ᵁ (D0.ι ''ᵁ ⊤))) =
      (1 : Γ(curveC, curveIdeal.subschemeι ⁻¹ᵁ (D0.ι ''ᵁ ⊤))) := by
    have hnat : Q.presheaf.map (homOfLE hD0_top.le).op q₀ =
        toShK.app (op (D0.ι ''ᵁ ⊤))
          (K.map (homOfLE hD0_top.le).op
            ((Limits.cokernel.π ιSub).app (op D0) ⟨f0Sec, hf0_mem⟩)) :=
      (ConcreteCategory.congr_hom (toShK.naturality (homOfLE hD0_top.le).op)
        ((Limits.cokernel.π ιSub).app (op D0) ⟨f0Sec, hf0_mem⟩)).symm
    have hnat_pi : K.map (homOfLE hD0_top.le).op
        ((Limits.cokernel.π ιSub).app (op D0) ⟨f0Sec, hf0_mem⟩) =
        (Limits.cokernel.π ιSub).app (op (D0.ι ''ᵁ ⊤))
          (sub1.toPresheafOfModules.map (homOfLE hD0_top.le).op ⟨f0Sec, hf0_mem⟩) :=
      (ConcreteCategory.congr_hom
        ((Limits.cokernel.π ιSub).naturality (homOfLE hD0_top.le).op) ⟨f0Sec, hf0_mem⟩).symm
    have hαK_val : (αK.app (op ⊤)
        ((Limits.cokernel.π ιSub).app (op (D0.ι ''ᵁ ⊤))
          (sub1.toPresheafOfModules.map (homOfLE hD0_top.le).op ⟨f0Sec, hf0_mem⟩)) :
        Γ(Fpush.restrict D0.ι, ⊤)) =
        Lmap ⊤ (sub1.toPresheafOfModules.map (homOfLE hD0_top.le).op ⟨f0Sec, hf0_mem⟩) :=
      hdescW_spec ⊤ _
    exact ((congrArg (αQ.app ⊤) hnat).trans ((hαQ ⊤ _).trans
      ((congrArg (αK.app (op ⊤)) hnat_pi).trans hαK_val))).trans
      (hL_one _ fun r hr => ConcreteCategory.congr_hom
        (P3.presheaf.map_comp (homOfLE hD0_top.le).op (homOfLE hr).op).symm f0Sec)
  have _ := hE
  obtain ⟨coord₁, hcoord₁⟩ := exists_coord_from_alphaQ Q q₀ αQ hD0_top hαQ1 htopU
  refine ⟨e₀, e₁', coord₁, hcoord₁, ?_⟩
  · -- Verify `e₁'|_W = sSec² • e₀|_W`!
    intro W hW1
    have hW0 : Uopen.ι ''ᵁ W ≤ C0 := fun _ ⟨u, _, he⟩ => he ▸ Uopen_eq_C0.le u.2
    have hW01 : Uopen.ι ''ᵁ W ≤ C0 ⊓ C1 := le_inf hW0 hW1
    have he1_01 : conormalE.presheaf.map (homOfLE (inf_le_right : C0 ⊓ C1 ≤ C1)).op e₁' =
        (curveC.presheaf.map (homOfLE (inf_le_right : C0 ⊓ C1 ≤ C1)).op sSec ^ 2) •
          conormalE.presheaf.map (homOfLE (inf_le_left : C0 ⊓ C1 ≤ C0)).op e₀_C0 := by
      have hn1 : conormalE.presheaf.map (homOfLE (inf_le_right : C0 ⊓ C1 ≤ C1)).op e₁' =
          (adjC.unit.app Q).app ((stdOpen 0).1 ⊓ (stdOpen 1).1)
            (Q.presheaf.map (homOfLE (inf_le_right : (stdOpen 0).1 ⊓ (stdOpen 1).1 ≤ _)).op q₁) :=
        (psh_nat (adjC.unit.app Q).mapPresheaf
          (homOfLE (inf_le_right : (stdOpen 0).1 ⊓ (stdOpen 1).1 ≤ _)) q₁).symm
      have hn0 : conormalE.presheaf.map (homOfLE (inf_le_left : C0 ⊓ C1 ≤ C0)).op e₀_C0 =
          (adjC.unit.app Q).app ((stdOpen 0).1 ⊓ (stdOpen 1).1)
            (Q.presheaf.map (homOfLE (inf_le_left : (stdOpen 0).1 ⊓ (stdOpen 1).1 ≤ _)).op q₀) :=
        (psh_nat (adjC.unit.app Q).mapPresheaf
          (homOfLE (inf_le_left : (stdOpen 0).1 ⊓ (stdOpen 1).1 ≤ _)) q₀).symm
      have hsm_q : ((adjC.unit.app Q).app ((stdOpen 0).1 ⊓ (stdOpen 1).1)
          (Q.presheaf.map (homOfLE (inf_le_right : (stdOpen 0).1 ⊓ (stdOpen 1).1 ≤ _)).op q₁) :
          Γ(conormalE, C0 ⊓ C1)) =
          (curveC.presheaf.map (homOfLE (inf_le_right : C0 ⊓ C1 ≤ C1)).op sSec ^ 2) •
            conormalE.presheaf.map (homOfLE (inf_le_left : C0 ⊓ C1 ≤ C0)).op e₀_C0 :=
        (congrArg ((adjC.unit.app Q).app _) hq_trans).trans
          ((Scheme.Modules.Hom.app_smul (adjC.unit.app Q) _ _).trans
            (congrArg₂ (fun (r : Γ(curveC, C0 ⊓ C1)) (m : Γ(conormalE, C0 ⊓ C1)) => r • m)
              ((map_pow (curveIdeal.subschemeι.app _).hom _ 2).trans
                (congrArg (· ^ 2) (ConcreteCategory.congr_hom (curveIdeal.subschemeι.naturality
                  (homOfLE (inf_le_right : (stdOpen 0).1 ⊓ (stdOpen 1).1 ≤ _)).op) sP3)))
              hn0.symm))
      exact hn1.trans hsm_q
    have he1_W := congrArg (conormalE.presheaf.map (homOfLE hW01).op) he1_01
    rw [conormalE.map_smul, map_pow] at he1_W
    simp only [← ConcreteCategory.comp_apply, ← conormalE.presheaf.map_comp,
      ← curveC.presheaf.map_comp] at he1_W
    change conormalE.presheaf.map (homOfLE hW1).op e₁' =
      ((Uopen.ι.appIso W).inv ((Uopen.ι.appIso W).hom
        (curveC.presheaf.map (homOfLE hW1).op sSec) ^ 2)) •
        conormalE.presheaf.map (homOfLE (hW0.trans htopU.ge)).op
          (conormalE.presheaf.map (homOfLE htopU.le).op e₀_C0)
    rw [map_pow, Iso.hom_inv_id_apply, ← ConcreteCategory.comp_apply,
      ← conormalE.presheaf.map_comp]
    exact he1_W

/-! ### Section 6: Sheaf property of `sheafHomPresheaf`, cokernel gluing, and `OMA.disproof` -/

private theorem sheafHomPresheaf_isSheaf {Y : Scheme} (M N : Y.Modules) :
    TopCat.Presheaf.IsSheaf (OMA.S_mo_156888.sheafHomPresheaf M N).presheaf := by
  let P := (OMA.S_mo_156888.sheafHomPresheaf M N).presheaf
  rw [TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing]
  intro ι U s hs
  -- For any `W ≤ ⨆ i, U i` and `m : Γ(M, W)`, glue `s i` on `{W ⊓ U i}` in the sheaf `N`!
  have hglueW : ∀ (W : Y.Opens) (hW : W ≤ ⨆ i, U i) (m : Γ(M, W)),
      ∃! t : Γ(N, W), ∀ i : ι,
        N.presheaf.map (homOfLE (inf_le_left : W ⊓ U i ≤ W)).op t =
          (s i).app (W ⊓ U i) inf_le_right
            (M.presheaf.map (homOfLE (inf_le_left : W ⊓ U i ≤ W)).op m) := fun W hW m => by
    have hcov : (⨆ i : ι, W ⊓ U i) = W := by
      ext x; simp only [Opens.mem_iSup, SetLike.mem_coe]
      exact ⟨fun ⟨_, hx, _⟩ => hx, fun hx => by
        obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (hW hx); exact ⟨i, hx, hi⟩⟩
    let tf : ∀ i : ι, Γ(N, W ⊓ U i) := fun i =>
      (s i).app (W ⊓ U i) inf_le_right (M.presheaf.map (homOfLE inf_le_left).op m)
    have hcompat : ∀ i j : ι,
        N.presheaf.map (homOfLE (inf_le_left : (W ⊓ U i) ⊓ (W ⊓ U j) ≤ W ⊓ U i)).op (tf i) =
        N.presheaf.map (homOfLE (inf_le_right : (W ⊓ U i) ⊓ (W ⊓ U j) ≤ W ⊓ U j)).op (tf j) :=
      fun i j => by
        simp only [tf, ← (s i).naturality, ← (s j).naturality,
          ← ConcreteCategory.comp_apply, ← M.presheaf.map_comp]
        have hij := hs i j
        have happ : ((s i).res (inf_le_left : U i ⊓ U j ≤ U i)).app ((W ⊓ U i) ⊓ (W ⊓ U j))
            (fun _ h => ⟨h.1.2, h.2.2⟩) =
            ((s j).res (inf_le_right : U i ⊓ U j ≤ U j)).app ((W ⊓ U i) ⊓ (W ⊓ U j))
            (fun _ h => ⟨h.1.2, h.2.2⟩) :=
          congrFun (congrFun (congrArg OMA.S_mo_156888.LocalModuleHom.app hij) _) _
        exact DFunLike.congr_fun happ _
    exact TopCat.Sheaf.existsUnique_gluing' ⟨N.presheaf, N.isSheaf⟩
      (fun i => W ⊓ U i) W (fun _ => homOfLE inf_le_left)
      (by rw [hcov]) tf hcompat
  let φ : OMA.S_mo_156888.LocalModuleHom M N (⨆ i, U i) :=
    { app := fun W hW =>
        { toFun := fun m => (hglueW W hW m).choose
          map_add' := fun a b => ((hglueW W hW (a + b)).choose_spec.2
            ((hglueW W hW a).choose + (hglueW W hW b).choose) fun i => by
              rw [map_add, (hglueW W hW a).choose_spec.1 i, (hglueW W hW b).choose_spec.1 i,
                ← ((s i).app (W ⊓ U i) inf_le_right).map_add, ← map_add]).symm
          map_smul' := fun r a => ((hglueW W hW (r • a)).choose_spec.2
            (r • (hglueW W hW a).choose) fun i => by
              rw [N.map_smul, (hglueW W hW a).choose_spec.1 i, M.map_smul,
                LinearMap.map_smul]).symm }
      naturality := fun {W₁ W₂} h₁ h₂ m =>
        ((hglueW W₂ (h₂.trans h₁) _).choose_spec.2
          (N.presheaf.map (homOfLE h₂).op (hglueW W₁ h₁ m).choose) fun i => by
            have hle : W₂ ⊓ U i ≤ W₁ ⊓ U i := inf_le_inf_right (U i) h₂
            rw [← ConcreteCategory.comp_apply, ← N.presheaf.map_comp,
              show (homOfLE h₂).op ≫ (homOfLE (inf_le_left : W₂ ⊓ U i ≤ W₂)).op =
                (homOfLE (inf_le_left : W₁ ⊓ U i ≤ W₁)).op ≫ (homOfLE hle).op from
                Subsingleton.elim _ _,
              N.presheaf.map_comp, ConcreteCategory.comp_apply,
              (hglueW W₁ h₁ m).choose_spec.1 i, ← (s i).naturality,
              ← ConcreteCategory.comp_apply, ← M.presheaf.map_comp,
              show (homOfLE (inf_le_left : W₁ ⊓ U i ≤ W₁)).op ≫ (homOfLE hle).op =
                (homOfLE h₂).op ≫ (homOfLE (inf_le_left : W₂ ⊓ U i ≤ W₂)).op from
                Subsingleton.elim _ _,
              M.presheaf.map_comp, ConcreteCategory.comp_apply]).symm }
  refine ⟨φ, fun i => ?_, fun ψ hψ => ?_⟩
  · apply (OMA.S_mo_156888.localModuleHomEquiv M N (U i)).injective
    apply Subtype.ext; ext W hW m
    have hWi : W ⊓ U i = W := inf_eq_left.mpr hW
    have h1 := (hglueW W (hW.trans (le_iSup U i)) m).choose_spec.1 i
    have h2 := congrArg (N.presheaf.map (homOfLE hWi.ge).op) h1
    simp only [← ConcreteCategory.comp_apply, ← N.presheaf.map_comp,
      show (homOfLE (inf_le_left : W ⊓ U i ≤ W)).op ≫ (homOfLE hWi.ge).op = 𝟙 (op W) from
        Subsingleton.elim _ _,
      N.presheaf.map_id, ConcreteCategory.id_apply, ← (s i).naturality,
      ← M.presheaf.map_comp, M.presheaf.map_id] at h2
    exact h2
  · apply (OMA.S_mo_156888.localModuleHomEquiv M N (⨆ i, U i)).injective
    apply Subtype.ext; ext W hW m
    refine (hglueW W hW m).choose_spec.2 (ψ.app W hW m) fun i => ?_
    rw [← ψ.naturality hW inf_le_left m]
    have hi := congrFun (congrFun (congrArg OMA.S_mo_156888.LocalModuleHom.app (hψ i)) (W ⊓ U i))
      inf_le_right
    exact DFunLike.congr_fun hi _

private theorem toSheafify_sheafHom_bijective {Y : Scheme} (M N : Y.Modules) (V : Y.Opens) :
    Function.Bijective
      (((PresheafOfModules.sheafificationAdjunction (𝟙 Y.ringCatSheaf.obj)).unit.app
        (OMA.S_mo_156888.sheafHomPresheaf M N)).app (op V)) := by
  have _ : IsIso (CategoryTheory.toSheafify (Opens.grothendieckTopology Y.carrier)
      (OMA.S_mo_156888.sheafHomPresheaf M N).presheaf) :=
    CategoryTheory.isIso_toSheafify _ (sheafHomPresheaf_isSheaf M N)
  have _ : IsIso ((CategoryTheory.toSheafify (Opens.grothendieckTopology Y.carrier)
      (OMA.S_mo_156888.sheafHomPresheaf M N).presheaf).app (op V)) := inferInstance
  exact (ConcreteCategory.bijective_of_isIso
    ((CategoryTheory.toSheafify (Opens.grothendieckTopology Y.carrier)
      (OMA.S_mo_156888.sheafHomPresheaf M N).presheaf).app (op V)))

private theorem restrictionHom_apply {C : Scheme} (U : C.Opens) (E : C.Modules) (V : C.Opens)
    (φ : OMA.S_mo_156888.LocalModuleHom E (OMA.S_mo_156888.extByZeroModule U) V) :
    (OMA.S_mo_156888.restrictionHom U E).app V
      (((PresheafOfModules.sheafificationAdjunction (𝟙 C.ringCatSheaf.obj)).unit.app
        (OMA.S_mo_156888.sheafHomPresheaf E (OMA.S_mo_156888.extByZeroModule U))).app (op V) φ) =
      (((PresheafOfModules.sheafificationAdjunction (𝟙 U.toScheme.ringCatSheaf.obj)).unit.app
        (OMA.S_mo_156888.sheafHomPresheaf (E.restrict U.ι)
          (OMA.S_mo_156888.structureModule U.toScheme))).app (op (U.ι ⁻¹ᵁ V)))
        (OMA.S_mo_156888.restrictLocalHom U E V φ) := by
  let adj := PresheafOfModules.sheafificationAdjunction (𝟙 C.ringCatSheaf.obj)
  let P₁ := OMA.S_mo_156888.sheafHomPresheaf E (OMA.S_mo_156888.extByZeroModule U)
  let S₂ := OMA.S_mo_156888.sheafHom (E.restrict U.ι)
    (OMA.S_mo_156888.structureModule U.toScheme)
  let F₂ := (Scheme.Modules.pushforward U.ι).obj S₂
  have h1 : ∀ α : P₁ ⟶ F₂.val,
      adj.unit.app P₁ ≫ ((adj.homEquiv P₁ F₂).symm α).val = α := fun α =>
    (Adjunction.homEquiv_unit adj P₁ F₂ _).symm.trans ((adj.homEquiv P₁ F₂).apply_symm_apply α)
  exact ConcreteCategory.congr_hom
    ((PresheafOfModules.evaluation _ (op V)).congr_map (h1 _)) φ

private theorem presheafCokernel_zero_of_cokernel_zero {Y : Scheme.{0}} {M N : Y.Modules}
    (f : M ⟶ N) {W : Y.Opens} {p : Y} (hpW : p ∈ W) (y : Γ(N, W))
    (hy : (Limits.cokernel.π f).app W y = 0) :
    ∃ (V : Y.Opens) (hV : V ≤ W), p ∈ V ∧
      (Limits.cokernel.π f.val).app (op V) (N.val.map (homOfLE hV).op y) = 0 := by
  let J := Opens.grothendieckTopology Y.carrier
  let adj := PresheafOfModules.sheafificationAdjunction (𝟙 Y.ringCatSheaf.obj)
  let Kpsh : Y.PresheafOfModules := Limits.cokernel f.val
  let Kmod : Y.Modules := (PresheafOfModules.sheafification (𝟙 Y.ringCatSheaf.obj)).obj Kpsh
  let πMod : N ⟶ Kmod := { val := Limits.cokernel.π f.val ≫ adj.unit.app Kpsh }
  have hπ_zero : f ≫ πMod = 0 := SheafOfModules.Hom.ext (by
    change f.val ≫ Limits.cokernel.π f.val ≫ adj.unit.app Kpsh = 0
    rw [← Category.assoc, Limits.cokernel.condition, Limits.zero_comp])
  have htz0 : (CategoryTheory.toSheafify J Kpsh.presheaf).app (op W)
      ((Limits.cokernel.π f.val).app (op W) y) = 0 := by
    have h : (Limits.cokernel.π f ≫ Limits.cokernel.desc f πMod hπ_zero).app W y = 0 := by
      rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, hy, map_zero]
    rwa [Limits.cokernel.π_desc] at h
  obtain ⟨V, g, hg, hpV⟩ := (Presheaf.equalizerSieve_mem J
    (CategoryTheory.toSheafify J Kpsh.presheaf) ((Limits.cokernel.π f.val).app (op W) y) 0
    (by rwa [map_zero])) p hpW
  have hV : V ≤ W := leOfHom g
  have hn : (Limits.cokernel.π f.val).app (op V) (N.val.map (homOfLE hV).op y) =
      Kpsh.presheaf.map (homOfLE hV).op ((Limits.cokernel.π f.val).app (op W) y) :=
    ConcreteCategory.congr_hom ((Limits.cokernel.π f.val).naturality (homOfLE hV).op) y
  have hg' : Kpsh.presheaf.map (homOfLE hV).op ((Limits.cokernel.π f.val).app (op W) y) =
      Kpsh.presheaf.map (homOfLE hV).op 0 :=
    (show homOfLE hV = g from Subsingleton.elim _ _) ▸ hg
  exact ⟨V, hV, hpV, hn.trans (hg'.trans (map_zero (Kpsh.presheaf.map (homOfLE hV).op).hom))⟩

/-- Local exactness of `M ⟶ N ⟶ cokernel f` in `Y.Modules`: if `(cokernel.π f).app W y = 0` and
`p ∈ W`, then on some open neighborhood `V ≤ W` of `p`, `y|_V` lies in the image of `f.app V`. -/
private theorem cokernel_pi_zero_exists_local {Y : Scheme.{0}} {M N : Y.Modules} (f : M ⟶ N)
    {W : Y.Opens} {p : Y} (hpW : p ∈ W) (y : Γ(N, W))
    (hy : (Limits.cokernel.π f).app W y = 0) :
    ∃ (V : Y.Opens) (hV : V ≤ W), p ∈ V ∧
      ∃ x : Γ(M, V), f.app V x = N.presheaf.map (homOfLE hV).op y := by
  have hex := @presheafCokernel_zero_of_cokernel_zero Y M N f W p hpW y hy
  rcases hex with ⟨V, hV, hpV, hπVz⟩
  let yV : N.val.obj (op V) := N.val.map (homOfLE hV).op y
  let qMap : N.val.obj (op V) →ₗ[Y.ringCatSheaf.obj.obj (op V)]
      (N.val.obj (op V) ⧸ LinearMap.range (f.val.app (op V)).hom) :=
    Submodule.mkQ _
  obtain ⟨dQ, hfac, _⟩ := presheafCokernel_desc f.val V (ModuleCat.ofHom qMap)
    (fun m => (Submodule.Quotient.mk_eq_zero
      (LinearMap.range (f.val.app (op V)).hom)).mpr ⟨m, rfl⟩)
  have hq0 : qMap yV = 0 := by
    have h1 := ConcreteCategory.congr_hom hfac yV
    exact h1.symm.trans ((congrArg dQ hπVz).trans (map_zero _))
  obtain ⟨x₀, hx₀⟩ := (Submodule.Quotient.mk_eq_zero _).mp hq0
  exact ⟨V, hV, hpV, x₀, hx₀⟩

/-- On `U ⊓ C₁`, every local morphism `ψ : LocalModuleHom (E|_U) 𝒪_U (U.ι ⁻¹ᵁ C₁)` restricts into
the image of `restrictionHom U E`, hence maps to `0` in `cokernel (restrictionHom U E)`. -/
private theorem openImmersion_res_eq_appIso_inv {W : curveC.Opens}
    (h : Uopen.ι ''ᵁ (Uopen.ι ⁻¹ᵁ W) ≤ W) (r : Γ(curveC, W)) :
    curveC.presheaf.map (homOfLE h).op r =
      (Uopen.ι.appIso (Uopen.ι ⁻¹ᵁ W)).inv (Uopen.ι.app W r) := by
  apply (Uopen.ι.appIso (Uopen.ι ⁻¹ᵁ W)).commRingCatIsoToRingEquiv.injective
  change (Uopen.ι.appIso (Uopen.ι ⁻¹ᵁ W)).hom _ =
    (Uopen.ι.appIso (Uopen.ι ⁻¹ᵁ W)).hom ((Uopen.ι.appIso (Uopen.ι ⁻¹ᵁ W)).inv _)
  rw [Iso.inv_hom_id_apply, Scheme.Hom.appIso_hom']
  have hnatr : Uopen.ι.app (Uopen.ι ''ᵁ Uopen.ι ⁻¹ᵁ W)
      (curveC.presheaf.map (homOfLE h).op r) =
      Uopen.toScheme.presheaf.map ((Opens.map Uopen.ι.base).map (homOfLE h)).op
        (Uopen.ι.app W r) :=
    (RingHom.ext_iff.mp (CommRingCat.hom_ext_iff.mp (Uopen.ι.naturality (homOfLE h).op)) r).symm
  change Uopen.toScheme.presheaf.map _ (Uopen.ι.app _ (curveC.presheaf.map (homOfLE h).op r)) = _
  rw [hnatr, ← CommRingCat.comp_apply, ← Uopen.toScheme.presheaf.map_comp,
    show ((Opens.map Uopen.ι.base).map (homOfLE h)).op ≫ _ = 𝟙 _ from Subsingleton.elim _ _,
    Uopen.toScheme.presheaf.map_id]; rfl

/-- Construct the local extension `LocalModuleHom conormalE (extByZeroModule U) (U ⊓ C₁)` of any
local morphism `ψ : LocalModuleHom (E|_U) 𝒪_U (U.ι ⁻¹ᵁ C₁)` and verify it restricts back to `ψ`. -/
private theorem exists_overlap_localHom
    (ψ : OMA.S_mo_156888.LocalModuleHom (conormalE.restrict Uopen.ι)
      (OMA.S_mo_156888.structureModule Uopen.toScheme) (Uopen.ι ⁻¹ᵁ C1)) :
    ∃ φ_ov : OMA.S_mo_156888.LocalModuleHom conormalE
        (OMA.S_mo_156888.extByZeroModule Uopen) (Uopen ⊓ C1),
      OMA.S_mo_156888.restrictLocalHom Uopen conormalE (Uopen ⊓ C1) φ_ov =
        ψ.res (fun _ hu => hu.2 : Uopen.ι ⁻¹ᵁ (Uopen ⊓ C1) ≤ Uopen.ι ⁻¹ᵁ C1) := by
  let liftExt : ∀ (W : curveC.Opens), W ≤ Uopen →
      Γ(OMA.S_mo_156888.structureModule Uopen.toScheme, Uopen.ι ⁻¹ᵁ W) →
        Γ(OMA.S_mo_156888.extByZeroModule Uopen, W) :=
    fun W hW => Function.surjInv (extByZeroInclusion_bijective_of_le hW).2
  have hlift_spec : ∀ (W : curveC.Opens) (hW : W ≤ Uopen)
      (y : Γ(OMA.S_mo_156888.structureModule Uopen.toScheme, Uopen.ι ⁻¹ᵁ W)),
      (OMA.S_mo_156888.extByZeroInclusion Uopen).app W (liftExt W hW y) = y :=
    fun W hW y => Function.surjInv_eq (extByZeroInclusion_bijective_of_le hW).2 y
  let ψ_res := ψ.res (fun _ hu => hu.2 : Uopen.ι ⁻¹ᵁ (Uopen ⊓ C1) ≤ Uopen.ι ⁻¹ᵁ C1)
  have himg_le : ∀ W : curveC.Opens, Uopen.ι ''ᵁ (Uopen.ι ⁻¹ᵁ W) ≤ W := Uopen.ι.image_preimage_le
  have himg_ge : ∀ (W : curveC.Opens), W ≤ Uopen → W ≤ Uopen.ι ''ᵁ (Uopen.ι ⁻¹ᵁ W) :=
    fun _ hWU q hq => ⟨⟨q, hWU hq⟩, hq, rfl⟩
  let toRestr : ∀ (W : curveC.Opens),
      Γ(conormalE, W) → Γ(conormalE.restrict Uopen.ι, Uopen.ι ⁻¹ᵁ W) :=
    fun W m => conormalE.presheaf.map (homOfLE (himg_le W)).op m
  refine ⟨{
    app := fun W hW =>
      let hWU : W ≤ Uopen := hW.trans inf_le_left
      let hWpre : Uopen.ι ⁻¹ᵁ W ≤ Uopen.ι ⁻¹ᵁ (Uopen ⊓ C1) := fun _ hu => hW hu
      { toFun := fun m => liftExt W hWU (ψ_res.app (Uopen.ι ⁻¹ᵁ W) hWpre (toRestr W m))
        map_add' := fun a b => (extByZeroInclusion_bijective_of_le hWU).1 (by
          have hadd : toRestr W (a + b) = toRestr W a + toRestr W b :=
            map_add (conormalE.presheaf.map (homOfLE (himg_le W)).op).hom a b
          rw [map_add, hlift_spec W hWU, hlift_spec W hWU, hlift_spec W hWU, hadd, map_add]; rfl)
        map_smul' := fun r a => (extByZeroInclusion_bijective_of_le hWU).1 (by
          have hsm : toRestr W (r • a) = (Uopen.ι.app W r) • toRestr W a := by
            have h1 : conormalE.presheaf.map (homOfLE (himg_le W)).op (r • a) =
                curveC.presheaf.map (homOfLE (himg_le W)).op r •
                  conormalE.presheaf.map (homOfLE (himg_le W)).op a :=
              conormalE.map_smul (homOfLE (himg_le W)) r a
            rw [openImmersion_res_eq_appIso_inv (himg_le W) r] at h1; exact h1
          rw [Scheme.Modules.Hom.app_smul, hlift_spec W hWU, hlift_spec W hWU, hsm]
          exact (ψ_res.app (Uopen.ι ⁻¹ᵁ W) hWpre).map_smul (Uopen.ι.app W r) _) }
    naturality := fun {W₁ W₂} h₁ h₂ m =>
      (extByZeroInclusion_bijective_of_le ((h₂.trans h₁).trans inf_le_left)).1 (by
        have hW₁ : W₁ ≤ Uopen := h₁.trans inf_le_left
        have hW₂ : W₂ ≤ Uopen := h₂.trans hW₁
        let y₁ := ψ_res.app (Uopen.ι ⁻¹ᵁ W₁) (fun _ hu => h₁ hu) (toRestr W₁ m)
        let y₂ := ψ_res.app (Uopen.ι ⁻¹ᵁ W₂) (fun _ hu => h₁ (h₂ hu))
          (toRestr W₂ (conormalE.presheaf.map (homOfLE h₂).op m))
        have hnat := ConcreteCategory.congr_hom
          ((OMA.S_mo_156888.extByZeroInclusion Uopen).mapPresheaf.naturality (homOfLE h₂).op)
          (liftExt W₁ hW₁ y₁)
        have h2' : toRestr W₂ (conormalE.presheaf.map (homOfLE h₂).op m) =
            (conormalE.restrict Uopen.ι).presheaf.map
              (homOfLE (fun _ hu => h₂ hu : Uopen.ι ⁻¹ᵁ W₂ ≤ Uopen.ι ⁻¹ᵁ W₁)).op
              (toRestr W₁ m) :=
          (ConcreteCategory.congr_hom
            (conormalE.presheaf.map_comp (homOfLE h₂).op (homOfLE (himg_le W₂)).op) m).symm.trans
            (ConcreteCategory.congr_hom
              (conormalE.presheaf.map_comp (homOfLE (himg_le W₁)).op
                (homOfLE (Scheme.Hom.image_mono Uopen.ι (fun _ hu => h₂ hu))).op) m)
        have h3' : y₂ = Uopen.toScheme.presheaf.map
            (homOfLE (fun _ hu => h₂ hu : Uopen.ι ⁻¹ᵁ W₂ ≤ Uopen.ι ⁻¹ᵁ W₁)).op y₁ :=
          (congrArg (ψ_res.app (Uopen.ι ⁻¹ᵁ W₂) _) h2').trans
            (ψ_res.naturality (fun _ hu => h₁ hu) (fun _ hu => h₂ hu) (toRestr W₁ m))
        exact (hlift_spec W₂ hW₂ y₂).trans (h3'.trans
          ((congrArg (Uopen.toScheme.presheaf.map _) (hlift_spec W₁ hW₁ y₁).symm).trans
            hnat.symm))) }, ?_⟩
  apply (OMA.S_mo_156888.localModuleHomEquiv _ _ _).injective
  apply Subtype.ext; ext W hW m
  have hWU : Uopen.ι ''ᵁ W ≤ Uopen := fun _ h => by obtain ⟨u, _, rfl⟩ := h; exact u.2
  have _ := himg_ge
  refine (congrArg (Uopen.toScheme.presheaf.map _) (hlift_spec (Uopen.ι ''ᵁ W) hWU _)).trans ?_
  refine (ψ_res.naturality _ _ _).symm.trans (congrArg (ψ_res.app W hW) ?_)
  exact (ConcreteCategory.congr_hom (conormalE.presheaf.map_comp _ _) m).symm.trans
    (ConcreteCategory.congr_hom (conormalE.presheaf.map_id (op (Uopen.ι ''ᵁ W))) m)

private theorem overlap_cokernel_zero
    (ψ : OMA.S_mo_156888.LocalModuleHom (conormalE.restrict Uopen.ι)
      (OMA.S_mo_156888.structureModule Uopen.toScheme) (Uopen.ι ⁻¹ᵁ C1)) :
    (Limits.cokernel.π (OMA.S_mo_156888.restrictionHom Uopen conormalE)).app (Uopen ⊓ C1)
      (((Scheme.Modules.pushforward Uopen.ι).obj
          (OMA.S_mo_156888.sheafHom (conormalE.restrict Uopen.ι)
            (OMA.S_mo_156888.structureModule Uopen.toScheme))).presheaf.map
        (homOfLE (inf_le_right : Uopen ⊓ C1 ≤ C1)).op
        (((PresheafOfModules.sheafificationAdjunction
            (𝟙 Uopen.toScheme.ringCatSheaf.obj)).unit.app
          (OMA.S_mo_156888.sheafHomPresheaf (conormalE.restrict Uopen.ι)
            (OMA.S_mo_156888.structureModule Uopen.toScheme))).app
          (op (Uopen.ι ⁻¹ᵁ C1)) ψ)) = 0 := by
  obtain ⟨φ_ov, hrest⟩ := exists_overlap_localHom ψ
  let π := OMA.S_mo_156888.restrictionHom Uopen conormalE
  let S₂ := OMA.S_mo_156888.sheafHom (conormalE.restrict Uopen.ι)
    (OMA.S_mo_156888.structureModule Uopen.toScheme)
  let toSh₂ :=
    (PresheafOfModules.sheafificationAdjunction (𝟙 Uopen.toScheme.ringCatSheaf.obj)).unit.app
      (OMA.S_mo_156888.sheafHomPresheaf (conormalE.restrict Uopen.ι)
        (OMA.S_mo_156888.structureModule Uopen.toScheme))
  let x₁ := ((PresheafOfModules.sheafificationAdjunction (𝟙 curveC.ringCatSheaf.obj)).unit.app
    (OMA.S_mo_156888.sheafHomPresheaf conormalE (OMA.S_mo_156888.extByZeroModule Uopen))).app
    (op (Uopen ⊓ C1)) φ_ov
  let gU := ((Opens.map Uopen.ι.base).map (homOfLE (inf_le_right : Uopen ⊓ C1 ≤ C1))).op
  have hpi : π.app (Uopen ⊓ C1) x₁ = S₂.presheaf.map gU (toSh₂.app (op (Uopen.ι ⁻¹ᵁ C1)) ψ) := by
    have hr := restrictionHom_apply Uopen conormalE (Uopen ⊓ C1) φ_ov
    rw [hrest] at hr
    exact hr.trans (ConcreteCategory.congr_hom (toSh₂.naturality gU) ψ)
  change (Limits.cokernel.π π).app (Uopen ⊓ C1)
    (S₂.presheaf.map gU (toSh₂.app (op (Uopen.ι ⁻¹ᵁ C1)) ψ)) = 0
  rw [← hpi]
  change (π ≫ Limits.cokernel.π π).app (Uopen ⊓ C1) x₁ = 0
  rw [Limits.cokernel.condition]; rfl

/-- Given a sheaf section on `C₁` vanishing on `U ⊓ C₁`, glue it with `0` on `U` to a global
section on `C = U ⊔ C₁` restricting back to the given section on `C₁`. -/
private theorem glue_with_zero_on_U (K : curveC.Modules) (s₁ : Γ(K, C1))
    (hov : K.presheaf.map (homOfLE (inf_le_right : Uopen ⊓ C1 ≤ C1)).op s₁ = 0) :
    ∃ γ : Γ(K, ⊤), K.presheaf.map C1.leTop.op γ = s₁ := by
  let Ucov : Bool → curveC.Opens := fun b => if b then C1 else Uopen
  have hUcov : (⨆ b : Bool, Ucov b) = ⊤ := by
    refine top_unique fun x _ => ?_
    have hx : x ∈ C0 ⊔ C1 := by rw [C0_sup_C1]; trivial
    rcases hx with h0 | h1
    · have h0' : x ∈ Uopen := Uopen_eq_C0.symm ▸ h0
      exact Opens.mem_iSup.mpr ⟨false, h0'⟩
    · exact Opens.mem_iSup.mpr ⟨true, h1⟩
  let scov : ∀ b : Bool, Γ(K, Ucov b) := fun b =>
    match b with
    | false => 0
    | true => s₁
  have hscov : ∀ b₁ b₂ : Bool,
      K.presheaf.map (homOfLE (inf_le_left : Ucov b₁ ⊓ Ucov b₂ ≤ Ucov b₁)).op (scov b₁) =
      K.presheaf.map (homOfLE (inf_le_right : Ucov b₁ ⊓ Ucov b₂ ≤ Ucov b₂)).op (scov b₂) := by
    intro b₁ b₂
    cases b₁ <;> cases b₂
    · simp [scov]
    · dsimp only [scov, Ucov]; rw [map_zero]; exact hov.symm
    · dsimp only [scov, Ucov]; rw [map_zero]
      have heq : C1 ⊓ Uopen ≤ Uopen ⊓ C1 := (inf_comm C1 Uopen).le
      have h1 : K.presheaf.map (homOfLE (inf_le_left : C1 ⊓ Uopen ≤ C1)).op s₁ =
          K.presheaf.map (homOfLE heq).op
            (K.presheaf.map (homOfLE (inf_le_right : Uopen ⊓ C1 ≤ C1)).op s₁) := by
        rw [← ConcreteCategory.comp_apply, ← K.presheaf.map_comp]; rfl
      rw [h1, hov, map_zero]
    · rfl
  obtain ⟨γ, hγ, _⟩ := TopCat.Sheaf.existsUnique_gluing'
    ⟨K.presheaf, K.isSheaf⟩ Ucov ⊤ (fun _ => homOfLE le_top) (by rw [hUcov]) scov hscov
  exact ⟨γ, hγ true⟩

/-- From assumed surjectivity of `(cokernel.π (restrictionHom U E)).app ⊤` and any local morphism
`ψ : LocalModuleHom (E|_U) 𝒪_U (U.ι ⁻¹ᵁ C₁)`, extract a global morphism
`Φ₀ : LocalModuleHom (E|_U) 𝒪_U (U.ι ⁻¹ᵁ ⊤)`, an open neighborhood `V₁ ≤ C₁` of `pPt`, and a
local lift `η₀ : LocalModuleHom E (extByZeroModule U) V₁` matching `Φ₀ - ψ` on `U.ι ⁻¹ᵁ V₁`. -/
private theorem exists_local_lift_near_pPt
    (hsurj : Function.Surjective
      ((Limits.cokernel.π (OMA.S_mo_156888.restrictionHom Uopen conormalE)).app ⊤))
    (ψ : OMA.S_mo_156888.LocalModuleHom (conormalE.restrict Uopen.ι)
      (OMA.S_mo_156888.structureModule Uopen.toScheme) (Uopen.ι ⁻¹ᵁ C1)) :
    ∃ (Φ₀ : OMA.S_mo_156888.LocalModuleHom (conormalE.restrict Uopen.ι)
        (OMA.S_mo_156888.structureModule Uopen.toScheme) (Uopen.ι ⁻¹ᵁ ⊤))
      (V₁ : curveC.Opens) (hV₁ : V₁ ≤ C1) (_ : pPt ∈ V₁)
      (η₀ : OMA.S_mo_156888.LocalModuleHom conormalE
        (OMA.S_mo_156888.extByZeroModule Uopen) V₁),
      OMA.S_mo_156888.restrictLocalHom Uopen conormalE V₁ η₀ =
        Φ₀.res (fun _ _ => trivial : Uopen.ι ⁻¹ᵁ V₁ ≤ Uopen.ι ⁻¹ᵁ ⊤) -
          ψ.res (fun _ hu => hV₁ hu : Uopen.ι ⁻¹ᵁ V₁ ≤ Uopen.ι ⁻¹ᵁ C1) := by
  let π := OMA.S_mo_156888.restrictionHom Uopen conormalE
  let S₂ := OMA.S_mo_156888.sheafHom (conormalE.restrict Uopen.ι)
    (OMA.S_mo_156888.structureModule Uopen.toScheme)
  let F₂ := (Scheme.Modules.pushforward Uopen.ι).obj S₂
  let cπ := Limits.cokernel.π π
  let toSh₂ :=
    (PresheafOfModules.sheafificationAdjunction (𝟙 Uopen.toScheme.ringCatSheaf.obj)).unit.app
      (OMA.S_mo_156888.sheafHomPresheaf (conormalE.restrict Uopen.ι)
        (OMA.S_mo_156888.structureModule Uopen.toScheme))
  let ψ' : Γ(F₂, C1) := toSh₂.app (op (Uopen.ι ⁻¹ᵁ C1)) ψ
  have hov : (Limits.cokernel π).presheaf.map (homOfLE (inf_le_right : Uopen ⊓ C1 ≤ C1)).op
      (cπ.app C1 ψ') = 0 := by
    have hn : (Limits.cokernel π).presheaf.map (homOfLE (inf_le_right : Uopen ⊓ C1 ≤ C1)).op
        (cπ.app C1 ψ') =
        cπ.app (Uopen ⊓ C1)
          (F₂.presheaf.map (homOfLE (inf_le_right : Uopen ⊓ C1 ≤ C1)).op ψ') :=
      (ConcreteCategory.congr_hom
        (cπ.mapPresheaf.naturality (homOfLE (inf_le_right : Uopen ⊓ C1 ≤ C1)).op) ψ').symm
    exact hn.trans (overlap_cokernel_zero ψ)
  obtain ⟨γ, hγ1⟩ := glue_with_zero_on_U (Limits.cokernel π) (cπ.app C1 ψ') hov
  obtain ⟨Φ, hΦ⟩ := hsurj γ
  obtain ⟨Φ₀, hΦ₀⟩ := (toSheafify_sheafHom_bijective (conormalE.restrict Uopen.ι)
    (OMA.S_mo_156888.structureModule Uopen.toScheme) (Uopen.ι ⁻¹ᵁ ⊤)).2 Φ
  have hdiff0 : cπ.app C1 (F₂.presheaf.map C1.leTop.op Φ - ψ') = 0 := by
    rw [map_sub]
    have hn := ConcreteCategory.congr_hom (cπ.mapPresheaf.naturality C1.leTop.op) Φ
    change cπ.app C1 (F₂.presheaf.map C1.leTop.op Φ) =
      (Limits.cokernel π).presheaf.map C1.leTop.op (cπ.app ⊤ Φ) at hn
    rw [hn, hΦ, hγ1, sub_self]
  obtain ⟨V₁, hV₁, hpV₁, η₁, hη₁⟩ := cokernel_pi_zero_exists_local π pPt_mem_C1 _ hdiff0
  obtain ⟨η₀, hη₀⟩ := (toSheafify_sheafHom_bijective conormalE
    (OMA.S_mo_156888.extByZeroModule Uopen) V₁).2 η₁
  have hη₁' : ((PresheafOfModules.sheafificationAdjunction
        (𝟙 Uopen.toScheme.ringCatSheaf.obj)).unit.app
      (OMA.S_mo_156888.sheafHomPresheaf (conormalE.restrict Uopen.ι)
        (OMA.S_mo_156888.structureModule Uopen.toScheme))).app (op (Uopen.ι ⁻¹ᵁ V₁))
      (OMA.S_mo_156888.restrictLocalHom Uopen conormalE V₁ η₀) =
      F₂.presheaf.map (homOfLE hV₁).op (F₂.presheaf.map C1.leTop.op Φ - ψ') :=
    (restrictionHom_apply Uopen conormalE V₁ η₀).symm.trans (hη₀ ▸ hη₁)
  have hrhs_sh : F₂.presheaf.map (homOfLE hV₁).op (F₂.presheaf.map C1.leTop.op Φ - ψ') =
      toSh₂.app (op (Uopen.ι ⁻¹ᵁ V₁))
        (Φ₀.res (fun _ _ => trivial : Uopen.ι ⁻¹ᵁ V₁ ≤ Uopen.ι ⁻¹ᵁ ⊤) -
          ψ.res (fun _ hu => hV₁ hu : Uopen.ι ⁻¹ᵁ V₁ ≤ Uopen.ι ⁻¹ᵁ C1)) := by
    have hleT : Uopen.ι ⁻¹ᵁ V₁ ≤ Uopen.ι ⁻¹ᵁ ⊤ := fun _ _ => trivial
    have hleC : Uopen.ι ⁻¹ᵁ V₁ ≤ Uopen.ι ⁻¹ᵁ C1 := fun _ hu => hV₁ hu
    have hnΦ : toSh₂.app (op (Uopen.ι ⁻¹ᵁ V₁)) (Φ₀.res hleT) =
        F₂.presheaf.map (homOfLE hV₁).op (F₂.presheaf.map C1.leTop.op Φ) := by
      have h1 := ConcreteCategory.congr_hom (toSh₂.naturality (homOfLE hleT).op) Φ₀
      change toSh₂.app (op (Uopen.ι ⁻¹ᵁ V₁)) (Φ₀.res hleT) =
        F₂.presheaf.map (homOfLE (le_top : V₁ ≤ ⊤)).op (toSh₂.app (op (Uopen.ι ⁻¹ᵁ ⊤)) Φ₀) at h1
      have h2 : F₂.presheaf.map (homOfLE (le_top : V₁ ≤ ⊤)).op Φ =
          F₂.presheaf.map (homOfLE hV₁).op (F₂.presheaf.map C1.leTop.op Φ) :=
        ConcreteCategory.congr_hom (F₂.presheaf.map_comp C1.leTop.op (homOfLE hV₁).op) Φ
      rw [hΦ₀] at h1; exact h1.trans h2
    have hnψ : toSh₂.app (op (Uopen.ι ⁻¹ᵁ V₁)) (ψ.res hleC) =
        F₂.presheaf.map (homOfLE hV₁).op ψ' :=
      ConcreteCategory.congr_hom (toSh₂.naturality (homOfLE hleC).op) ψ
    rw [map_sub, ← hnΦ, ← hnψ]
    exact (map_sub (toSh₂.app (op (Uopen.ι ⁻¹ᵁ V₁))).hom _ _).symm
  exact ⟨Φ₀, V₁, hV₁, hpV₁, η₀,
    (toSheafify_sheafHom_bijective _ _ (Uopen.ι ⁻¹ᵁ V₁)).1 (hη₁'.trans hrhs_sh)⟩

/-- No regular section `aC0 ∈ Γ(C, C₀)` can satisfy `sSec² · (aC0 - sSec) = 0` on a punctured
neighborhood `U.ι ''ᵁ (U.ι ⁻¹ᵁ V₁)` of `pPt ∈ V₁ ≤ C₁`: multiplying by `tSec³` and passing to
`ℂ[t]` gives `t · a₀(t) = 1`, contradiction at `t = 0`. -/
private theorem no_section_matching_sSec (aC0 : Γ(curveC, C0)) {V₁ : curveC.Opens}
    (hV₁ : V₁ ≤ C1) (hpV₁ : pPt ∈ V₁)
    (hWC₀ : Uopen.ι ''ᵁ (Uopen.ι ⁻¹ᵁ V₁) ≤ C0) (hWC₁ : Uopen.ι ''ᵁ (Uopen.ι ⁻¹ᵁ V₁) ≤ C1)
    (hvan_C : curveC.presheaf.map (homOfLE hWC₁).op sSec ^ 2 *
      (curveC.presheaf.map (homOfLE hWC₀).op aC0 -
        curveC.presheaf.map (homOfLE hWC₁).op sSec) = 0) : False := by
  obtain ⟨h, hhne, hBle⟩ := exists_nonzero_poly_basicOpen_le hV₁ hpV₁
  set k0 : Γ(curveC, C0) := ringC0Equiv.symm (dualC (Polynomial.X * h))
  set B : curveC.Opens := curveC.basicOpen k0
  have hBW : B ≤ Uopen.ι ''ᵁ (Uopen.ι ⁻¹ᵁ V₁) := by
    intro q hq
    have hq' : q ∈ V₁ ⊓ Uopen := hBle hq
    exact ⟨⟨q, hq'.2⟩, hq'.1, rfl⟩
  have hBC0 : B ≤ C0 := curveC.basicOpen_le k0
  have hBC1 : B ≤ C1 := hBW.trans hWC₁
  have hvan_B : curveC.presheaf.map (homOfLE hBC1).op sSec ^ 2 *
      (curveC.presheaf.map (homOfLE hBC0).op aC0 -
        curveC.presheaf.map (homOfLE hBC1).op sSec) = 0 := by
    have h1 := congrArg (curveC.presheaf.map (homOfLE hBW).op) hvan_C
    simp only [map_zero, map_mul, map_pow, map_sub] at h1
    have hrs : ∀ {V : curveC.Opens} (hWV : Uopen.ι ''ᵁ (Uopen.ι ⁻¹ᵁ V₁) ≤ V) (x : Γ(curveC, V)),
        curveC.presheaf.map (homOfLE hBW).op (curveC.presheaf.map (homOfLE hWV).op x) =
          curveC.presheaf.map (homOfLE (hBW.trans hWV)).op x := fun hWV x =>
      (RingHom.ext_iff.mp (CommRingCat.hom_ext_iff.mp
        (curveC.presheaf.map_comp (homOfLE hWV).op (homOfLE hBW).op)) x).symm
    rwa [hrs hWC₁ sSec, hrs hWC₀ aC0] at h1
  have hta_B : curveC.presheaf.map (homOfLE hBC0).op (tSec * aC0 - 1) = 0 := by
    have hts : curveC.presheaf.map (homOfLE hBC0).op tSec *
        curveC.presheaf.map (homOfLE hBC1).op sSec = 1 := tSec_mul_sSec hBC0 hBC1
    have hmul := congrArg (curveC.presheaf.map (homOfLE hBC0).op tSec ^ 3 * ·) hvan_B
    rw [mul_zero] at hmul
    have hsimp : curveC.presheaf.map (homOfLE hBC0).op tSec ^ 3 *
        (curveC.presheaf.map (homOfLE hBC1).op sSec ^ 2 *
          (curveC.presheaf.map (homOfLE hBC0).op aC0 -
            curveC.presheaf.map (homOfLE hBC1).op sSec)) =
        curveC.presheaf.map (homOfLE hBC0).op (tSec * aC0 - 1) := by
      simp only [map_sub, map_mul, map_one]
      set t := curveC.presheaf.map (homOfLE hBC0).op tSec
      set s := curveC.presheaf.map (homOfLE hBC1).op sSec
      set a := curveC.presheaf.map (homOfLE hBC0).op aC0
      calc t ^ 3 * (s ^ 2 * (a - s))
          = (t * s) ^ 2 * (t * a) - (t * s) ^ 3 := by ring
        _ = t * a - 1 := by rw [hts]; ring
    exact hsimp ▸ hmul
  let _ := (curveC.presheaf.map (homOfLE hBC0).op).hom.toAlgebra
  have _ : IsLocalization.Away k0 Γ(curveC, B) := isAffineOpen_C0.isLocalization_basicOpen k0
  obtain ⟨⟨_, N, rfl⟩, hN0⟩ :=
    (IsLocalization.eq_iff_exists (Submonoid.powers k0) Γ(curveC, B)).mp
      (hta_B.trans (map_zero _).symm)
  have hN : k0 ^ N * (tSec * aC0 - 1) = 0 := by simpa only [mul_zero] using hN0
  have hpoly : (Polynomial.X * h) ^ N * (Polynomial.X * dualMod (ringC0Equiv aC0) - 1) = 0 := by
    have := congrArg (fun x => dualMod (ringC0Equiv x)) hN
    simpa only [k0, map_mul, map_pow, map_sub, map_one, map_zero, RingEquiv.apply_symm_apply,
      ringC0Equiv_tSec, dualMod_dualC] using this
  have hxa : Polynomial.X * dualMod (ringC0Equiv aC0) - 1 = 0 :=
    (mul_eq_zero.mp hpoly).resolve_left
      (pow_ne_zero N (mul_ne_zero Polynomial.X_ne_zero hhne))
  have hev0 := congrArg (Polynomial.eval 0) hxa
  simp at hev0

/-- Local morphism `ψ : LocalModuleHom (E|_U) 𝒪_U (U.ι ⁻¹ᵁ C₁)` sending `m ↦ sSec · coord₁(m)`
(with simple pole `s = t⁻¹` at `pPt` relative to the frame `e₀`, yet regular on `C₁ \ {pPt}`). -/
private noncomputable def singularLocalHom
    (coord₁ : conormalE.restrict Uopen.ι ⟶ OMA.S_mo_156888.structureModule Uopen.toScheme) :
    OMA.S_mo_156888.LocalModuleHom (conormalE.restrict Uopen.ι)
      (OMA.S_mo_156888.structureModule Uopen.toScheme) (Uopen.ι ⁻¹ᵁ C1) :=
  let sU : Γ(Uopen.toScheme, Uopen.ι ⁻¹ᵁ C1) :=
    (Uopen.ι.appIso (Uopen.ι ⁻¹ᵁ C1)).hom
      (curveC.presheaf.map (homOfLE (Uopen.ι.image_preimage_le C1)).op sSec)
  { app := fun W hW =>
      (Uopen.toScheme.presheaf.map (homOfLE hW).op sU) •
        { toFun := fun m => coord₁.app W m
          map_add' := fun a b => map_add (coord₁.app W).hom a b
          map_smul' := fun r m => Scheme.Modules.Hom.app_smul coord₁ r m }
    naturality := fun {W₁ W₂} h₁ h₂ m => by
      change Uopen.toScheme.presheaf.map (homOfLE (h₂.trans h₁)).op sU •
          coord₁.app W₂ ((conormalE.restrict Uopen.ι).presheaf.map (homOfLE h₂).op m) =
        (OMA.S_mo_156888.structureModule Uopen.toScheme).presheaf.map (homOfLE h₂).op
          (Uopen.toScheme.presheaf.map (homOfLE h₁).op sU • coord₁.app W₁ m)
      have hs : Uopen.toScheme.presheaf.map (homOfLE h₂).op
          (Uopen.toScheme.presheaf.map (homOfLE h₁).op sU) =
          Uopen.toScheme.presheaf.map (homOfLE (h₂.trans h₁)).op sU := by
        rw [← CommRingCat.comp_apply, ← Uopen.toScheme.presheaf.map_comp]; rfl
      have hc : coord₁.app W₂ ((conormalE.restrict Uopen.ι).presheaf.map (homOfLE h₂).op m) =
          (OMA.S_mo_156888.structureModule Uopen.toScheme).presheaf.map (homOfLE h₂).op
            (coord₁.app W₁ m) :=
        ConcreteCategory.congr_hom (coord₁.mapPresheaf.naturality (homOfLE h₂).op) m
      rw [(OMA.S_mo_156888.structureModule Uopen.toScheme).map_smul, hs, hc] }

private theorem singularLocalHom_eval_e0
    (coord₁ : conormalE.restrict Uopen.ι ⟶ OMA.S_mo_156888.structureModule Uopen.toScheme)
    (e₀ : Γ(conormalE.restrict Uopen.ι, ⊤))
    (hcoord₁ : coord₁.app ⊤ e₀ = (1 : Γ(Uopen.toScheme, ⊤)))
    (W : Uopen.toScheme.Opens) (hW : W ≤ Uopen.ι ⁻¹ᵁ C1) (hWC₁ : Uopen.ι ''ᵁ W ≤ C1) :
    (singularLocalHom coord₁).app W hW
      ((conormalE.restrict Uopen.ι).presheaf.map W.leTop.op e₀) =
      (Uopen.ι.appIso W).hom (curveC.presheaf.map (homOfLE hWC₁).op sSec) := by
  let sU : Γ(Uopen.toScheme, Uopen.ι ⁻¹ᵁ C1) :=
    (Uopen.ι.appIso (Uopen.ι ⁻¹ᵁ C1)).hom
      (curveC.presheaf.map (homOfLE (Uopen.ι.image_preimage_le C1)).op sSec)
  let cVal : Γ(Uopen.toScheme, W) :=
    coord₁.app W ((conormalE.restrict Uopen.ι).presheaf.map W.leTop.op e₀)
  change Uopen.toScheme.presheaf.map (homOfLE hW).op sU * cVal = _
  have hc1 : cVal = 1 := by
    have hn := ConcreteCategory.congr_hom (coord₁.mapPresheaf.naturality W.leTop.op) e₀
    change cVal = Uopen.toScheme.presheaf.map W.leTop.op (coord₁.app ⊤ e₀) at hn
    rw [hn, hcoord₁, map_one]
  rw [hc1, mul_one]
  apply (Uopen.ι.appIso W).symm.commRingCatIsoToRingEquiv.injective
  change (Uopen.ι.appIso W).inv (Uopen.toScheme.presheaf.map (homOfLE hW).op sU) =
    ((Uopen.ι.appIso W).hom ≫ (Uopen.ι.appIso W).inv) _
  rw [Iso.hom_inv_id, CommRingCat.id_apply]
  have hnat := RingHom.ext_iff.mp (CommRingCat.hom_ext_iff.mp
    (Scheme.Hom.appIso_inv_naturality Uopen.ι (homOfLE hW).op)) sU
  change (Uopen.ι.appIso W).inv (Uopen.toScheme.presheaf.map (homOfLE hW).op sU) =
    curveC.presheaf.map _ ((Uopen.ι.appIso (Uopen.ι ⁻¹ᵁ C1)).inv sU) at hnat
  have hsU : (Uopen.ι.appIso (Uopen.ι ⁻¹ᵁ C1)).inv sU =
      curveC.presheaf.map (homOfLE (Uopen.ι.image_preimage_le C1)).op sSec :=
    (Uopen.ι.appIso (Uopen.ι ⁻¹ᵁ C1)).hom_inv_id_apply _
  rw [hnat, hsU, ← CommRingCat.comp_apply, ← curveC.presheaf.map_comp]; rfl

private theorem transfer_vanishing_to_C (aU : Γ(Uopen.toScheme, ⊤))
    (htopU : C0 ≤ Uopen.ι ''ᵁ (⊤ : Uopen.toScheme.Opens))
    {V₁ : curveC.Opens} (hWC₀ : Uopen.ι ''ᵁ (Uopen.ι ⁻¹ᵁ V₁) ≤ C0)
    (hWC₁ : Uopen.ι ''ᵁ (Uopen.ι ⁻¹ᵁ V₁) ≤ C1)
    (hvan_U : (Uopen.ι.appIso (Uopen.ι ⁻¹ᵁ V₁)).hom
        (curveC.presheaf.map (homOfLE hWC₁).op sSec) ^ 2 *
      (Uopen.toScheme.presheaf.map (Uopen.ι ⁻¹ᵁ V₁).leTop.op aU -
        (Uopen.ι.appIso (Uopen.ι ⁻¹ᵁ V₁)).hom
          (curveC.presheaf.map (homOfLE hWC₁).op sSec)) = 0) :
    curveC.presheaf.map (homOfLE hWC₁).op sSec ^ 2 *
      (curveC.presheaf.map (homOfLE hWC₀).op
        (curveC.presheaf.map (homOfLE htopU).op ((Uopen.ι.appIso ⊤).inv aU)) -
        curveC.presheaf.map (homOfLE hWC₁).op sSec) = 0 := by
  let W := Uopen.ι ⁻¹ᵁ V₁
  have h := congrArg (Uopen.ι.appIso W).inv hvan_U
  simp only [map_zero, map_mul, map_pow, map_sub] at h
  have hinv_s : (Uopen.ι.appIso W).inv
      ((Uopen.ι.appIso W).hom (curveC.presheaf.map (homOfLE hWC₁).op sSec)) =
      curveC.presheaf.map (homOfLE hWC₁).op sSec :=
    (Uopen.ι.appIso W).hom_inv_id_apply _
  have ha : (Uopen.ι.appIso W).inv (Uopen.toScheme.presheaf.map W.leTop.op aU) =
      curveC.presheaf.map (homOfLE hWC₀).op
        (curveC.presheaf.map (homOfLE htopU).op ((Uopen.ι.appIso ⊤).inv aU)) := by
    have hnat := RingHom.ext_iff.mp (CommRingCat.hom_ext_iff.mp
      (Scheme.Hom.appIso_inv_naturality Uopen.ι W.leTop.op)) aU
    change (Uopen.ι.appIso W).inv _ = curveC.presheaf.map _ ((Uopen.ι.appIso ⊤).inv aU) at hnat
    exact hnat.trans (RingHom.ext_iff.mp (CommRingCat.hom_ext_iff.mp
      (curveC.presheaf.map_comp (homOfLE htopU).op (homOfLE hWC₀).op)) _)
  rwa [hinv_s, ha] at h

private theorem quadric_doubleLine_not_surjective :
    ¬ Function.Surjective
        ((Limits.cokernel.π (OMA.S_mo_156888.restrictionHom Uopen conormalE)).app ⊤) := by
  intro hsurj
  obtain ⟨e₀, e₁', coord₁, hcoord₁, he₁_eq⟩ := exists_conormal_sections_and_coord
  let ψ := singularLocalHom coord₁
  obtain ⟨Φ₀, V₁, hV₁, hpV₁, η₀, hloc_eq⟩ := exists_local_lift_near_pPt hsurj ψ
  let W := Uopen.ι ⁻¹ᵁ V₁
  have hWV₁ : Uopen.ι ''ᵁ W ≤ V₁ := Uopen.ι.image_preimage_le V₁
  have hWC₁ : Uopen.ι ''ᵁ W ≤ C1 := hWV₁.trans hV₁
  let eW : Γ(conormalE.restrict Uopen.ι, W) := conormalE.presheaf.map (homOfLE hWC₁).op e₁'
  have hlhs_zero :
      (OMA.S_mo_156888.restrictLocalHom Uopen conormalE V₁ η₀).app W le_rfl eW = 0 := by
    have heW_res : (eW : Γ(conormalE, Uopen.ι ''ᵁ W)) =
        conormalE.presheaf.map (homOfLE hWV₁).op
          (conormalE.presheaf.map (homOfLE hV₁).op e₁') :=
      ConcreteCategory.congr_hom
        (conormalE.presheaf.map_comp (homOfLE hV₁).op (homOfLE hWV₁).op) e₁'
    have hη_zero : η₀.app (Uopen.ι ''ᵁ W) hWV₁ eW = 0 := by
      rw [heW_res, η₀.naturality le_rfl hWV₁,
        extByZeroModule_eq_zero_of_mem hpV₁ (η₀.app V₁ le_rfl _), map_zero]
    exact (congrArg (Uopen.toScheme.presheaf.map _)
      ((congrArg ((OMA.S_mo_156888.extByZeroInclusion Uopen).app (Uopen.ι ''ᵁ W)) hη_zero).trans
        (map_zero _))).trans (map_zero _)
  let aU : Γ(Uopen.toScheme, ⊤) := Φ₀.app ⊤ (fun _ _ => trivial) e₀
  let sW : Γ(Uopen.toScheme, W) :=
    (Uopen.ι.appIso W).hom (curveC.presheaf.map (homOfLE hWC₁).op sSec)
  have hvan_U : sW ^ 2 * (Uopen.toScheme.presheaf.map W.leTop.op aU - sW) = 0 := by
    have hrhs_val : (Φ₀.res (fun _ _ => trivial : W ≤ Uopen.ι ⁻¹ᵁ ⊤) -
        ψ.res (fun _ hu => hV₁ hu : W ≤ Uopen.ι ⁻¹ᵁ C1)).app W le_rfl eW =
        sW ^ 2 * (Uopen.toScheme.presheaf.map W.leTop.op aU - sW) := by
      have heW' : eW = sW ^ 2 • (conormalE.restrict Uopen.ι).presheaf.map W.leTop.op e₀ :=
        he₁_eq W hWC₁
      have hsub : (Φ₀.res (fun _ _ => trivial : W ≤ Uopen.ι ⁻¹ᵁ ⊤) -
          ψ.res (fun _ hu => hV₁ hu : W ≤ Uopen.ι ⁻¹ᵁ C1)).app W le_rfl eW =
          Φ₀.app W (fun _ _ => trivial) eW - ψ.app W (fun _ hu => hV₁ hu) eW := rfl
      let aW : Γ(Uopen.toScheme, W) := Uopen.toScheme.presheaf.map W.leTop.op aU
      have h1 : Φ₀.app W (fun _ _ => trivial) eW = sW ^ 2 * aW :=
        (congrArg (Φ₀.app W (fun _ _ => trivial)) heW').trans
          (((Φ₀.app W (fun _ _ => trivial)).map_smul (sW ^ 2) _).trans
            (congrArg (sW ^ 2 * ·) (Φ₀.naturality (fun _ _ => trivial) le_top e₀)))
      have h2 : ψ.app W (fun _ hu => hV₁ hu) eW = sW ^ 2 * sW :=
        (congrArg (ψ.app W (fun _ hu => hV₁ hu)) heW').trans
          (((ψ.app W (fun _ hu => hV₁ hu)).map_smul (sW ^ 2) _).trans
            (congrArg (sW ^ 2 * ·)
              (singularLocalHom_eval_e0 coord₁ e₀ hcoord₁ W (fun _ hu => hV₁ hu) hWC₁)))
      exact hsub.trans ((congrArg₂ (· - ·) h1 h2).trans (mul_sub (sW ^ 2) aW sW).symm)
    exact hrhs_val.symm.trans ((congrArg (fun φ => φ.app W le_rfl eW) hloc_eq.symm).trans hlhs_zero)
  have htopU : C0 ≤ Uopen.ι ''ᵁ (⊤ : Uopen.toScheme.Opens) :=
    fun q hq => ⟨⟨q, Uopen_eq_C0.symm ▸ hq⟩, trivial, rfl⟩
  have hWC₀ : Uopen.ι ''ᵁ W ≤ C0 :=
    fun _ h => by obtain ⟨u, _, rfl⟩ := h; exact Uopen_eq_C0 ▸ u.2
  exact no_section_matching_sSec _ hV₁ hpV₁ hWC₀ hWC₁
    (transfer_vanishing_to_C aU htopU hWC₀ hWC₁ hvan_U)

/-- Main disproof: the global-sections map `H⁰(C, i_* ℋom_U(i*(ℐ_C/ℐ_C²), 𝒪_U)) → H⁰(C, coker π)`
is NOT surjective for `(X, l, C, p) = (V_+(x₀ x₃ - x₁ x₂), V_+(x₂, x₃), 2l, [0:1:0:0])`. -/
private theorem not_main :
    ¬ (∀ (IX Il : OMA.S_mo_156888.projSpace3.IdealSheafData),
        OMA.S_mo_156888.IsSmoothProjectiveSurface IX →
        OMA.S_mo_156888.IsProjectiveLine Il →
        IX ≤ Il →
        let IC := OMA.S_mo_156888.doubleLineIdeal IX Il
        let C := IC.subscheme
        ∀ (p : C) (hp : IsClosed ({p} : Set C)),
          let U := OMA.S_mo_156888.puncturedOpen C p hp
          let π := OMA.S_mo_156888.restrictionHom U (OMA.S_mo_156888.conormalModule IC)
          Function.Surjective ((Limits.cokernel.π π).app ⊤)) :=
  fun hmain => quadric_doubleLine_not_surjective
    (hmain quadricIdeal lineIdeal quadricIdeal_isSmoothSurface
      lineIdeal_isProjectiveLine quadricIdeal_le_lineIdeal pPt isClosed_pPt)

end Mo156888

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_156888.main) :=
  Mo156888.not_main
