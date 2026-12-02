import OMAStatements.S_mo_19944

namespace Mathoverflow19944

open Set
open scoped BigOperators

/-- Ambient points in `ℝ⁴`, containing the regular tetrahedron `stdSimplex ℝ (Fin 4)`. -/
abbrev Point := Fin 4 → ℝ

/-- A maximal 3-simplex represented by its 4-element vertex set. -/
abbrev Tetrahedron := Finset Point

open Classical in
/-- The tetrahedra fill `stdSimplex ℝ (Fin 4)` and meet along common faces. -/
def IsTriangulation (facets : Finset Tetrahedron) : Prop :=
  (∀ s ∈ facets, s.card = 4 ∧ AffineIndependent ℝ (fun x : s => x.val)) ∧
  (∀ s ∈ facets, ∀ t ∈ facets,
    convexHull ℝ (s : Set Point) ∩ convexHull ℝ (t : Set Point) =
      convexHull ℝ (↑(s ∩ t) : Set Point)) ∧
  (⋃ s ∈ facets, convexHull ℝ (s : Set Point)) = stdSimplex ℝ (Fin 4)

/-- A shelling orders the maximal simplices so that each new simplex meets the union of all
earlier simplices in a nonempty union of codimension-1 (cardinality-3) faces. -/
def IsShellable {α : Type*} [DecidableEq α] (facets : Finset (Finset α)) : Prop :=
  ∃ e : Fin facets.card ≃ facets,
    ∀ i j : Fin facets.card, i < j →
      ∃ k : Fin facets.card, k < j ∧
        ((e i).val ∩ (e j).val) ⊆ ((e k).val ∩ (e j).val) ∧
        ((e k).val ∩ (e j).val).card = 3

/-- The 3-element subsets (triangular faces) of a finite vertex set. -/
def faces3 {α : Type*} [DecidableEq α] (s : Finset α) : Finset (Finset α) :=
  s.powersetCard 3

/-- The mod-2 boundary of a finite family of 3-simplices: all 3-element sets contained in
exactly one member of `U`. -/
def mod2Boundary {α : Type*} [DecidableEq α] (U : Finset (Finset α)) : Finset (Finset α) :=
  (U.biUnion faces3).filter fun F => (U.filter fun s => F ⊆ s).card = 1

/-! ### Section 1: Purely Combinatorial Strong Non-Shellability Criterion -/

section Combinatorial

variable {α : Type*} [DecidableEq α]

private lemma mem_faces3 {s F : Finset α} : F ∈ faces3 s ↔ F ⊆ s ∧ F.card = 3 :=
  Finset.mem_powersetCard

private lemma mem_mod2Boundary {U : Finset (Finset α)} {F : Finset α} :
    F ∈ mod2Boundary U ↔ F.card = 3 ∧ (U.filter fun s => F ⊆ s).card = 1 := by
  simp only [mod2Boundary, Finset.mem_filter, Finset.mem_biUnion, mem_faces3]
  constructor
  · rintro ⟨⟨_, _, _, hF⟩, h1⟩
    exact ⟨hF, h1⟩
  · rintro ⟨hF, h1⟩
    obtain ⟨s, hs⟩ := Finset.card_pos.mp (by omega : 0 < (U.filter fun s => F ⊆ s).card)
    rw [Finset.mem_filter] at hs
    exact ⟨⟨s, hs.1, hs.2, hF⟩, h1⟩

/-- Vertices incident to a family of finite sets. -/
private def vertsOf (E : Finset (Finset α)) : Finset α :=
  E.biUnion id

private lemma mem_vertsOf {E : Finset (Finset α)} {x : α} :
    x ∈ vertsOf E ↔ ∃ e ∈ E, x ∈ e := by
  simp [vertsOf]

/-- A finite 2-regular connected simple graph represented by its 2-element edges.
Connectedness is phrased in clopen-subset form: every nonempty edge-closed subset of
`vertsOf E` equals `vertsOf E`. -/
private structure IsLinkCycle (E : Finset (Finset α)) : Prop where
  card_two : ∀ e ∈ E, e.card = 2
  nonempty : E.Nonempty
  deg_two : ∀ x ∈ vertsOf E, (E.filter fun e => x ∈ e).card = 2
  conn : ∀ C : Finset α, C ⊆ vertsOf E → C.Nonempty →
    (∀ e ∈ E, ∀ u ∈ e, ∀ v ∈ e, u ∈ C → v ∈ C) → C = vertsOf E

private lemma pair_ne_pair {a b c d : α} (h : a ≠ c) (h' : a ≠ d) :
    ({a, b} : Finset α) ≠ {c, d} := by
  intro heq
  have ha : a ∈ ({c, d} : Finset α) := heq ▸ by simp
  simp [h, h'] at ha

private lemma pair_ne_pair_right {a b c : α} (hbc : b ≠ c) (hac : a ≠ c) :
    ({a, b} : Finset α) ≠ {a, c} := by
  intro heq
  have hc : c ∈ ({a, b} : Finset α) := heq ▸ by simp
  simp [hac.symm, hbc.symm] at hc

/-- The three edges of a triangle form a link cycle. -/
private def triEdges (a b c : α) : Finset (Finset α) :=
  {{a, b}, {a, c}, {b, c}}

private lemma vertsOf_triEdges {a b c : α} :
    vertsOf (triEdges a b c) = {a, b, c} := by
  ext x
  simp only [mem_vertsOf, triEdges, Finset.mem_insert, Finset.mem_singleton]
  aesop

private lemma isLinkCycle_triEdges {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    IsLinkCycle (triEdges a b c) := by
  have h12 : ({a, b} : Finset α) ≠ {a, c} := pair_ne_pair_right hbc hac
  have h13 : ({a, b} : Finset α) ≠ {b, c} := by
    rw [Finset.pair_comm a b]; exact pair_ne_pair_right hac hbc
  have h23 : ({a, c} : Finset α) ≠ {b, c} := by
    rw [Finset.pair_comm a c, Finset.pair_comm b c]; exact pair_ne_pair_right hab hbc.symm
  refine ⟨?_, ⟨{a, b}, by simp [triEdges]⟩, ?_, ?_⟩
  · intro e he
    simp only [triEdges, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl <;> simp [hab, hac, hbc]
  · intro x hx
    rw [vertsOf_triEdges] at hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with hxa | hxb | hxc
    · subst hxa
      have hf : (triEdges x b c).filter (fun e => x ∈ e) = {{x, b}, {x, c}} := by
        ext e; simp only [Finset.mem_filter, triEdges, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl, ha⟩
          · exact Or.inl rfl
          · exact Or.inr rfl
          · simp [hab, hac] at ha
        · rintro (rfl | rfl) <;> simp
      rw [hf, Finset.card_pair h12]
    · subst hxb
      have hf : (triEdges a x c).filter (fun e => x ∈ e) = {{a, x}, {x, c}} := by
        ext e; simp only [Finset.mem_filter, triEdges, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl, hb⟩
          · exact Or.inl rfl
          · simp [hab.symm, hbc] at hb
          · exact Or.inr rfl
        · rintro (rfl | rfl) <;> simp
      rw [hf, Finset.card_pair h13]
    · subst hxc
      have hf : (triEdges a b x).filter (fun e => x ∈ e) = {{a, x}, {b, x}} := by
        ext e; simp only [Finset.mem_filter, triEdges, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl, hc⟩
          · simp [hac.symm, hbc.symm] at hc
          · exact Or.inl rfl
          · exact Or.inr rfl
        · rintro (rfl | rfl) <;> simp
      rw [hf, Finset.card_pair h23]
  · intro C hC ⟨u, hu⟩ hcl
    rw [vertsOf_triEdges] at hC ⊢
    refine Finset.Subset.antisymm hC ?_
    intro y hy
    have hu' := hC hu
    have h12' : a ∈ C ↔ b ∈ C := ⟨hcl {a, b} (by simp [triEdges]) a (by simp) b (by simp),
      hcl {a, b} (by simp [triEdges]) b (by simp) a (by simp)⟩
    have h13' : a ∈ C ↔ c ∈ C := ⟨hcl {a, c} (by simp [triEdges]) a (by simp) c (by simp),
      hcl {a, c} (by simp [triEdges]) c (by simp) a (by simp)⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu' hy; grind

/-- A link cycle containing a 3-cycle equals that 3-cycle. -/
private lemma IsLinkCycle.eq_triEdges_of_subset {E : Finset (Finset α)} (hE : IsLinkCycle E)
    {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hsub : triEdges a b c ⊆ E) :
    E = triEdges a b c := by
  have hK := isLinkCycle_triEdges hab hac hbc
  have hvsub : ({a, b, c} : Finset α) ⊆ vertsOf E := by
    rw [← vertsOf_triEdges]
    intro x hx; obtain ⟨e, he, hxe⟩ := mem_vertsOf.mp hx; exact mem_vertsOf.mpr ⟨e, hsub he, hxe⟩
  have hfilter : ∀ x ∈ ({a, b, c} : Finset α),
      E.filter (fun e => x ∈ e) = (triEdges a b c).filter (fun e => x ∈ e) := by
    intro x hx
    refine (Finset.eq_of_subset_of_card_le (Finset.filter_subset_filter _ hsub) ?_).symm
    have hxK : x ∈ vertsOf (triEdges a b c) := by rwa [vertsOf_triEdges]
    rw [hE.deg_two x (hvsub hx), hK.deg_two x hxK]
  have hveq : ({a, b, c} : Finset α) = vertsOf E := by
    refine hE.conn {a, b, c} hvsub ⟨a, by simp⟩ fun e he u hue v hve hu => ?_
    have heK : e ∈ (triEdges a b c).filter (fun e => u ∈ e) := by
      rw [← hfilter u hu]; exact Finset.mem_filter.mpr ⟨he, hue⟩
    have hv : v ∈ vertsOf (triEdges a b c) :=
      mem_vertsOf.mpr ⟨e, (Finset.mem_filter.mp heK).1, hve⟩
    rwa [vertsOf_triEdges] at hv
  refine Finset.Subset.antisymm (fun e he => ?_) hsub
  have he2 : e.card = 2 := hE.card_two e he
  obtain ⟨u, hue⟩ := Finset.card_pos.mp (by omega : 0 < e.card)
  have hu : u ∈ ({a, b, c} : Finset α) := hveq.symm ▸ mem_vertsOf.mpr ⟨e, he, hue⟩
  have heK : e ∈ (triEdges a b c).filter (fun e => u ∈ e) := by
    rw [← hfilter u hu]; exact Finset.mem_filter.mpr ⟨he, hue⟩
  exact (Finset.mem_filter.mp heK).1

/-- Subdividing an edge `{u, v}` of a link cycle by a fresh vertex `w` preserves `IsLinkCycle`. -/
private lemma IsLinkCycle.subdivide {E : Finset (Finset α)} (hE : IsLinkCycle E)
    {u v w : α} (huv_mem : {u, v} ∈ E) (hw : w ∉ vertsOf E) :
    IsLinkCycle (insert {u, w} (insert {v, w} (E.erase {u, v}))) := by
  have huv : u ≠ v := by
    intro h; subst h
    have := hE.card_two {u, u} huv_mem; simp at this
  have huV : u ∈ vertsOf E := mem_vertsOf.mpr ⟨{u, v}, huv_mem, by simp⟩
  have hvV : v ∈ vertsOf E := mem_vertsOf.mpr ⟨{u, v}, huv_mem, by simp⟩
  have huw : u ≠ w := fun h => hw (h ▸ huV)
  have hvw : v ≠ w := fun h => hw (h ▸ hvV)
  have hne_uw_vw : ({u, w} : Finset α) ≠ {v, w} := by
    rw [Finset.pair_comm u w, Finset.pair_comm v w]; exact pair_ne_pair_right huv hvw.symm
  have hnotE : ∀ e ∈ E, w ∉ e := fun e he hwe => hw (mem_vertsOf.mpr ⟨e, he, hwe⟩)
  have huw_not : {u, w} ∉ E.erase {u, v} := fun h =>
    hnotE _ (Finset.mem_of_mem_erase h) (by simp)
  have hvw_not : {v, w} ∉ E.erase {u, v} := fun h =>
    hnotE _ (Finset.mem_of_mem_erase h) (by simp)
  set E' := insert {u, w} (insert {v, w} (E.erase {u, v}))
  have hverts : vertsOf E' = insert w (vertsOf E) := by
    ext x
    simp only [E', mem_vertsOf, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro ⟨e, rfl | rfl | ⟨_, he⟩, hxe⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hxe
        rcases hxe with rfl | rfl
        · exact Or.inr (mem_vertsOf.mp huV)
        · exact Or.inl rfl
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hxe
        rcases hxe with rfl | rfl
        · exact Or.inr (mem_vertsOf.mp hvV)
        · exact Or.inl rfl
      · exact Or.inr ⟨e, he, hxe⟩
    · rintro (rfl | ⟨e, he, hxe⟩)
      · exact ⟨{u, x}, Or.inl rfl, by simp⟩
      · by_cases heq : e = {u, v}
        · subst heq
          simp only [Finset.mem_insert, Finset.mem_singleton] at hxe
          rcases hxe with rfl | rfl
          · exact ⟨{x, w}, Or.inl rfl, by simp⟩
          · exact ⟨{x, w}, Or.inr (Or.inl rfl), by simp⟩
        · exact ⟨e, Or.inr (Or.inr ⟨heq, he⟩), hxe⟩
  refine ⟨?_, ⟨{u, w}, by simp [E']⟩, ?_, ?_⟩
  · intro e he
    simp only [E', Finset.mem_insert, Finset.mem_erase] at he
    rcases he with rfl | rfl | ⟨_, he⟩
    · exact Finset.card_pair huw
    · exact Finset.card_pair hvw
    · exact hE.card_two e he
  · intro x hx
    rw [hverts, Finset.mem_insert] at hx
    rcases hx with hxw_eq | hx
    · subst hxw_eq
      have hf : E'.filter (fun e => x ∈ e) = {{u, x}, {v, x}} := by
        ext e; simp only [E', Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
          Finset.mem_erase]
        constructor
        · rintro ⟨rfl | rfl | ⟨_, he⟩, hwe⟩
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact absurd hwe (hnotE e he)
        · rintro (rfl | rfl) <;> simp
      rw [hf, Finset.card_pair hne_uw_vw]
    · have hxw : x ≠ w := fun h => hw (h ▸ hx)
      by_cases hxu : x = u
      · subst hxu
        have hf : E'.filter (fun e => x ∈ e) =
            insert {x, w} ((E.filter fun e => x ∈ e).erase {x, v}) := by
          ext e; simp only [E', Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro ⟨rfl | rfl | ⟨hne, he⟩, hxe⟩
            · exact Or.inl rfl
            · simp [huv, hxw] at hxe
            · exact Or.inr ⟨hne, he, hxe⟩
          · rintro (rfl | ⟨hne, he, hxe⟩)
            · simp
            · exact ⟨Or.inr (Or.inr ⟨hne, he⟩), hxe⟩
        have hnot : {x, w} ∉ (E.filter fun e => x ∈ e).erase {x, v} := fun h =>
          huw_not (Finset.erase_subset_erase _ (Finset.filter_subset _ _) h)
        have hmem : {x, v} ∈ E.filter (fun e => x ∈ e) :=
          Finset.mem_filter.mpr ⟨huv_mem, by simp⟩
        rw [hf, Finset.card_insert_of_notMem hnot, Finset.card_erase_of_mem hmem, hE.deg_two x hx]
      · by_cases hxv : x = v
        · subst hxv
          have hf : E'.filter (fun e => x ∈ e) =
              insert {x, w} ((E.filter fun e => x ∈ e).erase {u, x}) := by
            ext e; simp only [E', Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
            constructor
            · rintro ⟨rfl | rfl | ⟨hne, he⟩, hxe⟩
              · simp [hxu, hxw] at hxe
              · exact Or.inl rfl
              · exact Or.inr ⟨hne, he, hxe⟩
            · rintro (rfl | ⟨hne, he, hxe⟩)
              · simp
              · exact ⟨Or.inr (Or.inr ⟨hne, he⟩), hxe⟩
          have hnot : {x, w} ∉ (E.filter fun e => x ∈ e).erase {u, x} := fun h =>
            hvw_not (Finset.erase_subset_erase _ (Finset.filter_subset _ _) h)
          have hmem : {u, x} ∈ E.filter (fun e => x ∈ e) :=
            Finset.mem_filter.mpr ⟨huv_mem, by simp⟩
          rw [hf, Finset.card_insert_of_notMem hnot, Finset.card_erase_of_mem hmem,
            hE.deg_two x hx]
        · have hf : E'.filter (fun e => x ∈ e) = E.filter (fun e => x ∈ e) := by
            ext e; simp only [E', Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
            constructor
            · rintro ⟨rfl | rfl | ⟨_, he⟩, hxe⟩
              · simp [hxu, hxw] at hxe
              · simp [hxv, hxw] at hxe
              · exact ⟨he, hxe⟩
            · rintro ⟨he, hxe⟩
              refine ⟨Or.inr (Or.inr ⟨?_, he⟩), hxe⟩
              rintro rfl; simp [hxu, hxv] at hxe
          rw [hf, hE.deg_two x hx]
  · intro C hC ⟨z, hz⟩ hcl
    rw [hverts] at hC ⊢
    refine Finset.Subset.antisymm hC ?_
    have hCE_ne : (C ∩ vertsOf E).Nonempty := by
      have hz' := Finset.mem_insert.mp (hC hz)
      rcases hz' with hzw | hzE
      · subst hzw
        exact ⟨u, Finset.mem_inter.mpr
          ⟨hcl {u, z} (by simp [E']) z (by simp) u (by simp) hz, huV⟩⟩
      · exact ⟨z, Finset.mem_inter.mpr ⟨hz, hzE⟩⟩
    have hCE : C ∩ vertsOf E = vertsOf E := by
      refine hE.conn (C ∩ vertsOf E) Finset.inter_subset_right hCE_ne ?_
      intro e he a hae b hbe ha
      have haC := (Finset.mem_inter.mp ha).1
      have hbE : b ∈ vertsOf E := mem_vertsOf.mpr ⟨e, he, hbe⟩
      refine Finset.mem_inter.mpr ⟨?_, hbE⟩
      by_cases heq : e = {u, v}
      · subst heq
        simp only [Finset.mem_insert, Finset.mem_singleton] at hae hbe
        rcases hae with rfl | rfl <;> rcases hbe with rfl | rfl
        · exact haC
        · have hwC := hcl {a, w} (by simp [E']) a (by simp) w (by simp) haC
          exact hcl {b, w} (by simp [E']) w (by simp) b (by simp) hwC
        · have hwC := hcl {a, w} (by simp [E']) a (by simp) w (by simp) haC
          exact hcl {b, w} (by simp [E']) w (by simp) b (by simp) hwC
        · exact haC
      · exact hcl e (by simp [E', heq, he]) a hae b hbe haC
    have hsubE : vertsOf E ⊆ C := hCE ▸ Finset.inter_subset_left
    have hwC : w ∈ C := hcl {u, w} (by simp [E']) u (by simp) w (by simp) (hsubE huV)
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hyE
    · exact hwC
    · exact hsubE hyE

/-- Smoothing a degree-2 vertex `w` with neighbors `u ≠ v` and `{u, v} ∉ E` preserves
`IsLinkCycle`. -/
private lemma IsLinkCycle.smooth {E : Finset (Finset α)} (hE : IsLinkCycle E)
    {u v w : α} (huv : u ≠ v) (huw_mem : {u, w} ∈ E) (hvw_mem : {v, w} ∈ E)
    (huv_not : {u, v} ∉ E) :
    IsLinkCycle (insert {u, v} ((E.erase {u, w}).erase {v, w})) := by
  have huw : u ≠ w := by
    intro h; subst h; have := hE.card_two {u, u} huw_mem; simp at this
  have hvw : v ≠ w := by
    intro h; subst h; have := hE.card_two {v, v} hvw_mem; simp at this
  have hne : ({u, w} : Finset α) ≠ {v, w} := by
    rw [Finset.pair_comm u w, Finset.pair_comm v w]; exact pair_ne_pair_right huv hvw.symm
  have hwV : w ∈ vertsOf E := mem_vertsOf.mpr ⟨{u, w}, huw_mem, by simp⟩
  have huV : u ∈ vertsOf E := mem_vertsOf.mpr ⟨{u, w}, huw_mem, by simp⟩
  have hvV : v ∈ vertsOf E := mem_vertsOf.mpr ⟨{v, w}, hvw_mem, by simp⟩
  have hw_edges : E.filter (fun e => w ∈ e) = {{u, w}, {v, w}} := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro e he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨huw_mem, by simp⟩
      · exact Finset.mem_filter.mpr ⟨hvw_mem, by simp⟩
    · rw [hE.deg_two w hwV, Finset.card_pair hne]
  have hw_only : ∀ e ∈ E, w ∈ e → e = {u, w} ∨ e = {v, w} := by
    intro e he hwe
    have : e ∈ ({{u, w}, {v, w}} : Finset (Finset α)) :=
      hw_edges ▸ Finset.mem_filter.mpr ⟨he, hwe⟩
    simpa using this
  set E₀ := (E.erase {u, w}).erase {v, w}
  set E' := insert {u, v} E₀
  have hnot_w : ∀ e ∈ E', w ∉ e := by
    intro e he hwe
    simp only [E', E₀, Finset.mem_insert, Finset.mem_erase] at he
    rcases he with rfl | ⟨h1, h2, he⟩
    · simp [huw.symm, hvw.symm] at hwe
    · rcases hw_only e he hwe with rfl | rfl
      · exact h2 rfl
      · exact h1 rfl
  have hverts : vertsOf E' = (vertsOf E).erase w := by
    ext x
    simp only [mem_vertsOf, Finset.mem_erase]
    constructor
    · rintro ⟨e, he, hxe⟩
      refine ⟨fun h => hnot_w e he (h ▸ hxe), ?_⟩
      simp only [E', E₀, Finset.mem_insert, Finset.mem_erase] at he
      rcases he with rfl | ⟨_, _, he⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hxe
        rcases hxe with rfl | rfl
        · exact ⟨{x, w}, huw_mem, by simp⟩
        · exact ⟨{x, w}, hvw_mem, by simp⟩
      · exact ⟨e, he, hxe⟩
    · rintro ⟨hxw, e, he, hxe⟩
      by_cases h1 : e = {v, w}
      · subst h1
        simp only [Finset.mem_insert, Finset.mem_singleton, hxw, or_false] at hxe
        subst hxe
        exact ⟨{u, x}, by simp [E'], by simp⟩
      · by_cases h2 : e = {u, w}
        · subst h2
          simp only [Finset.mem_insert, Finset.mem_singleton, hxw, or_false] at hxe
          subst hxe
          exact ⟨{x, v}, by simp [E'], by simp⟩
        · exact ⟨e, Finset.mem_insert_of_mem (by simp [E₀, h1, h2, he]), hxe⟩
  refine ⟨?_, ⟨{u, v}, by simp [E']⟩, ?_, ?_⟩
  · intro e he
    simp only [E', E₀, Finset.mem_insert, Finset.mem_erase] at he
    rcases he with rfl | ⟨_, _, he⟩
    · exact Finset.card_pair huv
    · exact hE.card_two e he
  · intro x hx
    rw [hverts, Finset.mem_erase] at hx
    obtain ⟨hxw, hxE⟩ := hx
    have huv_not_f : {u, v} ∉ ((E.filter fun e => x ∈ e).erase {u, w}).erase {v, w} := fun h =>
      huv_not (Finset.mem_filter.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))).1
    by_cases hxu : x = u
    · subst hxu
      have hf : E'.filter (fun e => x ∈ e) =
          insert {x, v} ((E.filter fun e => x ∈ e).erase {x, w}) := by
        ext e; simp only [E', E₀, Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro ⟨rfl | ⟨_, h2, he⟩, hxe⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨h2, he, hxe⟩
        · rintro (rfl | ⟨h2, he, hxe⟩)
          · simp
          · refine ⟨Or.inr ⟨?_, h2, he⟩, hxe⟩
            rintro rfl; simp [huv, hxw] at hxe
      have hnot : {x, v} ∉ (E.filter fun e => x ∈ e).erase {x, w} := fun h =>
        huv_not (Finset.mem_filter.mp (Finset.mem_of_mem_erase h)).1
      rw [hf, Finset.card_insert_of_notMem hnot,
        Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨huw_mem, by simp⟩), hE.deg_two x hxE]
    · by_cases hxv : x = v
      · subst hxv
        have hf : E'.filter (fun e => x ∈ e) =
            insert {u, x} ((E.filter fun e => x ∈ e).erase {x, w}) := by
          ext e; simp only [E', E₀, Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro ⟨rfl | ⟨h1, _, he⟩, hxe⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨h1, he, hxe⟩
          · rintro (rfl | ⟨h1, he, hxe⟩)
            · simp
            · refine ⟨Or.inr ⟨h1, ?_, he⟩, hxe⟩
              rintro rfl; simp [hxu, hxw] at hxe
        have hnot : {u, x} ∉ (E.filter fun e => x ∈ e).erase {x, w} := fun h =>
          huv_not (Finset.mem_filter.mp (Finset.mem_of_mem_erase h)).1
        rw [hf, Finset.card_insert_of_notMem hnot,
          Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hvw_mem, by simp⟩), hE.deg_two x hxE]
      · have hf : E'.filter (fun e => x ∈ e) = E.filter (fun e => x ∈ e) := by
          ext e; simp only [E', E₀, Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro ⟨rfl | ⟨_, _, he⟩, hxe⟩
            · simp [hxu, hxv] at hxe
            · exact ⟨he, hxe⟩
          · rintro ⟨he, hxe⟩
            refine ⟨Or.inr ⟨?_, ?_, he⟩, hxe⟩
            · rintro rfl; simp [hxv, hxw] at hxe
            · rintro rfl; simp [hxu, hxw] at hxe
        rw [hf, hE.deg_two x hxE]
  · intro C hC ⟨z, hz⟩ hcl
    rw [hverts] at hC ⊢
    refine Finset.Subset.antisymm hC ?_
    set D : Finset α := if u ∈ C then insert w C else C
    have hDsub : D ⊆ vertsOf E := by
      intro y hy
      by_cases hu : u ∈ C
      · simp only [D, if_pos hu, Finset.mem_insert] at hy
        rcases hy with rfl | hy
        · exact hwV
        · exact Finset.mem_of_mem_erase (hC hy)
      · simp only [D, if_neg hu] at hy
        exact Finset.mem_of_mem_erase (hC hy)
    have hDne : D.Nonempty := by
      refine ⟨z, ?_⟩
      by_cases hu : u ∈ C <;> simp [D, hu, hz]
    have huv_iff : u ∈ C ↔ v ∈ C :=
      ⟨hcl {u, v} (by simp [E']) u (by simp) v (by simp),
       hcl {u, v} (by simp [E']) v (by simp) u (by simp)⟩
    have hDeq : D = vertsOf E := by
      refine hE.conn D hDsub hDne fun e he a hae b hbe haD => ?_
      by_cases h1 : e = {u, w}
      · subst h1
        simp only [Finset.mem_insert, Finset.mem_singleton] at hae hbe
        have huC : u ∈ C := by
          by_cases hu : u ∈ C
          · exact hu
          · simp only [D, if_neg hu] at haD
            rcases hae with rfl | rfl
            · exact haD
            · exact absurd (Finset.mem_erase.mp (hC haD)).1 (fun h => h rfl)
        simp only [D, if_pos huC, Finset.mem_insert]
        rcases hbe with rfl | rfl
        · exact Or.inr huC
        · exact Or.inl rfl
      · by_cases h2 : e = {v, w}
        · subst h2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hae hbe
          have huC : u ∈ C := by
            by_cases hu : u ∈ C
            · exact hu
            · simp only [D, if_neg hu] at haD
              rcases hae with rfl | rfl
              · exact huv_iff.mpr haD
              · exact absurd (Finset.mem_erase.mp (hC haD)).1 (fun h => h rfl)
          simp only [D, if_pos huC, Finset.mem_insert]
          rcases hbe with rfl | rfl
          · exact Or.inr (huv_iff.mp huC)
          · exact Or.inl rfl
        · have haw : a ≠ w := fun h => (hw_only e he (h ▸ hae)).elim h1 h2
          have haC : a ∈ C := by
            by_cases hu : u ∈ C
            · simp only [D, if_pos hu, Finset.mem_insert, haw, false_or] at haD; exact haD
            · simpa [D, if_neg hu] using haD
          have hbC : b ∈ C :=
            hcl e (Finset.mem_insert_of_mem (by simp [E₀, h1, h2, he])) a hae b hbe haC
          by_cases hu : u ∈ C <;> simp [D, hu, hbC]
    intro y hy
    obtain ⟨hyw, hyE⟩ := Finset.mem_erase.mp hy
    rw [← hDeq] at hyE
    by_cases hu : u ∈ C
    · simpa [D, if_pos hu, hyw] using hyE
    · simpa [D, if_neg hu] using hyE

/-- Vertex link in a pure 2-complex of triangles. -/
private def vlink (B : Finset (Finset α)) (x : α) : Finset (Finset α) :=
  (B.filter fun F => x ∈ F).image fun F => F.erase x

private lemma mem_vlink {B : Finset (Finset α)} (hcard : ∀ F ∈ B, F.card = 3)
    {x : α} {e : Finset α} :
    e ∈ vlink B x ↔ e.card = 2 ∧ x ∉ e ∧ insert x e ∈ B := by
  simp only [vlink, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨F, ⟨hFB, hxF⟩, rfl⟩
    refine ⟨?_, Finset.notMem_erase x F, by rwa [Finset.insert_erase hxF]⟩
    have := hcard F hFB; have := Finset.card_erase_of_mem hxF; omega
  · rintro ⟨he, hxe, hB⟩
    exact ⟨insert x e, ⟨hB, by simp⟩, Finset.erase_insert hxe⟩

/-- Combinatorial 2-sphere invariant satisfied by every proper shelling prefix boundary:
a nonempty dual-connected family of 3-sets in which every vertex link is a link cycle. -/
private structure IsTriSphere (B : Finset (Finset α)) : Prop where
  card_three : ∀ F ∈ B, F.card = 3
  nonempty : B.Nonempty
  links : ∀ x ∈ vertsOf B, IsLinkCycle (vlink B x)
  dualConn : ∀ S : Finset (Finset α), S ⊆ B → S.Nonempty →
    (∀ F ∈ S, ∀ G ∈ B, (F ∩ G).card = 2 → G ∈ S) → S = B

/-- In a `IsTriSphere`, every edge `{a, b}` of a face `F ∈ B` lies in a second face `G ≠ F` of
`B`, and lies in at most two faces of `B`. -/
private lemma IsTriSphere.exists_other_face {B : Finset (Finset α)} (hB : IsTriSphere B)
    {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hF : {a, b, c} ∈ B) :
    ∃ d, d ≠ a ∧ d ≠ b ∧ d ≠ c ∧ {a, b, d} ∈ B := by
  have haV : a ∈ vertsOf B := mem_vertsOf.mpr ⟨{a, b, c}, hF, by simp⟩
  have hlk := hB.links a haV
  have hbc_lk : {b, c} ∈ vlink B a :=
    (mem_vlink hB.card_three).mpr ⟨Finset.card_pair hbc, by simp [hab, hac], hF⟩
  have hbV : b ∈ vertsOf (vlink B a) := mem_vertsOf.mpr ⟨{b, c}, hbc_lk, by simp⟩
  have hdeg := hlk.deg_two b hbV
  have hmem : {b, c} ∈ (vlink B a).filter (fun e => b ∈ e) :=
    Finset.mem_filter.mpr ⟨hbc_lk, by simp⟩
  have hpos : 0 < (((vlink B a).filter fun e => b ∈ e).erase {b, c}).card := by
    rw [Finset.card_erase_of_mem hmem, hdeg]; omega
  obtain ⟨e, he⟩ := Finset.card_pos.mp hpos
  obtain ⟨hne, he_f⟩ := Finset.mem_erase.mp he
  obtain ⟨he_lk, hbe⟩ := Finset.mem_filter.mp he_f
  obtain ⟨he2, hae, hG⟩ := (mem_vlink hB.card_three).mp he_lk
  have hed : (e.erase b).card = 1 := by rw [Finset.card_erase_of_mem hbe, he2]
  obtain ⟨d, hd⟩ := Finset.card_eq_one.mp hed
  have he_eq : e = {b, d} := by
    rw [← Finset.insert_erase hbe, hd]
  subst he_eq
  have hda : d ≠ a := fun h => hae (by simp [h])
  have hdb : d ≠ b := by
    intro h; subst h; simp at he2
  have hdc : d ≠ c := fun h => hne (by rw [h])
  refine ⟨d, hda, hdb, hdc, ?_⟩
  convert hG using 1

private lemma IsTriSphere.edge_unique_two {B : Finset (Finset α)} (hB : IsTriSphere B)
    {a b c d : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (had : a ≠ d) (hbd : b ≠ d)
    (hcd : c ≠ d) (h1 : {a, b, c} ∈ B) (h2 : {a, b, d} ∈ B) {G : Finset α}
    (hG : G ∈ B) (haG : a ∈ G) (hbG : b ∈ G) : G = {a, b, c} ∨ G = {a, b, d} := by
  have haV : a ∈ vertsOf B := mem_vertsOf.mpr ⟨{a, b, c}, h1, by simp⟩
  have hlk := hB.links a haV
  have he1 : {b, c} ∈ (vlink B a).filter (fun e => b ∈ e) :=
    Finset.mem_filter.mpr
      ⟨(mem_vlink hB.card_three).mpr ⟨Finset.card_pair hbc, by simp [hab, hac], h1⟩, by simp⟩
  have he2 : {b, d} ∈ (vlink B a).filter (fun e => b ∈ e) :=
    Finset.mem_filter.mpr
      ⟨(mem_vlink hB.card_three).mpr ⟨Finset.card_pair hbd, by simp [hab, had], h2⟩, by simp⟩
  have hbV : b ∈ vertsOf (vlink B a) := mem_vertsOf.mpr ⟨{b, c}, (Finset.mem_filter.mp he1).1,
    by simp⟩
  have hne : ({b, c} : Finset α) ≠ {b, d} := pair_ne_pair_right hcd hbd
  have hfeq : (vlink B a).filter (fun e => b ∈ e) = {{b, c}, {b, d}} := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl <;> assumption
    · rw [hlk.deg_two b hbV, Finset.card_pair hne]
  have hGe : G.erase a ∈ (vlink B a).filter (fun e => b ∈ e) := by
    refine Finset.mem_filter.mpr ⟨?_, Finset.mem_erase.mpr ⟨hab.symm, hbG⟩⟩
    exact Finset.mem_image.mpr ⟨G, Finset.mem_filter.mpr ⟨hG, haG⟩, rfl⟩
  rw [hfeq, Finset.mem_insert, Finset.mem_singleton] at hGe
  rcases hGe with h | h
  · left; rw [← Finset.insert_erase haG, h]
  · right; rw [← Finset.insert_erase haG, h]

private lemma faces3_four {a b c d : α} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    faces3 ({a, b, c, d} : Finset α) =
      {{a, b, c}, {a, b, d}, {a, c, d}, {b, c, d}} := by
  have hcard4 : ({a, b, c, d} : Finset α).card = 4 := by
    simp [hab, hac, had, hbc, hbd, hcd]
  ext F
  simp only [mem_faces3, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hsub, hF3⟩
    have hdiff : (({a, b, c, d} : Finset α) \ F).card = 1 := by
      rw [Finset.card_sdiff_of_subset hsub, hcard4, hF3]
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hdiff
    have hFeq : F = ({a, b, c, d} : Finset α).erase x := by
      ext y; constructor
      · intro hy
        refine Finset.mem_erase.mpr ⟨?_, hsub hy⟩
        rintro rfl
        have : y ∈ ({a, b, c, d} : Finset α) \ F := hx ▸ Finset.mem_singleton_self y
        exact (Finset.mem_sdiff.mp this).2 hy
      · intro hy
        obtain ⟨hyx, hy4⟩ := Finset.mem_erase.mp hy
        by_contra hny
        have : y ∈ ({x} : Finset α) := hx ▸ Finset.mem_sdiff.mpr ⟨hy4, hny⟩
        exact hyx (Finset.mem_singleton.mp this)
    have hx4 : x ∈ ({a, b, c, d} : Finset α) :=
      (Finset.mem_sdiff.mp (hx ▸ Finset.mem_singleton_self x)).1
    subst hFeq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx4
    rcases hx4 with rfl | rfl | rfl | rfl
    · right; right; right
      ext y; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun h => h.2.resolve_left h.1,
        fun h => ⟨by rintro rfl; rcases h with rfl | rfl | rfl <;> contradiction, Or.inr h⟩⟩
    · right; right; left
      ext y; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hne, rfl | rfl | h⟩
        · exact Or.inl rfl
        · exact absurd rfl hne
        · exact Or.inr h
      · rintro (rfl | rfl | rfl)
        · exact ⟨hab, by simp⟩
        · exact ⟨hbc.symm, by simp⟩
        · exact ⟨hbd.symm, by simp⟩
    · right; left
      ext y; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hne, rfl | rfl | rfl | rfl⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact absurd rfl hne
        · exact Or.inr (Or.inr rfl)
      · rintro (rfl | rfl | rfl)
        · exact ⟨hac, by simp⟩
        · exact ⟨hbc, by simp⟩
        · exact ⟨hcd.symm, by simp⟩
    · left
      ext y; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hne, rfl | rfl | rfl | rfl⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
        · exact absurd rfl hne
      · rintro (rfl | rfl | rfl)
        · exact ⟨had, by simp⟩
        · exact ⟨hbd, by simp⟩
        · exact ⟨hcd, by simp⟩
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨by intro y; grind, by simp [hab, hac, hbc]⟩
    · exact ⟨by intro y; grind, by simp [hab, had, hbd]⟩
    · exact ⟨by intro y; grind, by simp [hac, had, hcd]⟩
    · exact ⟨by intro y; grind, by simp [hbc, hbd, hcd]⟩

private lemma card_inter_two_of_sub {F G : Finset α} {u v : α} (huv : u ≠ v)
    (hu : u ∈ F ∩ G) (hv : v ∈ F ∩ G) (hF : F.card = 3) (hG : G.card = 3) (hne : F ≠ G) :
    (F ∩ G).card = 2 := by
  have hge : 2 ≤ (F ∩ G).card := by
    rw [← Finset.card_pair huv]
    refine Finset.card_le_card fun y hy => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl <;> assumption
  have hle : (F ∩ G).card ≤ 3 := hF ▸ Finset.card_le_card Finset.inter_subset_left
  by_cases h3 : (F ∩ G).card = 3
  · exfalso; apply hne
    have h1 : F ∩ G = F := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
    have h2 : F ∩ G = G := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
    exact h1.symm.trans h2
  · omega

private lemma erase_triple_first {x y z : α} (hxy : x ≠ y) (hxz : x ≠ z) :
    ({x, y, z} : Finset α).erase x = {y, z} :=
  Finset.erase_insert (by simp [hxy, hxz])

private lemma erase_triple_second {x y z : α} (hxy : x ≠ y) (hyz : y ≠ z) :
    ({x, y, z} : Finset α).erase y = {x, z} := by
  have : ({x, y, z} : Finset α) = insert y {x, z} := by grind
  rw [this]; exact Finset.erase_insert (by simp [hxy.symm, hyz])

private lemma erase_triple_third {x y z : α} (hxz : x ≠ z) (hyz : y ≠ z) :
    ({x, y, z} : Finset α).erase z = {x, y} := by
  have : ({x, y, z} : Finset α) = insert z {x, y} := by grind
  rw [this]; exact Finset.erase_insert (by simp [hxz.symm, hyz.symm])

/-- Base case: the four triangular faces of a single tetrahedron form a `IsTriSphere`. -/
private lemma isTriSphere_faces3 {s : Finset α} (hs : s.card = 4) :
    IsTriSphere (faces3 s) := by
  obtain ⟨a, t1, hat1, rfl, ht1⟩ : ∃ a t1, a ∉ t1 ∧ insert a t1 = s ∧ t1.card = 3 := by
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
    exact ⟨a, s.erase a, Finset.notMem_erase a s, Finset.insert_erase ha,
      by rw [Finset.card_erase_of_mem ha, hs]⟩
  obtain ⟨b, t2, hbt2, rfl, ht2⟩ : ∃ b t2, b ∉ t2 ∧ insert b t2 = t1 ∧ t2.card = 2 := by
    obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < t1.card)
    exact ⟨b, t1.erase b, Finset.notMem_erase b t1, Finset.insert_erase hb,
      by rw [Finset.card_erase_of_mem hb, ht1]⟩
  obtain ⟨c, d, hcd, rfl⟩ := Finset.card_eq_two.mp ht2
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hat1 hbt2
  have hab : a ≠ b := hat1.1; have hac : a ≠ c := hat1.2.1; have had : a ≠ d := hat1.2.2
  have hbc : b ≠ c := hbt2.1; have hbd : b ≠ d := hbt2.2
  have hf4 := faces3_four hab hac had hbc hbd hcd
  have hcard : ∀ F ∈ faces3 {a, b, c, d}, F.card = 3 := fun _ h => (mem_faces3.mp h).2
  refine ⟨hcard, ⟨{a, b, c}, by simp [hf4]⟩, ?_, ?_⟩
  · have hlink : ∀ x y z w : α, x ≠ y → x ≠ z → x ≠ w → y ≠ z → y ≠ w → z ≠ w →
        ({x, y, z, w} : Finset α) = {a, b, c, d} →
        vlink (faces3 {a, b, c, d}) x = triEdges y z w := by
      intro x y z w hxy hxz hxw hyz hyw hzw heq
      rw [← heq, faces3_four hxy hxz hxw hyz hyw hzw]
      ext e
      rw [mem_vlink (by rw [← faces3_four hxy hxz hxw hyz hyw hzw, heq]; exact hcard)]
      simp only [triEdges, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨he2, hxe, h1 | h2 | h3 | h4⟩
        · left; rw [← Finset.erase_insert hxe, h1, erase_triple_first hxy hxz]
        · right; left; rw [← Finset.erase_insert hxe, h2, erase_triple_first hxy hxw]
        · right; right; rw [← Finset.erase_insert hxe, h3, erase_triple_first hxz hxw]
        · exfalso; have : x ∈ ({y, z, w} : Finset α) := h4 ▸ by simp
          simp [hxy, hxz, hxw] at this
      · rintro (rfl | rfl | rfl)
        · exact ⟨Finset.card_pair hyz, by simp [hxy, hxz], Or.inl rfl⟩
        · exact ⟨Finset.card_pair hyw, by simp [hxy, hxw], Or.inr (Or.inl rfl)⟩
        · exact ⟨Finset.card_pair hzw, by simp [hxz, hxw], Or.inr (Or.inr (Or.inl rfl))⟩
    intro x hx
    obtain ⟨F, hF, hxF⟩ := mem_vertsOf.mp hx
    have hx4 : x ∈ ({a, b, c, d} : Finset α) := (mem_faces3.mp hF).1 hxF
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx4
    rcases hx4 with rfl | rfl | rfl | rfl
    · rw [hlink x b c d hab hac had hbc hbd hcd rfl]
      exact isLinkCycle_triEdges hbc hbd hcd
    · rw [hlink x a c d hab.symm hbc hbd hac had hcd (by grind)]
      exact isLinkCycle_triEdges hac had hcd
    · rw [hlink x a b d hac.symm hbc.symm hcd hab had hbd (by grind)]
      exact isLinkCycle_triEdges hab had hbd
    · rw [hlink x a b c had.symm hbd.symm hcd.symm hab hac hbc (by grind)]
      exact isLinkCycle_triEdges hab hac hbc
  · intro S hS ⟨F, hFS⟩ hcl
    refine Finset.Subset.antisymm hS fun G hGB => ?_
    by_cases hFG : F = G
    · exact hFG ▸ hFS
    · have hFB := hS hFS
      have hsubF := (mem_faces3.mp hFB).1
      have hsubG := (mem_faces3.mp hGB).1
      have hunion : (F ∪ G).card ≤ 4 :=
        (by simp [hab, hac, had, hbc, hbd, hcd] : ({a, b, c, d} : Finset α).card = 4) ▸
          Finset.card_le_card (Finset.union_subset hsubF hsubG)
      have hci := Finset.card_union_add_card_inter F G
      have hF3 := hcard F hFB; have hG3 := hcard G hGB
      have hle : (F ∩ G).card ≤ 2 := by
        by_contra hgt
        have h1 : F ∩ G = F :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
        have h2 : F ∩ G = G :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
        exact hFG (h1.symm.trans h2)
      exact hcl F hFS G hGB (by omega)

/-- 1-to-3 stellar shelling move (`|A| = 1`): replaces `{a, b, c}` by `{a, b, d}, {a, c, d},
{b, c, d}` for a fresh vertex `d ∉ vertsOf B`. -/
private lemma cone_three_eq {a b c x y z : α} (d : α)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (heq : ({x, y, z} : Finset α) = {a, b, c}) :
    ({{a, b, d}, {a, c, d}, {b, c, d}} : Finset (Finset α)) =
      {{x, y, d}, {x, z, d}, {y, z, d}} := by
  have hx : x = a ∨ x = b ∨ x = c := by
    have h : x ∈ ({a, b, c} : Finset α) := by rw [← heq]; simp
    simpa only [Finset.mem_insert, Finset.mem_singleton] using h
  have hy : y = a ∨ y = b ∨ y = c := by
    have h : y ∈ ({a, b, c} : Finset α) := by rw [← heq]; simp
    simpa only [Finset.mem_insert, Finset.mem_singleton] using h
  have hz : z = a ∨ z = b ∨ z = c := by
    have h : z ∈ ({a, b, c} : Finset α) := by rw [← heq]; simp
    simpa only [Finset.mem_insert, Finset.mem_singleton] using h
  have hpair : ∀ u v w : α, ({v, u, w} : Finset α) = {u, v, w} := fun u v w => by
    ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    rcases hz with rfl | rfl | rfl
  all_goals first
    | exact absurd rfl hxy
    | exact absurd rfl hxz
    | exact absurd rfl hyz
    | (try rw [hpair y x d]
       try rw [hpair z x d]
       try rw [hpair z y d]
       try (ext F; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto))

private lemma IsTriSphere.step_one {B : Finset (Finset α)} (hB : IsTriSphere B)
    {a b c d : α} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (hcd : c ≠ d) (habc : {a, b, c} ∈ B) (hd : d ∉ vertsOf B) :
    IsTriSphere (insert {a, b, d} (insert {a, c, d} (insert {b, c, d} (B.erase {a, b, c})))) := by
  have hd_not : ∀ G ∈ B, d ∉ G := fun G hG hdG => hd (mem_vertsOf.mpr ⟨G, hG, hdG⟩)
  set B' := insert {a, b, d} (insert {a, c, d} (insert {b, c, d} (B.erase {a, b, c})))
  have hcard' : ∀ F ∈ B', F.card = 3 := by
    intro F hF
    simp only [B', Finset.mem_insert, Finset.mem_erase] at hF
    rcases hF with rfl | rfl | rfl | ⟨_, hF⟩
    · simp [hab, had, hbd]
    · simp [hac, had, hcd]
    · simp [hbc, hbd, hcd]
    · exact hB.card_three F hF
  have hlink_sub : ∀ x y z : α, x ≠ y → x ≠ z → y ≠ z → x ≠ d → y ≠ d → z ≠ d →
      ({x, y, z} : Finset α) = {a, b, c} →
      vlink B' x = insert {y, d} (insert {z, d} ((vlink B x).erase {y, z})) := by
    intro x y z hxy hxz hyz hxd hyd hzd heq
    have h1 : ({x, y, d} : Finset α) ∈ B' := by
      have : x = a ∧ y = b ∨ x = b ∧ y = a ∨ x = a ∧ y = c ∨ x = c ∧ y = a ∨
          x = b ∧ y = c ∨ x = c ∧ y = b := by
        have hx : x ∈ ({a, b, c} : Finset α) := heq ▸ by simp
        have hy : y ∈ ({a, b, c} : Finset α) := heq ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy; grind
      rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Finset.mem_insert_self _ _
      · convert Finset.mem_insert_self {y, x, d} _ using 1; grind
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      · convert Finset.mem_insert_of_mem (Finset.mem_insert_self {y, x, d} _) using 1
        grind
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      · convert Finset.mem_insert_of_mem
          (Finset.mem_insert_of_mem (Finset.mem_insert_self {y, x, d} _)) using 1
        grind
    have h2 : ({x, z, d} : Finset α) ∈ B' := by
      have : x = a ∧ z = b ∨ x = b ∧ z = a ∨ x = a ∧ z = c ∨ x = c ∧ z = a ∨
          x = b ∧ z = c ∨ x = c ∧ z = b := by
        have hx : x ∈ ({a, b, c} : Finset α) := heq ▸ by simp
        have hz : z ∈ ({a, b, c} : Finset α) := heq ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hz; grind
      rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Finset.mem_insert_self _ _
      · convert Finset.mem_insert_self {z, x, d} _ using 1; grind
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      · convert Finset.mem_insert_of_mem (Finset.mem_insert_self {z, x, d} _) using 1
        grind
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      · convert Finset.mem_insert_of_mem
          (Finset.mem_insert_of_mem (Finset.mem_insert_self {z, x, d} _)) using 1
        grind
    have hB'set : B' = insert {x, y, d} (insert {x, z, d} (insert {y, z, d}
        (B.erase {x, y, z}))) := by
      have hu1 : B' = ({{a, b, d}, {a, c, d}, {b, c, d}} : Finset (Finset α)) ∪
          B.erase {a, b, c} := by
        ext F; simp only [B', Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, or_assoc]
      rw [hu1, cone_three_eq d hxy hxz hyz heq, ← heq]
      ext F; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, or_assoc]
    ext e
    rw [mem_vlink hcard']
    simp only [Finset.mem_insert, Finset.mem_erase, mem_vlink hB.card_three]
    constructor
    · rintro ⟨he2, hxe, hFB'⟩
      rw [hB'set] at hFB'
      simp only [Finset.mem_insert, Finset.mem_erase] at hFB'
      rcases hFB' with h | h | h | ⟨hne, hFB⟩
      · left; rw [← Finset.erase_insert hxe, h, erase_triple_first hxy hxd]
      · right; left; rw [← Finset.erase_insert hxe, h, erase_triple_first hxz hxd]
      · exfalso
        have hx' : x ∈ ({y, z, d} : Finset α) := by rw [← h]; exact Finset.mem_insert_self x e
        simp [hxy, hxz, hxd] at hx'
      · right; right; refine ⟨?_, he2, hxe, hFB⟩
        rintro rfl; exact hne rfl
    · rintro (rfl | rfl | ⟨hne, he2, hxe, hFB⟩)
      · exact ⟨Finset.card_pair hyd, by simp [hxy, hxd], h1⟩
      · exact ⟨Finset.card_pair hzd, by simp [hxz, hxd], h2⟩
      · refine ⟨he2, hxe, ?_⟩
        rw [hB'set]
        refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_erase.mpr ⟨?_, hFB⟩)))
        intro h; apply hne
        rw [← Finset.erase_insert hxe, h, erase_triple_first hxy hxz]
  refine ⟨hcard', ⟨{a, b, d}, by simp [B']⟩, ?_, ?_⟩
  · intro x hx
    have hnot_d_lk : ∀ u : α, d ∉ vertsOf (vlink B u) := by
      intro u hdu
      obtain ⟨e, he, hde⟩ := mem_vertsOf.mp hdu
      obtain ⟨_, _, hG⟩ := (mem_vlink hB.card_three).mp he
      exact hd_not _ hG (Finset.mem_insert_of_mem hde)
    by_cases hxd : x = d
    · subst hxd
      have hlkd : vlink B' x = triEdges a b c := by
        ext e
        simp only [mem_vlink hcard', triEdges, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨he2, hxe, hFB'⟩
          simp only [B', Finset.mem_insert, Finset.mem_erase] at hFB'
          rcases hFB' with h | h | h | ⟨_, hFB⟩
          · left; rw [← Finset.erase_insert hxe, h, erase_triple_third had hbd]
          · right; left; rw [← Finset.erase_insert hxe, h, erase_triple_third had hcd]
          · right; right; rw [← Finset.erase_insert hxe, h, erase_triple_third hbd hcd]
          · exact absurd (Finset.mem_insert_self x e) (hd_not _ hFB)
        · rintro (rfl | rfl | rfl)
          · refine ⟨Finset.card_pair hab, by simp [had.symm, hbd.symm], ?_⟩
            convert Finset.mem_insert_self {a, b, x} _ using 1; grind
          · refine ⟨Finset.card_pair hac, by simp [had.symm, hcd.symm], ?_⟩
            convert Finset.mem_insert_of_mem (Finset.mem_insert_self {a, c, x} _) using 1
            grind
          · refine ⟨Finset.card_pair hbc, by simp [hbd.symm, hcd.symm], ?_⟩
            convert Finset.mem_insert_of_mem
              (Finset.mem_insert_of_mem (Finset.mem_insert_self {b, c, x} _)) using 1
            grind
      rw [hlkd]; exact isLinkCycle_triEdges hab hac hbc
    · by_cases hxa : x = a
      · subst hxa
        rw [hlink_sub x b c hab hac hbc had hbd hcd rfl]
        refine (hB.links x (mem_vertsOf.mpr ⟨{x, b, c}, habc, by simp⟩)).subdivide ?_ (hnot_d_lk x)
        exact (mem_vlink hB.card_three).mpr ⟨Finset.card_pair hbc, by simp [hab, hac], habc⟩
      · by_cases hxb : x = b
        · subst hxb
          rw [hlink_sub x a c hab.symm hbc hac hbd had hcd (by grind)]
          refine (hB.links x (mem_vertsOf.mpr ⟨{a, x, c}, habc, by simp⟩)).subdivide ?_
            (hnot_d_lk x)
          refine (mem_vlink hB.card_three).mpr ⟨Finset.card_pair hac, by simp [hab.symm, hbc], ?_⟩
          convert habc using 1; grind
        · by_cases hxc : x = c
          · subst hxc
            rw [hlink_sub x a b hac.symm hbc.symm hab hcd had hbd (by grind)]
            refine (hB.links x (mem_vertsOf.mpr ⟨{a, b, x}, habc, by simp⟩)).subdivide ?_
              (hnot_d_lk x)
            refine (mem_vlink hB.card_three).mpr
              ⟨Finset.card_pair hab, by simp [hac.symm, hbc.symm], ?_⟩
            convert habc using 1; grind
          · have hlk_eq : vlink B' x = vlink B x := by
              ext e
              simp only [mem_vlink hcard', mem_vlink hB.card_three, B', Finset.mem_insert,
                Finset.mem_erase]
              constructor
              · rintro ⟨he2, hxe, h | h | h | ⟨_, hFB⟩⟩
                · exfalso; have : x ∈ ({a, b, d} : Finset α) := h ▸ by simp
                  simp [hxa, hxb, hxd] at this
                · exfalso; have : x ∈ ({a, c, d} : Finset α) := h ▸ by simp
                  simp [hxa, hxc, hxd] at this
                · exfalso; have : x ∈ ({b, c, d} : Finset α) := h ▸ by simp
                  simp [hxb, hxc, hxd] at this
                · exact ⟨he2, hxe, hFB⟩
              · rintro ⟨he2, hxe, hFB⟩
                refine ⟨he2, hxe, Or.inr (Or.inr (Or.inr ⟨?_, hFB⟩))⟩
                intro h; have : x ∈ ({a, b, c} : Finset α) := h ▸ by simp
                simp [hxa, hxb, hxc] at this
            have hxB : x ∈ vertsOf B := by
              obtain ⟨F, hF, hxF⟩ := mem_vertsOf.mp hx
              simp only [B', Finset.mem_insert, Finset.mem_erase] at hF
              rcases hF with rfl | rfl | rfl | ⟨_, hF⟩
              · simp [hxa, hxb, hxd] at hxF
              · simp [hxa, hxc, hxd] at hxF
              · simp [hxb, hxc, hxd] at hxF
              · exact mem_vertsOf.mpr ⟨F, hF, hxF⟩
            rw [hlk_eq]; exact hB.links x hxB
  · intro S hS ⟨F₀, hF₀⟩ hcl
    refine Finset.Subset.antisymm hS ?_
    have hnew1 : ({a, b, d} : Finset α) ∈ B' := by simp [B']
    have hnew2 : ({a, c, d} : Finset α) ∈ B' := by simp [B']
    have hnew3 : ({b, c, d} : Finset α) ∈ B' := by simp [B']
    have hadj12 : (({a, b, d} : Finset α) ∩ {a, c, d}).card = 2 :=
      card_inter_two_of_sub had (by simp) (by simp) (hcard' _ hnew1) (hcard' _ hnew2)
        (fun h => by
          have hc' : c ∈ ({a, b, d} : Finset α) := by rw [h]; simp
          simp [hac.symm, hbc.symm, hcd] at hc')
    have hadj13 : (({a, b, d} : Finset α) ∩ {b, c, d}).card = 2 :=
      card_inter_two_of_sub hbd (by simp) (by simp) (hcard' _ hnew1) (hcard' _ hnew3)
        (fun h => by
          have hc' : c ∈ ({a, b, d} : Finset α) := by rw [h]; simp
          simp [hac.symm, hbc.symm, hcd] at hc')
    have hall_new : ({a, b, d} ∈ S ∨ {a, c, d} ∈ S ∨ {b, c, d} ∈ S) →
        {a, b, d} ∈ S ∧ {a, c, d} ∈ S ∧ {b, c, d} ∈ S := by
      intro h
      have h1 : {a, b, d} ∈ S := by
        rcases h with h | h | h
        · exact h
        · exact hcl _ h _ hnew1 (by rwa [Finset.inter_comm])
        · exact hcl _ h _ hnew1 (by rwa [Finset.inter_comm])
      exact ⟨h1, hcl _ h1 _ hnew2 hadj12, hcl _ h1 _ hnew3 hadj13⟩
    have hnbr_new : ∀ G ∈ B.erase {a, b, c}, (G ∩ {a, b, c}).card = 2 →
        (G ∩ {a, b, d}).card = 2 ∨ (G ∩ {a, c, d}).card = 2 ∨ (G ∩ {b, c, d}).card = 2 := by
      intro G hG hint
      obtain ⟨hne, hGB⟩ := Finset.mem_erase.mp hG
      have hG3 := hB.card_three G hGB
      obtain ⟨u, v, huv, huveq⟩ := Finset.card_eq_two.mp hint
      have hu := Finset.mem_inter.mp (huveq ▸ by simp : u ∈ G ∩ {a, b, c})
      have hv := Finset.mem_inter.mp (huveq ▸ by simp : v ∈ G ∩ {a, b, c})
      have hGd : d ∉ G := hd_not G hGB
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu.2 with rfl | rfl | rfl <;> rcases hv.2 with rfl | rfl | rfl
      · exact absurd rfl huv
      · left; exact card_inter_two_of_sub huv (by simp [hu.1]) (by simp [hv.1]) hG3
          (hcard' _ hnew1) (fun h => hGd (h ▸ by simp))
      · right; left; exact card_inter_two_of_sub huv (by simp [hu.1]) (by simp [hv.1]) hG3
          (hcard' _ hnew2) (fun h => hGd (h ▸ by simp))
      · left; exact card_inter_two_of_sub huv (by simp [hu.1]) (by simp [hv.1]) hG3
          (hcard' _ hnew1) (fun h => hGd (h ▸ by simp))
      · exact absurd rfl huv
      · right; right; exact card_inter_two_of_sub huv (by simp [hu.1]) (by simp [hv.1]) hG3
          (hcard' _ hnew3) (fun h => hGd (h ▸ by simp))
      · right; left; exact card_inter_two_of_sub huv (by simp [hu.1]) (by simp [hv.1]) hG3
          (hcard' _ hnew2) (fun h => hGd (h ▸ by simp))
      · right; right; exact card_inter_two_of_sub huv (by simp [hu.1]) (by simp [hv.1]) hG3
          (hcard' _ hnew3) (fun h => hGd (h ▸ by simp))
      · exact absurd rfl huv
    obtain ⟨w, hwa, hwb, hwc, habw⟩ := hB.exists_other_face hab hac hbc habc
    have habw_er : {a, b, w} ∈ B.erase {a, b, c} :=
      Finset.mem_erase.mpr ⟨fun h => hwc (by
        have : w ∈ ({a, b, c} : Finset α) := h ▸ by simp
        simpa [hwa, hwb] using this), habw⟩
    have habw_adj : (({a, b, w} : Finset α) ∩ {a, b, d}).card = 2 :=
      card_inter_two_of_sub hab (by simp) (by simp) (hB.card_three _ habw) (hcard' _ hnew1)
        (fun h => hd_not _ habw (h ▸ by simp))
    set T : Finset (Finset α) :=
      if {a, b, d} ∈ S then insert {a, b, c} (S ∩ B.erase {a, b, c}) else S ∩ B.erase {a, b, c}
    have hTsub : T ⊆ B := by
      intro G hG
      by_cases h1 : {a, b, d} ∈ S
      · simp only [T, if_pos h1, Finset.mem_insert, Finset.mem_inter, Finset.mem_erase] at hG
        rcases hG with rfl | ⟨_, _, hGB⟩ <;> assumption
      · simp only [T, if_neg h1, Finset.mem_inter, Finset.mem_erase] at hG
        exact hG.2.2
    have hTne : T.Nonempty := by
      have hF₀' := hS hF₀
      simp only [B', Finset.mem_insert] at hF₀'
      rcases hF₀' with rfl | rfl | rfl | hF₀er
      · exact ⟨{a, b, c}, by simp [T, if_pos hF₀]⟩
      · have h1 := (hall_new (Or.inr (Or.inl hF₀))).1
        exact ⟨{a, b, c}, by simp [T, if_pos h1]⟩
      · have h1 := (hall_new (Or.inr (Or.inr hF₀))).1
        exact ⟨{a, b, c}, by simp [T, if_pos h1]⟩
      · refine ⟨F₀, ?_⟩
        by_cases h1 : {a, b, d} ∈ S <;> simp [T, h1, hF₀, hF₀er]
    have hTeq : T = B := by
      refine hB.dualConn T hTsub hTne fun F hFT G hGB hint => ?_
      by_cases hGabc : G = {a, b, c}
      · subst hGabc
        by_cases hFabc : F = {a, b, c}
        · exact hFabc ▸ hFT
        · have hFS : F ∈ S ∧ F ∈ B.erase {a, b, c} := by
            by_cases h1 : {a, b, d} ∈ S
            · simpa [T, if_pos h1, hFabc] using hFT
            · simpa [T, if_neg h1] using hFT
          have h1 : {a, b, d} ∈ S := by
            rcases hnbr_new F hFS.2 hint with h | h | h
            · exact (hall_new (Or.inl (hcl F hFS.1 _ hnew1 h))).1
            · exact (hall_new (Or.inr (Or.inl (hcl F hFS.1 _ hnew2 h)))).1
            · exact (hall_new (Or.inr (Or.inr (hcl F hFS.1 _ hnew3 h)))).1
          simp [T, if_pos h1]
      · have hGer : G ∈ B.erase {a, b, c} := Finset.mem_erase.mpr ⟨hGabc, hGB⟩
        have hGB' : G ∈ B' := by simp [B', hGer]
        have hGS : G ∈ S := by
          by_cases hFabc : F = {a, b, c}
          · subst hFabc
            have h1 : {a, b, d} ∈ S := by
              by_cases h1 : {a, b, d} ∈ S
              · exact h1
              · simp [T, if_neg h1] at hFT
            obtain ⟨hs1, hs2, hs3⟩ := hall_new (Or.inl h1)
            rcases hnbr_new G hGer (by rwa [Finset.inter_comm]) with h | h | h
            · exact hcl _ hs1 G hGB' (by rwa [Finset.inter_comm])
            · exact hcl _ hs2 G hGB' (by rwa [Finset.inter_comm])
            · exact hcl _ hs3 G hGB' (by rwa [Finset.inter_comm])
          · have hFS : F ∈ S := by
              by_cases h1 : {a, b, d} ∈ S
              · exact ((by simpa [T, if_pos h1, hFabc] using hFT : F ∈ S ∧ _)).1
              · exact ((by simpa [T, if_neg h1] using hFT : F ∈ S ∧ _)).1
            exact hcl F hFS G hGB' hint
        by_cases h1 : {a, b, d} ∈ S <;> simp [T, h1, hGS, hGer]
    have habwS : {a, b, w} ∈ S := by
      have : {a, b, w} ∈ T := hTeq.symm ▸ habw
      have hne : ({a, b, w} : Finset α) ≠ {a, b, c} := (Finset.mem_erase.mp habw_er).1
      by_cases h1 : {a, b, d} ∈ S
      · exact ((by simpa [T, if_pos h1, hne] using this : _ ∧ _)).1
      · exact ((by simpa [T, if_neg h1] using this : _ ∧ _)).1
    obtain ⟨hs1, hs2, hs3⟩ := hall_new (Or.inl (hcl _ habwS _ hnew1 habw_adj))
    intro G hG
    simp only [B', Finset.mem_insert] at hG
    rcases hG with rfl | rfl | rfl | hGer
    · exact hs1
    · exact hs2
    · exact hs3
    · have hGT : G ∈ T := hTeq.symm ▸ Finset.mem_of_mem_erase hGer
      obtain ⟨hne, hGB⟩ := Finset.mem_erase.mp hGer
      simpa [T, if_pos hs1, hne, hGB] using hGT

/-- 2-to-2 bistellar flip (`|A| = 2`): replaces `{a, b, c}, {a, b, d}` by `{a, c, d}, {b, c, d}`
when no face of `B` contains `{c, d}`. -/
private lemma IsTriSphere.step_two {B : Finset (Finset α)} (hB : IsTriSphere B)
    {a b c d : α} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (hcd : c ≠ d) (habc : {a, b, c} ∈ B) (habd : {a, b, d} ∈ B)
    (hno_cd : ∀ G ∈ B, ¬ ({c, d} : Finset α) ⊆ G) :
    IsTriSphere (insert {a, c, d} (insert {b, c, d} ((B.erase {a, b, c}).erase {a, b, d}))) := by
  have hnot_cd : ∀ G ∈ B, c ∈ G → d ∈ G → False := fun G hG hcG hdG =>
    hno_cd G hG (by
      intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl <;> assumption)
  set B₀ := (B.erase {a, b, c}).erase {a, b, d}
  set B' := insert {a, c, d} (insert {b, c, d} B₀)
  have hcard' : ∀ F ∈ B', F.card = 3 := by
    intro F hF
    simp only [B', B₀, Finset.mem_insert, Finset.mem_erase] at hF
    rcases hF with rfl | rfl | ⟨_, _, hF⟩
    · simp [hac, had, hcd]
    · simp [hbc, hbd, hcd]
    · exact hB.card_three F hF
  refine ⟨hcard', ⟨{a, c, d}, by simp [B']⟩, ?_, ?_⟩
  · have hsmooth : ∀ x y : α, x ≠ y → x ≠ c → x ≠ d → y ≠ c → y ≠ d →
        ({x, y} : Finset α) = {a, b} →
        vlink B' x = insert {c, d} (((vlink B x).erase {y, c}).erase {y, d}) := by
      intro x y hxy hxc hxd hyc hyd hxyeq
      have hxc_eq : ({x, y, c} : Finset α) = {a, b, c} := by
        ext u; have := Finset.ext_iff.mp hxyeq u; grind
      have hxd_eq : ({x, y, d} : Finset α) = {a, b, d} := by
        ext u; have := Finset.ext_iff.mp hxyeq u; grind
      have hB'eq : B' = insert {x, c, d} (insert {y, c, d}
          ((B.erase {x, y, c}).erase {x, y, d})) := by
        have hxab : x = a ∧ y = b ∨ x = b ∧ y = a := by
          have hx : x ∈ ({a, b} : Finset α) := hxyeq ▸ by simp
          have hy : y ∈ ({a, b} : Finset α) := hxyeq ▸ by simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy; grind
        ext F; simp only [B', B₀, hxc_eq, hxd_eq, Finset.mem_insert, Finset.mem_erase]
        rcases hxab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
      ext e
      simp only [mem_vlink hcard', Finset.mem_insert, Finset.mem_erase, mem_vlink hB.card_three]
      constructor
      · rintro ⟨he2, hxe, hFB'⟩
        rw [hB'eq] at hFB'
        simp only [Finset.mem_insert, Finset.mem_erase] at hFB'
        rcases hFB' with h | h | ⟨h1, h2, hFB⟩
        · left; rw [← Finset.erase_insert hxe, h, erase_triple_first hxc hxd]
        · exfalso
          have hx' : x ∈ ({y, c, d} : Finset α) := by rw [← h]; exact Finset.mem_insert_self x e
          simp [hxy, hxc, hxd] at hx'
        · right; refine ⟨?_, ?_, he2, hxe, hFB⟩
          · rintro rfl; exact h1 (by grind)
          · rintro rfl; exact h2 (by grind)
      · rintro (rfl | ⟨h1, h2, he2, hxe, hFB⟩)
        · exact ⟨Finset.card_pair hcd, by simp [hxc, hxd], by rw [hB'eq]; simp⟩
        · refine ⟨he2, hxe, ?_⟩
          rw [hB'eq]
          refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (by
            simp only [Finset.mem_erase]
            refine ⟨fun h => h1 ?_, fun h => h2 ?_, hFB⟩
            · rw [← Finset.erase_insert hxe, h, erase_triple_first hxy hxd]
            · rw [← Finset.erase_insert hxe, h, erase_triple_first hxy hxc]))
    have hsub : ∀ z w : α, z ≠ w → a ≠ z → b ≠ z → a ≠ w → b ≠ w →
        ({z, w} : Finset α) = {c, d} →
        vlink B' z = insert {a, w} (insert {b, w} ((vlink B z).erase {a, b})) := by
      intro z w hzw haz hbz haw hbw hzweq
      have hzw_or : z = c ∧ w = d ∨ z = d ∧ w = c := by
        have hz : z ∈ ({c, d} : Finset α) := hzweq ▸ by simp
        have hw : w ∈ ({c, d} : Finset α) := hzweq ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz hw; grind
      have hazw : ({a, z, w} : Finset α) = {a, c, d} := by
        rcases hzw_or with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · grind
      have hbzw : ({b, z, w} : Finset α) = {b, c, d} := by
        rcases hzw_or with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · grind
      ext e
      simp only [mem_vlink hcard', Finset.mem_insert, Finset.mem_erase, mem_vlink hB.card_three]
      constructor
      · rintro ⟨he2, hze, hFB'⟩
        simp only [B', B₀, Finset.mem_insert, Finset.mem_erase] at hFB'
        rcases hFB' with h | h | ⟨h1, h2, hFB⟩
        · left; rw [← hazw] at h; rw [← Finset.erase_insert hze, h, erase_triple_second haz hzw]
        · right; left; rw [← hbzw] at h
          rw [← Finset.erase_insert hze, h, erase_triple_second hbz hzw]
        · right; right; refine ⟨?_, he2, hze, hFB⟩
          rintro rfl
          rcases hzw_or with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact h2 (by grind)
          · exact h1 (by grind)
      · rintro (rfl | rfl | ⟨hne, he2, hze, hFB⟩)
        · refine ⟨Finset.card_pair haw, by simp [haz.symm, hzw], ?_⟩
          have : insert z ({a, w} : Finset α) = {a, c, d} := by
            rw [← hazw]; grind
          rw [this]; simp [B']
        · refine ⟨Finset.card_pair hbw, by simp [hbz.symm, hzw], ?_⟩
          have : insert z ({b, w} : Finset α) = {b, c, d} := by
            rw [← hbzw]; grind
          rw [this]; simp [B']
        · refine ⟨he2, hze, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ?_)⟩
          simp only [B₀, Finset.mem_erase]
          refine ⟨fun h => ?_, fun h => ?_, hFB⟩
          · rcases hzw_or with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hnot_cd _ hFB (by simp) (by rw [h]; simp)
            · apply hne; rw [← Finset.erase_insert hze, h, erase_triple_third had hbd]
          · rcases hzw_or with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · apply hne; rw [← Finset.erase_insert hze, h, erase_triple_third hac hbc]
            · exact hnot_cd _ hFB (by rw [h]; simp) (by simp)
    intro x hx
    by_cases hxa : x = a
    · subst hxa
      rw [hsmooth x b hab hac had hbc hbd rfl, Finset.pair_comm b c, Finset.pair_comm b d]
      refine (hB.links x (mem_vertsOf.mpr ⟨{x, b, c}, habc, by simp⟩)).smooth hcd ?_ ?_ ?_
      · rw [Finset.pair_comm c b]
        exact (mem_vlink hB.card_three).mpr ⟨Finset.card_pair hbc, by simp [hab, hac], habc⟩
      · rw [Finset.pair_comm d b]
        exact (mem_vlink hB.card_three).mpr ⟨Finset.card_pair hbd, by simp [hab, had], habd⟩
      · intro h; obtain ⟨_, _, hG⟩ := (mem_vlink hB.card_three).mp h
        exact hnot_cd _ hG (by simp) (by simp)
    · by_cases hxb : x = b
      · subst hxb
        rw [hsmooth x a hab.symm hbc hbd hac had (Finset.pair_comm x a),
          Finset.pair_comm a c, Finset.pair_comm a d]
        refine (hB.links x (mem_vertsOf.mpr ⟨{a, x, c}, habc, by simp⟩)).smooth hcd ?_ ?_ ?_
        · rw [Finset.pair_comm c a]
          refine (mem_vlink hB.card_three).mpr ⟨Finset.card_pair hac, by simp [hab.symm, hbc], ?_⟩
          convert habc using 1; grind
        · rw [Finset.pair_comm d a]
          refine (mem_vlink hB.card_three).mpr ⟨Finset.card_pair had, by simp [hab.symm, hbd], ?_⟩
          convert habd using 1; grind
        · intro h; obtain ⟨_, _, hG⟩ := (mem_vlink hB.card_three).mp h
          exact hnot_cd _ hG (by simp) (by simp)
      · by_cases hxc : x = c
        · subst hxc
          rw [hsub x d hcd hac hbc had hbd rfl]
          refine (hB.links x (mem_vertsOf.mpr ⟨{a, b, x}, habc, by simp⟩)).subdivide ?_ ?_
          · refine (mem_vlink hB.card_three).mpr
              ⟨Finset.card_pair hab, by simp [hac.symm, hbc.symm], ?_⟩
            convert habc using 1; grind
          · intro hdV; obtain ⟨e, he, hde⟩ := mem_vertsOf.mp hdV
            obtain ⟨_, _, hG⟩ := (mem_vlink hB.card_three).mp he
            exact hnot_cd _ hG (by simp) (Finset.mem_insert_of_mem hde)
        · by_cases hxd : x = d
          · subst hxd
            rw [hsub x c hcd.symm had hbd hac hbc (Finset.pair_comm x c)]
            refine (hB.links x (mem_vertsOf.mpr ⟨{a, b, x}, habd, by simp⟩)).subdivide ?_ ?_
            · refine (mem_vlink hB.card_three).mpr
                ⟨Finset.card_pair hab, by simp [had.symm, hbd.symm], ?_⟩
              convert habd using 1; grind
            · intro hcV; obtain ⟨e, he, hce⟩ := mem_vertsOf.mp hcV
              obtain ⟨_, _, hG⟩ := (mem_vlink hB.card_three).mp he
              exact hnot_cd _ hG (Finset.mem_insert_of_mem hce) (by simp)
          · have hlk_eq : vlink B' x = vlink B x := by
              ext e
              simp only [mem_vlink hcard', mem_vlink hB.card_three, B', B₀, Finset.mem_insert,
                Finset.mem_erase]
              constructor
              · rintro ⟨he2, hxe, h | h | ⟨_, _, hFB⟩⟩
                · exfalso; have : x ∈ ({a, c, d} : Finset α) := h ▸ by simp
                  simp [hxa, hxc, hxd] at this
                · exfalso; have : x ∈ ({b, c, d} : Finset α) := h ▸ by simp
                  simp [hxb, hxc, hxd] at this
                · exact ⟨he2, hxe, hFB⟩
              · rintro ⟨he2, hxe, hFB⟩
                refine ⟨he2, hxe, Or.inr (Or.inr ⟨?_, ?_, hFB⟩)⟩
                · intro h; have : x ∈ ({a, b, d} : Finset α) := h ▸ by simp
                  simp [hxa, hxb, hxd] at this
                · intro h; have : x ∈ ({a, b, c} : Finset α) := h ▸ by simp
                  simp [hxa, hxb, hxc] at this
            have hxB : x ∈ vertsOf B := by
              obtain ⟨F, hF, hxF⟩ := mem_vertsOf.mp hx
              simp only [B', B₀, Finset.mem_insert, Finset.mem_erase] at hF
              rcases hF with rfl | rfl | ⟨_, _, hF⟩
              · simp [hxa, hxc, hxd] at hxF
              · simp [hxb, hxc, hxd] at hxF
              · exact mem_vertsOf.mpr ⟨F, hF, hxF⟩
            rw [hlk_eq]; exact hB.links x hxB
  · intro S hS ⟨F₀, hF₀⟩ hcl
    refine Finset.Subset.antisymm hS ?_
    have hn1 : ({a, c, d} : Finset α) ∈ B' := by simp [B']
    have hn2 : ({b, c, d} : Finset α) ∈ B' := by simp [B']
    have hadj12 : (({a, c, d} : Finset α) ∩ {b, c, d}).card = 2 :=
      card_inter_two_of_sub hcd (by simp) (by simp) (hcard' _ hn1) (hcard' _ hn2)
        (fun h => by
          have hb' : b ∈ ({a, c, d} : Finset α) := by rw [h]; simp
          simp [hab.symm, hbc, hbd] at hb')
    have hboth : ({a, c, d} ∈ S ∨ {b, c, d} ∈ S) → {a, c, d} ∈ S ∧ {b, c, d} ∈ S := by
      rintro (h | h)
      · exact ⟨h, hcl _ h _ hn2 hadj12⟩
      · exact ⟨hcl _ h _ hn1 (by rwa [Finset.inter_comm]), h⟩
    have hnbr : ∀ G ∈ B₀, ((G ∩ {a, b, c}).card = 2 ∨ (G ∩ {a, b, d}).card = 2) →
        (G ∩ {a, c, d}).card = 2 ∨ (G ∩ {b, c, d}).card = 2 := by
      intro G hG hint
      simp only [B₀, Finset.mem_erase] at hG
      obtain ⟨hne2, hne1, hGB⟩ := hG
      have hG3 := hB.card_three G hGB
      have hnot_ab : ¬ (a ∈ G ∧ b ∈ G) := fun ⟨ha, hb⟩ =>
        (hB.edge_unique_two hab hac hbc had hbd hcd habc habd hGB ha hb).elim hne1 hne2
      have hnot_Gcd : ¬ (c ∈ G ∧ d ∈ G) := fun ⟨hc, hd⟩ => hnot_cd G hGB hc hd
      rcases hint with h | h
      · have hne1' : G ≠ {a, c, d} := fun hh => hnot_Gcd ⟨by simp [hh], by simp [hh]⟩
        have hne2' : G ≠ {b, c, d} := fun hh => hnot_Gcd ⟨by simp [hh], by simp [hh]⟩
        have hacG : a ∈ G ∧ c ∈ G → (G ∩ {a, c, d}).card = 2 := fun ⟨h1', h2'⟩ =>
          card_inter_two_of_sub hac (by simp [h1']) (by simp [h2']) hG3 (hcard' _ hn1) hne1'
        have hbcG : b ∈ G ∧ c ∈ G → (G ∩ {b, c, d}).card = 2 := fun ⟨h1', h2'⟩ =>
          card_inter_two_of_sub hbc (by simp [h1']) (by simp [h2']) hG3 (hcard' _ hn2) hne2'
        obtain ⟨u, v, huv, heq⟩ := Finset.card_eq_two.mp h
        have hu := Finset.mem_inter.mp (show u ∈ G ∩ {a, b, c} by rw [heq]; simp)
        have hv := Finset.mem_inter.mp (show v ∈ G ∩ {a, b, c} by rw [heq]; simp)
        rcases hu with ⟨huG, hu2⟩; rcases hv with ⟨hvG, hv2⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu2 hv2
        rcases hu2 with rfl | rfl | rfl <;> rcases hv2 with rfl | rfl | rfl
        · exact absurd rfl huv
        · exact absurd ⟨huG, hvG⟩ hnot_ab
        · exact Or.inl (hacG ⟨huG, hvG⟩)
        · exact absurd ⟨hvG, huG⟩ hnot_ab
        · exact absurd rfl huv
        · exact Or.inr (hbcG ⟨huG, hvG⟩)
        · exact Or.inl (hacG ⟨hvG, huG⟩)
        · exact Or.inr (hbcG ⟨hvG, huG⟩)
        · exact absurd rfl huv
      · have hne1' : G ≠ {a, c, d} := fun hh => hnot_Gcd ⟨by simp [hh], by simp [hh]⟩
        have hne2' : G ≠ {b, c, d} := fun hh => hnot_Gcd ⟨by simp [hh], by simp [hh]⟩
        have hadG : a ∈ G ∧ d ∈ G → (G ∩ {a, c, d}).card = 2 := fun ⟨h1', h2'⟩ =>
          card_inter_two_of_sub had (by simp [h1']) (by simp [h2']) hG3 (hcard' _ hn1) hne1'
        have hbdG : b ∈ G ∧ d ∈ G → (G ∩ {b, c, d}).card = 2 := fun ⟨h1', h2'⟩ =>
          card_inter_two_of_sub hbd (by simp [h1']) (by simp [h2']) hG3 (hcard' _ hn2) hne2'
        obtain ⟨u, v, huv, heq⟩ := Finset.card_eq_two.mp h
        have hu := Finset.mem_inter.mp (show u ∈ G ∩ {a, b, d} by rw [heq]; simp)
        have hv := Finset.mem_inter.mp (show v ∈ G ∩ {a, b, d} by rw [heq]; simp)
        rcases hu with ⟨huG, hu2⟩; rcases hv with ⟨hvG, hv2⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu2 hv2
        rcases hu2 with rfl | rfl | rfl <;> rcases hv2 with rfl | rfl | rfl
        · exact absurd rfl huv
        · exact absurd ⟨huG, hvG⟩ hnot_ab
        · exact Or.inl (hadG ⟨huG, hvG⟩)
        · exact absurd ⟨hvG, huG⟩ hnot_ab
        · exact absurd rfl huv
        · exact Or.inr (hbdG ⟨huG, hvG⟩)
        · exact Or.inl (hadG ⟨hvG, huG⟩)
        · exact Or.inr (hbdG ⟨hvG, huG⟩)
        · exact absurd rfl huv
    have hacb : ({a, c, b} : Finset α) ∈ B := by
      convert habc using 1; ext u; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    obtain ⟨w, hwa, hwc, hwb, hacw⟩ := hB.exists_other_face hac hab hbc.symm hacb
    have hwd : w ≠ d := fun h => hnot_cd _ hacw (by simp) (by simp [h])
    have hacw0 : {a, c, w} ∈ B₀ := by
      simp only [B₀, Finset.mem_erase]
      refine ⟨fun h => ?_, fun h => ?_, hacw⟩
      · have hb' : b ∈ ({a, c, w} : Finset α) := by rw [h]; simp
        simp [hab.symm, hbc, hwb.symm] at hb'
      · have hb' : b ∈ ({a, c, w} : Finset α) := by rw [h]; simp
        simp [hab.symm, hbc, hwb.symm] at hb'
    have hacw_adj : (({a, c, w} : Finset α) ∩ {a, c, d}).card = 2 :=
      card_inter_two_of_sub hac (by simp) (by simp) (hB.card_three _ hacw) (hcard' _ hn1)
        (fun h => hwd (by
          have : w ∈ ({a, c, d} : Finset α) := h ▸ by simp
          simpa [hwa, hwc] using this))
    set T : Finset (Finset α) :=
      if {a, c, d} ∈ S then insert {a, b, c} (insert {a, b, d} (S ∩ B₀)) else S ∩ B₀
    have hTsub : T ⊆ B := by
      intro G hG
      by_cases h1 : {a, c, d} ∈ S
      · simp only [T, if_pos h1, Finset.mem_insert, Finset.mem_inter, B₀, Finset.mem_erase] at hG
        rcases hG with rfl | rfl | ⟨_, _, _, hGB⟩ <;> assumption
      · simp only [T, if_neg h1, Finset.mem_inter, B₀, Finset.mem_erase] at hG
        exact hG.2.2.2
    have hTne : T.Nonempty := by
      have hF₀' := hS hF₀
      simp only [B', Finset.mem_insert] at hF₀'
      rcases hF₀' with rfl | rfl | hF₀0
      · exact ⟨{a, b, c}, by simp [T, if_pos hF₀]⟩
      · exact ⟨{a, b, c}, by simp [T, if_pos (hboth (Or.inr hF₀)).1]⟩
      · refine ⟨F₀, ?_⟩
        by_cases h1 : {a, c, d} ∈ S <;> simp [T, h1, hF₀, hF₀0]
    have hTeq : T = B := by
      refine hB.dualConn T hTsub hTne fun F hFT G hGB hint => ?_
      by_cases hGold : G = {a, b, c} ∨ G = {a, b, d}
      · by_cases hFold : F = {a, b, c} ∨ F = {a, b, d}
        · have h1 : {a, c, d} ∈ S := by
            by_cases h1 : {a, c, d} ∈ S
            · exact h1
            · simp only [T, if_neg h1, Finset.mem_inter, B₀, Finset.mem_erase] at hFT
              rcases hFold with rfl | rfl
              · exact absurd rfl hFT.2.2.1
              · exact absurd rfl hFT.2.1
          rcases hGold with rfl | rfl <;> simp [T, if_pos h1]
        · have hFS : F ∈ S ∧ F ∈ B₀ := by
            by_cases h1 : {a, c, d} ∈ S
            · simp only [T, if_pos h1, Finset.mem_insert] at hFT
              rcases hFT with rfl | rfl | h
              · exact absurd (Or.inl rfl) hFold
              · exact absurd (Or.inr rfl) hFold
              · exact Finset.mem_inter.mp h
            · exact Finset.mem_inter.mp (by simpa [T, if_neg h1] using hFT)
          have h1 : {a, c, d} ∈ S := by
            have hor : (F ∩ {a, b, c}).card = 2 ∨ (F ∩ {a, b, d}).card = 2 := by
              rcases hGold with rfl | rfl
              · exact Or.inl hint
              · exact Or.inr hint
            rcases hnbr F hFS.2 hor with h | h
            · exact (hboth (Or.inl (hcl F hFS.1 _ hn1 h))).1
            · exact (hboth (Or.inr (hcl F hFS.1 _ hn2 h))).1
          rcases hGold with rfl | rfl <;> simp [T, if_pos h1]
      · have hG0 : G ∈ B₀ := by
          simp only [B₀, Finset.mem_erase]; exact ⟨fun h => hGold (Or.inr h),
            fun h => hGold (Or.inl h), hGB⟩
        have hGB' : G ∈ B' := by simp [B', hG0]
        have hGS : G ∈ S := by
          by_cases hFold : F = {a, b, c} ∨ F = {a, b, d}
          · have h1 : {a, c, d} ∈ S := by
              by_cases h1 : {a, c, d} ∈ S
              · exact h1
              · simp only [T, if_neg h1, Finset.mem_inter, B₀, Finset.mem_erase] at hFT
                rcases hFold with rfl | rfl
                · exact absurd rfl hFT.2.2.1
                · exact absurd rfl hFT.2.1
            obtain ⟨hs1, hs2⟩ := hboth (Or.inl h1)
            have hor : (G ∩ {a, b, c}).card = 2 ∨ (G ∩ {a, b, d}).card = 2 := by
              rw [Finset.inter_comm] at hint
              rcases hFold with rfl | rfl
              · exact Or.inl hint
              · exact Or.inr hint
            rcases hnbr G hG0 hor with h | h
            · exact hcl _ hs1 G hGB' (by rwa [Finset.inter_comm])
            · exact hcl _ hs2 G hGB' (by rwa [Finset.inter_comm])
          · have hFS : F ∈ S := by
              by_cases h1 : {a, c, d} ∈ S
              · simp only [T, if_pos h1, Finset.mem_insert] at hFT
                rcases hFT with rfl | rfl | h
                · exact absurd (Or.inl rfl) hFold
                · exact absurd (Or.inr rfl) hFold
                · exact (Finset.mem_inter.mp h).1
              · exact (Finset.mem_inter.mp (by simpa [T, if_neg h1] using hFT)).1
            exact hcl F hFS G hGB' hint
        by_cases h1 : {a, c, d} ∈ S <;> simp [T, h1, hGS, hG0]
    have hacwS : {a, c, w} ∈ S := by
      have hT : {a, c, w} ∈ T := hTeq.symm ▸ hacw
      have hacw0' := hacw0
      simp only [B₀, Finset.mem_erase] at hacw0'
      obtain ⟨h2, h1, _⟩ := hacw0'
      by_cases hs : {a, c, d} ∈ S
      · simpa [T, if_pos hs, h1, h2, hacw0] using hT
      · simpa [T, if_neg hs, hacw0] using hT
    obtain ⟨hs1, hs2⟩ := hboth (Or.inl (hcl _ hacwS _ hn1 hacw_adj))
    intro G hG
    simp only [B', Finset.mem_insert] at hG
    rcases hG with rfl | rfl | hG0
    · exact hs1
    · exact hs2
    · have hGT : G ∈ T := hTeq.symm ▸ (by simp only [B₀, Finset.mem_erase] at hG0; exact hG0.2.2)
      have hG0' := hG0
      simp only [B₀, Finset.mem_erase] at hG0'
      obtain ⟨h2, h1, _⟩ := hG0'
      simpa [T, if_pos hs1, h1, h2, hG0] using hGT

/-- In a `IsTriSphere`, if `{a, b, d}, {a, c, d}, {b, c, d} ∈ B`, then those are the *only*
members of `B` containing `d`. -/
private lemma IsTriSphere.apex_faces_only {B : Finset (Finset α)} (hB : IsTriSphere B)
    {a b c d : α} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (hcd : c ≠ d) (h1 : {a, b, d} ∈ B) (h2 : {a, c, d} ∈ B) (h3 : {b, c, d} ∈ B)
    {G : Finset α} (hGB : G ∈ B) (hdG : d ∈ G) :
    G = {a, b, d} ∨ G = {a, c, d} ∨ G = {b, c, d} := by
  have hdV : d ∈ vertsOf B := mem_vertsOf.mpr ⟨{a, b, d}, h1, by simp⟩
  have hsub : triEdges a b c ⊆ vlink B d := by
    intro e he
    rw [mem_vlink hB.card_three]
    simp only [triEdges, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · refine ⟨Finset.card_pair hab, by simp [had.symm, hbd.symm], ?_⟩
      convert h1 using 1; grind
    · refine ⟨Finset.card_pair hac, by simp [had.symm, hcd.symm], ?_⟩
      convert h2 using 1; grind
    · refine ⟨Finset.card_pair hbc, by simp [hbd.symm, hcd.symm], ?_⟩
      convert h3 using 1; grind
  have hlk_eq := (hB.links d hdV).eq_triEdges_of_subset hab hac hbc hsub
  have hGe : G.erase d ∈ triEdges a b c :=
    hlk_eq ▸ Finset.mem_image.mpr ⟨G, Finset.mem_filter.mpr ⟨hGB, hdG⟩, rfl⟩
  simp only [triEdges, Finset.mem_insert, Finset.mem_singleton] at hGe
  rcases hGe with h | h | h
  · left; rw [← Finset.insert_erase hdG, h]; grind
  · right; left; rw [← Finset.insert_erase hdG, h]; grind
  · right; right; rw [← Finset.insert_erase hdG, h]; grind

/-- 3-to-1 inverse stellar shelling move (`|A| = 3`): replaces `{a, b, d}, {a, c, d}, {b, c, d}`
by `{a, b, c}` when `{a, b, c} ∉ B`. -/
private lemma IsTriSphere.step_three {B : Finset (Finset α)} (hB : IsTriSphere B)
    {a b c d : α} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (hcd : c ≠ d) (h1 : {a, b, d} ∈ B) (h2 : {a, c, d} ∈ B) (h3 : {b, c, d} ∈ B)
    (hnot : {a, b, c} ∉ B) :
    IsTriSphere (insert {a, b, c} (((B.erase {a, b, d}).erase {a, c, d}).erase {b, c, d})) := by
  set B₀ := ((B.erase {a, b, d}).erase {a, c, d}).erase {b, c, d}
  set B' := insert {a, b, c} B₀
  have hcard' : ∀ F ∈ B', F.card = 3 := by
    intro F hF
    simp only [B', B₀, Finset.mem_insert, Finset.mem_erase] at hF
    rcases hF with rfl | ⟨_, _, _, hF⟩
    · simp [hab, hac, hbc]
    · exact hB.card_three F hF
  have hd_not : ∀ G ∈ B', d ∉ G := by
    intro G hG hdG
    simp only [B', B₀, Finset.mem_insert, Finset.mem_erase] at hG
    rcases hG with rfl | ⟨hn3, hn2, hn1, hGB⟩
    · simp [had.symm, hbd.symm, hcd.symm] at hdG
    · rcases hB.apex_faces_only hab hac had hbc hbd hcd h1 h2 h3 hGB hdG with rfl | rfl | rfl
      · exact hn1 rfl
      · exact hn2 rfl
      · exact hn3 rfl
  refine ⟨hcard', ⟨{a, b, c}, by simp [B']⟩, ?_, ?_⟩
  · have hsm : ∀ x y z : α, x ≠ y → x ≠ z → y ≠ z → x ≠ d → y ≠ d → z ≠ d →
        ({x, y, z} : Finset α) = {a, b, c} →
        vlink B' x = insert {y, z} (((vlink B x).erase {y, d}).erase {z, d}) := by
      intro x y z hxy hxz hyz hxd hyd hzd heq
      have hset : ({{a, b, d}, {a, c, d}, {b, c, d}} : Finset (Finset α)) =
          {{x, y, d}, {x, z, d}, {y, z, d}} := cone_three_eq d hxy hxz hyz heq
      have hB0eq : ∀ F, F ∈ B₀ ↔ F ≠ {y, z, d} ∧ F ≠ {x, z, d} ∧ F ≠ {x, y, d} ∧ F ∈ B := by
        intro F
        have hm := Finset.ext_iff.mp hset F
        simp only [B₀, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hm ⊢
        tauto
      ext e
      simp only [mem_vlink hcard', Finset.mem_insert, Finset.mem_erase, mem_vlink hB.card_three]
      constructor
      · rintro ⟨he2, hxe, hFB'⟩
        simp only [B', ← heq, Finset.mem_insert, hB0eq] at hFB'
        rcases hFB' with h | ⟨_, hn2, hn1, hFB⟩
        · left; rw [← Finset.erase_insert hxe, h, erase_triple_first hxy hxz]
        · right; refine ⟨?_, ?_, he2, hxe, hFB⟩
          · rintro rfl; exact hn2 rfl
          · rintro rfl; exact hn1 rfl
      · rintro (rfl | ⟨hn2, hn1, he2, hxe, hFB⟩)
        · exact ⟨Finset.card_pair hyz, by simp [hxy, hxz], by simp [B', ← heq]⟩
        · refine ⟨he2, hxe, Finset.mem_insert_of_mem ((hB0eq _).mpr ⟨?_, ?_, ?_, hFB⟩)⟩
          · intro h
            have hx' : x ∈ ({y, z, d} : Finset α) := by rw [← h]; exact Finset.mem_insert_self x e
            simp [hxy, hxz, hxd] at hx'
          · intro h; apply hn2; rw [← Finset.erase_insert hxe, h, erase_triple_first hxz hxd]
          · intro h; apply hn1; rw [← Finset.erase_insert hxe, h, erase_triple_first hxy hxd]
    intro x hx
    have hxd : x ≠ d := by
      rintro rfl; obtain ⟨G, hG, hdG⟩ := mem_vertsOf.mp hx; exact hd_not G hG hdG
    by_cases hxa : x = a
    · subst hxa
      rw [hsm x b c hab hac hbc had hbd hcd rfl]
      refine (hB.links x (mem_vertsOf.mpr ⟨{x, b, d}, h1, by simp⟩)).smooth hbc ?_ ?_ ?_
      · exact (mem_vlink hB.card_three).mpr ⟨Finset.card_pair hbd, by simp [hab, had], h1⟩
      · exact (mem_vlink hB.card_three).mpr ⟨Finset.card_pair hcd, by simp [hac, had], h2⟩
      · intro h; exact hnot ((mem_vlink hB.card_three).mp h).2.2
    · by_cases hxb : x = b
      · subst hxb
        rw [hsm x a c hab.symm hbc hac hbd had hcd (by grind)]
        refine (hB.links x (mem_vertsOf.mpr ⟨{a, x, d}, h1, by simp⟩)).smooth hac ?_ ?_ ?_
        · refine (mem_vlink hB.card_three).mpr ⟨Finset.card_pair had, by simp [hab.symm, hbd], ?_⟩
          convert h1 using 1; grind
        · exact (mem_vlink hB.card_three).mpr ⟨Finset.card_pair hcd, by simp [hbc, hbd], h3⟩
        · intro h; apply hnot
          convert ((mem_vlink hB.card_three).mp h).2.2 using 1; grind
      · by_cases hxc : x = c
        · subst hxc
          rw [hsm x a b hac.symm hbc.symm hab hcd had hbd (by grind)]
          refine (hB.links x (mem_vertsOf.mpr ⟨{a, x, d}, h2, by simp⟩)).smooth hab ?_ ?_ ?_
          · refine (mem_vlink hB.card_three).mpr
              ⟨Finset.card_pair had, by simp [hac.symm, hcd], ?_⟩
            convert h2 using 1; grind
          · refine (mem_vlink hB.card_three).mpr
              ⟨Finset.card_pair hbd, by simp [hbc.symm, hcd], ?_⟩
            convert h3 using 1; grind
          · intro h; apply hnot
            convert ((mem_vlink hB.card_three).mp h).2.2 using 1; grind
        · have hlk_eq : vlink B' x = vlink B x := by
            ext e
            simp only [mem_vlink hcard', mem_vlink hB.card_three, B', B₀, Finset.mem_insert,
              Finset.mem_erase]
            constructor
            · rintro ⟨he2, hxe, h | ⟨_, _, _, hFB⟩⟩
              · exfalso; have : x ∈ ({a, b, c} : Finset α) := h ▸ by simp
                simp [hxa, hxb, hxc] at this
              · exact ⟨he2, hxe, hFB⟩
            · rintro ⟨he2, hxe, hFB⟩
              refine ⟨he2, hxe, Or.inr ⟨?_, ?_, ?_, hFB⟩⟩
              · intro h; have : x ∈ ({b, c, d} : Finset α) := h ▸ by simp
                simp [hxb, hxc, hxd] at this
              · intro h; have : x ∈ ({a, c, d} : Finset α) := h ▸ by simp
                simp [hxa, hxc, hxd] at this
              · intro h; have : x ∈ ({a, b, d} : Finset α) := h ▸ by simp
                simp [hxa, hxb, hxd] at this
          have hxB : x ∈ vertsOf B := by
            obtain ⟨F, hF, hxF⟩ := mem_vertsOf.mp hx
            simp only [B', B₀, Finset.mem_insert, Finset.mem_erase] at hF
            rcases hF with rfl | ⟨_, _, _, hF⟩
            · simp [hxa, hxb, hxc] at hxF
            · exact mem_vertsOf.mpr ⟨F, hF, hxF⟩
          rw [hlk_eq]; exact hB.links x hxB
  · intro S hS ⟨F₀, hF₀⟩ hcl
    refine Finset.Subset.antisymm hS ?_
    have hnew : ({a, b, c} : Finset α) ∈ B' := by simp [B']
    have hnbr : ∀ G ∈ B₀,
        ((G ∩ {a, b, d}).card = 2 ∨ (G ∩ {a, c, d}).card = 2 ∨ (G ∩ {b, c, d}).card = 2) →
        (G ∩ {a, b, c}).card = 2 := by
      intro G hG hor
      have hGd : d ∉ G := hd_not G (by simp [B', hG])
      simp only [B₀, Finset.mem_erase] at hG
      have hGB := hG.2.2.2
      have hG3 := hB.card_three G hGB
      have hne : G ≠ {a, b, c} := fun h => hnot (h ▸ hGB)
      have hsub : ∀ x y : α, ({x, y} : Finset α) ⊆ {a, b, c} →
          (G ∩ {x, y, d}).card = 2 → (G ∩ {a, b, c}).card = 2 := by
        intro x y hxy_sub h
        obtain ⟨u, v, huv, heq⟩ := Finset.card_eq_two.mp h
        have hu := Finset.mem_inter.mp (show u ∈ G ∩ {x, y, d} by rw [heq]; simp)
        have hv := Finset.mem_inter.mp (show v ∈ G ∩ {x, y, d} by rw [heq]; simp)
        have huabc : u ∈ ({a, b, c} : Finset α) := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu.2 with rfl | rfl | rfl
          · exact hxy_sub (by simp)
          · exact hxy_sub (by simp)
          · exact absurd hu.1 hGd
        have hvabc : v ∈ ({a, b, c} : Finset α) := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv.2 with rfl | rfl | rfl
          · exact hxy_sub (by simp)
          · exact hxy_sub (by simp)
          · exact absurd hv.1 hGd
        exact card_inter_two_of_sub huv (Finset.mem_inter.mpr ⟨hu.1, huabc⟩)
          (Finset.mem_inter.mpr ⟨hv.1, hvabc⟩) hG3 (hcard' _ hnew) hne
      rcases hor with h | h | h
      · exact hsub a b (by intro u hu; simp at hu ⊢; tauto) h
      · exact hsub a c (by intro u hu; simp at hu ⊢; tauto) h
      · exact hsub b c (by intro u hu; simp at hu ⊢; tauto) h
    obtain ⟨w, hwa, hwb, hwd, habw⟩ := hB.exists_other_face hab had hbd h1
    have hwc : w ≠ c := fun h => hnot (h ▸ habw)
    have habw0 : {a, b, w} ∈ B₀ := by
      simp only [B₀, Finset.mem_erase]
      refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, habw⟩
      all_goals
        have hd' : d ∈ ({a, b, w} : Finset α) := by rw [h]; simp
        simp [had.symm, hbd.symm, hwd.symm] at hd'
    have habw_adj : (({a, b, w} : Finset α) ∩ {a, b, c}).card = 2 :=
      card_inter_two_of_sub hab (by simp) (by simp) (hB.card_three _ habw) (hcard' _ hnew)
        (fun h => hwc (by
          have : w ∈ ({a, b, c} : Finset α) := h ▸ by simp
          simpa [hwa, hwb] using this))
    set T : Finset (Finset α) :=
      if {a, b, c} ∈ S then insert {a, b, d} (insert {a, c, d} (insert {b, c, d} (S ∩ B₀)))
      else S ∩ B₀
    have hTsub : T ⊆ B := by
      intro G hG
      by_cases hs : {a, b, c} ∈ S
      · simp only [T, if_pos hs, Finset.mem_insert, Finset.mem_inter, B₀, Finset.mem_erase] at hG
        rcases hG with rfl | rfl | rfl | ⟨_, _, _, _, hGB⟩ <;> assumption
      · simp only [T, if_neg hs, Finset.mem_inter, B₀, Finset.mem_erase] at hG
        exact hG.2.2.2.2
    have hTne : T.Nonempty := by
      have hF₀' := hS hF₀
      simp only [B', Finset.mem_insert] at hF₀'
      rcases hF₀' with rfl | hF₀0
      · exact ⟨{a, b, d}, by simp [T, if_pos hF₀]⟩
      · refine ⟨F₀, ?_⟩
        by_cases hs : {a, b, c} ∈ S <;> simp [T, hs, hF₀, hF₀0]
    have hTeq : T = B := by
      refine hB.dualConn T hTsub hTne fun F hFT G hGB hint => ?_
      by_cases hGold : G = {a, b, d} ∨ G = {a, c, d} ∨ G = {b, c, d}
      · have hs : {a, b, c} ∈ S := by
          by_cases hs : {a, b, c} ∈ S
          · exact hs
          · simp only [T, if_neg hs, Finset.mem_inter] at hFT
            have hor : (F ∩ {a, b, d}).card = 2 ∨ (F ∩ {a, c, d}).card = 2 ∨
                (F ∩ {b, c, d}).card = 2 := by
              rcases hGold with rfl | rfl | rfl
              · exact Or.inl hint
              · exact Or.inr (Or.inl hint)
              · exact Or.inr (Or.inr hint)
            exact hcl F hFT.1 _ hnew (hnbr F hFT.2 hor)
        rcases hGold with rfl | rfl | rfl <;> simp [T, if_pos hs]
      · have hG0 : G ∈ B₀ := by
          simp only [B₀, Finset.mem_erase]
          exact ⟨fun h => hGold (Or.inr (Or.inr h)), fun h => hGold (Or.inr (Or.inl h)),
            fun h => hGold (Or.inl h), hGB⟩
        have hGB' : G ∈ B' := by simp [B', hG0]
        have hGS : G ∈ S := by
          by_cases hFold : F = {a, b, d} ∨ F = {a, c, d} ∨ F = {b, c, d}
          · have hs : {a, b, c} ∈ S := by
              by_cases hs : {a, b, c} ∈ S
              · exact hs
              · simp only [T, if_neg hs, Finset.mem_inter, B₀, Finset.mem_erase] at hFT
                rcases hFold with rfl | rfl | rfl
                · exact absurd rfl hFT.2.2.2.1
                · exact absurd rfl hFT.2.2.1
                · exact absurd rfl hFT.2.1
            have hor : (G ∩ {a, b, d}).card = 2 ∨ (G ∩ {a, c, d}).card = 2 ∨
                (G ∩ {b, c, d}).card = 2 := by
              rw [Finset.inter_comm] at hint
              rcases hFold with rfl | rfl | rfl
              · exact Or.inl hint
              · exact Or.inr (Or.inl hint)
              · exact Or.inr (Or.inr hint)
            exact hcl _ hs G hGB' (by rw [Finset.inter_comm]; exact hnbr G hG0 hor)
          · have hFS : F ∈ S := by
              by_cases hs : {a, b, c} ∈ S
              · simp only [T, if_pos hs, Finset.mem_insert] at hFT
                rcases hFT with rfl | rfl | rfl | h
                · exact absurd (Or.inl rfl) hFold
                · exact absurd (Or.inr (Or.inl rfl)) hFold
                · exact absurd (Or.inr (Or.inr rfl)) hFold
                · exact (Finset.mem_inter.mp h).1
              · exact (Finset.mem_inter.mp (by simpa [T, if_neg hs] using hFT)).1
            exact hcl F hFS G hGB' hint
        by_cases hs : {a, b, c} ∈ S <;> simp [T, hs, hGS, hG0]
    have habwS : {a, b, w} ∈ S := by
      have hT : {a, b, w} ∈ T := hTeq.symm ▸ habw
      have habw0' := habw0
      simp only [B₀, Finset.mem_erase] at habw0'
      obtain ⟨hn3, hn2, hn1, _⟩ := habw0'
      by_cases hs : {a, b, c} ∈ S
      · simpa [T, if_pos hs, hn1, hn2, hn3, habw0] using hT
      · simpa [T, if_neg hs, habw0] using hT
    have hs : {a, b, c} ∈ S := hcl _ habwS _ hnew habw_adj
    intro G hG
    simp only [B', Finset.mem_insert] at hG
    rcases hG with rfl | hG0
    · exact hs
    · have hG0' := hG0
      simp only [B₀, Finset.mem_erase] at hG0'
      obtain ⟨hn3, hn2, hn1, hGB⟩ := hG0'
      have hGT : G ∈ T := hTeq.symm ▸ hGB
      simpa [T, if_pos hs, hn1, hn2, hn3, hG0] using hGT

/-- Degenerate case (`|A| = 4`): if all four faces of a tetrahedron `t` belong to a
`IsTriSphere B`, then `B = faces3 t`. -/
private lemma IsTriSphere.eq_faces3_of_subset {B : Finset (Finset α)} (hB : IsTriSphere B)
    {a b c d : α} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (hcd : c ≠ d) (hsub : faces3 ({a, b, c, d} : Finset α) ⊆ B) :
    B = faces3 {a, b, c, d} := by
  have hf := faces3_four hab hac had hbc hbd hcd
  have h1 : ({a, b, c} : Finset α) ∈ B := hsub (by simp [hf])
  have h2 : ({a, b, d} : Finset α) ∈ B := hsub (by simp [hf])
  have h3 : ({a, c, d} : Finset α) ∈ B := hsub (by simp [hf])
  have h4 : ({b, c, d} : Finset α) ∈ B := hsub (by simp [hf])
  refine (hB.dualConn (faces3 {a, b, c, d}) hsub ⟨{a, b, c}, by simp [hf]⟩ ?_).symm
  intro F hF G hGB hint
  obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < (F ∩ G).card)
  have hu4 : u ∈ ({a, b, c, d} : Finset α) :=
    (mem_faces3.mp hF).1 (Finset.mem_inter.mp hu).1
  have huG : u ∈ G := (Finset.mem_inter.mp hu).2
  rw [hf]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu4 ⊢
  rcases hu4 with rfl | rfl | rfl | rfl
  · have := hB.apex_faces_only hbc hbd hab.symm hcd hac.symm had.symm
      (by convert h1 using 1; grind)
      (by convert h2 using 1; grind)
      (by convert h3 using 1; grind) hGB huG
    rcases this with rfl | rfl | rfl
    · left; grind
    · right; left; grind
    · right; right; left; grind
  · have := hB.apex_faces_only hac had hab hcd hbc.symm hbd.symm
      (by convert h1 using 1; grind)
      (by convert h2 using 1; grind)
      (by convert h4 using 1; grind) hGB huG
    rcases this with rfl | rfl | rfl
    · left; grind
    · right; left; grind
    · right; right; right; grind
  · have := hB.apex_faces_only hab had hac hbd hbc hcd.symm h1
      (by convert h3 using 1; grind)
      (by convert h4 using 1; grind) hGB huG
    rcases this with rfl | rfl | rfl
    · left; rfl
    · right; right; left; grind
    · right; right; right; grind
  · rcases hB.apex_faces_only hab hac had hbc hbd hcd h2 h3 h4 hGB huG with rfl | rfl | rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))

/-- Mod-2 boundary update when inserting a new 3-simplex `t` into `U ⊆ facets` inside a
3-pseudomanifold. -/
private lemma mod2Boundary_insert {facets U : Finset (Finset α)} {t : Finset α}
    (hdeg : ∀ F : Finset α, F.card = 3 → (facets.filter fun s => F ⊆ s).card ≤ 2)
    (hU : U ⊆ facets) (ht : t ∈ facets) (htU : t ∉ U) :
    let A := (faces3 t).filter fun F => ∃ s ∈ U, F ⊆ s
    A ⊆ mod2Boundary U ∧ mod2Boundary U ∩ faces3 t = A ∧
      mod2Boundary (insert t U) = (mod2Boundary U \ A) ∪ (faces3 t \ A) := by
  intro A
  have hle1 : ∀ F ∈ faces3 t, (U.filter fun s => F ⊆ s).card ≤ 1 := by
    intro F hF
    have h2 := hdeg F (mem_faces3.mp hF).2
    have hsub : insert t (U.filter fun s => F ⊆ s) ⊆ facets.filter fun s => F ⊆ s := by
      intro s hs
      rcases Finset.mem_insert.mp hs with rfl | hs
      · exact Finset.mem_filter.mpr ⟨ht, (mem_faces3.mp hF).1⟩
      · obtain ⟨hsU, hFs⟩ := Finset.mem_filter.mp hs
        exact Finset.mem_filter.mpr ⟨hU hsU, hFs⟩
    have hnot : t ∉ U.filter (fun s => F ⊆ s) := fun h => htU (Finset.mem_filter.mp h).1
    have hle := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hnot] at hle
    omega
  have hAsub : A ⊆ mod2Boundary U := by
    intro F hF
    obtain ⟨hFt, s, hsU, hFs⟩ := Finset.mem_filter.mp hF
    have h1 := hle1 F hFt
    have hpos : 0 < (U.filter fun s => F ⊆ s).card :=
      Finset.card_pos.mpr ⟨s, Finset.mem_filter.mpr ⟨hsU, hFs⟩⟩
    exact mem_mod2Boundary.mpr ⟨(mem_faces3.mp hFt).2, by omega⟩
  have hinter : mod2Boundary U ∩ faces3 t = A := by
    refine Finset.Subset.antisymm (fun F hF => ?_)
      (Finset.subset_inter hAsub (Finset.filter_subset _ _))
    obtain ⟨hFB, hFt⟩ := Finset.mem_inter.mp hF
    obtain ⟨_, h1⟩ := mem_mod2Boundary.mp hFB
    obtain ⟨s, hs⟩ := Finset.card_pos.mp (by omega : 0 < (U.filter fun s => F ⊆ s).card)
    obtain ⟨hsU, hFs⟩ := Finset.mem_filter.mp hs
    exact Finset.mem_filter.mpr ⟨hFt, s, hsU, hFs⟩
  refine ⟨hAsub, hinter, ?_⟩
  ext F
  simp only [mem_mod2Boundary, Finset.mem_union, Finset.mem_sdiff, Finset.filter_insert]
  by_cases hFt : F ⊆ t
  · simp only [if_pos hFt]
    by_cases hF3 : F.card = 3
    · have hmem : F ∈ faces3 t := mem_faces3.mpr ⟨hFt, hF3⟩
      have h1 := hle1 F hmem
      have hnot : t ∉ U.filter (fun s => F ⊆ s) := fun h => htU (Finset.mem_filter.mp h).1
      rw [Finset.card_insert_of_notMem hnot]
      have hFA : F ∈ A ↔ 0 < (U.filter fun s => F ⊆ s).card := by
        simp only [A, Finset.mem_filter, hmem, true_and, Finset.card_pos, Finset.Nonempty]
      simp only [hF3, true_and, mem_faces3, hFt, hFA]
      omega
    · simp [hF3, mem_faces3]
  · simp only [if_neg hFt]
    have hnFt : F ∉ faces3 t := fun h => hFt (mem_faces3.mp h).1
    have hnFA : F ∉ A := fun h => hnFt (Finset.mem_filter.mp h).1
    simp [hnFt, hnFA]

/-- Prefix `{e i | i.val ≤ m}` of a facet enumeration. -/
private def shellPrefix {facets : Finset (Finset α)} (e : Fin facets.card ≃ facets) (m : ℕ) :
    Finset (Finset α) :=
  (Finset.univ.filter fun i : Fin facets.card => i.val ≤ m).image fun i => (e i).val

private lemma mem_shellPrefix {facets : Finset (Finset α)} (e : Fin facets.card ≃ facets)
    {m : ℕ} {s : Finset α} :
    s ∈ shellPrefix e m ↔ ∃ i : Fin facets.card, i.val ≤ m ∧ (e i).val = s := by
  simp [shellPrefix]

private lemma shellPrefix_succ {facets : Finset (Finset α)} (e : Fin facets.card ≃ facets)
    {m : ℕ} (hm : m + 1 < facets.card) :
    shellPrefix e (m + 1) = insert (e ⟨m + 1, hm⟩).val (shellPrefix e m) := by
  ext s
  simp only [mem_shellPrefix, Finset.mem_insert]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rcases Nat.eq_or_lt_of_le hi with heq | hlt
    · left; have hfin : (⟨m + 1, hm⟩ : Fin facets.card) = i := Fin.ext heq.symm; rw [hfin]
    · right; exact ⟨i, by omega, rfl⟩
  · rintro (rfl | ⟨i, hi, rfl⟩)
    · exact ⟨⟨m + 1, hm⟩, le_rfl, rfl⟩
    · exact ⟨i, by omega, rfl⟩

private lemma shellPrefix_notMem {facets : Finset (Finset α)} (e : Fin facets.card ≃ facets)
    {m : ℕ} (hm : m + 1 < facets.card) :
    (e ⟨m + 1, hm⟩).val ∉ shellPrefix e m := by
  rw [mem_shellPrefix]
  rintro ⟨i, hi, heq⟩
  have hfin : i = ⟨m + 1, hm⟩ := e.injective (Subtype.ext heq)
  have : i.val = m + 1 := congr_arg Fin.val hfin
  omega

/-- Every prefix boundary of a shelling of a 3-pseudomanifold with nonempty boundary satisfies
`IsTriSphere`. -/
private lemma isTriSphere_shellPrefix {facets : Finset (Finset α)}
    (hcard4 : ∀ s ∈ facets, s.card = 4)
    (hdeg : ∀ F : Finset α, F.card = 3 → (facets.filter fun s => F ⊆ s).card ≤ 2)
    (hbdry : (mod2Boundary facets).Nonempty)
    (e : Fin facets.card ≃ facets)
    (hshell : ∀ i j : Fin facets.card, i < j →
      ∃ k : Fin facets.card, k < j ∧
        ((e i).val ∩ (e j).val) ⊆ ((e k).val ∩ (e j).val) ∧
        ((e k).val ∩ (e j).val).card = 3) :
    ∀ m : ℕ, m < facets.card → IsTriSphere (mod2Boundary (shellPrefix e m)) := by
  intro m
  induction m with
  | zero =>
    intro h0
    have hpre : shellPrefix e 0 = {(e ⟨0, h0⟩).val} := by
      ext s; simp only [mem_shellPrefix, Finset.mem_singleton]
      constructor
      · rintro ⟨i, hi, rfl⟩; congr 2; exact Fin.ext (by simp at hi ⊢; omega)
      · rintro rfl; exact ⟨⟨0, h0⟩, le_rfl, rfl⟩
    have hmod : mod2Boundary {(e ⟨0, h0⟩).val} = faces3 (e ⟨0, h0⟩).val := by
      ext F; simp only [mem_mod2Boundary, mem_faces3, Finset.filter_singleton]
      by_cases h : F ⊆ (e ⟨0, h0⟩).val <;> simp [h]
    rw [hpre, hmod]
    exact isTriSphere_faces3 (hcard4 _ (e ⟨0, h0⟩).property)
  | succ m ih =>
    intro hm1
    have hB : IsTriSphere (mod2Boundary (shellPrefix e m)) := ih (by omega)
    set U := shellPrefix e m
    set B := mod2Boundary U
    set j : Fin facets.card := ⟨m + 1, hm1⟩
    set t := (e j).val
    have hUsub : U ⊆ facets := by
      intro s hs; obtain ⟨i, _, rfl⟩ := (mem_shellPrefix e).mp hs; exact (e i).property
    have ht : t ∈ facets := (e j).property
    have htU : t ∉ U := shellPrefix_notMem e hm1
    obtain ⟨hAsub, hinter, hupd⟩ := mod2Boundary_insert hdeg hUsub ht htU
    set A := (faces3 t).filter fun F => ∃ s ∈ U, F ⊆ s
    rw [shellPrefix_succ e hm1, hupd]
    have hcov : ∀ G ∈ B, ∃ F ∈ A, G ∩ t ⊆ F := by
      intro G hGB
      obtain ⟨_, h1⟩ := mem_mod2Boundary.mp hGB
      obtain ⟨s, hs⟩ := Finset.card_pos.mp (by omega : 0 < (U.filter fun s => G ⊆ s).card)
      obtain ⟨hsU, hGs⟩ := Finset.mem_filter.mp hs
      obtain ⟨i, hi, rfl⟩ := (mem_shellPrefix e).mp hsU
      obtain ⟨k, hkj, hsub, hk3⟩ := hshell i j (Fin.mk_lt_mk.mpr (by omega))
      refine ⟨(e k).val ∩ t, ?_, (Finset.inter_subset_inter_right hGs).trans hsub⟩
      refine Finset.mem_filter.mpr ⟨mem_faces3.mpr ⟨Finset.inter_subset_right, hk3⟩,
        (e k).val, (mem_shellPrefix e).mpr ⟨k, by change k.val < m + 1 at hkj; omega, rfl⟩,
        Finset.inter_subset_left⟩
    have hAne : A.Nonempty := by
      obtain ⟨k, hkj, _, hk3⟩ := hshell ⟨0, by omega⟩ j (Fin.mk_lt_mk.mpr (by omega))
      exact ⟨(e k).val ∩ t, Finset.mem_filter.mpr
        ⟨mem_faces3.mpr ⟨Finset.inter_subset_right, hk3⟩, (e k).val,
          (mem_shellPrefix e).mpr ⟨k, by
            rw [Fin.lt_def] at hkj; simpa using Nat.le_of_lt_succ hkj, rfl⟩,
          Finset.inter_subset_left⟩⟩
    have ht4 : t.card = 4 := hcard4 t ht
    have hA_not4 : A ≠ faces3 t := by
      intro heq
      obtain ⟨a, t1, hat1, ht1eq, ht1⟩ : ∃ a t1, a ∉ t1 ∧ insert a t1 = t ∧ t1.card = 3 := by
        obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < t.card)
        exact ⟨a, t.erase a, Finset.notMem_erase a t, Finset.insert_erase ha,
          by rw [Finset.card_erase_of_mem ha, ht4]⟩
      obtain ⟨b, t2, hbt2, ht2eq, ht2⟩ : ∃ b t2, b ∉ t2 ∧ insert b t2 = t1 ∧ t2.card = 2 := by
        obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < t1.card)
        exact ⟨b, t1.erase b, Finset.notMem_erase b t1, Finset.insert_erase hb,
          by rw [Finset.card_erase_of_mem hb, ht1]⟩
      obtain ⟨c, d, hcd, rfl⟩ := Finset.card_eq_two.mp ht2
      subst ht2eq
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hat1 hbt2
      have hsubB : faces3 {a, b, c, d} ⊆ B := by rw [ht1eq, ← heq]; exact hAsub
      have hBeq : B = faces3 t := by
        rw [← ht1eq]
        exact hB.eq_faces3_of_subset hat1.1 hat1.2.1 hat1.2.2 hbt2.1 hbt2.2 hcd hsubB
      have hempty : mod2Boundary (shellPrefix e (m + 1)) = ∅ := by
        rw [shellPrefix_succ e hm1, hupd]; change (B \ A) ∪ (faces3 t \ A) = ∅; rw [heq, hBeq]; simp
      by_cases hlast : m + 2 = facets.card
      · have hall : shellPrefix e (m + 1) = facets := by
          ext s; simp only [mem_shellPrefix]
          constructor
          · rintro ⟨i, _, rfl⟩; exact (e i).property
          · intro hs
            obtain ⟨i, hi⟩ := e.surjective ⟨s, hs⟩
            exact ⟨i, by omega, congr_arg Subtype.val hi⟩
        rw [hall] at hempty
        exact hbdry.ne_empty hempty
      · have hm2 : m + 2 < facets.card := by omega
        set U' := shellPrefix e (m + 1)
        have hU'sub : U' ⊆ facets := by
          intro s hs; obtain ⟨i, _, rfl⟩ := (mem_shellPrefix e).mp hs; exact (e i).property
        obtain ⟨hA'sub, _, _⟩ := mod2Boundary_insert hdeg hU'sub (e ⟨m + 2, hm2⟩).property
          (shellPrefix_notMem e hm2)
        obtain ⟨k, hkj, _, hk3⟩ :=
          hshell ⟨0, by omega⟩ ⟨m + 2, hm2⟩ (Fin.mk_lt_mk.mpr (by omega))
        have hmem : (e k).val ∩ (e ⟨m + 2, hm2⟩).val ∈ mod2Boundary U' :=
          hA'sub (Finset.mem_filter.mpr
            ⟨mem_faces3.mpr ⟨Finset.inter_subset_right, hk3⟩, (e k).val,
              (mem_shellPrefix e).mpr ⟨k, by
                rw [Fin.lt_def] at hkj; simpa using Nat.le_of_lt_succ hkj, rfl⟩,
              Finset.inter_subset_left⟩)
        rw [hempty] at hmem; simp at hmem
    have hft_card : (faces3 t).card = 4 := by
      simp [faces3, Finset.card_powersetCard, ht4]
    have hA_lt4 : A.card < 4 := by
      have hle := Finset.card_le_card (Finset.filter_subset _ (faces3 t) : A ⊆ faces3 t)
      by_contra hge
      exact hA_not4 (Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega))
    have hA_pos : 0 < A.card := Finset.card_pos.mpr hAne
    have hcases : A.card = 1 ∨ A.card = 2 ∨ A.card = 3 := by omega
    rcases hcases with hc1 | hc2 | hc3
    · -- Case |A| = 1
      obtain ⟨F, hAeq⟩ := Finset.card_eq_one.mp hc1
      have hFA : F ∈ A := by rw [hAeq]; simp
      have hFt : F ∈ faces3 t := (Finset.mem_filter.mp hFA).1
      obtain ⟨hFsub, hF3⟩ := mem_faces3.mp hFt
      obtain ⟨d, hd⟩ := Finset.card_eq_one.mp
        (by rw [Finset.card_sdiff_of_subset hFsub, ht4, hF3] : (t \ F).card = 1)
      have hd_mem := Finset.mem_sdiff.mp (hd ▸ Finset.mem_singleton_self d)
      obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hF3
      have hteq : t = {a, b, c, d} := by
        ext u; constructor
        · intro hut
          by_cases huF : u ∈ ({a, b, c} : Finset α)
          · grind
          · have : u = d := Finset.mem_singleton.mp (hd ▸ Finset.mem_sdiff.mpr ⟨hut, huF⟩)
            simp [this]
        · intro hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl | rfl | rfl
          · exact hFsub (by simp)
          · exact hFsub (by simp)
          · exact hFsub (by simp)
          · exact hd_mem.1
      have ⟨had, hbd, hcd⟩ : a ≠ d ∧ b ≠ d ∧ c ≠ d := by
        have h := hd_mem.2; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
        exact ⟨Ne.symm h.1, Ne.symm h.2.1, Ne.symm h.2.2⟩
      have hdV : d ∉ vertsOf B := by
        intro hdB; obtain ⟨G, hGB, hdG⟩ := mem_vertsOf.mp hdB
        obtain ⟨F', hF'A, hsub⟩ := hcov G hGB
        rw [hAeq, Finset.mem_singleton] at hF'A; subst hF'A
        exact hd_mem.2 (hsub (Finset.mem_inter.mpr ⟨hdG, hd_mem.1⟩))
      have habcB : ({a, b, c} : Finset α) ∈ B := hAsub hFA
      have hseteq : (B \ A) ∪ (faces3 t \ A) =
          insert {a, b, d} (insert {a, c, d} (insert {b, c, d} (B.erase {a, b, c}))) := by
        rw [hAeq, hteq, faces3_four hab hac had hbc hbd hcd]
        have hn1 : ({a, b, d} : Finset α) ≠ {a, b, c} := fun h => hd_mem.2 (h ▸ by simp)
        have hn2 : ({a, c, d} : Finset α) ≠ {a, b, c} := fun h => hd_mem.2 (h ▸ by simp)
        have hn3 : ({b, c, d} : Finset α) ≠ {a, b, c} := fun h => hd_mem.2 (h ▸ by simp)
        ext G; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert,
          Finset.mem_singleton, Finset.mem_erase]; grind
      rw [hseteq]
      exact hB.step_one hab hac had hbc hbd hcd habcB hdV
    · -- Case |A| = 2
      obtain ⟨F₁, F₂, hF12, hAeq⟩ := Finset.card_eq_two.mp hc2
      have hF1A : F₁ ∈ A := by rw [hAeq]; simp
      have hF2A : F₂ ∈ A := by rw [hAeq]; simp
      have hF1t : F₁ ∈ faces3 t := (Finset.mem_filter.mp hF1A).1
      have hF2t : F₂ ∈ faces3 t := (Finset.mem_filter.mp hF2A).1
      obtain ⟨h1sub, h13⟩ := mem_faces3.mp hF1t
      obtain ⟨h2sub, h23⟩ := mem_faces3.mp hF2t
      obtain ⟨c, hc⟩ := Finset.card_eq_one.mp
        (by rw [Finset.card_sdiff_of_subset h2sub, ht4, h23] : (t \ F₂).card = 1)
      obtain ⟨d, hd⟩ := Finset.card_eq_one.mp
        (by rw [Finset.card_sdiff_of_subset h1sub, ht4, h13] : (t \ F₁).card = 1)
      have hc_m := Finset.mem_sdiff.mp (hc ▸ Finset.mem_singleton_self c)
      have hd_m := Finset.mem_sdiff.mp (hd ▸ Finset.mem_singleton_self d)
      have hcd : c ≠ d := by
        rintro rfl; apply hF12
        ext u; constructor
        · intro hu; by_contra hn
          exact hd_m.2 (by
            have : u = c := Finset.mem_singleton.mp (hc ▸ Finset.mem_sdiff.mpr ⟨h1sub hu, hn⟩)
            exact this ▸ hu)
        · intro hu; by_contra hn
          exact hc_m.2 (by
            have : u = c := Finset.mem_singleton.mp (hd ▸ Finset.mem_sdiff.mpr ⟨h2sub hu, hn⟩)
            exact this ▸ hu)
      have hcd_sub : ({c, d} : Finset α) ⊆ t := by
        intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl
        · exact hc_m.1
        · exact hd_m.1
      have hab_card : (t \ {c, d}).card = 2 := by
        rw [Finset.card_sdiff_of_subset hcd_sub, ht4, Finset.card_pair hcd]
      obtain ⟨a, b, hab, habeq⟩ := Finset.card_eq_two.mp hab_card
      have ha_m := Finset.mem_sdiff.mp (habeq ▸ by simp : a ∈ t \ {c, d})
      have hb_m := Finset.mem_sdiff.mp (habeq ▸ by simp : b ∈ t \ {c, d})
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha_m hb_m
      obtain ⟨hac, had⟩ := ha_m.2
      obtain ⟨hbc, hbd⟩ := hb_m.2
      have hteq : t = {a, b, c, d} := by
        ext u; constructor
        · intro hut
          by_cases hucd : u ∈ ({c, d} : Finset α)
          · grind
          · have : u ∈ ({a, b} : Finset α) := habeq ▸ Finset.mem_sdiff.mpr ⟨hut, hucd⟩
            grind
        · intro hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl | rfl | rfl
          · exact ha_m.1
          · exact hb_m.1
          · exact hc_m.1
          · exact hd_m.1
      have hF1eq : F₁ = {a, b, c} := by
        refine (Finset.eq_of_subset_of_card_le ?_ (by rw [h13]; simp [hab, hac, hbc])).symm
        intro u hu
        have hut : u ∈ t := hteq ▸ by grind
        have hud : u ≠ d := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl | rfl <;> assumption
        by_contra hn
        exact hud (Finset.mem_singleton.mp (hd ▸ Finset.mem_sdiff.mpr ⟨hut, hn⟩))
      have hF2eq : F₂ = {a, b, d} := by
        refine (Finset.eq_of_subset_of_card_le ?_ (by rw [h23]; simp [hab, had, hbd])).symm
        intro u hu
        have hut : u ∈ t := hteq ▸ by grind
        have huc : u ≠ c := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl | rfl
          · exact hac
          · exact hbc
          · exact hcd.symm
        by_contra hn
        exact huc (Finset.mem_singleton.mp (hc ▸ Finset.mem_sdiff.mpr ⟨hut, hn⟩))
      subst hF1eq hF2eq
      have hno_cd : ∀ G ∈ B, ¬ ({c, d} : Finset α) ⊆ G := by
        intro G hGB hsub
        obtain ⟨F', hF'A, hGt⟩ := hcov G hGB
        have hcdF' : ({c, d} : Finset α) ⊆ F' := (Finset.subset_inter hsub hcd_sub).trans hGt
        rw [hAeq, Finset.mem_insert, Finset.mem_singleton] at hF'A
        rcases hF'A with rfl | rfl
        · have hd' : d ∈ ({a, b, c} : Finset α) := hcdF' (by simp)
          simp [Ne.symm had, Ne.symm hbd, Ne.symm hcd] at hd'
        · have hc' : c ∈ ({a, b, d} : Finset α) := hcdF' (by simp)
          simp [Ne.symm hac, Ne.symm hbc, hcd] at hc'
      have hseteq : (B \ A) ∪ (faces3 t \ A) =
          insert {a, c, d} (insert {b, c, d} ((B.erase {a, b, c}).erase {a, b, d})) := by
        rw [hAeq, hteq, faces3_four hab hac had hbc hbd hcd]
        have hn1 : ({a, c, d} : Finset α) ≠ {a, b, c} := fun h => hd_m.2 (h ▸ by simp)
        have hn2 : ({a, c, d} : Finset α) ≠ {a, b, d} := fun h => hc_m.2 (h ▸ by simp)
        have hn3 : ({b, c, d} : Finset α) ≠ {a, b, c} := fun h => hd_m.2 (h ▸ by simp)
        have hn4 : ({b, c, d} : Finset α) ≠ {a, b, d} := fun h => hc_m.2 (h ▸ by simp)
        ext G; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert,
          Finset.mem_singleton, Finset.mem_erase]; grind
      rw [hseteq]
      exact hB.step_two hab hac had hbc hbd hcd (hAsub hF1A) (hAsub hF2A) hno_cd
    · -- Case |A| = 3
      have hAsub_ft : A ⊆ faces3 t := Finset.filter_subset _ _
      obtain ⟨F, hF⟩ := Finset.card_eq_one.mp
        (by rw [Finset.card_sdiff_of_subset hAsub_ft, hft_card, hc3] : (faces3 t \ A).card = 1)
      have hF_m := Finset.mem_sdiff.mp (hF ▸ Finset.mem_singleton_self F)
      obtain ⟨hFsub, hF3⟩ := mem_faces3.mp hF_m.1
      obtain ⟨d, hd⟩ := Finset.card_eq_one.mp
        (by rw [Finset.card_sdiff_of_subset hFsub, ht4, hF3] : (t \ F).card = 1)
      have hd_m := Finset.mem_sdiff.mp (hd ▸ Finset.mem_singleton_self d)
      obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hF3
      have ⟨had, hbd, hcd⟩ : a ≠ d ∧ b ≠ d ∧ c ≠ d := by
        have h := hd_m.2; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
        exact ⟨Ne.symm h.1, Ne.symm h.2.1, Ne.symm h.2.2⟩
      have hteq : t = {a, b, c, d} := by
        ext u; constructor
        · intro hut
          by_cases huF : u ∈ ({a, b, c} : Finset α)
          · grind
          · have : u = d := Finset.mem_singleton.mp (hd ▸ Finset.mem_sdiff.mpr ⟨hut, huF⟩)
            simp [this]
        · intro hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl | rfl | rfl
          · exact hFsub (by simp)
          · exact hFsub (by simp)
          · exact hFsub (by simp)
          · exact hd_m.1
      have hAeq : A = {{a, b, d}, {a, c, d}, {b, c, d}} := by
        ext G; constructor
        · intro hGA
          have hGt : G ∈ faces3 t := hAsub_ft hGA
          rw [hteq, faces3_four hab hac had hbc hbd hcd] at hGt
          simp only [Finset.mem_insert, Finset.mem_singleton] at hGt ⊢
          rcases hGt with rfl | h
          · exact absurd hGA hF_m.2
          · exact h
        · intro hG
          have hGt : G ∈ faces3 t := by
            rw [hteq, faces3_four hab hac had hbc hbd hcd]
            grind
          have hne : G ≠ {a, b, c} := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hG
            rcases hG with rfl | rfl | rfl <;> (intro h; exact hd_m.2 (h ▸ by simp))
          by_contra hnA
          exact hne (Finset.mem_singleton.mp (hF ▸ Finset.mem_sdiff.mpr ⟨hGt, hnA⟩))
      have hnotB : ({a, b, c} : Finset α) ∉ B := fun hB' =>
        hF_m.2 (by rw [← hinter]; exact Finset.mem_inter.mpr ⟨hB', hF_m.1⟩)
      have hseteq : (B \ A) ∪ (faces3 t \ A) =
          insert {a, b, c} (((B.erase {a, b, d}).erase {a, c, d}).erase {b, c, d}) := by
        rw [hF, hAeq]
        ext G; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert,
          Finset.mem_singleton, Finset.mem_erase]; grind
      rw [hseteq]
      exact hB.step_three hab hac had hbc hbd hcd (hAsub (by rw [hAeq]; simp))
        (hAsub (by rw [hAeq]; simp)) (hAsub (by rw [hAeq]; simp)) hnotB

/-- **Combinatorial strong non-shellability criterion**: A finite 3-dimensional simplicial
pseudomanifold with nonempty mod-2 boundary is not shellable if every facet contains at most one
boundary 2-face and, whenever a facet `s` contains a boundary 2-face `F`, every vertex in `s \ F`
belongs to some other boundary 2-face `T₀ ≠ F`. -/
theorem not_isShellable_of_no_free_facet {α : Type*} [DecidableEq α]
    (facets : Finset (Finset α))
    (hcard4 : ∀ s ∈ facets, s.card = 4)
    (hdeg : ∀ F : Finset α, F.card = 3 → (facets.filter fun s => F ⊆ s).card ≤ 2)
    (hbdry : (mod2Boundary facets).Nonempty)
    (hle1 : ∀ s ∈ facets, ((mod2Boundary facets).filter fun F => F ⊆ s).card ≤ 1)
    (hapex : ∀ s ∈ facets, ∀ F ∈ mod2Boundary facets, F ⊆ s →
      ∀ p ∈ s \ F, ∃ T₀ ∈ mod2Boundary facets, T₀ ≠ F ∧ p ∈ T₀) :
    ¬ IsShellable facets := by
  rintro ⟨e, hshell⟩
  obtain ⟨F₀, hF₀⟩ := hbdry
  have hpos : 0 < facets.card := by
    obtain ⟨_, h1⟩ := mem_mod2Boundary.mp hF₀
    obtain ⟨s, hs⟩ := Finset.card_pos.mp (by omega : 0 < (facets.filter fun s => F₀ ⊆ s).card)
    exact Finset.card_pos.mpr ⟨s, (Finset.mem_filter.mp hs).1⟩
  have hge2 : 2 ≤ facets.card := by
    by_contra hlt
    have h1 : facets.card = 1 := by omega
    obtain ⟨s, rfl⟩ := Finset.card_eq_one.mp h1
    have hmod : ((mod2Boundary {s}).filter fun F => F ⊆ s) = faces3 s := by
      ext F; simp only [Finset.mem_filter, mem_mod2Boundary, mem_faces3, Finset.filter_singleton]
      by_cases h : F ⊆ s <;> simp [h]
    have hle := hle1 s (by simp)
    rw [hmod] at hle
    have h4 : (faces3 s).card = 4 := by
      simp [faces3, Finset.card_powersetCard, hcard4 s (by simp)]
    omega
  set m := facets.card - 2
  have hm1 : m + 1 < facets.card := by omega
  have hlast : m + 1 = facets.card - 1 := by omega
  have hB : IsTriSphere (mod2Boundary (shellPrefix e m)) :=
    isTriSphere_shellPrefix hcard4 hdeg ⟨F₀, hF₀⟩ e hshell m (by omega)
  have hall : shellPrefix e (m + 1) = facets := by
    ext s; simp only [mem_shellPrefix]
    constructor
    · rintro ⟨i, _, rfl⟩; exact (e i).property
    · intro hs; obtain ⟨i, hi⟩ := e.surjective ⟨s, hs⟩
      exact ⟨i, by omega, congr_arg Subtype.val hi⟩
  set U := shellPrefix e m
  set B := mod2Boundary U
  set t := (e ⟨m + 1, hm1⟩).val
  have hUsub : U ⊆ facets := by
    intro s hs; obtain ⟨i, _, rfl⟩ := (mem_shellPrefix e).mp hs; exact (e i).property
  have ht : t ∈ facets := (e ⟨m + 1, hm1⟩).property
  have htU : t ∉ U := shellPrefix_notMem e hm1
  obtain ⟨hAsub, _, hupd⟩ := mod2Boundary_insert hdeg hUsub ht htU
  set A := (faces3 t).filter fun F => ∃ s ∈ U, F ⊆ s
  have hbdry_eq : mod2Boundary facets = (B \ A) ∪ (faces3 t \ A) := by
    rw [← hall, shellPrefix_succ e hm1, hupd]
  have hsub_bdry : faces3 t \ A ⊆ (mod2Boundary facets).filter fun F => F ⊆ t := by
    intro F hF
    exact Finset.mem_filter.mpr
      ⟨hbdry_eq ▸ Finset.mem_union_right _ hF, (mem_faces3.mp (Finset.mem_sdiff.mp hF).1).1⟩
  have hdiff_le : (faces3 t \ A).card ≤ 1 := (Finset.card_le_card hsub_bdry).trans (hle1 t ht)
  have ht4 : t.card = 4 := hcard4 t ht
  have hdiff_pos : 0 < (faces3 t \ A).card := by
    by_contra h0
    have hAeq : A = faces3 t := by
      refine Finset.Subset.antisymm (Finset.filter_subset _ _) fun F hF => ?_
      by_contra hnA
      have : 0 < (faces3 t \ A).card := Finset.card_pos.mpr ⟨F, Finset.mem_sdiff.mpr ⟨hF, hnA⟩⟩
      omega
    obtain ⟨a, t1, hat1, ht1eq, ht1⟩ : ∃ a t1, a ∉ t1 ∧ insert a t1 = t ∧ t1.card = 3 := by
      obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < t.card)
      exact ⟨a, t.erase a, Finset.notMem_erase a t, Finset.insert_erase ha,
        by rw [Finset.card_erase_of_mem ha, ht4]⟩
    obtain ⟨b, t2, hbt2, ht2eq, ht2⟩ : ∃ b t2, b ∉ t2 ∧ insert b t2 = t1 ∧ t2.card = 2 := by
      obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < t1.card)
      exact ⟨b, t1.erase b, Finset.notMem_erase b t1, Finset.insert_erase hb,
        by rw [Finset.card_erase_of_mem hb, ht1]⟩
    obtain ⟨c, d, hcd, rfl⟩ := Finset.card_eq_two.mp ht2
    subst ht2eq
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hat1 hbt2
    have hsubB : faces3 {a, b, c, d} ⊆ B := by rw [ht1eq, ← hAeq]; exact hAsub
    have hBeq : B = faces3 t := by
      rw [← ht1eq]
      exact hB.eq_faces3_of_subset hat1.1 hat1.2.1 hat1.2.2 hbt2.1 hbt2.2 hcd hsubB
    rw [hAeq, hBeq] at hbdry_eq
    simp only [Finset.sdiff_self, Finset.union_idempotent] at hbdry_eq
    rw [hbdry_eq] at hF₀; simp at hF₀
  obtain ⟨F, hFeq⟩ := Finset.card_eq_one.mp (by omega : (faces3 t \ A).card = 1)
  have hF_diff : F ∈ faces3 t \ A := hFeq ▸ Finset.mem_singleton_self F
  have hF_bdry : F ∈ mod2Boundary facets := (Finset.mem_filter.mp (hsub_bdry hF_diff)).1
  obtain ⟨hFsub, hF3⟩ := mem_faces3.mp (Finset.mem_sdiff.mp hF_diff).1
  obtain ⟨p, hp⟩ := Finset.card_eq_one.mp
    (by rw [Finset.card_sdiff_of_subset hFsub, ht4, hF3] : (t \ F).card = 1)
  have hp_diff : p ∈ t \ F := hp ▸ Finset.mem_singleton_self p
  have hp_m := Finset.mem_sdiff.mp hp_diff
  obtain ⟨T₀, hT₀, hT₀ne, hpT₀⟩ := hapex t ht F hF_bdry hFsub p hp_diff
  rw [hbdry_eq, hFeq, Finset.mem_union, Finset.mem_singleton] at hT₀
  have hT₀BA : T₀ ∈ B \ A := hT₀.resolve_right hT₀ne
  obtain ⟨hT₀B, hT₀nA⟩ := Finset.mem_sdiff.mp hT₀BA
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hF3
  have ⟨hap, hbp, hcp⟩ : a ≠ p ∧ b ≠ p ∧ c ≠ p := by
    have h := hp_m.2; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
    exact ⟨Ne.symm h.1, Ne.symm h.2.1, Ne.symm h.2.2⟩
  have hmemA : ∀ G : Finset α, G ⊆ t → G.card = 3 → G ≠ {a, b, c} → G ∈ A := by
    intro G hGt hG3 hne
    by_contra hnA
    exact hne (Finset.mem_singleton.mp
      (hFeq ▸ Finset.mem_sdiff.mpr ⟨mem_faces3.mpr ⟨hGt, hG3⟩, hnA⟩))
  have hsub_t : ∀ u ∈ ({a, b, c, p} : Finset α), u ∈ t := by
    intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact hFsub (by simp)
    · exact hFsub (by simp)
    · exact hFsub (by simp)
    · exact hp_m.1
  have h1A : ({a, b, p} : Finset α) ∈ A := hmemA _ (fun u hu => hsub_t u (by grind))
    (by simp [hab, hap, hbp]) (fun h => hp_m.2 (h ▸ by simp))
  have h2A : ({a, c, p} : Finset α) ∈ A := hmemA _ (fun u hu => hsub_t u (by grind))
    (by simp [hac, hap, hcp]) (fun h => hp_m.2 (h ▸ by simp))
  have h3A : ({b, c, p} : Finset α) ∈ A := hmemA _ (fun u hu => hsub_t u (by grind))
    (by simp [hbc, hbp, hcp]) (fun h => hp_m.2 (h ▸ by simp))
  rcases hB.apex_faces_only hab hac hap hbc hbp hcp (hAsub h1A) (hAsub h2A) (hAsub h3A)
      hT₀B hpT₀ with rfl | rfl | rfl
  · exact hT₀nA h1A
  · exact hT₀nA h2A
  · exact hT₀nA h3A

end Combinatorial

/-! ### Section 2: Hyperplane Separation, Pseudomanifold Degree, and Ray-Shooting Cover -/

section Geometric

private def rdot (φ x : Point) : ℝ := ∑ i : Fin 4, φ i * x i

private lemma rdot_add_smul (φ x y : Point) (a b : ℝ) :
    rdot φ (a • x + b • y) = a * rdot φ x + b * rdot φ y := by
  simp only [rdot, Fin.sum_univ_four, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

private lemma rdot_sum {ι : Type*} (φ : Point) (s : Finset ι) (w : ι → ℝ) (f : ι → Point) :
    rdot φ (∑ a ∈ s, w a • f a) = ∑ a ∈ s, w a * rdot φ (f a) := by
  simp only [rdot, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => ?_
  ring

open Classical in
/-- One-sided hyperplane separation certifies `conv(s) ∩ conv(t) = conv(s ∩ t)`. -/
private lemma convexHull_inter_of_sep {s t : Tetrahedron} (φ : Point)
    (hs : ∀ x ∈ s, rdot φ x ≤ 0) (ht : ∀ y ∈ t, 0 ≤ rdot φ y)
    (hstrict : ∀ x ∈ s, x ∉ t → rdot φ x < 0) :
    convexHull ℝ (s : Set Point) ∩ convexHull ℝ (t : Set Point) =
      convexHull ℝ (↑(s ∩ t) : Set Point) := by
  refine Subset.antisymm ?_ (subset_inter
    (convexHull_mono (by simp)) (convexHull_mono (by simp)))
  rintro z ⟨hzs, hzt⟩
  rw [Finset.convexHull_eq] at hzs hzt ⊢
  obtain ⟨ws, hws0, hws1, hzs_eq⟩ := hzs
  obtain ⟨wt, hwt0, hwt1, hzt_eq⟩ := hzt
  rw [s.centerMass_eq_of_sum_1 id hws1] at hzs_eq; simp only [id_eq] at hzs_eq
  have hge : 0 ≤ rdot φ z := by
    rw [t.centerMass_eq_of_sum_1 id hwt1] at hzt_eq; simp only [id_eq] at hzt_eq
    rw [← hzt_eq, rdot_sum]
    exact Finset.sum_nonneg fun y hy => mul_nonneg (hwt0 y hy) (ht y hy)
  have hle : ∑ x ∈ s, ws x * rdot φ x ≤ 0 :=
    Finset.sum_nonpos fun x hx => mul_nonpos_of_nonneg_of_nonpos (hws0 x hx) (hs x hx)
  have hsum0 : ∑ x ∈ s, ws x * rdot φ x = 0 := by
    have heq : rdot φ z = ∑ x ∈ s, ws x * rdot φ x := by rw [← hzs_eq, rdot_sum]
    linarith
  have hvanish : ∀ x ∈ s, x ∉ t → ws x = 0 := by
    intro x hxs hxnt
    have hterm0 : ws x * rdot φ x = 0 := by
      have hrest : ∑ u ∈ s.erase x, ws u * rdot φ u ≤ 0 :=
        Finset.sum_nonpos fun u hu =>
          mul_nonpos_of_nonneg_of_nonpos (hws0 u (Finset.mem_of_mem_erase hu))
            (hs u (Finset.mem_of_mem_erase hu))
      have hsp : ws x * rdot φ x + ∑ u ∈ s.erase x, ws u * rdot φ u = 0 := by
        rw [Finset.add_sum_erase s (fun u => ws u * rdot φ u) hxs, hsum0]
      have hme : ws x * rdot φ x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (hws0 x hxs) (hs x hxs)
      linarith
    rcases mul_eq_zero.mp hterm0 with hw | hr
    · exact hw
    · linarith [hstrict x hxs hxnt]
  refine ⟨ws, fun x hx => hws0 x (Finset.mem_of_mem_inter_left hx), ?_, ?_⟩
  · rw [← hws1]
    refine Finset.sum_subset Finset.inter_subset_left fun x hxs hxst => ?_
    exact hvanish x hxs fun hxt => hxst (Finset.mem_inter.mpr ⟨hxs, hxt⟩)
  · have h1 : ∑ x ∈ s ∩ t, ws x = 1 := by
      rw [← hws1]
      exact Finset.sum_subset Finset.inter_subset_left fun x hxs hxst =>
        hvanish x hxs fun hxt => hxst (Finset.mem_inter.mpr ⟨hxs, hxt⟩)
    rw [(s ∩ t).centerMass_eq_of_sum_1 id h1, ← hzs_eq]
    simp only [id_eq]
    refine Finset.sum_subset Finset.inter_subset_left fun x hxs hxst => ?_
    rw [hvanish x hxs fun hxt => hxst (Finset.mem_inter.mpr ⟨hxs, hxt⟩), zero_smul]

/-- A 4-tuple of points with `∑ i, v j i = 1` is affinely independent iff it is linearly
independent. -/
private lemma affineIndependent_iff_linearIndependent {v : Fin 4 → Point}
    (hsum : ∀ j, ∑ i : Fin 4, v j i = 1) :
    AffineIndependent ℝ v ↔ LinearIndependent ℝ v := by
  constructor
  · intro haff
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hg0 : ∑ j, g j = 0 := by
      have : ∑ i : Fin 4, (∑ j, g j • v j) i = 0 := by rw [hg]; simp
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
      rw [Finset.sum_comm] at this
      simpa only [← Finset.mul_sum, hsum, mul_one] using this
    intro i; exact affineIndependent_iff.mp haff Finset.univ g hg0 hg i (Finset.mem_univ i)
  · exact fun hli => hli.affineIndependent

/-- An affinely independent 4-tuple in `{∑ xᵢ = 1}` is a linear basis of `Point = Fin 4 → ℝ`. -/
private lemma affineBasis_coords {v : Fin 4 → Point} (hsum : ∀ j, ∑ i : Fin 4, v j i = 1)
    (haff : AffineIndependent ℝ v) (x : Point) :
    ∃! c : Fin 4 → ℝ, (∑ j, c j • v j) = x ∧ (∑ j, c j) = ∑ i, x i := by
  have hli : LinearIndependent ℝ v := (affineIndependent_iff_linearIndependent hsum).mp haff
  let b : Module.Basis (Fin 4) ℝ Point := Module.Basis.mk hli (by
    exact top_le_iff.mpr (Submodule.eq_top_of_finrank_eq (by
      rw [finrank_span_eq_card hli, Module.finrank_fin_fun, Fintype.card_fin])))
  set c : Fin 4 → ℝ := fun j => b.repr x j
  have hc : ∑ j, c j • v j = x := by simpa [c, b] using b.sum_repr x
  have hcsum : ∑ j, c j = ∑ i, x i := by
    rw [← hc]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    simp [← Finset.mul_sum, hsum]
  refine ⟨c, ⟨hc, hcsum⟩, fun c' ⟨hc', _⟩ => funext fun j => sub_eq_zero.mp ?_⟩
  exact Fintype.linearIndependent_iff.mp hli (c' - c) (by
    simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, hc', hc, sub_self]) j

open Classical in
private lemma sum_mem_convexHull {s : Tetrahedron} {m : ℕ} {v : Fin m → Point} {w : Fin m → ℝ}
    (hv : ∀ j, v j ∈ s) (hw0 : ∀ j, 0 ≤ w j) (hw1 : ∑ j, w j = 1) :
    (∑ j, w j • v j) ∈ convexHull ℝ (s : Set Point) :=
  (convex_convexHull ℝ (s : Set Point)).sum_mem (fun j _ => hw0 j) hw1
    fun j _ => subset_convexHull ℝ (s : Set Point) (hv j)

open Classical in
private lemma four_set_enum {s : Tetrahedron} {a b c d : Point}
    (hs : s = {a, b, c, d}) (hcard : s.card = 4)
    (haff : AffineIndependent ℝ (fun x : s => x.val)) :
    Function.Injective (![a, b, c, d] : Fin 4 → Point) ∧
      AffineIndependent ℝ (![a, b, c, d] : Fin 4 → Point) := by
  have hinj : Function.Injective (![a, b, c, d] : Fin 4 → Point) := by
    have hsurj : (Finset.univ.image (![a, b, c, d] : Fin 4 → Point)) = s := by
      rw [hs]; ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨j, rfl⟩; fin_cases j <;> simp
      · rintro (rfl | rfl | rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
        · exact ⟨3, rfl⟩
    have hcard_im : (Finset.univ.image (![a, b, c, d] : Fin 4 → Point)).card =
        (Finset.univ : Finset (Fin 4)).card := by rw [hsurj, hcard]; simp
    intro i j hij
    exact Finset.injOn_of_card_image_eq hcard_im (Finset.mem_univ i) (Finset.mem_univ j) hij
  refine ⟨hinj, ?_⟩
  let f : Fin 4 → s := fun j => ⟨![a, b, c, d] j, by rw [hs]; fin_cases j <;> simp⟩
  have hfinj : Function.Injective f := fun i j h => hinj (congr_arg Subtype.val h)
  exact haff.comp_embedding ⟨f, hfinj⟩

open Classical in
/-- If two distinct affinely independent 4-simplices in `{∑ xᵢ = 1}` share `{v 0, v 1, v 2}` and
intersect properly, the fourth vertex `u` of `t` has negative `v 3`-coordinate in the basis `v`. -/
private lemma opposite_bary_neg {s t : Tetrahedron} {v : Fin 4 → Point} {u : Point}
    (hs_eq : s = {v 0, v 1, v 2, v 3}) (ht_eq : t = {v 0, v 1, v 2, u})
    (hsum_v : ∀ j, ∑ i, v j i = 1) (hsum_u : ∑ i, u i = 1)
    (haff_s : AffineIndependent ℝ v)
    (ht_card : t.card = 4) (haff_t : AffineIndependent ℝ (fun x : t => x.val))
    (hinter : convexHull ℝ (s : Set Point) ∩ convexHull ℝ (t : Set Point) =
      convexHull ℝ (↑(s ∩ t) : Set Point))
    (hst : s ≠ t)
    {c : Fin 4 → ℝ} (hc : ∑ j, c j • v j = u) (hc1 : ∑ j, c j = 1) :
    c 3 < 0 := by
  obtain ⟨hinj_t, haff_tv⟩ := four_set_enum ht_eq ht_card haff_t
  have hli_s : LinearIndependent ℝ v :=
    (affineIndependent_iff_linearIndependent hsum_v).mp haff_s
  have hne0 : c 3 ≠ 0 := by
    intro h0
    have hdep : ∑ j : Fin 4, (![c 0, c 1, c 2, -1] : Fin 4 → ℝ) j •
        (![v 0, v 1, v 2, u] : Fin 4 → Point) j = 0 := by
      rw [Fin.sum_univ_four]
      have hcu : c 0 • v 0 + c 1 • v 1 + c 2 • v 2 = u := by
        rw [Fin.sum_univ_four, h0, zero_smul, add_zero] at hc; exact hc
      change c 0 • v 0 + c 1 • v 1 + c 2 • v 2 + (-1 : ℝ) • u = 0
      rw [hcu, neg_one_smul, add_neg_cancel]
    have hg0 : ∑ j : Fin 4, (![c 0, c 1, c 2, -1] : Fin 4 → ℝ) j = 0 := by
      rw [Fin.sum_univ_four]; rw [Fin.sum_univ_four, h0] at hc1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; linarith
    have hbad : (![c 0, c 1, c 2, (-1 : ℝ)] : Fin 4 → ℝ) 3 = 0 :=
      (linearIndependent_iff'.mp ((affineIndependent_iff_linearIndependent (fun j => by
        fin_cases j
        · exact hsum_v 0
        · exact hsum_v 1
        · exact hsum_v 2
        · exact hsum_u)).mp haff_tv)) Finset.univ ![c 0, c 1, c 2, -1] hdep 3 (Finset.mem_univ 3)
    simp at hbad
  by_contra hge
  have hpos : 0 < c 3 := lt_of_le_of_ne (not_lt.mp hge) hne0.symm
  have hM : ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
      ∀ k : Fin 3, 0 ≤ (1 - δ) * (1 / 3) + δ * c k.castSucc := by
    set M : ℝ := max 1 (max (|c 0|) (max (|c 1|) (|c 2|)))
    have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    refine ⟨1 / (4 * M), by positivity, ?_, fun k => ?_⟩
    · rw [div_lt_one (by positivity)]
      linarith [le_max_left (1 : ℝ) (max (|c 0|) (max (|c 1|) (|c 2|)))]
    · have hck : -M ≤ c k.castSucc := by
        have habs : |c k.castSucc| ≤ M := by
          fin_cases k
          · exact le_trans (le_max_left _ _) (le_max_right _ _)
          · exact le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
          · exact le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)
        linarith [neg_abs_le (c k.castSucc)]
      have hδM : 1 / (4 * M) * M = 1 / 4 := by field_simp
      have hδle : 1 / (4 * M) ≤ 1 / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        linarith [le_max_left (1 : ℝ) (max (|c 0|) (max (|c 1|) (|c 2|)))]
      have : (1 / (4 * M)) * (-M) ≤ (1 / (4 * M)) * c k.castSucc :=
        mul_le_mul_of_nonneg_left hck (by positivity)
      linarith
  obtain ⟨δ, hδ0, hδ1, hδk⟩ := hM
  set ws : Fin 4 → ℝ := fun j =>
    if h : j.val < 3 then (1 - δ) * (1 / 3) + δ * c j else δ * c 3
  set p : Point := ∑ j, ws j • v j
  have hws0 : ∀ j, 0 ≤ ws j := by
    intro j; fin_cases j
    · exact hδk 0
    · exact hδk 1
    · exact hδk 2
    · dsimp [ws]; positivity
  have hws1 : ∑ j, ws j = 1 := by
    rw [Fin.sum_univ_four]; rw [Fin.sum_univ_four] at hc1
    change ((1 - δ) * (1 / 3) + δ * c 0) + ((1 - δ) * (1 / 3) + δ * c 1) +
      ((1 - δ) * (1 / 3) + δ * c 2) + δ * c 3 = 1
    calc ((1 - δ) * (1 / 3) + δ * c 0) + ((1 - δ) * (1 / 3) + δ * c 1) +
          ((1 - δ) * (1 / 3) + δ * c 2) + δ * c 3
        = (1 - δ) + δ * (c 0 + c 1 + c 2 + c 3) := by ring
      _ = 1 := by rw [hc1]; ring
  have hp_s : p ∈ convexHull ℝ (s : Set Point) :=
    sum_mem_convexHull (fun j => by rw [hs_eq]; fin_cases j <;> simp) hws0 hws1
  set wt : Fin 4 → ℝ := ![(1 - δ) * (1 / 3), (1 - δ) * (1 / 3), (1 - δ) * (1 / 3), δ]
  have hp_eq_t : p = ∑ j, wt j • (![v 0, v 1, v 2, u] : Fin 4 → Point) j := by
    rw [show p = ∑ j, ws j • v j from rfl, Fin.sum_univ_four, Fin.sum_univ_four]
    simp only [ws, wt, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, ← hc]
    rw [Fin.sum_univ_four]; norm_num; module
  have hp_t : p ∈ convexHull ℝ (t : Set Point) := by
    rw [hp_eq_t]
    refine sum_mem_convexHull (fun j => by rw [ht_eq]; fin_cases j <;> simp)
      (fun j => by fin_cases j <;> simp [wt] <;> linarith)
      (by rw [Fin.sum_univ_four]
          simp only [wt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring)
  have hp_st : p ∈ convexHull ℝ (↑(s ∩ t) : Set Point) := hinter ▸ ⟨hp_s, hp_t⟩
  have hst_eq : s ∩ t = {v 0, v 1, v 2} := by
    refine Finset.Subset.antisymm (fun x hx => ?_) (fun x hx => ?_)
    · obtain ⟨hxs, hxt⟩ := Finset.mem_inter.mp hx
      rw [hs_eq] at hxs; simp only [Finset.mem_insert, Finset.mem_singleton] at hxs ⊢
      rcases hxs with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · exfalso; rw [ht_eq] at hxt; simp only [Finset.mem_insert, Finset.mem_singleton] at hxt
        rcases hxt with h | h | h | h
        · exact absurd h.symm (hli_s.injective.ne (by omega))
        · exact absurd h.symm (hli_s.injective.ne (by omega))
        · exact absurd h.symm (hli_s.injective.ne (by omega))
        · exact hst (by rw [hs_eq, ht_eq, h])
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;>
        exact Finset.mem_inter.mpr ⟨by simp [hs_eq], by simp [ht_eq]⟩
  rw [hst_eq, Finset.convexHull_eq] at hp_st
  obtain ⟨wf, _, hwf1, hwf_eq⟩ := hp_st
  rw [Finset.centerMass_eq_of_sum_1 _ id hwf1] at hwf_eq
  simp only [id_eq] at hwf_eq
  have hv01 : v 0 ≠ v 1 := hli_s.injective.ne (by omega)
  have hv02 : v 0 ≠ v 2 := hli_s.injective.ne (by omega)
  have hv12 : v 1 ≠ v 2 := hli_s.injective.ne (by omega)
  have hwf_sum : ∑ j : Fin 4, (![wf (v 0), wf (v 1), wf (v 2), 0] : Fin 4 → ℝ) j • v j = p := by
    rw [← hwf_eq, Finset.sum_insert (by simp [hv01, hv02]), Finset.sum_insert (by simp [hv12]),
      Finset.sum_singleton, Fin.sum_univ_four]
    simp [← add_assoc]
  have huniq := (affineBasis_coords hsum_v haff_s p).unique
    ⟨hwf_sum, by
      have : ∑ x ∈ ({v 0, v 1, v 2} : Finset Point), wf x = wf (v 0) + wf (v 1) + wf (v 2) := by
        rw [Finset.sum_insert (by simp [hv01, hv02]), Finset.sum_insert (by simp [hv12]),
          Finset.sum_singleton]; ring
      have hpsum : ∑ i, p i = 1 := by
        simp only [p, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_comm]; simp [← Finset.mul_sum, hsum_v, hws1]
      rw [hpsum, Fin.sum_univ_four]; simp; linarith⟩
    ⟨rfl, by
      simp only [p, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_comm]; simp [← Finset.mul_sum, hsum_v]⟩
  have hws3 : ws 3 = 0 := by have := congr_fun huniq 3; simpa using this.symm
  have hws3_pos : 0 < ws 3 := by dsimp [ws]; positivity
  have _ := hinj_t; linarith

open Classical in
/-- Proper intersection forces every 3-element face to belong to at most two facets. -/
private lemma face_deg_le_two {facets : Finset Tetrahedron}
    (h1 : ∀ s ∈ facets, s.card = 4 ∧ AffineIndependent ℝ (fun x : s => x.val))
    (h2 : ∀ s ∈ facets, ∀ t ∈ facets,
      convexHull ℝ (s : Set Point) ∩ convexHull ℝ (t : Set Point) =
        convexHull ℝ (↑(s ∩ t) : Set Point))
    (hstd : ∀ s ∈ facets, ∀ x ∈ s, x ∈ stdSimplex ℝ (Fin 4))
    (F : Tetrahedron) (hF : F.card = 3) :
    (facets.filter fun s => F ⊆ s).card ≤ 2 := by
  by_contra hgt
  have hge3 : 2 < (facets.filter fun s => F ⊆ s).card := by omega
  obtain ⟨s₁, hs₁, s₂, hs₂, s₃, hs₃, h12, h13, h23⟩ :
      ∃ s₁ ∈ facets.filter (F ⊆ ·), ∃ s₂ ∈ facets.filter (F ⊆ ·),
        ∃ s₃ ∈ facets.filter (F ⊆ ·), s₁ ≠ s₂ ∧ s₁ ≠ s₃ ∧ s₂ ≠ s₃ := by
    obtain ⟨T, hTsub, hT3⟩ := Finset.exists_subset_card_eq hge3
    obtain ⟨s₁, s₂, s₃, h12, h13, h23, rfl⟩ := Finset.card_eq_three.mp hT3
    exact ⟨s₁, hTsub (by simp), s₂, hTsub (by simp), s₃, hTsub (by simp), h12, h13, h23⟩
  obtain ⟨hs₁f, hFs₁⟩ := Finset.mem_filter.mp hs₁
  obtain ⟨hs₂f, hFs₂⟩ := Finset.mem_filter.mp hs₂
  obtain ⟨hs₃f, hFs₃⟩ := Finset.mem_filter.mp hs₃
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hF
  have fourth : ∀ s ∈ facets, ({a, b, c} : Tetrahedron) ⊆ s →
      ∃ d, s = {a, b, c, d} := by
    intro s hsf hsub
    obtain ⟨d, hd⟩ := Finset.card_eq_one.mp
      (by rw [Finset.card_sdiff_of_subset hsub, (h1 s hsf).1,
            show ({a, b, c} : Tetrahedron).card = 3 by simp [hab, hac, hbc]] :
        (s \ {a, b, c}).card = 1)
    refine ⟨d, ?_⟩
    ext x; constructor
    · intro hxs
      by_cases hxF : x ∈ ({a, b, c} : Tetrahedron)
      · simp at hxF ⊢; tauto
      · have : x = d := Finset.mem_singleton.mp (hd ▸ Finset.mem_sdiff.mpr ⟨hxs, hxF⟩)
        simp [this]
    · intro hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact hsub (by simp)
      · exact hsub (by simp)
      · exact hsub (by simp)
      · exact (Finset.mem_sdiff.mp (by rw [hd]; simp)).1
  obtain ⟨d₁, hd₁⟩ := fourth s₁ hs₁f hFs₁
  obtain ⟨d₂, hd₂⟩ := fourth s₂ hs₂f hFs₂
  obtain ⟨d₃, hd₃⟩ := fourth s₃ hs₃f hFs₃
  set v₁ : Fin 4 → Point := ![a, b, c, d₁]
  have hsum1 : ∀ j, ∑ i, v₁ j i = 1 := fun j =>
    (hstd s₁ hs₁f _ (by rw [hd₁]; fin_cases j <;> simp [v₁])).2
  have haff1 : AffineIndependent ℝ v₁ := (four_set_enum hd₁ (h1 s₁ hs₁f).1 (h1 s₁ hs₁f).2).2
  have hd2_sum : ∑ i, d₂ i = 1 := (hstd s₂ hs₂f d₂ (by simp [hd₂])).2
  have hd3_sum : ∑ i, d₃ i = 1 := (hstd s₃ hs₃f d₃ (by simp [hd₃])).2
  obtain ⟨c₂, ⟨hc₂, hc₂1⟩, _⟩ := affineBasis_coords hsum1 haff1 d₂
  obtain ⟨c₃, ⟨hc₃, hc₃1⟩, _⟩ := affineBasis_coords hsum1 haff1 d₃
  rw [hd2_sum] at hc₂1; rw [hd3_sum] at hc₃1
  have hc2_neg : c₂ 3 < 0 := opposite_bary_neg hd₁ hd₂ hsum1 hd2_sum haff1
    (h1 s₂ hs₂f).1 (h1 s₂ hs₂f).2 (h2 s₁ hs₁f s₂ hs₂f) h12 hc₂ hc₂1
  have hc3_neg : c₃ 3 < 0 := opposite_bary_neg hd₁ hd₃ hsum1 hd3_sum haff1
    (h1 s₃ hs₃f).1 (h1 s₃ hs₃f).2 (h2 s₁ hs₁f s₃ hs₃f) h13 hc₃ hc₃1
  set v₂ : Fin 4 → Point := ![a, b, c, d₂]
  have hsum2 : ∀ j, ∑ i, v₂ j i = 1 := fun j =>
    (hstd s₂ hs₂f _ (by rw [hd₂]; fin_cases j <;> simp [v₂])).2
  have haff2 : AffineIndependent ℝ v₂ := (four_set_enum hd₂ (h1 s₂ hs₂f).1 (h1 s₂ hs₂f).2).2
  set q : ℝ := c₃ 3 / c₂ 3
  set b₃ : Fin 4 → ℝ := ![c₃ 0 - q * c₂ 0, c₃ 1 - q * c₂ 1, c₃ 2 - q * c₂ 2, q]
  have hq_pos : 0 < q := div_pos_of_neg_of_neg hc3_neg hc2_neg
  have hqd₂ : q • d₂ = q • (c₂ 0 • a + c₂ 1 • b + c₂ 2 • c) + c₃ 3 • d₁ := by
    have hmul : q * c₂ 3 = c₃ 3 := div_mul_cancel₀ _ (ne_of_lt hc2_neg)
    rw [← hc₂, Fin.sum_univ_four]
    simp only [v₁, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, smul_add, smul_smul,
      hmul]
  have hb3_eq : ∑ j, b₃ j • v₂ j = d₃ := by
    rw [Fin.sum_univ_four]
    simp only [b₃, v₂, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hqd₂]
    rw [← hc₃, Fin.sum_univ_four]
    simp only [v₁, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    module
  have hb3_1 : ∑ j, b₃ j = 1 := by
    rw [Fin.sum_univ_four]
    simp only [b₃, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [Fin.sum_univ_four] at hc₂1 hc₃1
    have hmul : q * c₂ 3 = c₃ 3 := div_mul_cancel₀ _ (ne_of_lt hc2_neg)
    nlinarith
  have hb3_neg : b₃ 3 < 0 := opposite_bary_neg hd₂ hd₃ hsum2 hd3_sum haff2
    (h1 s₃ hs₃f).1 (h1 s₃ hs₃f).2 (h2 s₂ hs₂f s₃ hs₃f) h23 hb3_eq hb3_1
  simp only [b₃, Matrix.cons_val] at hb3_neg
  linarith

open Classical in
/-- A 3-element face contained in a boundary hyperplane `{x | x r = 0}` lies in at most one
facet inside `stdSimplex ℝ (Fin 4)`. -/
private lemma bdry_face_deg_le_one {facets : Finset Tetrahedron}
    (h1 : ∀ s ∈ facets, s.card = 4 ∧ AffineIndependent ℝ (fun x : s => x.val))
    (h2 : ∀ s ∈ facets, ∀ t ∈ facets,
      convexHull ℝ (s : Set Point) ∩ convexHull ℝ (t : Set Point) =
        convexHull ℝ (↑(s ∩ t) : Set Point))
    (hstd : ∀ s ∈ facets, ∀ x ∈ s, x ∈ stdSimplex ℝ (Fin 4))
    (F : Tetrahedron) (hF : F.card = 3) (r : Fin 4) (hr : ∀ x ∈ F, x r = 0) :
    (facets.filter fun s => F ⊆ s).card ≤ 1 := by
  by_contra hgt
  obtain ⟨s₁, hs₁, s₂, hs₂, h12⟩ :=
    Finset.one_lt_card.mp (by omega : 1 < (facets.filter fun s => F ⊆ s).card)
  obtain ⟨hs₁f, hFs₁⟩ := Finset.mem_filter.mp hs₁
  obtain ⟨hs₂f, hFs₂⟩ := Finset.mem_filter.mp hs₂
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hF
  obtain ⟨d₁, hd₁_m⟩ := Finset.card_eq_one.mp
    (by rw [Finset.card_sdiff_of_subset hFs₁, (h1 s₁ hs₁f).1,
          show ({a, b, c} : Tetrahedron).card = 3 by simp [hab, hac, hbc]] :
      (s₁ \ {a, b, c}).card = 1)
  obtain ⟨d₂, hd₂_m⟩ := Finset.card_eq_one.mp
    (by rw [Finset.card_sdiff_of_subset hFs₂, (h1 s₂ hs₂f).1,
          show ({a, b, c} : Tetrahedron).card = 3 by simp [hab, hac, hbc]] :
      (s₂ \ {a, b, c}).card = 1)
  have hseq : ∀ s d, ({a, b, c} : Tetrahedron) ⊆ s → s \ {a, b, c} = {d} → s = {a, b, c, d} := by
    intro s d hsub hd; ext x; constructor
    · intro hxs
      by_cases hxF : x ∈ ({a, b, c} : Tetrahedron)
      · simp at hxF ⊢; tauto
      · simp [Finset.mem_singleton.mp (hd ▸ Finset.mem_sdiff.mpr ⟨hxs, hxF⟩)]
    · intro hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact hsub (by simp)
      · exact hsub (by simp)
      · exact hsub (by simp)
      · exact (Finset.mem_sdiff.mp (by rw [hd]; simp)).1
  have hs₁eq := hseq s₁ d₁ hFs₁ hd₁_m
  have hs₂eq := hseq s₂ d₂ hFs₂ hd₂_m
  set v₁ : Fin 4 → Point := ![a, b, c, d₁]
  have hsum1 : ∀ j, ∑ i, v₁ j i = 1 := fun j =>
    (hstd s₁ hs₁f _ (by rw [hs₁eq]; fin_cases j <;> simp [v₁])).2
  have haff1 : AffineIndependent ℝ v₁ := (four_set_enum hs₁eq (h1 s₁ hs₁f).1 (h1 s₁ hs₁f).2).2
  have hd2_std := hstd s₂ hs₂f d₂ (by simp [hs₂eq])
  obtain ⟨c₂, ⟨hc₂, hc₂1⟩, _⟩ := affineBasis_coords hsum1 haff1 d₂
  rw [hd2_std.2] at hc₂1
  have hc2_neg : c₂ 3 < 0 := opposite_bary_neg hs₁eq hs₂eq hsum1 hd2_std.2 haff1
    (h1 s₂ hs₂f).1 (h1 s₂ hs₂f).2 (h2 s₁ hs₁f s₂ hs₂f) h12 hc₂ hc₂1
  have hcoord : c₂ 3 * d₁ r = d₂ r := by
    have := congr_fun hc₂ r
    simp only [Fin.sum_univ_four, Pi.add_apply, Pi.smul_apply, smul_eq_mul, v₁,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      hr a (by simp), hr b (by simp), hr c (by simp), mul_zero, add_zero, zero_add] at this
    exact this
  have hd1_pos : 0 < d₁ r := by
    have hd1_nn : 0 ≤ d₁ r := (hstd s₁ hs₁f d₁ (by simp [hs₁eq])).1 r
    refine lt_of_le_of_ne hd1_nn fun h0 => ?_
    obtain ⟨cr, ⟨hcr, _⟩, _⟩ := affineBasis_coords hsum1 haff1 (Pi.single r 1)
    have h10 := congr_fun hcr r
    simp only [Fin.sum_univ_four, Pi.add_apply, Pi.smul_apply, smul_eq_mul, v₁,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.single_eq_same,
      hr a (by simp), hr b (by simp), hr c (by simp), ← h0, mul_zero, add_zero] at h10
    norm_num at h10
  have hd2_nn : 0 ≤ d₂ r := hd2_std.1 r
  have hneg : c₂ 3 * d₁ r < 0 := mul_neg_of_neg_of_pos hc2_neg hd1_pos
  linarith

open Classical in
/-- Any finite collection of proper linear subspaces of `{x : Point | ∑ i, x i = 0}` omits some
vector `δ`. -/
private lemma exists_outside_hyperplanes (L : Finset Point)
    (hL : ∀ ψ ∈ L, ∃ x : Point, (∑ i, x i = 0) ∧ rdot ψ x ≠ 0) :
    ∃ δ : Point, (∑ i, δ i = 0) ∧ ∀ ψ ∈ L, rdot ψ δ ≠ 0 := by
  induction L using Finset.induction_on with
  | empty => exact ⟨0, by simp, by simp⟩
  | @insert φ S hφ ih =>
    obtain ⟨δ, hδ0, hδS⟩ := ih (fun ψ hψ => hL ψ (Finset.mem_insert_of_mem hψ))
    by_cases hφδ : rdot φ δ ≠ 0
    · exact ⟨δ, hδ0, fun ψ hψ => by
        rcases Finset.mem_insert.mp hψ with rfl | hψ
        · exact hφδ
        · exact hδS ψ hψ⟩
    · have hφδ0 : rdot φ δ = 0 := not_not.mp hφδ
      obtain ⟨w, hw0, hφw⟩ := hL φ (Finset.mem_insert_self φ S)
      have hlin : ∀ t : ℝ, ∀ ψ : Point, rdot ψ (δ + t • w) = rdot ψ δ + t * rdot ψ w := by
        intro t ψ; simp only [rdot, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      set bad : Finset ℝ := insert 0 (S.image fun ψ => -rdot ψ δ / rdot ψ w)
      obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ b ∈ bad, b < M :=
        ⟨(bad.sup' ⟨0, by simp [bad]⟩ id) + 1, fun b hb =>
          lt_of_le_of_lt (Finset.le_sup' id hb) (by linarith)⟩
      have hMne0 : M ≠ 0 := ne_of_gt (hM 0 (by simp [bad]))
      refine ⟨δ + M • w, ?_, fun ψ hψ => ?_⟩
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, hδ0, hw0, mul_zero, add_zero]
      · rw [hlin]
        rcases Finset.mem_insert.mp hψ with rfl | hψ
        · rw [hφδ0, zero_add]; exact mul_ne_zero hMne0 hφw
        · by_cases hψw : rdot ψ w = 0
          · rw [hψw, mul_zero, add_zero]; exact hδS ψ hψ
          · intro h0
            have hMeq : M = -rdot ψ δ / rdot ψ w := by
              rw [eq_div_iff hψw]; linarith
            exact (ne_of_gt (hM _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hψ)))) hMeq

open Classical in
private lemma approx_generic_stdSimplex (q₀ : Point) (hq₀_std : q₀ ∈ stdSimplex ℝ (Fin 4))
    (hq₀_pos : ∀ r : Fin 4, 0 < q₀ r) (edges : Finset Tetrahedron)
    (hq₀_not_edge : ∀ e ∈ edges, q₀ ∉ convexHull ℝ (e : Set Point))
    (hedge_psi : ∀ e ∈ edges, ∃ ψ : Point, (∀ u ∈ e, rdot ψ u = 0) ∧ rdot ψ q₀ = 0 ∧
      ∃ x : Point, (∑ i, x i = 0) ∧ rdot ψ x ≠ 0)
    (U : Set Point) (hU_closed : IsClosed U)
    (hgeneric_mem : ∀ q ∈ stdSimplex ℝ (Fin 4), (∀ r : Fin 4, 0 < q r) →
      (∀ e ∈ edges, ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • q₀ + t • q ∉ convexHull ℝ (e : Set Point)) →
      q ∈ U) :
    stdSimplex ℝ (Fin 4) ⊆ U := by
  choose ψf hψ_edge hψ_q₀ hψ_ne using fun (e : edges) => hedge_psi e.1 e.2
  obtain ⟨δ, hδ_sum, hδ_ne⟩ := exists_outside_hyperplanes (Finset.univ.image ψf) (by
    intro ψ hψ; obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hψ; exact hψ_ne e)
  have hψδ : ∀ e : edges, rdot (ψf e) δ ≠ 0 := fun e =>
    hδ_ne (ψf e) (Finset.mem_image_of_mem ψf (Finset.mem_univ e))
  intro z hz
  rw [← hU_closed.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  set a : ℝ := min (1 / 2) (ε / (2 * (‖q₀ - z‖ + 1)))
  have ha0 : 0 < a := lt_min (by norm_num) (div_pos hε (by positivity))
  have ha1 : a < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  set p' : Point := (1 - a) • z + a • q₀
  have hp'_pos : ∀ r : Fin 4, 0 < p' r := fun r => by
    simp only [p', Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h1 : 0 ≤ (1 - a) * z r := mul_nonneg (by linarith) (hz.1 r)
    have h2 : 0 < a * q₀ r := mul_pos ha0 (hq₀_pos r)
    linarith
  have hp'_sum : ∑ i, p' i = 1 := by
    simp only [p', Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hz.2, hq₀_std.2]; ring
  set mp : ℝ := Finset.univ.inf' ⟨0, Finset.mem_univ 0⟩ p'
  have hmp : 0 < mp := (Finset.lt_inf'_iff _).mpr fun r _ => hp'_pos r
  set τ₁ : ℝ := min (mp / (2 * (‖δ‖ + 1))) (ε / (2 * (‖δ‖ + 1)))
  have hτ₁ : 0 < τ₁ := lt_min (div_pos hmp (by positivity)) (div_pos hε (by positivity))
  set posRoots : Finset ℝ :=
    (Finset.univ.image fun e : edges => -rdot (ψf e) p' / rdot (ψf e) δ).filter (0 < ·)
  set τ : ℝ := if h : posRoots.Nonempty then min (τ₁ / 2) ((posRoots.inf' h id) / 2) else τ₁ / 2
  have hτ_pos : 0 < τ := by
    by_cases h : posRoots.Nonempty
    · simp only [τ, dif_pos h]
      refine lt_min (by linarith) (half_pos ?_)
      exact (Finset.lt_inf'_iff _).mpr fun x hx => (Finset.mem_filter.mp hx).2
    · simp only [τ, dif_neg h]; linarith
  have hτ_lt : τ < τ₁ := by
    by_cases h : posRoots.Nonempty
    · simp only [τ, dif_pos h]; exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
    · simp only [τ, dif_neg h]; linarith
  have hτ_avoid : ∀ e : edges, rdot (ψf e) (p' + τ • δ) ≠ 0 := by
    intro e h0
    have hlin : rdot (ψf e) (p' + τ • δ) = rdot (ψf e) p' + τ * rdot (ψf e) δ := by
      simp only [rdot, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← Finset.sum_add_distrib,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hlin] at h0
    have hτeq : τ = -rdot (ψf e) p' / rdot (ψf e) δ := by
      rw [eq_div_iff (hψδ e)]; linarith
    have hmem : τ ∈ posRoots := Finset.mem_filter.mpr
      ⟨Finset.mem_image.mpr ⟨e, Finset.mem_univ e, hτeq.symm⟩, hτ_pos⟩
    have hne_pr : posRoots.Nonempty := ⟨τ, hmem⟩
    have hle_inf : posRoots.inf' hne_pr id ≤ τ := Finset.inf'_le id hmem
    have hτ_le : τ ≤ (posRoots.inf' hne_pr id) / 2 := by
      simpa only [τ, dif_pos hne_pr] using min_le_right (τ₁ / 2) ((posRoots.inf' hne_pr id) / 2)
    linarith
  set q : Point := p' + τ • δ
  have hq_pos : ∀ r : Fin 4, 0 < q r := fun r => by
    simp only [q, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hδr : |δ r| ≤ ‖δ‖ := norm_le_pi_norm δ r
    have h1 : |τ * δ r| ≤ τ₁ * (‖δ‖ + 1) := by
      rw [abs_mul, abs_of_pos hτ_pos]
      exact mul_le_mul (le_of_lt hτ_lt) (by linarith) (abs_nonneg _) (le_of_lt hτ₁)
    have h2 : τ₁ * (‖δ‖ + 1) ≤ mp / 2 := by
      have htle : τ₁ ≤ mp / (2 * (‖δ‖ + 1)) := min_le_left _ _
      have hdnn : 0 ≤ ‖δ‖ + 1 := add_nonneg (norm_nonneg δ) zero_le_one
      have hmul := mul_le_mul_of_nonneg_right htle hdnn
      have hsimp : mp / (2 * (‖δ‖ + 1)) * (‖δ‖ + 1) = mp / 2 := by field_simp
      linarith
    have h3 : mp ≤ p' r := Finset.inf'_le p' (Finset.mem_univ r)
    linarith [neg_abs_le (τ * δ r)]
  have hq_std : q ∈ stdSimplex ℝ (Fin 4) := ⟨fun r => le_of_lt (hq_pos r), by
    simp only [q, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hp'_sum, hδ_sum, mul_zero, add_zero]⟩
  have hq_U : q ∈ U := by
    refine hgeneric_mem q hq_std hq_pos fun e he t ht hmem => ?_
    by_cases ht0 : t = 0
    · subst ht0; simp only [sub_zero, one_smul, zero_smul, add_zero] at hmem
      exact hq₀_not_edge e he hmem
    · have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
      let esub : edges := ⟨e, he⟩
      have hlhs : rdot (ψf esub) ((1 - t) • q₀ + t • q) = t * rdot (ψf esub) q := by
        rw [rdot_add_smul, hψ_q₀ esub, mul_zero, zero_add]
      have hrhs : rdot (ψf esub) ((1 - t) • q₀ + t • q) = 0 := by
        rw [Finset.convexHull_eq] at hmem
        obtain ⟨w, _, hw1, hweq⟩ := hmem
        rw [Finset.centerMass_eq_of_sum_1 _ id hw1] at hweq; simp only [id_eq] at hweq
        rw [← hweq, rdot_sum]
        exact Finset.sum_eq_zero fun u hu => by rw [hψ_edge esub u hu, mul_zero]
      exact hτ_avoid esub ((mul_eq_zero.mp (hlhs.symm.trans hrhs)).resolve_left (ne_of_gt ht_pos))
  refine ⟨q, hq_U, ?_⟩
  have hdiff : z - q = a • (z - q₀) - τ • δ := by
    ext i; simp only [q, p', Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [dist_eq_norm, hdiff]
  have hn1 : ‖a • (z - q₀)‖ < ε / 2 := by
    rw [norm_smul, Real.norm_of_nonneg (le_of_lt ha0), norm_sub_rev]
    have hle : a ≤ ε / (2 * (‖q₀ - z‖ + 1)) := min_le_right _ _
    have hmul : a * ‖q₀ - z‖ < a * (‖q₀ - z‖ + 1) := mul_lt_mul_of_pos_left (by linarith) ha0
    have hmul2 : a * (‖q₀ - z‖ + 1) ≤ ε / 2 := by
      have h := mul_le_mul_of_nonneg_right hle (add_nonneg (norm_nonneg (q₀ - z)) zero_le_one)
      have hs : ε / (2 * (‖q₀ - z‖ + 1)) * (‖q₀ - z‖ + 1) = ε / 2 := by field_simp
      linarith
    linarith
  have hn2 : ‖τ • δ‖ < ε / 2 := by
    rw [norm_smul, Real.norm_of_nonneg (le_of_lt hτ_pos)]
    have h1 : τ * ‖δ‖ < τ₁ * (‖δ‖ + 1) := by
      have : τ * ‖δ‖ ≤ τ * (‖δ‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hτ_pos)
      have : τ * (‖δ‖ + 1) < τ₁ * (‖δ‖ + 1) := mul_lt_mul_of_pos_right hτ_lt (by positivity)
      linarith
    have h2 : τ₁ * (‖δ‖ + 1) ≤ ε / 2 := by
      have htle : τ₁ ≤ ε / (2 * (‖δ‖ + 1)) := min_le_right _ _
      have hdnn : 0 ≤ ‖δ‖ + 1 := add_nonneg (norm_nonneg δ) zero_le_one
      have h := mul_le_mul_of_nonneg_right htle hdnn
      have hs : ε / (2 * (‖δ‖ + 1)) * (‖δ‖ + 1) = ε / 2 := by field_simp
      linarith
    linarith
  exact lt_of_le_of_lt (norm_sub_le _ _) (by linarith)

end Geometric

open Classical in
/-- **Pseudomanifold ray-shooting covering lemma**: if a nonempty finite family `facets` of
4-simplices inside `stdSimplex ℝ (Fin 4)` satisfies nondegeneracy, proper pairwise intersection,
and closure of all non-boundary 3-faces (every 3-face not lying in any `{x | x r = 0}` belongs to
a second facet), then `⋃ s ∈ facets, convexHull ℝ s = stdSimplex ℝ (Fin 4)`. -/
private lemma union_convexHull_eq_stdSimplex {facets : Finset Tetrahedron}
    (hne : facets.Nonempty)
    (h1 : ∀ s ∈ facets, s.card = 4 ∧ AffineIndependent ℝ (fun x : s => x.val))
    (h2 : ∀ s ∈ facets, ∀ t ∈ facets,
      convexHull ℝ (s : Set Point) ∩ convexHull ℝ (t : Set Point) =
        convexHull ℝ (↑(s ∩ t) : Set Point))
    (hstd : ∀ s ∈ facets, ∀ x ∈ s, x ∈ stdSimplex ℝ (Fin 4))
    (htwin : ∀ s ∈ facets, ∀ F ∈ faces3 s,
      (¬ ∃ r : Fin 4, ∀ x ∈ F, x r = 0) → ∃ s' ∈ facets, s' ≠ s ∧ F ⊆ s') :
    (⋃ s ∈ facets, convexHull ℝ (s : Set Point)) = stdSimplex ℝ (Fin 4) := by
  set U : Set Point := ⋃ s ∈ facets, convexHull ℝ (s : Set Point)
  have hU_sub : U ⊆ stdSimplex ℝ (Fin 4) := by
    refine iUnion₂_subset fun s hs =>
      convexHull_min (fun x hx => hstd s hs x hx) (convex_stdSimplex ℝ (Fin 4))
  refine Subset.antisymm hU_sub ?_
  have hU_closed : IsClosed U :=
    facets.finite_toSet.isClosed_biUnion fun s _ => by
      have himg : convexHull ℝ (s : Set Point) =
          (fun w : s → ℝ => ∑ x : s, w x • x.val) '' (stdSimplex ℝ s) := by
        ext z; rw [Finset.convexHull_eq, Set.mem_image]
        constructor
        · rintro ⟨w, hw0, hw1, hzeq⟩
          rw [s.centerMass_eq_of_sum_1 id hw1] at hzeq
          exact ⟨fun x => w x.val, ⟨fun x => hw0 x.val x.2, by
            simpa using (s.sum_attach w).trans hw1⟩, by
            simpa using (s.sum_attach fun x => w x • x).trans hzeq⟩
        · rintro ⟨w, ⟨hw0, hw1⟩, rfl⟩
          have hw1' : ∑ x ∈ s, (if h : x ∈ s then w ⟨x, h⟩ else 0) = 1 := by
            rw [← s.sum_attach]; simpa using hw1
          refine ⟨fun x => if h : x ∈ s then w ⟨x, h⟩ else 0,
            fun x hx => by simp [hx, hw0 ⟨x, hx⟩], hw1', ?_⟩
          rw [s.centerMass_eq_of_sum_1 id hw1', ← s.sum_attach]; simp
      rw [himg]
      exact ((isCompact_stdSimplex ℝ s).image (continuous_finsetSum _ fun x _ =>
        (continuous_apply x).smul continuous_const)).isClosed
  -- Pick the centroid `q₀` of an anchor facet `s₀ ∈ facets`.
  obtain ⟨s₀, hs₀⟩ := hne
  set q₀ : Point := ∑ x ∈ s₀, (1 / 4 : ℝ) • x
  have hs₀4 : s₀.card = 4 := (h1 s₀ hs₀).1
  have hq₀_in : q₀ ∈ convexHull ℝ (s₀ : Set Point) :=
    (convex_convexHull ℝ (s₀ : Set Point)).sum_mem (fun _ _ => by norm_num)
      (by simp [hs₀4]) (fun x hx => subset_convexHull ℝ _ hx)
  have hq₀_U : q₀ ∈ U := mem_iUnion₂.mpr ⟨s₀, hs₀, hq₀_in⟩
  have hq₀_std : q₀ ∈ stdSimplex ℝ (Fin 4) := hU_sub hq₀_U
  have hq₀_pos : ∀ r : Fin 4, 0 < q₀ r := by
    intro r
    by_contra hle
    have h0 : q₀ r = 0 := le_antisymm (not_lt.mp hle) (hq₀_std.1 r)
    have hall0 : ∀ x ∈ s₀, x r = 0 := by
      intro x hx
      have hnn : ∀ y ∈ s₀, 0 ≤ (1 / 4 : ℝ) * y r := fun y hy =>
        mul_nonneg (by norm_num) ((hstd s₀ hs₀ y hy).1 r)
      have heq0 : (1 / 4 : ℝ) * x r = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg hnn).mp
          (by simpa [q₀, Finset.sum_apply, smul_eq_mul] using h0) x hx
      linarith
    -- Four points with `x r = 0` cannot be linearly independent in `Fin 4 → ℝ`!
    obtain ⟨a, b, c, d, hs₀eq⟩ : ∃ a b c d, s₀ = {a, b, c, d} := by
      obtain ⟨F, hFsub, hF3⟩ := Finset.exists_subset_card_eq (by omega : 3 ≤ s₀.card)
      obtain ⟨d, hd⟩ := Finset.card_eq_one.mp
        (by rw [Finset.card_sdiff_of_subset hFsub, hs₀4, hF3] : (s₀ \ F).card = 1)
      obtain ⟨a, b, c, _, _, _, rfl⟩ := Finset.card_eq_three.mp hF3
      refine ⟨a, b, c, d, ?_⟩
      ext y; constructor
      · intro hy; by_cases h : y ∈ ({a, b, c} : Tetrahedron)
        · grind
        · simp [Finset.mem_singleton.mp (hd ▸ Finset.mem_sdiff.mpr ⟨hy, h⟩)]
      · intro hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl | rfl | rfl
        · exact hFsub (by simp)
        · exact hFsub (by simp)
        · exact hFsub (by simp)
        · exact (Finset.mem_sdiff.mp (by rw [hd]; simp)).1
    have haff0 := (four_set_enum hs₀eq hs₀4 (h1 s₀ hs₀).2).2
    have hsum0 : ∀ j, ∑ i, (![a, b, c, d] : Fin 4 → Point) j i = 1 := fun j =>
      (hstd s₀ hs₀ _ (by rw [hs₀eq]; fin_cases j <;> simp)).2
    obtain ⟨w, ⟨hw, _⟩, _⟩ := affineBasis_coords hsum0 haff0 (Pi.single r 1)
    have := congr_fun hw r
    simp only [Fin.sum_univ_four, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hall0 a (by simp [hs₀eq]),
      hall0 b (by simp [hs₀eq]), hall0 c (by simp [hs₀eq]), hall0 d (by simp [hs₀eq]),
      mul_zero, add_zero] at this
    norm_num at this
  -- `q₀` lies in no 2-vertex span of any facet `s ∈ facets`.
  have hq₀_not_edge : ∀ s ∈ facets, ∀ e ∈ s.powersetCard 2,
      q₀ ∉ convexHull ℝ (e : Set Point) := by
    intro s hs e he hqe
    obtain ⟨hes, he2⟩ := Finset.mem_powersetCard.mp he
    have hqs : q₀ ∈ convexHull ℝ (s : Set Point) := convexHull_mono (by exact_mod_cast hes) hqe
    have hqst : q₀ ∈ convexHull ℝ (↑(s₀ ∩ s) : Set Point) :=
      (h2 s₀ hs₀ s hs) ▸ ⟨hq₀_in, hqs⟩
    have hss : s₀ = s := by
      by_contra hne_s
      have hlt : (s₀ ∩ s).card < 4 := by
        by_contra hge
        have h1eq : s₀ ∩ s = s₀ :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [hs₀4]; omega)
        have h2eq : s₀ ∩ s = s :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [(h1 s hs).1]; omega)
        exact hne_s (h1eq.symm.trans h2eq)
      obtain ⟨y, hy⟩ : (s₀ \ (s₀ ∩ s)).Nonempty := Finset.nonempty_of_ne_empty fun hemp => by
        have hsub : s₀ ⊆ s₀ ∩ s := Finset.sdiff_eq_empty_iff_subset.mp hemp
        have hc' := Finset.card_le_card hsub
        omega
      have hy_m := Finset.mem_sdiff.mp hy
      rw [Finset.convexHull_eq] at hqst
      obtain ⟨w, _, hw1, hweq⟩ := hqst
      rw [Finset.centerMass_eq_of_sum_1 _ id hw1] at hweq; simp only [id_eq] at hweq
      set g : s₀ → ℝ := fun z => (1 / 4 : ℝ) - if z.val ∈ s₀ ∩ s then w z.val else 0
      have hg_sum : ∑ z : s₀, g z = 0 := by
        simp only [g, Finset.sum_sub_distrib]
        have h1s : ∑ _z : s₀, (1 / 4 : ℝ) = 1 := by simp [hs₀4]
        have h2s : (∑ z : s₀, if z.val ∈ s₀ ∩ s then w z.val else 0) = 1 := by
          calc (∑ z : s₀, if z.val ∈ s₀ ∩ s then w z.val else 0)
              = ∑ x ∈ s₀, if x ∈ s₀ ∩ s then w x else 0 :=
                Finset.sum_attach s₀ (fun x => if x ∈ s₀ ∩ s then w x else 0)
            _ = ∑ x ∈ s₀ ∩ s, w x := by
                rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
                  Finset.inter_eq_right.mpr Finset.inter_subset_left]
            _ = 1 := hw1
        linarith
      have hg_vec : ∑ z : s₀, g z • z.val = 0 := by
        simp only [g, sub_smul, Finset.sum_sub_distrib]
        have h1v : ∑ z : s₀, (1 / 4 : ℝ) • z.val = q₀ := by
          simpa [q₀] using Finset.sum_attach s₀ fun x => (1 / 4 : ℝ) • x
        have h2v : (∑ z : s₀, (if z.val ∈ s₀ ∩ s then w z.val else 0) • z.val) = q₀ := by
          calc (∑ z : s₀, (if z.val ∈ s₀ ∩ s then w z.val else 0) • z.val)
              = ∑ x ∈ s₀, if x ∈ s₀ ∩ s then w x • x else 0 := by
                simp only [ite_smul, zero_smul]
                exact Finset.sum_attach s₀ (fun x => if x ∈ s₀ ∩ s then w x • x else 0)
            _ = ∑ x ∈ s₀ ∩ s, w x • x := by
                rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
                  Finset.inter_eq_right.mpr Finset.inter_subset_left]
            _ = q₀ := hweq
        rw [h1v, h2v, sub_self]
      have hgy : g ⟨y, hy_m.1⟩ = 0 := affineIndependent_iff.mp (h1 s₀ hs₀).2 Finset.univ g hg_sum
        hg_vec ⟨y, hy_m.1⟩ (Finset.mem_univ _)
      simp only [g, if_neg hy_m.2, sub_zero] at hgy; norm_num at hgy
    subst hss
    obtain ⟨y, hy⟩ : (s₀ \ e).Nonempty := Finset.nonempty_of_ne_empty fun hemp => by
      have := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp); omega
    have hy_m := Finset.mem_sdiff.mp hy
    rw [Finset.convexHull_eq] at hqe
    obtain ⟨w, _, hw1, hweq⟩ := hqe
    rw [Finset.centerMass_eq_of_sum_1 _ id hw1] at hweq; simp only [id_eq] at hweq
    set g : s₀ → ℝ := fun z => (1 / 4 : ℝ) - if z.val ∈ e then w z.val else 0
    have hg_sum : ∑ z : s₀, g z = 0 := by
      simp only [g, Finset.sum_sub_distrib]
      have h1s : ∑ _z : s₀, (1 / 4 : ℝ) = 1 := by simp [hs₀4]
      have h2s : (∑ z : s₀, if z.val ∈ e then w z.val else 0) = 1 := by
        calc (∑ z : s₀, if z.val ∈ e then w z.val else 0)
            = ∑ x ∈ s₀, if x ∈ e then w x else 0 :=
              Finset.sum_attach s₀ (fun x => if x ∈ e then w x else 0)
          _ = ∑ x ∈ e, w x := by
              rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hes]
          _ = 1 := hw1
      linarith
    have hg_vec : ∑ z : s₀, g z • z.val = 0 := by
      simp only [g, sub_smul, Finset.sum_sub_distrib]
      have h1v : ∑ z : s₀, (1 / 4 : ℝ) • z.val = q₀ := by
        simpa [q₀] using Finset.sum_attach s₀ fun x => (1 / 4 : ℝ) • x
      have h2v : (∑ z : s₀, (if z.val ∈ e then w z.val else 0) • z.val) = q₀ := by
        calc (∑ z : s₀, (if z.val ∈ e then w z.val else 0) • z.val)
            = ∑ x ∈ s₀, if x ∈ e then w x • x else 0 := by
              simp only [ite_smul, zero_smul]
              exact Finset.sum_attach s₀ (fun x => if x ∈ e then w x • x else 0)
          _ = ∑ x ∈ e, w x • x := by
              rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hes]
          _ = q₀ := hweq
      rw [h1v, h2v, sub_self]
    have hgy : g ⟨y, hy_m.1⟩ = 0 := affineIndependent_iff.mp (h1 s₀ hs₀).2 Finset.univ g hg_sum
        hg_vec ⟨y, hy_m.1⟩ (Finset.mem_univ _)
    simp only [g, if_neg hy_m.2, sub_zero] at hgy; norm_num at hgy
  -- Collect all 2-element faces `edges` and choose a linear functional `ψ_e` vanishing on `e, q₀`.
  set edges : Finset Tetrahedron := facets.biUnion fun s => s.powersetCard 2
  have hedge_psi : ∀ e ∈ edges, ∃ ψ : Point, (∀ u ∈ e, rdot ψ u = 0) ∧ rdot ψ q₀ = 0 ∧
      ∃ x : Point, (∑ i, x i = 0) ∧ rdot ψ x ≠ 0 := by
    intro e he
    obtain ⟨s, hs, hes⟩ := Finset.mem_biUnion.mp he
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hes).2
    -- Note `exists_vanishing_functional` does not even require `q₀ ∉ span {u, v}`, only dim ≤ 3!
    have hfin : Module.finrank ℝ (Submodule.span ℝ ({u, v, q₀} : Set Point)) ≤ 3 := by
      have hset : ({u, v, q₀} : Set Point) = (({u, v, q₀} : Finset Point) : Set Point) := by
        simp
      rw [hset]
      refine le_trans (finrank_span_finset_le_card ({u, v, q₀} : Finset Point)) ?_
      exact le_trans (Finset.card_insert_le _ _)
        (Nat.add_le_add_right (le_trans (Finset.card_insert_le _ _) (by simp)) 1)
    obtain ⟨ψ, hu, hv, hq, hx⟩ : ∃ ψ : Point, rdot ψ u = 0 ∧ rdot ψ v = 0 ∧ rdot ψ q₀ = 0 ∧
        ∃ x : Point, (∑ i, x i = 0) ∧ rdot ψ x ≠ 0 := by
      set W := Submodule.span ℝ ({u, v, q₀} : Set Point)
      have hpos : 0 < Module.finrank ℝ (Module.Dual ℝ (Point ⧸ W)) := by
        rw [Subspace.dual_finrank_eq]
        have hadd := Submodule.finrank_quotient_add_finrank W
        rw [Module.finrank_fin_fun] at hadd; omega
      obtain ⟨g, hg⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hpos
      set f : Module.Dual ℝ Point := g.comp W.mkQ
      have hfW : ∀ w ∈ W, f w = 0 := fun w hw => by
        change g (Submodule.Quotient.mk w) = 0
        rw [(Submodule.Quotient.mk_eq_zero W).mpr hw, map_zero]
      have hf_ne : f ≠ 0 := fun h0 => hg (LinearMap.ext fun z => by
        obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective W z
        exact DFunLike.congr_fun h0 x)
      set ψ : Point := fun i => f (Pi.single i 1)
      have hfeq : ∀ x : Point, rdot ψ x = f x := fun x => by
        conv_rhs => rw [show x = ∑ i : Fin 4, x i • Pi.single i (1 : ℝ) by
          ext j; simp [Pi.single_apply]]
        simp [map_sum, map_smul, rdot, ψ, mul_comm]
      obtain ⟨y, hy⟩ : ∃ y : Point, f y ≠ 0 := by
        by_contra hall; apply hf_ne; exact LinearMap.ext fun y => by
          by_contra h; exact hall ⟨y, h⟩
      refine ⟨ψ, ?_, ?_, ?_, y - (∑ i, y i) • q₀, ?_, ?_⟩
      · rw [hfeq]; exact hfW u (Submodule.subset_span (by simp))
      · rw [hfeq]; exact hfW v (Submodule.subset_span (by simp))
      · rw [hfeq]; exact hfW q₀ (Submodule.subset_span (by simp))
      · simp [Finset.sum_sub_distrib, ← Finset.mul_sum, hq₀_std.2]
      · rw [hfeq, map_sub, map_smul, hfW q₀ (Submodule.subset_span (by simp)), smul_zero, sub_zero]
        exact hy
    refine ⟨ψ, fun z hz => ?_, hq, hx⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  -- Key segment continuation: every generic strictly positive `q ∈ stdSimplex` belongs to `U`.
  have hgeneric_mem : ∀ q ∈ stdSimplex ℝ (Fin 4), (∀ r, 0 < q r) →
      (∀ e ∈ edges, ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • q₀ + t • q ∉ convexHull ℝ (e : Set Point)) →
      q ∈ U := by
    intro q hq_std hq_pos hq_gen
    set γ : ℝ → Point := fun t => (1 - t) • q₀ + t • q
    have hγ_cont : Continuous γ := by fun_prop
    set T : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | γ t ∈ U}
    have hT_closed : IsClosed T := isClosed_Icc.inter (hU_closed.preimage hγ_cont)
    have hT_comp : IsCompact T := isCompact_Icc.of_isClosed_subset hT_closed inter_subset_left
    have h0T : (0 : ℝ) ∈ T := ⟨⟨le_rfl, zero_le_one⟩, by simpa [γ] using hq₀_U⟩
    set tm : ℝ := sSup T
    have htm_T : tm ∈ T := hT_comp.sSup_mem ⟨0, h0T⟩
    have htm_le : ∀ t ∈ T, t ≤ tm := fun t ht => le_csSup hT_comp.bddAbove ht
    have htm_eq : tm = 1 := by
      by_contra hne1
      have htm_lt : tm < 1 := lt_of_le_of_ne htm_T.1.2 hne1
      have htm_ge : 0 ≤ tm := htm_T.1.1
      set p := γ tm
      have hp_pos : ∀ r : Fin 4, 0 < p r := fun r => by
        simp only [p, γ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have h1 : 0 < (1 - tm) * q₀ r := mul_pos (by linarith) (hq₀_pos r)
        have h2 : 0 ≤ tm * q r := mul_nonneg htm_ge (le_of_lt (hq_pos r))
        linarith
      obtain ⟨s, hs, hps⟩ := mem_iUnion₂.mp htm_T.2
      rw [Finset.convexHull_eq] at hps
      obtain ⟨w, hw0, hw1, hweq⟩ := hps
      rw [Finset.centerMass_eq_of_sum_1 _ id hw1] at hweq; simp only [id_eq] at hweq
      set supp := s.filter fun x => 0 < w x
      have hsupp_pos : ∀ x ∈ s, x ∉ supp → w x = 0 := fun x hxs hxn => by
        have hle : w x ≤ 0 := not_lt.mp fun h => hxn (Finset.mem_filter.mpr ⟨hxs, h⟩)
        linarith [hw0 x hxs]
      have hsupp_card : 3 ≤ supp.card := by
        by_contra hlt
        have hle2 : supp.card ≤ 2 := by omega
        obtain ⟨e, hesub, hes, he2⟩ : ∃ e, supp ⊆ e ∧ e ⊆ s ∧ e.card = 2 := by
          obtain ⟨e, hse, hes, he2⟩ := Finset.exists_subsuperset_card_eq
            (Finset.filter_subset _ s : supp ⊆ s) hle2 (by rw [(h1 s hs).1]; omega)
          exact ⟨e, hse, hes, he2⟩
        have hpe : p ∈ convexHull ℝ (e : Set Point) := by
          have hw1e : ∑ x ∈ e, w x = 1 := by
            rw [← hw1]; exact Finset.sum_subset hes fun x hxs hxe =>
              hsupp_pos x hxs fun hxsp => hxe (hesub hxsp)
          have hpeq : ∑ x ∈ e, w x • x = p := by
            change ∑ x ∈ e, w x • x = γ tm
            rw [← hweq]; exact Finset.sum_subset hes fun x hxs hxe => by
              rw [hsupp_pos x hxs fun hxsp => hxe (hesub hxsp), zero_smul]
          rw [← hpeq]
          exact (convex_convexHull ℝ (e : Set Point)).sum_mem (fun x hx => hw0 x (hes hx)) hw1e
            fun x hx => subset_convexHull ℝ _ hx
        exact hq_gen e (Finset.mem_biUnion.mpr ⟨s, hs, Finset.mem_powersetCard.mpr ⟨hes, he2⟩⟩)
          tm htm_T.1 hpe
      have hstep : ∀ s₁ ∈ facets, ∀ v : Fin 4 → Point, s₁ = {v 0, v 1, v 2, v 3} →
          ∀ wb : Fin 4 → ℝ, (∀ j, 0 ≤ wb j) → ∑ j, wb j = 1 → ∑ j, wb j • v j = p →
          (∀ k : Fin 3, 0 < wb k.castSucc) →
          (wb 3 > 0 ∨ ∀ d : Fin 4 → ℝ, ∑ j, d j • v j = q - p → 0 ≤ d 3) → False := by
        intro s₁ hs₁ v hveq wb hwb0 hwb1 hwbp hwbk hlast
        have hsum_v : ∀ j, ∑ i, v j i = 1 := fun j =>
          (hstd s₁ hs₁ _ (by rw [hveq]; fin_cases j <;> simp)).2
        have haff_v := (four_set_enum hveq (h1 s₁ hs₁).1 (h1 s₁ hs₁).2).2
        have hv_eq : (![v 0, v 1, v 2, v 3] : Fin 4 → Point) = v := by
          ext j; fin_cases j <;> rfl
        rw [hv_eq] at haff_v
        obtain ⟨d, ⟨hd, hd0⟩, _⟩ := affineBasis_coords hsum_v haff_v (q - p)
        have hpsum : ∑ i, p i = 1 := by
          rw [← hwbp]; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          rw [Finset.sum_comm]; simp [← Finset.mul_sum, hsum_v, hwb1]
        have hd_sum0 : ∑ j, d j = 0 := by
          rw [hd0]; simp [Finset.sum_sub_distrib, hq_std.2, hpsum]
        have hsmall : ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ ∀ j : Fin 4, 0 ≤ wb j + η * d j := by
          set M : ℝ := max 1 (Finset.univ.sup' ⟨0, Finset.mem_univ 0⟩ fun j => |d j|)
          have hM1 : 1 ≤ M := le_max_left _ _
          have hdM : ∀ j, -M ≤ d j := fun j => by
            have : |d j| ≤ M := le_trans
              (Finset.le_sup' (fun k => |d k|) (Finset.mem_univ j)) (le_max_right _ _)
            linarith [neg_abs_le (d j)]
          set m₀ : ℝ := min (wb 0) (min (wb 1) (wb 2))
          have hm₀ : 0 < m₀ := lt_min (hwbk 0) (lt_min (hwbk 1) (hwbk 2))
          rcases hlast with hwb3 | hd3_fn
          · set m : ℝ := min m₀ (wb 3)
            have hm : 0 < m := lt_min hm₀ hwb3
            set η : ℝ := min 1 (m / (2 * M))
            have hη0 : 0 < η := lt_min zero_lt_one (by positivity)
            refine ⟨η, hη0, min_le_left _ _, fun j => ?_⟩
            have hwbj : m ≤ wb j := by
              fin_cases j
              · exact le_trans (min_le_left _ _) (min_le_left _ _)
              · exact le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
              · exact le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
              · exact min_le_right _ _
            have hηM : η * M ≤ m / 2 := by
              have : η ≤ m / (2 * M) := min_le_right _ _
              have hmul : η * M ≤ m / (2 * M) * M :=
                mul_le_mul_of_nonneg_right this (by linarith)
              have hsimp : m / (2 * M) * M = m / 2 := by field_simp
              linarith
            have : η * (-M) ≤ η * d j := mul_le_mul_of_nonneg_left (hdM j) (le_of_lt hη0)
            linarith
          · have hd3 : 0 ≤ d 3 := hd3_fn d hd
            set η : ℝ := min 1 (m₀ / (2 * M))
            have hη0 : 0 < η := lt_min zero_lt_one (by positivity)
            refine ⟨η, hη0, min_le_left _ _, fun j => ?_⟩
            have hηM : η * M ≤ m₀ / 2 := by
              have hmul : η * M ≤ m₀ / (2 * M) * M :=
                mul_le_mul_of_nonneg_right (min_le_right _ _) (by linarith)
              have hsimp : m₀ / (2 * M) * M = m₀ / 2 := by field_simp
              linarith
            fin_cases j
            · change 0 ≤ wb 0 + η * d 0
              have := mul_le_mul_of_nonneg_left (hdM 0) (le_of_lt hη0)
              have : m₀ ≤ wb 0 := min_le_left (wb 0) (min (wb 1) (wb 2)); linarith
            · change 0 ≤ wb 1 + η * d 1
              have := mul_le_mul_of_nonneg_left (hdM 1) (le_of_lt hη0)
              have : m₀ ≤ wb 1 := le_trans (min_le_right _ _) (min_le_left _ _); linarith
            · change 0 ≤ wb 2 + η * d 2
              have := mul_le_mul_of_nonneg_left (hdM 2) (le_of_lt hη0)
              have : m₀ ≤ wb 2 := le_trans (min_le_right _ _) (min_le_right _ _); linarith
            · change 0 ≤ wb 3 + η * d 3
              have := hwb0 3; nlinarith
        obtain ⟨η, hη0, hη1, hη_nn⟩ := hsmall
        set t' : ℝ := tm + η * (1 - tm)
        have ht'_gt : tm < t' := by
          have : 0 < η * (1 - tm) := mul_pos hη0 (by linarith)
          linarith
        have ht'_le : t' ≤ 1 := by nlinarith
        have hγt' : γ t' = ∑ j, (wb j + η * d j) • v j := by
          have halg : γ t' = p + η • (q - p) := by
            simp only [γ, p, t']; module
          rw [halg, ← hd, ← hwbp, Finset.smul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => by rw [add_smul, smul_smul]
        have hγ_in : γ t' ∈ convexHull ℝ (s₁ : Set Point) := by
          rw [hγt']
          exact sum_mem_convexHull (fun j => by rw [hveq]; fin_cases j <;> simp) hη_nn
            (by simp [Finset.sum_add_distrib, ← Finset.mul_sum, hwb1, hd_sum0])
        have ht'T : t' ∈ T := ⟨⟨by linarith, ht'_le⟩, mem_iUnion₂.mpr ⟨s₁, hs₁, hγ_in⟩⟩
        linarith [htm_le t' ht'T]
      have hsupp_le : supp.card ≤ 4 := (h1 s hs).1 ▸ Finset.card_le_card (Finset.filter_subset _ _)
      by_cases hsc4 : supp.card = 4
      · have hsuppeq : supp = s :=
          Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by rw [(h1 s hs).1, hsc4])
        obtain ⟨F, hFs, hF3⟩ := Finset.exists_subset_card_eq (by rw [(h1 s hs).1]; omega : 3 ≤ _)
        obtain ⟨x₃, hx₃⟩ := Finset.card_eq_one.mp
          (by rw [Finset.card_sdiff_of_subset hFs, (h1 s hs).1, hF3] : (s \ F).card = 1)
        obtain ⟨x₀, x₁, x₂, hx01, hx02, hx12, rfl⟩ := Finset.card_eq_three.mp hF3
        have hx3m := Finset.mem_sdiff.mp (hx₃ ▸ Finset.mem_singleton_self x₃)
        have hseq : s = {x₀, x₁, x₂, x₃} := by
          ext y; constructor
          · intro hy; by_cases h : y ∈ ({x₀, x₁, x₂} : Tetrahedron)
            · grind
            · simp [Finset.mem_singleton.mp (hx₃ ▸ Finset.mem_sdiff.mpr ⟨hy, h⟩)]
          · intro hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
            rcases hy with rfl | rfl | rfl | rfl
            · exact hFs (by simp)
            · exact hFs (by simp)
            · exact hFs (by simp)
            · exact hx3m.1
        have hwpos : ∀ x ∈ s, 0 < w x := fun x hx => by
          rw [← hsuppeq] at hx; exact (Finset.mem_filter.mp hx).2
        have hsum_eq : ∑ j : Fin 4, w (![x₀, x₁, x₂, x₃] j) = 1 := by
          rw [← hw1, hseq]
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx3m
          rw [Finset.sum_insert (by simp [hx01, hx02, Ne.symm hx3m.2.1]),
            Finset.sum_insert (by simp [hx12, Ne.symm hx3m.2.2.1]),
            Finset.sum_insert (by simp [Ne.symm hx3m.2.2.2]),
            Finset.sum_singleton, Fin.sum_univ_four]
          simp [← add_assoc]
        have hvec_eq : ∑ j : Fin 4, w (![x₀, x₁, x₂, x₃] j) • (![x₀, x₁, x₂, x₃] j) = p := by
          change ∑ j : Fin 4, w (![x₀, x₁, x₂, x₃] j) • (![x₀, x₁, x₂, x₃] j) = γ tm
          rw [← hweq, hseq]
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx3m
          rw [Finset.sum_insert (by simp [hx01, hx02, Ne.symm hx3m.2.1]),
            Finset.sum_insert (by simp [hx12, Ne.symm hx3m.2.2.1]),
            Finset.sum_insert (by simp [Ne.symm hx3m.2.2.2]),
            Finset.sum_singleton, Fin.sum_univ_four]
          simp [← add_assoc]
        exact hstep s hs ![x₀, x₁, x₂, x₃] hseq (fun j => w (![x₀, x₁, x₂, x₃] j))
          (fun j => hw0 _ (by rw [hseq]; fin_cases j <;> simp)) hsum_eq hvec_eq
          (fun k => hwpos _ (by rw [hseq]; fin_cases k <;> simp))
          (Or.inl (hwpos x₃ hx3m.1))
      · -- `supp.card = 3`: exit across the interior 3-face `supp` into its twin facet `s'`.
        have hsc3 : supp.card = 3 := by omega
        have hsub_s : supp ⊆ s := Finset.filter_subset _ _
        obtain ⟨x₃, hx₃⟩ := Finset.card_eq_one.mp
          (by rw [Finset.card_sdiff_of_subset hsub_s, (h1 s hs).1, hsc3] : (s \ supp).card = 1)
        have hx3m := Finset.mem_sdiff.mp (hx₃ ▸ Finset.mem_singleton_self x₃)
        have hwx3 : w x₃ = 0 := hsupp_pos x₃ hx3m.1 hx3m.2
        obtain ⟨x₀, x₁, x₂, hx01, hx02, hx12, hsuppeq⟩ := Finset.card_eq_three.mp hsc3
        have hwpos_k : ∀ k : Fin 3, 0 < w (![x₀, x₁, x₂, x₃] k.castSucc) := fun k => by
          have hm : (![x₀, x₁, x₂, x₃] k.castSucc) ∈ supp := by
            rw [hsuppeq]; fin_cases k <;> simp
          exact (Finset.mem_filter.mp hm).2
        have hseq : s = {x₀, x₁, x₂, x₃} := by
          ext y; constructor
          · intro hy; by_cases h : y ∈ supp
            · rw [hsuppeq] at h; grind
            · simp [Finset.mem_singleton.mp (hx₃ ▸ Finset.mem_sdiff.mpr ⟨hy, h⟩)]
          · intro hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
            rcases hy with rfl | rfl | rfl | rfl
            · exact hsub_s (by simp [hsuppeq])
            · exact hsub_s (by simp [hsuppeq])
            · exact hsub_s (by simp [hsuppeq])
            · exact hx3m.1
        set v : Fin 4 → Point := ![x₀, x₁, x₂, x₃]
        have hx3not : x₃ ∉ ({x₀, x₁, x₂} : Tetrahedron) := hsuppeq ▸ hx3m.2
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx3not
        have hsum_eq : ∑ j : Fin 4, w (v j) = 1 := by
          rw [← hw1, hseq, Finset.sum_insert (by simp [hx01, hx02, Ne.symm hx3not.1]),
            Finset.sum_insert (by simp [hx12, Ne.symm hx3not.2.1]),
            Finset.sum_insert (by simp [Ne.symm hx3not.2.2]),
            Finset.sum_singleton, Fin.sum_univ_four]
          simp [v, ← add_assoc]
        have hvec_eq : ∑ j : Fin 4, w (v j) • v j = p := by
          change ∑ j : Fin 4, w (v j) • v j = γ tm
          rw [← hweq, hseq, Finset.sum_insert (by simp [hx01, hx02, Ne.symm hx3not.1]),
            Finset.sum_insert (by simp [hx12, Ne.symm hx3not.2.1]),
            Finset.sum_insert (by simp [Ne.symm hx3not.2.2]),
            Finset.sum_singleton, Fin.sum_univ_four]
          simp [v, ← add_assoc]
        have hsum_v : ∀ j, ∑ i, v j i = 1 := fun j =>
          (hstd s hs _ (by rw [hseq]; fin_cases j <;> simp [v])).2
        have haff_v := (four_set_enum hseq (h1 s hs).1 (h1 s hs).2).2
        obtain ⟨d, ⟨hd, _⟩, hd_uniq⟩ := affineBasis_coords hsum_v haff_v (q - p)
        by_cases hd3 : 0 ≤ d 3
        · refine hstep s hs v hseq (fun j => w (v j))
            (fun j => hw0 _ (by rw [hseq]; fin_cases j <;> simp [v])) hsum_eq hvec_eq hwpos_k
            (Or.inr fun d' hd' => ?_)
          have hdeq : d' = d := hd_uniq d' ⟨hd', by
            rw [← hd']; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
            rw [Finset.sum_comm]; simp [← Finset.mul_sum, hsum_v]⟩
          rwa [hdeq]
        · have hd3_neg : d 3 < 0 := lt_of_not_ge hd3
          have hnot_bdry : ¬ ∃ r : Fin 4, ∀ x ∈ supp, x r = 0 := by
            rintro ⟨r, hr⟩
            have hpr : p r = 0 := by
              have := congr_fun hvec_eq r
              simp only [Fin.sum_univ_four, Pi.add_apply, Pi.smul_apply, smul_eq_mul, v,
                Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hwx3, zero_mul,
                add_zero, hr x₀ (by simp [hsuppeq]), hr x₁ (by simp [hsuppeq]),
                hr x₂ (by simp [hsuppeq]), mul_zero] at this
              exact this.symm
            linarith [hp_pos r]
          obtain ⟨s', hs', hs'ne, hsub_s'⟩ :=
            htwin s hs supp (mem_faces3.mpr ⟨hsub_s, hsc3⟩) hnot_bdry
          obtain ⟨u, hu⟩ := Finset.card_eq_one.mp
            (by rw [Finset.card_sdiff_of_subset hsub_s', (h1 s' hs').1, hsc3] :
              (s' \ supp).card = 1)
          have hum := Finset.mem_sdiff.mp (hu ▸ Finset.mem_singleton_self u)
          have hs'eq : s' = {x₀, x₁, x₂, u} := by
            ext y; constructor
            · intro hy
              simp only [Finset.mem_insert, Finset.mem_singleton]
              by_cases h : y ∈ supp
              · rw [hsuppeq] at h
                simp only [Finset.mem_insert, Finset.mem_singleton] at h
                rcases h with rfl | rfl | rfl
                · exact Or.inl rfl
                · exact Or.inr (Or.inl rfl)
                · exact Or.inr (Or.inr (Or.inl rfl))
              · exact Or.inr (Or.inr (Or.inr
                  (Finset.mem_singleton.mp (hu ▸ Finset.mem_sdiff.mpr ⟨hy, h⟩))))
            · intro hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
              rcases hy with rfl | rfl | rfl | rfl
              · exact hsub_s' (hsuppeq ▸ Finset.mem_insert_self _ _)
              · exact hsub_s' (hsuppeq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
              · exact hsub_s' (hsuppeq ▸ Finset.mem_insert_of_mem
                  (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
              · exact hum.1
          have hu_sum : ∑ i, u i = 1 := (hstd s' hs' u hum.1).2
          obtain ⟨c, ⟨hc, hc1⟩, _⟩ := affineBasis_coords hsum_v haff_v u
          rw [hu_sum] at hc1
          have hseq_v : s = {v 0, v 1, v 2, v 3} := hseq
          have hs'eq_v : s' = {v 0, v 1, v 2, u} := hs'eq
          have hc3_neg : c 3 < 0 :=
            @opposite_bary_neg s s' v u hseq_v hs'eq_v hsum_v hu_sum haff_v
              (h1 s' hs').1 (h1 s' hs').2 (h2 s hs s' hs') hs'ne.symm c hc hc1
          set v' : Fin 4 → Point := ![x₀, x₁, x₂, u]
          have hsum_v' : ∀ j, ∑ i, v' j i = 1 := fun j =>
            (hstd s' hs' _ (by
              rw [hs'eq]
              fin_cases j <;>
                simp only [v', Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
                  Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
                  Finset.mem_insert, Finset.mem_singleton, true_or, or_true])).2
          have haff_v' := (four_set_enum hs'eq (h1 s' hs').1 (h1 s' hs').2).2
          set wb' : Fin 4 → ℝ := ![w x₀, w x₁, w x₂, 0]
          have hwb'1 : ∑ j, wb' j = 1 := by
            rw [← hsum_eq, Fin.sum_univ_four, Fin.sum_univ_four]
            simp [wb', v, hwx3]
          have hwb'p : ∑ j, wb' j • v' j = p := by
            rw [← hvec_eq, Fin.sum_univ_four, Fin.sum_univ_four]
            simp [wb', v, v', hwx3]
          set r₀ : ℝ := d 3 / c 3
          have hr₀_pos : 0 < r₀ := div_pos_of_neg_of_neg hd3_neg hc3_neg
          set d' : Fin 4 → ℝ := ![d 0 - r₀ * c 0, d 1 - r₀ * c 1, d 2 - r₀ * c 2, r₀]
          have hd'_eq : ∑ j, d' j • v' j = q - p := by
            have hmul : r₀ * c 3 = d 3 := div_mul_cancel₀ _ (ne_of_lt hc3_neg)
            have hru : ∀ i : Fin 4,
                r₀ * u i = r₀ * c 0 * x₀ i + r₀ * c 1 * x₁ i + r₀ * c 2 * x₂ i + d 3 * x₃ i := by
              intro i
              have hi := congr_fun hc i
              rw [Fin.sum_univ_four] at hi
              change c 0 * x₀ i + c 1 * x₁ i + c 2 * x₂ i + c 3 * x₃ i = u i at hi
              calc r₀ * u i
                  = r₀ * c 0 * x₀ i + r₀ * c 1 * x₁ i + r₀ * c 2 * x₂ i + (r₀ * c 3) * x₃ i := by
                    rw [← hi]; ring
                _ = r₀ * c 0 * x₀ i + r₀ * c 1 * x₁ i + r₀ * c 2 * x₂ i + d 3 * x₃ i := by
                    rw [hmul]
            rw [← hd, Fin.sum_univ_four, Fin.sum_univ_four]
            ext i
            change (d 0 - r₀ * c 0) * x₀ i + (d 1 - r₀ * c 1) * x₁ i +
                (d 2 - r₀ * c 2) * x₂ i + r₀ * u i =
              d 0 * x₀ i + d 1 * x₁ i + d 2 * x₂ i + d 3 * x₃ i
            rw [hru i]; ring
          refine hstep s' hs' v' hs'eq wb'
            (fun j => by
              fin_cases j
              · exact hw0 x₀ (by simp [hseq])
              · exact hw0 x₁ (by simp [hseq])
              · exact hw0 x₂ (by simp [hseq])
              · exact le_rfl)
            hwb'1 hwb'p (fun k => by
              fin_cases k
              · exact hwpos_k 0
              · exact hwpos_k 1
              · exact hwpos_k 2)
            (Or.inr fun d'' hd'' => ?_)
          have huniq' : d'' = d' := (affineBasis_coords hsum_v' haff_v' (q - p)).unique
            ⟨hd'', by
              rw [← hd'']; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
              rw [Finset.sum_comm]; simp only [← Finset.mul_sum, hsum_v', mul_one]⟩
            ⟨hd'_eq, by
              rw [← hd'_eq]; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
              rw [Finset.sum_comm]; simp only [← Finset.mul_sum, hsum_v', mul_one]⟩
          rw [huniq']; exact le_of_lt hr₀_pos
    have h1T : (1 : ℝ) ∈ T := by rw [← htm_eq]; exact htm_T
    simpa [γ] using h1T.2
  exact approx_generic_stdSimplex q₀ hq₀_std hq₀_pos edges
    (fun e he => by
      obtain ⟨s, hs, hes⟩ := Finset.mem_biUnion.mp he; exact hq₀_not_edge s hs e hes)
    hedge_psi U hU_closed hgeneric_mem

/-! ### Section 3: Explicit 27-Vertex, 116-Facet `A₄`-Invariant Triangulation -/

section Witness

/-- The 12 even permutations of `Fin 4` (the tetrahedral rotation group `T₁₂ ≅ A₄`). -/
private def a4Fun : Fin 12 → Fin 4 → Fin 4
  | ⟨0, _⟩ => ![0, 1, 2, 3]
  | ⟨1, _⟩ => ![0, 2, 3, 1]
  | ⟨2, _⟩ => ![0, 3, 1, 2]
  | ⟨3, _⟩ => ![1, 0, 3, 2]
  | ⟨4, _⟩ => ![1, 2, 0, 3]
  | ⟨5, _⟩ => ![1, 3, 2, 0]
  | ⟨6, _⟩ => ![2, 0, 1, 3]
  | ⟨7, _⟩ => ![2, 1, 3, 0]
  | ⟨8, _⟩ => ![2, 3, 0, 1]
  | ⟨9, _⟩ => ![3, 0, 2, 1]
  | ⟨10, _⟩ => ![3, 1, 0, 2]
  | ⟨11, _⟩ => ![3, 2, 1, 0]

private def a4InvIdx : Fin 12 → Fin 12
  | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 1 | ⟨3, _⟩ => 3 | ⟨4, _⟩ => 6 | ⟨5, _⟩ => 9
  | ⟨6, _⟩ => 4 | ⟨7, _⟩ => 10 | ⟨8, _⟩ => 8 | ⟨9, _⟩ => 5 | ⟨10, _⟩ => 7 | ⟨11, _⟩ => 11

private def a4Perm (k : Fin 12) : Equiv.Perm (Fin 4) where
  toFun := a4Fun k
  invFun := a4Fun (a4InvIdx k)
  left_inv i := by fin_cases k <;> fin_cases i <;> rfl
  right_inv i := by fin_cases k <;> fin_cases i <;> rfl

private lemma sign_a4Perm (k : Fin 12) : Equiv.Perm.sign (a4Perm k) = 1 := by
  have htwo : ∀ p q r s : Fin 4, p ≠ q → r ≠ s → a4Perm k = Equiv.swap p q * Equiv.swap r s →
      Equiv.Perm.sign (a4Perm k) = 1 := by
    intro p q r s hpq hrs heq
    rw [heq, map_mul, Equiv.Perm.sign_swap hpq, Equiv.Perm.sign_swap hrs]; rfl
  fin_cases k
  · change Equiv.Perm.sign (1 : Equiv.Perm (Fin 4)) = 1; exact map_one _
  · exact htwo 1 2 2 3 (by omega) (by omega) (by ext j; fin_cases j <;> rfl)
  · exact htwo 1 3 2 3 (by omega) (by omega) (by ext j; fin_cases j <;> rfl)
  · exact htwo 0 1 2 3 (by omega) (by omega) (by ext j; fin_cases j <;> rfl)
  · exact htwo 0 1 1 2 (by omega) (by omega) (by ext j; fin_cases j <;> rfl)
  · exact htwo 0 1 1 3 (by omega) (by omega) (by ext j; fin_cases j <;> rfl)
  · exact htwo 0 2 1 2 (by omega) (by omega) (by ext j; fin_cases j <;> rfl)
  · exact htwo 0 2 2 3 (by omega) (by omega) (by ext j; fin_cases j <;> rfl)
  · exact htwo 0 2 1 3 (by omega) (by omega) (by ext j; fin_cases j <;> rfl)
  · exact htwo 0 3 1 3 (by omega) (by omega) (by ext j; fin_cases j <;> rfl)
  · exact htwo 0 3 2 3 (by omega) (by omega) (by ext j; fin_cases j <;> rfl)
  · exact htwo 0 3 1 2 (by omega) (by omega) (by ext j; fin_cases j <;> rfl)

private lemma mem_range_a4Perm {g : Equiv.Perm (Fin 4)} (hg : Equiv.Perm.sign g = 1) :
    ∃ k : Fin 12, a4Perm k = g := by
  have h01 : g 0 ≠ g 1 := g.injective.ne (by omega)
  have h02 : g 0 ≠ g 2 := g.injective.ne (by omega)
  have h03 : g 0 ≠ g 3 := g.injective.ne (by omega)
  have h12 : g 1 ≠ g 2 := g.injective.ne (by omega)
  have h13 : g 1 ≠ g 3 := g.injective.ne (by omega)
  have h23 : g 2 ≠ g 3 := g.injective.ne (by omega)
  have hmk : ∀ k : Fin 12, g 0 = a4Fun k 0 → g 1 = a4Fun k 1 → g 2 = a4Fun k 2 →
      g 3 = a4Fun k 3 → a4Perm k = g := by
    intro k e0 e1 e2 e3; ext i; fin_cases i <;> simp [a4Perm, e0, e1, e2, e3]
  have hswap : ∀ k : Fin 12,
      g 0 = a4Fun k 0 → g 1 = a4Fun k 1 → g 2 = a4Fun k 3 → g 3 = a4Fun k 2 → False := by
    intro k ha hb hc hd
    have hne23 : a4Fun k 2 ≠ a4Fun k 3 := (a4Perm k).injective.ne (by omega)
    have hne02 : a4Fun k 0 ≠ a4Fun k 2 := (a4Perm k).injective.ne (by omega)
    have hne03 : a4Fun k 0 ≠ a4Fun k 3 := (a4Perm k).injective.ne (by omega)
    have hne12 : a4Fun k 1 ≠ a4Fun k 2 := (a4Perm k).injective.ne (by omega)
    have hne13 : a4Fun k 1 ≠ a4Fun k 3 := (a4Perm k).injective.ne (by omega)
    have hgeq : g = Equiv.swap (a4Fun k 2) (a4Fun k 3) * a4Perm k := by
      ext i; fin_cases i
      · simp [ha, a4Perm, Equiv.swap_apply_of_ne_of_ne hne02 hne03]
      · simp [hb, a4Perm, Equiv.swap_apply_of_ne_of_ne hne12 hne13]
      · simp [hc, a4Perm]
      · simp [hd, a4Perm]
    have hsg : Equiv.Perm.sign g = -1 := by
      rw [hgeq, map_mul, Equiv.Perm.sign_swap hne23, sign_a4Perm k]; rfl
    rw [hsg] at hg; norm_num at hg
  have hpick : ∀ k : Fin 12, g 0 = a4Fun k 0 → g 1 = a4Fun k 1 → ∃ j : Fin 12, a4Perm j = g := by
    intro k e0 e1
    have hcover : ∀ z : Fin 4,
        z = a4Fun k 0 ∨ z = a4Fun k 1 ∨ z = a4Fun k 2 ∨ z = a4Fun k 3 := fun z => by
      obtain ⟨i, hi⟩ := (a4Perm k).surjective z
      fin_cases i <;> simp [← hi, a4Perm]
    rcases hcover (g 2) with h2 | h2 | h2 | h2
    · exact absurd (e0.trans h2.symm) h02
    · exact absurd (e1.trans h2.symm) h12
    · rcases hcover (g 3) with h3 | h3 | h3 | h3
      · exact absurd (e0.trans h3.symm) h03
      · exact absurd (e1.trans h3.symm) h13
      · exact absurd (h2.trans h3.symm) h23
      · exact ⟨k, hmk k e0 e1 h2 h3⟩
    · rcases hcover (g 3) with h3 | h3 | h3 | h3
      · exact absurd (e0.trans h3.symm) h03
      · exact absurd (e1.trans h3.symm) h13
      · exact (hswap k e0 e1 h2 h3).elim
      · exact absurd (h2.trans h3.symm) h23
  rcases (⟨g 0, g 1, rfl, rfl⟩ : ∃ a b : Fin 4, g 0 = a ∧ g 1 = b) with ⟨a, b, ea, eb⟩
  fin_cases a <;> fin_cases b
  · exact absurd (ea.trans eb.symm) h01
  · exact hpick 0 ea eb
  · exact hpick 1 ea eb
  · exact hpick 2 ea eb
  · exact hpick 3 ea eb
  · exact absurd (ea.trans eb.symm) h01
  · exact hpick 4 ea eb
  · exact hpick 5 ea eb
  · exact hpick 6 ea eb
  · exact hpick 7 ea eb
  · exact absurd (ea.trans eb.symm) h01
  · exact hpick 8 ea eb
  · exact hpick 9 ea eb
  · exact hpick 10 ea eb
  · exact hpick 11 ea eb
  · exact absurd (ea.trans eb.symm) h01

private def a4MulIdx : Fin 12 → Fin 12 → Fin 12
  | 0 => ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
  | 1 => ![1, 2, 0, 6, 8, 7, 9, 11, 10, 3, 4, 5]
  | 2 => ![2, 0, 1, 9, 10, 11, 3, 5, 4, 6, 8, 7]
  | 3 => ![3, 5, 4, 0, 2, 1, 10, 9, 11, 7, 6, 8]
  | 4 => ![4, 3, 5, 7, 6, 8, 0, 1, 2, 10, 11, 9]
  | 5 => ![5, 4, 3, 10, 11, 9, 7, 8, 6, 0, 2, 1]
  | 6 => ![6, 7, 8, 1, 0, 2, 4, 3, 5, 11, 9, 10]
  | 7 => ![7, 8, 6, 4, 5, 3, 11, 10, 9, 1, 0, 2]
  | 8 => ![8, 6, 7, 11, 9, 10, 1, 2, 0, 4, 5, 3]
  | 9 => ![9, 11, 10, 2, 1, 0, 8, 6, 7, 5, 3, 4]
  | 10 => ![10, 9, 11, 5, 3, 4, 2, 0, 1, 8, 7, 6]
  | 11 => ![11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0]

private lemma a4MulIdx_spec (j k : Fin 12) (i : Fin 4) :
    a4Fun (a4MulIdx j k) i = a4Fun j (a4Fun k i) := by
  fin_cases j <;> fin_cases k <;> fin_cases i <;> rfl

private lemma a4InvIdx_mul (j k : Fin 12) (i : Fin 4) :
    a4Fun (a4InvIdx (a4MulIdx j k)) i = a4Fun (a4InvIdx k) (a4Fun (a4InvIdx j) i) := by
  have h1 := (a4Perm (a4MulIdx j k)).left_inv (a4Fun (a4InvIdx k) (a4Fun (a4InvIdx j) i))
  change a4Fun (a4InvIdx (a4MulIdx j k))
    (a4Fun (a4MulIdx j k) (a4Fun (a4InvIdx k) (a4Fun (a4InvIdx j) i))) = _ at h1
  rw [a4MulIdx_spec] at h1
  have hk : a4Fun k (a4Fun (a4InvIdx k) (a4Fun (a4InvIdx j) i)) = a4Fun (a4InvIdx j) i :=
    (a4Perm k).right_inv _
  have hj : a4Fun j (a4Fun (a4InvIdx j) i) = i := (a4Perm j).right_inv i
  rw [hk, hj] at h1; exact h1

/-- Scaled integer coordinates (`24 • v`) of the 27 vertices of our `A₄`-invariant triangulation:
4 corners (`0..3`), 6 edge midpoints (`4..9`), 4 face barycenters (`10..13`), 12 chiral
face-pinwheel vertices (`14..25`, orbit of `(19, 1, 4, 0)`), and 1 barycenter (`26`). -/
private def icoord : Fin 27 → Fin 4 → ℤ
  | ⟨0, _⟩ => ![24, 0, 0, 0]
  | ⟨1, _⟩ => ![0, 24, 0, 0]
  | ⟨2, _⟩ => ![0, 0, 24, 0]
  | ⟨3, _⟩ => ![0, 0, 0, 24]
  | ⟨4, _⟩ => ![12, 12, 0, 0]
  | ⟨5, _⟩ => ![12, 0, 12, 0]
  | ⟨6, _⟩ => ![12, 0, 0, 12]
  | ⟨7, _⟩ => ![0, 12, 12, 0]
  | ⟨8, _⟩ => ![0, 12, 0, 12]
  | ⟨9, _⟩ => ![0, 0, 12, 12]
  | ⟨10, _⟩ => ![0, 8, 8, 8]
  | ⟨11, _⟩ => ![8, 0, 8, 8]
  | ⟨12, _⟩ => ![8, 8, 0, 8]
  | ⟨13, _⟩ => ![8, 8, 8, 0]
  | ⟨14, _⟩ => ![19, 1, 4, 0]
  | ⟨15, _⟩ => ![19, 0, 1, 4]
  | ⟨16, _⟩ => ![19, 4, 0, 1]
  | ⟨17, _⟩ => ![1, 19, 0, 4]
  | ⟨18, _⟩ => ![4, 19, 1, 0]
  | ⟨19, _⟩ => ![0, 19, 4, 1]
  | ⟨20, _⟩ => ![1, 4, 19, 0]
  | ⟨21, _⟩ => ![0, 1, 19, 4]
  | ⟨22, _⟩ => ![4, 0, 19, 1]
  | ⟨23, _⟩ => ![1, 0, 4, 19]
  | ⟨24, _⟩ => ![4, 1, 0, 19]
  | ⟨25, _⟩ => ![0, 4, 1, 19]
  | ⟨26, _⟩ => ![6, 6, 6, 6]
  | ⟨_ + 27, h⟩ => absurd h (by omega)

private noncomputable def vpoint (u : Fin 27) : Point := fun i => (icoord u i : ℝ) / 24

private def actPt (g : Equiv.Perm (Fin 4)) (x : Point) : Point := fun i => x (g.symm i)

private def actV : Fin 12 → Fin 27 → Fin 27
  | ⟨0, _⟩ => ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13,
           14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26]
  | ⟨1, _⟩ => ![0, 2, 3, 1, 5, 6, 4, 9, 7, 8, 10, 12, 13, 11,
           15, 16, 14, 20, 22, 21, 23, 25, 24, 17, 18, 19, 26]
  | ⟨2, _⟩ => ![0, 3, 1, 2, 6, 4, 5, 8, 9, 7, 10, 13, 11, 12,
           16, 14, 15, 23, 24, 25, 17, 19, 18, 20, 22, 21, 26]
  | ⟨3, _⟩ => ![1, 0, 3, 2, 4, 8, 7, 6, 5, 9, 11, 10, 13, 12,
           17, 19, 18, 14, 16, 15, 24, 23, 25, 21, 20, 22, 26]
  | ⟨4, _⟩ => ![1, 2, 0, 3, 7, 4, 8, 5, 9, 6, 11, 12, 10, 13,
           18, 17, 19, 21, 20, 22, 14, 15, 16, 24, 25, 23, 26]
  | ⟨5, _⟩ => ![1, 3, 2, 0, 8, 7, 4, 9, 6, 5, 11, 13, 12, 10,
           19, 18, 17, 24, 25, 23, 21, 22, 20, 14, 16, 15, 26]
  | ⟨6, _⟩ => ![2, 0, 1, 3, 5, 7, 9, 4, 6, 8, 12, 10, 11, 13,
           20, 21, 22, 15, 14, 16, 18, 17, 19, 25, 23, 24, 26]
  | ⟨7, _⟩ => ![2, 1, 3, 0, 7, 9, 5, 8, 4, 6, 12, 11, 13, 10,
           21, 22, 20, 18, 19, 17, 25, 24, 23, 15, 14, 16, 26]
  | ⟨8, _⟩ => ![2, 3, 0, 1, 9, 5, 7, 6, 8, 4, 12, 13, 10, 11,
           22, 20, 21, 25, 23, 24, 15, 16, 14, 18, 19, 17, 26]
  | ⟨9, _⟩ => ![3, 0, 2, 1, 6, 9, 8, 5, 4, 7, 13, 10, 12, 11,
           23, 25, 24, 16, 15, 14, 22, 20, 21, 19, 17, 18, 26]
  | ⟨10, _⟩ => ![3, 1, 0, 2, 8, 6, 9, 4, 7, 5, 13, 11, 10, 12,
           24, 23, 25, 19, 17, 18, 16, 14, 15, 22, 21, 20, 26]
  | ⟨11, _⟩ => ![3, 2, 1, 0, 9, 8, 6, 7, 5, 4, 13, 12, 11, 10,
           25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 26]

private def zEq (a b : ℤ) : Bool :=
  match a - b with
  | .ofNat 0 => true
  | _ => false

private lemma zEq_iff {a b : ℤ} : zEq a b = true ↔ a = b := by
  unfold zEq
  suffices ∀ d : ℤ, (match d with | .ofNat 0 => true | _ => false) = true ↔ d = 0 by
    rw [this]; omega
  intro d
  cases d with
  | ofNat n =>
    cases n with
    | zero => exact ⟨fun _ => rfl, fun _ => rfl⟩
    | succ _ => exact ⟨fun h => Bool.noConfusion h, fun h => by cases h⟩
  | negSucc _ => exact ⟨fun h => Bool.noConfusion h, fun h => by cases h⟩

private def zNonpos : ℤ → Bool
  | .ofNat 0 => true
  | .negSucc _ => true
  | .ofNat (_ + 1) => false

private def zNeg : ℤ → Bool
  | .negSucc _ => true
  | .ofNat _ => false

private def zNonneg : ℤ → Bool
  | .ofNat _ => true
  | .negSucc _ => false

private lemma zNonpos_iff {a : ℤ} : zNonpos a = true ↔ a ≤ 0 := by
  cases a with
  | ofNat n =>
    cases n with
    | zero => simp [zNonpos]
    | succ n => simp [zNonpos]
  | negSucc n => simp [zNonpos]; omega

private lemma zNeg_iff {a : ℤ} : zNeg a = true ↔ a < 0 := by
  cases a with
  | ofNat n => simp [zNeg]
  | negSucc n => simp [zNeg]

private lemma zNonneg_iff {a : ℤ} : zNonneg a = true ↔ 0 ≤ a := by
  rcases a with n | n <;> simp [zNonneg]

private def allFin (n : ℕ) (p : Fin n → Bool) : Bool :=
  (List.finRange n).all p

private lemma allFin_iff {n : ℕ} {p : Fin n → Bool} :
    allFin n p = true ↔ ∀ i : Fin n, p i = true := by
  simp [allFin]

private lemma icoord_std_ok :
    allFin 27 (fun u =>
      allFin 4 (fun i => zNonneg (icoord u i)) &&
        zEq (icoord u 0 + icoord u 1 + icoord u 2 + icoord u 3) 24) = true := rfl

private lemma vpoint_mem_stdSimplex (u : Fin 27) : vpoint u ∈ stdSimplex ℝ (Fin 4) := by
  have hu := allFin_iff.mp icoord_std_ok u
  rw [Bool.and_eq_true, allFin_iff, zEq_iff] at hu
  refine ⟨fun i => div_nonneg (by exact_mod_cast zNonneg_iff.mp (hu.1 i)) (by norm_num), ?_⟩
  rw [Fin.sum_univ_four]; simp only [vpoint]
  have hsum : (icoord u 0 : ℝ) + icoord u 1 + icoord u 2 + icoord u 3 = 24 := by
    exact_mod_cast hu.2
  linarith

private lemma icoord_inj_ok :
    allFin 27 (fun u => allFin 27 (fun v =>
      (u == v) || !(allFin 4 (fun i => zEq (icoord u i) (icoord v i))))) = true := rfl

private lemma icoord_injective : Function.Injective icoord := by
  intro u v huv
  have h := allFin_iff.mp (allFin_iff.mp icoord_inj_ok u) v
  have hall : allFin 4 (fun i => zEq (icoord u i) (icoord v i)) = true :=
    allFin_iff.mpr fun i => zEq_iff.mpr (congr_fun huv i)
  rw [hall] at h; simpa using h

private lemma vpoint_injective : Function.Injective vpoint := by
  intro u v huv
  refine icoord_injective (funext fun i => ?_)
  have hi : (icoord u i : ℝ) / 24 = (icoord v i : ℝ) / 24 := congr_fun huv i
  exact_mod_cast (by linarith : (icoord u i : ℝ) = (icoord v i : ℝ))

private lemma actV_spec_ok :
    allFin 12 (fun k => allFin 27 (fun u => allFin 4 (fun i =>
      zEq (icoord (actV k u) i) (icoord u (a4Fun (a4InvIdx k) i))))) = true := rfl

private lemma icoord_actV (k : Fin 12) (u : Fin 27) (i : Fin 4) :
    icoord (actV k u) i = icoord u (a4Fun (a4InvIdx k) i) :=
  zEq_iff.mp (allFin_iff.mp (allFin_iff.mp (allFin_iff.mp actV_spec_ok k) u) i)

private lemma vpoint_actV (k : Fin 12) (u : Fin 27) :
    vpoint (actV k u) = actPt (a4Perm k) (vpoint u) := by
  ext i; simp [vpoint, actPt, a4Perm, icoord_actV]

private lemma actV_zero (u : Fin 27) : actV 0 u = u :=
  icoord_injective (funext fun i => by rw [icoord_actV]; fin_cases i <;> rfl)

private lemma actV_mul (j k : Fin 12) (u : Fin 27) :
    actV j (actV k u) = actV (a4MulIdx j k) u :=
  icoord_injective (funext fun i => by simp [icoord_actV, a4InvIdx_mul])

/-- The 11 orbit-representative tetrahedra (`9` of orbit size 12 and `2` of orbit size 4, totaling
`116` facets). Orbits `0..3` each carry one boundary face (`j = 0, 1, 2`) and opposite boundary
apex (`j = 3`); orbits `4..10` are purely interior (`4..7` collar, `8..10` barycenter cone). -/
private def baseTet : Fin 11 → Fin 4 → Fin 27
  | ⟨0, _⟩ => ![0, 16, 6, 25]
  | ⟨1, _⟩ => ![0, 16, 4, 19]
  | ⟨2, _⟩ => ![14, 20, 5, 16]
  | ⟨3, _⟩ => ![14, 20, 13, 16]
  | ⟨4, _⟩ => ![0, 16, 14, 19]
  | ⟨5, _⟩ => ![16, 14, 13, 19]
  | ⟨6, _⟩ => ![16, 14, 5, 22]
  | ⟨7, _⟩ => ![0, 16, 14, 15]
  | ⟨8, _⟩ => ![16, 14, 15, 26]
  | ⟨9, _⟩ => ![16, 13, 22, 26]
  | ⟨10, _⟩ => ![16, 14, 22, 26]

private def idxTet (o : Fin 11) (k : Fin 12) : Finset (Fin 27) :=
  Finset.univ.image fun j : Fin 4 => actV k (baseTet o j)

open Classical in
private noncomputable def geomTet (o : Fin 11) (k : Fin 12) : Tetrahedron :=
  (idxTet o k).image vpoint

open Classical in
/-- The explicit 27-vertex, 116-facet `A₄`-invariant strongly non-shellable triangulation of
`stdSimplex ℝ (Fin 4)`. -/
private noncomputable def symFacets : Finset Tetrahedron :=
  (Finset.univ : Finset (Fin 11)).biUnion fun o =>
    (Finset.univ : Finset (Fin 12)).image fun k => geomTet o k

open Classical in
private lemma mem_symFacets {s : Tetrahedron} :
    s ∈ symFacets ↔ ∃ o : Fin 11, ∃ k : Fin 12, geomTet o k = s := by
  simp [symFacets]

open Classical in
private lemma geomTet_act (j : Fin 12) (o : Fin 11) (k : Fin 12) :
    (geomTet o k).image (actPt (a4Perm j)) = geomTet o (a4MulIdx j k) := by
  ext x
  simp only [geomTet, idxTet, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨_, ⟨_, ⟨i, rfl⟩, rfl⟩, rfl⟩
    exact ⟨actV (a4MulIdx j k) (baseTet o i), ⟨i, rfl⟩, by rw [← actV_mul, vpoint_actV]⟩
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨vpoint (actV k (baseTet o i)), ⟨actV k (baseTet o i), ⟨i, rfl⟩, rfl⟩,
      by rw [← vpoint_actV, actV_mul]⟩

open Classical in
private lemma symFacets_a4_invariant (g : Equiv.Perm (Fin 4)) (hg : Equiv.Perm.sign g = 1)
    (s : Tetrahedron) (hs : s ∈ symFacets) :
    s.image (fun x i => x (g.symm i)) ∈ symFacets := by
  obtain ⟨j, rfl⟩ := mem_range_a4Perm hg
  obtain ⟨o, k, rfl⟩ := mem_symFacets.mp hs
  change (geomTet o k).image (actPt (a4Perm j)) ∈ symFacets
  rw [geomTet_act]
  exact mem_symFacets.mpr ⟨o, a4MulIdx j k, rfl⟩

private lemma baseTet_li (o : Fin 11) :
    LinearIndependent ℝ (fun j : Fin 4 => vpoint (baseTet o j)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hrow : ∀ i : Fin 4,
      c 0 * (icoord (baseTet o 0) i : ℝ) + c 1 * (icoord (baseTet o 1) i : ℝ) +
        c 2 * (icoord (baseTet o 2) i : ℝ) + c 3 * (icoord (baseTet o 3) i : ℝ) = 0 := by
    intro i
    have hi := congr_fun hc i
    simp only [Fin.sum_univ_four, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      vpoint] at hi
    linarith
  have h0 := hrow 0; have h1 := hrow 1; have h2 := hrow 2; have h3 := hrow 3
  fin_cases o
  all_goals
    simp only [baseTet, icoord, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      at h0 h1 h2 h3
    norm_num at h0 h1 h2 h3
    intro j; fin_cases j
    · change c 0 = 0; linarith
    · change c 1 = 0; linarith
    · change c 2 = 0; linarith
    · change c 3 = 0; linarith

open Classical in
private lemma symFacets_nondeg (s : Tetrahedron) (hs : s ∈ symFacets) :
    s.card = 4 ∧ AffineIndependent ℝ (fun x : s => x.val) := by
  obtain ⟨o, k, rfl⟩ := mem_symFacets.mp hs
  set f : Fin 4 → Point := fun j => vpoint (actV k (baseTet o j))
  have hli : LinearIndependent ℝ f := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    refine Fintype.linearIndependent_iff.mp (baseTet_li o) c ?_
    ext i
    have hi := congr_fun hc (a4Perm k i)
    simpa only [f, vpoint_actV, actPt, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Equiv.symm_apply_apply, Pi.zero_apply] using hi
  have hinj : Function.Injective f := hli.injective
  have hgeq : geomTet o k = Finset.univ.image f := by
    ext x; simp [geomTet, idxTet, f]
  have hmemf : ∀ x : Point, x ∈ geomTet o k → ∃ j : Fin 4, f j = x := fun x hx => by
    rw [hgeq] at hx; obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hx; exact ⟨j, hj⟩
  have hcard : (geomTet o k).card = 4 := by
    rw [hgeq, Finset.card_image_of_injective _ hinj]; simp
  refine ⟨hcard, ?_⟩
  let e : geomTet o k → Fin 4 := fun x => Classical.choose (hmemf x.val x.property)
  have he : ∀ x : geomTet o k, f (e x) = x.val := fun x =>
    Classical.choose_spec (hmemf x.val x.property)
  have he_inj : Function.Injective e := fun x y hxy =>
    Subtype.ext (by rw [← he x, ← he y, hxy])
  have hcomp : (fun x : geomTet o k => x.val) = f ∘ e := funext fun x => (he x).symm
  rw [hcomp]
  exact hli.affineIndependent.comp_embedding ⟨e, he_inj⟩

/-- Pool of 159 integer separating covectors certifying all 6,670 facet pairs. -/
private def sepPool : Fin 159 → Fin 4 → ℤ
  | ⟨0, _⟩ => ![0, 0, 1, -1]
  | ⟨1, _⟩ => ![0, 1, -1, 0]
  | ⟨2, _⟩ => ![-1, 1, 1, -1]
  | ⟨3, _⟩ => ![-2, 2, 6, -1]
  | ⟨4, _⟩ => ![0, -1, -72, 4]
  | ⟨5, _⟩ => ![-2, -6, 2, 1]
  | ⟨6, _⟩ => ![-1, 4, -72, 0]
  | ⟨7, _⟩ => ![-72, -1, 4, 0]
  | ⟨8, _⟩ => ![-1, -10, 10, 1]
  | ⟨9, _⟩ => ![0, 4, -15, -16]
  | ⟨10, _⟩ => ![0, -1, 4, 0]
  | ⟨11, _⟩ => ![-30, 2, 17, -2]
  | ⟨12, _⟩ => ![-2, 17, 2, -30]
  | ⟨13, _⟩ => ![-2, -30, 17, 2]
  | ⟨14, _⟩ => ![-15, 4, -16, 0]
  | ⟨15, _⟩ => ![-1, -1, 1, 0]
  | ⟨16, _⟩ => ![-1, 15, 1, -41]
  | ⟨17, _⟩ => ![2, -9, 74, -2]
  | ⟨18, _⟩ => ![0, 0, -1, 1]
  | ⟨19, _⟩ => ![0, 1, -4, 0]
  | ⟨20, _⟩ => ![-2, 9, -74, 2]
  | ⟨21, _⟩ => ![-41, 1, 15, -1]
  | ⟨22, _⟩ => ![-1, 6, 39, -5]
  | ⟨23, _⟩ => ![-6, 5, -71, 1]
  | ⟨24, _⟩ => ![-6, -71, 1, 5]
  | ⟨25, _⟩ => ![0, 4, -1, -16]
  | ⟨26, _⟩ => ![0, 1, 72, -4]
  | ⟨27, _⟩ => ![-38, -209, 7, 19]
  | ⟨28, _⟩ => ![-19, -76, 114, 9]
  | ⟨29, _⟩ => ![-1, 4, -16, 0]
  | ⟨30, _⟩ => ![-16, -1, 4, 0]
  | ⟨31, _⟩ => ![-1, 6, 71, -5]
  | ⟨32, _⟩ => ![-2, 8, 60, -5]
  | ⟨33, _⟩ => ![-6, -39, 1, 5]
  | ⟨34, _⟩ => ![-6, 5, -39, 1]
  | ⟨35, _⟩ => ![-1, -15, 15, 1]
  | ⟨36, _⟩ => ![-17, 2, 30, -2]
  | ⟨37, _⟩ => ![-2, -17, 30, 2]
  | ⟨38, _⟩ => ![-15, 1, 15, -1]
  | ⟨39, _⟩ => ![0, 1, 16, -4]
  | ⟨40, _⟩ => ![-19, -19, -19, 5]
  | ⟨41, _⟩ => ![-3, -7, 9, 1]
  | ⟨42, _⟩ => ![-53, -301, 327, 27]
  | ⟨43, _⟩ => ![-15, 19, 0, -4]
  | ⟨44, _⟩ => ![0, 1, -2, 0]
  | ⟨45, _⟩ => ![0, 0, -2, 1]
  | ⟨46, _⟩ => ![-2, -8, 10, 1]
  | ⟨47, _⟩ => ![-11, 34, 301, -23]
  | ⟨48, _⟩ => ![-1, 7, 3, -9]
  | ⟨49, _⟩ => ![-19, -152, 342, 13]
  | ⟨50, _⟩ => ![-61, -421, 1019, 35]
  | ⟨51, _⟩ => ![-9, 3, 7, -1]
  | ⟨52, _⟩ => ![0, -1, 1, 1]
  | ⟨53, _⟩ => ![2, -2, 17, -30]
  | ⟨54, _⟩ => ![-15, 0, 4, -16]
  | ⟨55, _⟩ => ![-1, 0, -1, 1]
  | ⟨56, _⟩ => ![-30, -2, 2, 17]
  | ⟨57, _⟩ => ![0, 1, -1, -1]
  | ⟨58, _⟩ => ![0, 0, -1, 4]
  | ⟨59, _⟩ => ![-41, -1, 1, 15]
  | ⟨60, _⟩ => ![-457, -1, -25, 119]
  | ⟨61, _⟩ => ![0, -4, 15, 16]
  | ⟨62, _⟩ => ![-1, 0, 4, -16]
  | ⟨63, _⟩ => ![-16, 0, -1, 4]
  | ⟨64, _⟩ => ![-1, -1, 1, 6]
  | ⟨65, _⟩ => ![-1, 1, -15, 15]
  | ⟨66, _⟩ => ![-2, 2, -17, 30]
  | ⟨67, _⟩ => ![-15, -1, 1, 15]
  | ⟨68, _⟩ => ![-19, 5, -19, -19]
  | ⟨69, _⟩ => ![-3, 1, -7, 9]
  | ⟨70, _⟩ => ![-301, -53, 27, 327]
  | ⟨71, _⟩ => ![0, 1, -2, -2]
  | ⟨72, _⟩ => ![-1, 0, -1, 2]
  | ⟨73, _⟩ => ![-9, -1, 3, 7]
  | ⟨74, _⟩ => ![-1, 1, -41, 15]
  | ⟨75, _⟩ => ![-1, 1, -1, 1]
  | ⟨76, _⟩ => ![1, -119, 25, 457]
  | ⟨77, _⟩ => ![-1, 0, 0, 1]
  | ⟨78, _⟩ => ![-119, 25, 1, 457]
  | ⟨79, _⟩ => ![-41, 15, -1, 1]
  | ⟨80, _⟩ => ![0, -1, 0, 1]
  | ⟨81, _⟩ => ![0, 1, 0, -1]
  | ⟨82, _⟩ => ![-1, 119, -25, -457]
  | ⟨83, _⟩ => ![2, 9, -2, -74]
  | ⟨84, _⟩ => ![1, 5, -6, -71]
  | ⟨85, _⟩ => ![-5, 6, -1, 39]
  | ⟨86, _⟩ => ![-71, -6, 5, 1]
  | ⟨87, _⟩ => ![0, -1, -16, 4]
  | ⟨88, _⟩ => ![-1, 1, -1, 6]
  | ⟨89, _⟩ => ![-3, 3, -1, 36]
  | ⟨90, _⟩ => ![-4, 1, 0, 72]
  | ⟨91, _⟩ => ![-16, 4, 0, -1]
  | ⟨92, _⟩ => ![-1, -16, 0, 4]
  | ⟨93, _⟩ => ![1, 5, -6, -39]
  | ⟨94, _⟩ => ![1, -6, -39, 5]
  | ⟨95, _⟩ => ![-6, 9, -2, 72]
  | ⟨96, _⟩ => ![-5, 6, -1, 71]
  | ⟨97, _⟩ => ![-39, 5, 1, -6]
  | ⟨98, _⟩ => ![1, -15, -1, 41]
  | ⟨99, _⟩ => ![-15, -1, 1, 41]
  | ⟨100, _⟩ => ![1, -15, -1, 15]
  | ⟨101, _⟩ => ![5, -19, -19, -19]
  | ⟨102, _⟩ => ![-4, 1, 0, 16]
  | ⟨103, _⟩ => ![1, -7, -3, 9]
  | ⟨104, _⟩ => ![-7, -3, 1, 9]
  | ⟨105, _⟩ => ![-23, 34, -11, 301]
  | ⟨106, _⟩ => ![-53, 27, -301, 327]
  | ⟨107, _⟩ => ![-4, 19, -15, 0]
  | ⟨108, _⟩ => ![0, 1, 0, -2]
  | ⟨109, _⟩ => ![-1, 3, -9, 7]
  | ⟨110, _⟩ => ![-27, 53, -327, 301]
  | ⟨111, _⟩ => ![-421, -61, 35, 1019]
  | ⟨112, _⟩ => ![-9, 7, -1, 3]
  | ⟨113, _⟩ => ![5, -71, -6, 1]
  | ⟨114, _⟩ => ![5, -6, 1, -71]
  | ⟨115, _⟩ => ![-1, -5, 6, 39]
  | ⟨116, _⟩ => ![7, -209, 19, -38]
  | ⟨117, _⟩ => ![19, -209, -38, 7]
  | ⟨118, _⟩ => ![1, -39, 5, -6]
  | ⟨119, _⟩ => ![23, -301, -34, 11]
  | ⟨120, _⟩ => ![0, -19, 4, 15]
  | ⟨121, _⟩ => ![27, -301, -53, 327]
  | ⟨122, _⟩ => ![-1, 1, -7, 7]
  | ⟨123, _⟩ => ![7, 19, -38, -209]
  | ⟨124, _⟩ => ![-1, -1, 1, 1]
  | ⟨125, _⟩ => ![-38, 19, -209, 7]
  | ⟨126, _⟩ => ![-7, -19, 38, 209]
  | ⟨127, _⟩ => ![-6, 1, 5, -39]
  | ⟨128, _⟩ => ![-39, 1, -6, 5]
  | ⟨129, _⟩ => ![-1, 1, -6, 1]
  | ⟨130, _⟩ => ![-17, -2, 2, 30]
  | ⟨131, _⟩ => ![0, -4, 1, 16]
  | ⟨132, _⟩ => ![-1, 1, -7, 8]
  | ⟨133, _⟩ => ![-15, -4, 19, 0]
  | ⟨134, _⟩ => ![-1, -9, 7, 3]
  | ⟨135, _⟩ => ![-11, -23, 34, 301]
  | ⟨136, _⟩ => ![11, 23, -34, -301]
  | ⟨137, _⟩ => ![-1, 15, 1, -15]
  | ⟨138, _⟩ => ![-1, 1, 0, 1]
  | ⟨139, _⟩ => ![2, -17, -2, 30]
  | ⟨140, _⟩ => ![0, -1, -1, 1]
  | ⟨141, _⟩ => ![-3, 9, 1, -7]
  | ⟨142, _⟩ => ![-35, 421, 61, -1019]
  | ⟨143, _⟩ => ![-19, 15, 4, 0]
  | ⟨144, _⟩ => ![0, -1, -1, 2]
  | ⟨145, _⟩ => ![35, -421, -61, 1019]
  | ⟨146, _⟩ => ![-327, -27, 53, 301]
  | ⟨147, _⟩ => ![-1, 1, 1, 1]
  | ⟨148, _⟩ => ![-5, 19, 19, 19]
  | ⟨149, _⟩ => ![1, 9, -7, -3]
  | ⟨150, _⟩ => ![1, -3, 9, -7]
  | ⟨151, _⟩ => ![-1, 1, 0, 0]
  | ⟨152, _⟩ => ![-1, 0, 1, 0]
  | ⟨153, _⟩ => ![-53, 327, 27, -301]
  | ⟨154, _⟩ => ![1, -1, 0, 0]
  | ⟨155, _⟩ => ![-2, 1, 0, 1]
  | ⟨156, _⟩ => ![53, -327, -27, 301]
  | ⟨157, _⟩ => ![4, -19, 15, 0]
  | ⟨158, _⟩ => ![19, -15, -4, 0]
  | ⟨_ + 159, h⟩ => absurd h (by omega)

/-- One-sided separator `(flip, poolIdx)` for `baseTet o₁` vs `actV k (baseTet o₂)` (`o₁ ≤ o₂`). -/
private def sepLookup : Fin 11 → Fin 11 → Fin 12 → Bool × Fin 159
  | ⟨0, _⟩, ⟨0, _⟩ => ![(false, 0), (false, 0), (true, 1), (false, 2),
    (false, 3), (true, 4), (false, 5), (true, 4),
    (false, 2), (false, 6), (false, 7), (false, 8)]
  | ⟨0, _⟩, ⟨1, _⟩ => ![(false, 9), (false, 0), (false, 10), (true, 4),
    (false, 2), (false, 11), (false, 12), (false, 2),
    (false, 5), (false, 13), (false, 14), (false, 15)]
  | ⟨0, _⟩, ⟨2, _⟩ => ![(false, 16), (true, 1), (true, 4), (true, 17),
    (true, 4), (false, 2), (true, 18), (true, 19),
    (true, 1), (false, 5), (false, 20), (false, 21)]
  | ⟨0, _⟩, ⟨3, _⟩ => ![(true, 4), (true, 1), (false, 22), (false, 23),
    (true, 18), (false, 2), (true, 18), (true, 19),
    (true, 1), (false, 24), (true, 17), (true, 4)]
  | ⟨0, _⟩, ⟨4, _⟩ => ![(false, 25), (true, 1), (false, 26), (true, 4),
    (false, 2), (true, 4), (true, 4), (false, 2),
    (false, 27), (false, 28), (false, 29), (false, 30)]
  | ⟨0, _⟩, ⟨5, _⟩ => ![(true, 4), (true, 1), (false, 31), (false, 32),
    (true, 18), (true, 4), (true, 4), (false, 2),
    (false, 33), (false, 28), (false, 34), (true, 19)]
  | ⟨0, _⟩, ⟨6, _⟩ => ![(true, 4), (false, 35), (true, 4), (false, 36),
    (true, 4), (false, 2), (true, 18), (true, 1),
    (true, 18), (false, 5), (false, 37), (false, 38)]
  | ⟨0, _⟩, ⟨7, _⟩ => ![(false, 39), (false, 39), (false, 39), (false, 2),
    (false, 2), (false, 2), (true, 18), (true, 18),
    (true, 18), (false, 40), (false, 40), (false, 40)]
  | ⟨0, _⟩, ⟨8, _⟩ => ![(true, 4), (true, 4), (true, 4), (false, 2),
    (false, 2), (false, 2), (false, 2), (false, 2),
    (false, 2), (false, 41), (false, 41), (false, 41)]
  | ⟨0, _⟩, ⟨9, _⟩ => ![(true, 4), (false, 42), (false, 32), (false, 43),
    (true, 4), (false, 2), (false, 2), (true, 44),
    (true, 45), (false, 46), (false, 47), (true, 4)]
  | ⟨0, _⟩, ⟨10, _⟩ => ![(false, 48), (false, 49), (true, 4), (true, 4),
    (true, 4), (false, 2), (false, 2), (true, 44),
    (true, 45), (false, 46), (false, 50), (false, 51)]
  | ⟨1, _⟩, ⟨1, _⟩ => ![(false, 0), (false, 52), (false, 52), (true, 53),
    (false, 54), (false, 55), (true, 9), (false, 56),
    (true, 57), (true, 57), (true, 53), (true, 57)]
  | ⟨1, _⟩, ⟨2, _⟩ => ![(true, 9), (true, 57), (true, 53), (true, 53),
    (true, 58), (false, 59), (true, 58), (true, 57),
    (true, 57), (true, 57), (true, 9), (true, 9)]
  | ⟨1, _⟩, ⟨3, _⟩ => ![(true, 9), (true, 57), (true, 53), (true, 53),
    (true, 58), (false, 60), (true, 58), (true, 57),
    (true, 57), (true, 57), (true, 9), (true, 9)]
  | ⟨1, _⟩, ⟨4, _⟩ => ![(false, 61), (false, 52), (true, 9), (true, 53),
    (false, 62), (false, 63), (true, 9), (false, 64),
    (true, 57), (true, 57), (true, 53), (true, 57)]
  | ⟨1, _⟩, ⟨5, _⟩ => ![(true, 9), (true, 57), (true, 9), (true, 53),
    (true, 58), (true, 53), (true, 9), (false, 64),
    (true, 57), (true, 57), (true, 53), (true, 57)]
  | ⟨1, _⟩, ⟨6, _⟩ => ![(true, 9), (true, 57), (false, 65), (true, 53),
    (false, 66), (false, 67), (true, 58), (true, 57),
    (true, 57), (true, 57), (true, 57), (false, 55)]
  | ⟨1, _⟩, ⟨7, _⟩ => ![(true, 9), (true, 9), (true, 9), (false, 68),
    (false, 68), (false, 68), (true, 57), (true, 57),
    (true, 57), (true, 57), (true, 57), (true, 57)]
  | ⟨1, _⟩, ⟨8, _⟩ => ![(true, 9), (true, 9), (true, 9), (false, 69),
    (false, 69), (false, 69), (true, 57), (true, 57),
    (true, 57), (true, 57), (true, 57), (true, 57)]
  | ⟨1, _⟩, ⟨9, _⟩ => ![(true, 9), (true, 57), (true, 53), (true, 53),
    (true, 9), (false, 70), (true, 9), (true, 57),
    (true, 57), (true, 57), (true, 71), (false, 72)]
  | ⟨1, _⟩, ⟨10, _⟩ => ![(true, 9), (true, 57), (true, 53), (true, 53),
    (true, 53), (false, 73), (true, 9), (true, 57),
    (true, 57), (true, 57), (true, 57), (false, 72)]
  | ⟨2, _⟩, ⟨2, _⟩ => ![(false, 0), (true, 16), (false, 74), (false, 75),
    (true, 76), (false, 77), (false, 78), (false, 79),
    (false, 80), (true, 81), (true, 16), (false, 75)]
  | ⟨2, _⟩, ⟨3, _⟩ => ![(false, 82), (true, 16), (true, 83), (false, 75),
    (false, 84), (false, 77), (false, 85), (false, 86),
    (true, 81), (true, 81), (true, 16), (false, 75)]
  | ⟨2, _⟩, ⟨4, _⟩ => ![(false, 25), (true, 16), (false, 87), (false, 88),
    (false, 89), (false, 75), (false, 90), (false, 91),
    (false, 92), (true, 16), (false, 75), (true, 83)]
  | ⟨2, _⟩, ⟨5, _⟩ => ![(false, 93), (true, 16), (false, 94), (false, 88),
    (false, 95), (false, 75), (false, 96), (false, 97),
    (true, 81), (true, 16), (false, 75), (true, 83)]
  | ⟨2, _⟩, ⟨6, _⟩ => ![(false, 98), (true, 16), (false, 65), (false, 75),
    (false, 66), (false, 67), (false, 99), (true, 83),
    (false, 100), (true, 81), (true, 81), (false, 75)]
  | ⟨2, _⟩, ⟨7, _⟩ => ![(false, 101), (false, 101), (false, 101), (false, 75),
    (false, 75), (false, 75), (false, 102), (false, 102),
    (false, 102), (true, 81), (true, 81), (true, 81)]
  | ⟨2, _⟩, ⟨8, _⟩ => ![(false, 103), (false, 103), (false, 103), (false, 75),
    (false, 75), (false, 75), (false, 104), (false, 104),
    (false, 104), (false, 75), (false, 75), (false, 75)]
  | ⟨2, _⟩, ⟨9, _⟩ => ![(false, 105), (true, 16), (false, 106), (false, 75),
    (false, 107), (true, 83), (false, 95), (true, 83),
    (true, 16), (false, 77), (true, 108), (false, 75)]
  | ⟨2, _⟩, ⟨10, _⟩ => ![(true, 16), (true, 16), (false, 109), (false, 75),
    (false, 110), (false, 67), (false, 111), (false, 112),
    (true, 16), (false, 77), (true, 108), (false, 75)]
  | ⟨3, _⟩, ⟨3, _⟩ => ![(false, 0), (false, 113), (true, 114), (false, 75),
    (true, 115), (false, 77), (false, 85), (true, 114),
    (false, 80), (false, 80), (true, 114), (false, 75)]
  | ⟨3, _⟩, ⟨4, _⟩ => ![(true, 115), (false, 116), (false, 87), (true, 114),
    (true, 114), (false, 75), (false, 90), (false, 91),
    (false, 80), (false, 117), (false, 75), (true, 114)]
  | ⟨3, _⟩, ⟨5, _⟩ => ![(false, 93), (false, 118), (false, 94), (true, 114),
    (true, 114), (false, 75), (false, 96), (false, 97),
    (false, 80), (false, 119), (false, 75), (true, 114)]
  | ⟨3, _⟩, ⟨6, _⟩ => ![(false, 98), (true, 82), (false, 65), (false, 75),
    (false, 66), (false, 67), (false, 99), (true, 114),
    (false, 100), (false, 80), (false, 80), (false, 75)]
  | ⟨3, _⟩, ⟨7, _⟩ => ![(false, 101), (false, 101), (false, 101), (false, 75),
    (false, 75), (false, 75), (false, 102), (false, 102),
    (false, 102), (false, 80), (false, 80), (false, 80)]
  | ⟨3, _⟩, ⟨8, _⟩ => ![(false, 103), (false, 103), (false, 103), (false, 75),
    (false, 75), (false, 75), (false, 104), (false, 104),
    (false, 104), (false, 80), (false, 80), (false, 80)]
  | ⟨3, _⟩, ⟨9, _⟩ => ![(true, 114), (true, 82), (true, 114), (false, 75),
    (false, 107), (true, 114), (true, 114), (false, 120),
    (false, 121), (false, 80), (false, 80), (false, 75)]
  | ⟨3, _⟩, ⟨10, _⟩ => ![(true, 82), (true, 82), (false, 109), (false, 75),
    (true, 114), (false, 67), (true, 114), (false, 112),
    (false, 100), (false, 80), (false, 80), (false, 75)]
  | ⟨4, _⟩, ⟨4, _⟩ => ![(false, 0), (true, 25), (true, 25), (false, 122),
    (false, 62), (false, 63), (true, 25), (true, 123),
    (false, 124), (true, 25), (false, 125), (false, 124)]
  | ⟨4, _⟩, ⟨5, _⟩ => ![(false, 126), (true, 25), (true, 25), (false, 122),
    (false, 127), (false, 128), (true, 123), (true, 123),
    (true, 81), (true, 25), (false, 34), (false, 124)]
  | ⟨4, _⟩, ⟨6, _⟩ => ![(true, 25), (true, 25), (false, 65), (false, 129),
    (true, 61), (false, 67), (false, 130), (false, 124),
    (true, 25), (true, 81), (true, 81), (false, 55)]
  | ⟨4, _⟩, ⟨7, _⟩ => ![(false, 131), (false, 131), (false, 131), (true, 61),
    (true, 61), (true, 61), (false, 124), (false, 124),
    (false, 124), (true, 81), (true, 81), (true, 81)]
  | ⟨4, _⟩, ⟨8, _⟩ => ![(true, 25), (true, 25), (true, 25), (false, 69),
    (false, 69), (false, 69), (false, 124), (false, 124),
    (false, 124), (false, 124), (false, 124), (false, 124)]
  | ⟨4, _⟩, ⟨9, _⟩ => ![(true, 123), (true, 25), (false, 106), (false, 132),
    (true, 123), (true, 123), (false, 133), (false, 124),
    (true, 25), (false, 124), (true, 108), (false, 72)]
  | ⟨4, _⟩, ⟨10, _⟩ => ![(true, 25), (false, 134), (false, 65), (false, 132),
    (false, 110), (false, 73), (true, 123), (false, 124),
    (true, 25), (false, 124), (true, 108), (false, 72)]
  | ⟨5, _⟩, ⟨5, _⟩ => ![(false, 0), (true, 93), (true, 93), (false, 122),
    (false, 127), (false, 128), (true, 93), (true, 93),
    (false, 80), (true, 93), (false, 34), (false, 124)]
  | ⟨5, _⟩, ⟨6, _⟩ => ![(true, 93), (true, 93), (false, 65), (false, 129),
    (false, 66), (false, 67), (false, 130), (false, 124),
    (false, 100), (false, 80), (false, 80), (false, 55)]
  | ⟨5, _⟩, ⟨7, _⟩ => ![(false, 131), (false, 131), (false, 131), (false, 68),
    (false, 68), (false, 68), (false, 124), (false, 124),
    (false, 124), (false, 80), (false, 80), (false, 80)]
  | ⟨5, _⟩, ⟨8, _⟩ => ![(false, 103), (false, 103), (false, 103), (false, 69),
    (false, 69), (false, 69), (false, 124), (false, 124),
    (false, 124), (false, 80), (false, 80), (false, 80)]
  | ⟨5, _⟩, ⟨9, _⟩ => ![(true, 93), (true, 93), (false, 106), (false, 132),
    (false, 135), (true, 93), (false, 133), (false, 124),
    (true, 93), (false, 80), (false, 80), (false, 72)]
  | ⟨5, _⟩, ⟨10, _⟩ => ![(true, 93), (false, 134), (false, 65), (false, 132),
    (false, 110), (false, 73), (true, 136), (false, 124),
    (false, 100), (false, 80), (false, 80), (false, 72)]
  | ⟨6, _⟩, ⟨6, _⟩ => ![(false, 0), (true, 137), (false, 65), (false, 138),
    (true, 139), (false, 138), (true, 139), (false, 138),
    (false, 100), (false, 138), (false, 140), (false, 138)]
  | ⟨6, _⟩, ⟨7, _⟩ => ![(false, 101), (false, 101), (false, 101), (false, 138),
    (false, 138), (false, 138), (false, 102), (false, 102),
    (false, 102), (false, 140), (false, 140), (false, 140)]
  | ⟨6, _⟩, ⟨8, _⟩ => ![(false, 103), (false, 103), (false, 103), (false, 138),
    (false, 138), (false, 138), (false, 141), (false, 141),
    (false, 104), (false, 138), (false, 138), (false, 138)]
  | ⟨6, _⟩, ⟨9, _⟩ => ![(false, 105), (true, 142), (false, 106), (false, 138),
    (false, 107), (false, 138), (false, 143), (false, 138),
    (false, 121), (false, 138), (false, 144), (false, 138)]
  | ⟨6, _⟩, ⟨10, _⟩ => ![(false, 145), (true, 142), (false, 109), (false, 138),
    (false, 110), (false, 138), (false, 146), (false, 138),
    (true, 142), (false, 138), (false, 144), (false, 138)]
  | ⟨7, _⟩, ⟨7, _⟩ => ![(false, 0), (false, 0), (false, 0), (false, 147),
    (false, 147), (false, 147), (false, 147), (false, 147),
    (false, 147), (false, 147), (false, 147), (false, 147)]
  | ⟨7, _⟩, ⟨8, _⟩ => ![(false, 148), (false, 148), (false, 148), (false, 147),
    (false, 147), (false, 147), (false, 147), (false, 147),
    (false, 147), (false, 147), (false, 147), (false, 147)]
  | ⟨7, _⟩, ⟨9, _⟩ => ![(true, 101), (true, 101), (true, 101), (false, 147),
    (true, 101), (false, 147), (false, 147), (false, 147),
    (true, 101), (false, 147), (true, 101), (false, 147)]
  | ⟨7, _⟩, ⟨10, _⟩ => ![(false, 48), (false, 134), (false, 109), (false, 147),
    (true, 101), (false, 147), (false, 147), (false, 147),
    (true, 101), (false, 147), (true, 101), (false, 147)]
  | ⟨8, _⟩, ⟨8, _⟩ => ![(false, 0), (false, 0), (false, 0), (false, 2),
    (false, 2), (false, 2), (false, 2), (false, 2),
    (false, 2), (false, 75), (false, 75), (false, 75)]
  | ⟨8, _⟩, ⟨9, _⟩ => ![(true, 103), (true, 149), (true, 150), (false, 151),
    (true, 103), (false, 2), (false, 2), (false, 152),
    (true, 149), (false, 77), (true, 150), (false, 75)]
  | ⟨8, _⟩, ⟨10, _⟩ => ![(false, 48), (false, 134), (false, 109), (false, 151),
    (true, 150), (false, 2), (false, 2), (false, 152),
    (true, 149), (false, 77), (true, 149), (false, 75)]
  | ⟨9, _⟩, ⟨9, _⟩ => ![(false, 0), (true, 153), (false, 106), (false, 75),
    (false, 107), (true, 154), (false, 143), (false, 155),
    (true, 153), (false, 77), (false, 144), (false, 75)]
  | ⟨9, _⟩, ⟨10, _⟩ => ![(false, 156), (true, 153), (false, 109), (true, 154),
    (true, 157), (true, 154), (true, 158), (false, 155),
    (false, 100), (false, 77), (false, 144), (false, 75)]
  | ⟨10, _⟩, ⟨10, _⟩ => ![(false, 0), (true, 48), (false, 109), (false, 151),
    (true, 156), (false, 151), (true, 156), (false, 155),
    (false, 100), (false, 77), (false, 144), (false, 75)]
  | _, _ => fun _ => (false, 0)

private def idot (φ v : Fin 4 → ℤ) : ℤ :=
  φ 0 * v 0 + φ 1 * v 1 + φ 2 * v 2 + φ 3 * v 3

private def inTuple (u : Fin 27) (t : Fin 4 → Fin 27) : Bool :=
  (u == t 0) || (u == t 1) || (u == t 2) || (u == t 3)

private lemma inTuple_iff {u : Fin 27} {t : Fin 4 → Fin 27} :
    inTuple u t = true ↔ ∃ j : Fin 4, t j = u := by
  simp only [inTuple, Bool.or_eq_true, beq_iff_eq]
  constructor
  · rintro (((rfl | rfl) | rfl) | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
  · rintro ⟨j, rfl⟩; fin_cases j <;> simp

private def sameTupleSet (s t : Fin 4 → Fin 27) : Bool :=
  allFin 4 (fun i => inTuple (s i) t) && allFin 4 (fun j => inTuple (t j) s)

private def intSepOk (φ : Fin 4 → ℤ) (s t : Fin 4 → Fin 27) : Bool :=
  allFin 4 (fun i => zNonpos (idot φ (icoord (s i)))) &&
  allFin 4 (fun j => zNonneg (idot φ (icoord (t j)))) &&
  allFin 4 (fun i => inTuple (s i) t || zNeg (idot φ (icoord (s i))))

private def checkSepPair (o₁ o₂ : Fin 11) (k : Fin 12) : Bool :=
  let s : Fin 4 → Fin 27 := baseTet o₁
  let t : Fin 4 → Fin 27 := fun j => actV k (baseTet o₂ j)
  sameTupleSet s t ||
    let entry := sepLookup o₁ o₂ k
    if entry.1 then intSepOk (sepPool entry.2) t s else intSepOk (sepPool entry.2) s t

private def checkSepOrb (o₁ : Fin 11) : Bool :=
  allFin 11 (fun o₂ => if Nat.ble o₁.val o₂.val then allFin 12 (checkSepPair o₁ o₂) else true)

private lemma checkSepOrb_0 : checkSepOrb 0 = true := rfl
private lemma checkSepOrb_1 : checkSepOrb 1 = true := rfl
private lemma checkSepOrb_2 : checkSepOrb 2 = true := rfl
private lemma checkSepOrb_3 : checkSepOrb 3 = true := rfl
private lemma checkSepOrb_4 : checkSepOrb 4 = true := rfl
private lemma checkSepOrb_5 : checkSepOrb 5 = true := rfl
private lemma checkSepOrb_6 : checkSepOrb 6 = true := rfl
private lemma checkSepOrb_7 : checkSepOrb 7 = true := rfl
private lemma checkSepOrb_8 : checkSepOrb 8 = true := rfl
private lemma checkSepOrb_9 : checkSepOrb 9 = true := rfl
private lemma checkSepOrb_10 : checkSepOrb 10 = true := rfl

private lemma checkSepOrb_all : ∀ o₁ : Fin 11, checkSepOrb o₁ = true
  | ⟨0, _⟩ => checkSepOrb_0
  | ⟨1, _⟩ => checkSepOrb_1
  | ⟨2, _⟩ => checkSepOrb_2
  | ⟨3, _⟩ => checkSepOrb_3
  | ⟨4, _⟩ => checkSepOrb_4
  | ⟨5, _⟩ => checkSepOrb_5
  | ⟨6, _⟩ => checkSepOrb_6
  | ⟨7, _⟩ => checkSepOrb_7
  | ⟨8, _⟩ => checkSepOrb_8
  | ⟨9, _⟩ => checkSepOrb_9
  | ⟨10, _⟩ => checkSepOrb_10
  | ⟨_ + 11, h⟩ => absurd h (by omega)

private lemma rdot_cast_vpoint (φ : Fin 4 → ℤ) (u : Fin 27) :
    rdot (fun i => (φ i : ℝ)) (vpoint u) = (idot φ (icoord u) : ℝ) / 24 := by
  simp only [rdot, Fin.sum_univ_four, vpoint, idot, Int.cast_add, Int.cast_mul]
  ring

open Classical in
private lemma intSepOk_sound {φ : Fin 4 → ℤ} {s t : Fin 4 → Fin 27}
    (hok : intSepOk φ s t = true) :
    convexHull ℝ (((Finset.univ.image s).image vpoint : Tetrahedron) : Set Point) ∩
      convexHull ℝ (((Finset.univ.image t).image vpoint : Tetrahedron) : Set Point) =
      convexHull ℝ (↑(((Finset.univ.image s).image vpoint) ∩
        ((Finset.univ.image t).image vpoint)) : Set Point) := by
  simp only [intSepOk, Bool.and_eq_true, allFin_iff] at hok
  obtain ⟨⟨hs, ht⟩, hstr⟩ := hok
  refine convexHull_inter_of_sep (fun i => (φ i : ℝ)) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hx
    obtain ⟨_, ⟨i, rfl⟩, rfl⟩ := hx
    rw [rdot_cast_vpoint]
    exact div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast zNonpos_iff.mp (hs i)) (by norm_num)
  · intro y hy
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hy
    obtain ⟨_, ⟨j, rfl⟩, rfl⟩ := hy
    rw [rdot_cast_vpoint]
    exact div_nonneg (by exact_mod_cast zNonneg_iff.mp (ht j)) (by norm_num)
  · intro x hx hxnt
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hx
    obtain ⟨_, ⟨i, rfl⟩, rfl⟩ := hx
    have hnot : inTuple (s i) t = false := by
      cases hb : inTuple (s i) t with
      | false => rfl
      | true =>
        obtain ⟨j, hj⟩ := inTuple_iff.mp hb
        exact absurd (by
          simp only [Finset.mem_image, Finset.mem_univ, true_and]
          exact ⟨t j, ⟨j, rfl⟩, by rw [hj]⟩) hxnt
    have hi := hstr i
    rw [hnot, Bool.false_or, zNeg_iff] at hi
    rw [rdot_cast_vpoint]
    exact div_neg_of_neg_of_pos (by exact_mod_cast hi) (by norm_num)

open Classical in
private lemma base_geomTet_inter (o₁ o₂ : Fin 11) (hle : o₁.val ≤ o₂.val) (k : Fin 12) :
    convexHull ℝ (geomTet o₁ 0 : Set Point) ∩ convexHull ℝ (geomTet o₂ k : Set Point) =
      convexHull ℝ (↑(geomTet o₁ 0 ∩ geomTet o₂ k) : Set Point) := by
  have h1 := allFin_iff.mp (checkSepOrb_all o₁) o₂
  rw [if_pos (Nat.ble_eq.mpr hle), allFin_iff] at h1
  have hk := h1 k
  have hS : geomTet o₁ 0 = (Finset.univ.image (baseTet o₁)).image vpoint := by
    simp [geomTet, idxTet, actV_zero]
  have hT : geomTet o₂ k =
      (Finset.univ.image (fun j => actV k (baseTet o₂ j))).image vpoint := rfl
  unfold checkSepPair at hk
  rw [Bool.or_eq_true] at hk
  rcases hk with hsame | hsep
  · have heq : geomTet o₁ 0 = geomTet o₂ k := by
      rw [hS, hT]; congr 1
      simp only [sameTupleSet, Bool.and_eq_true, allFin_iff] at hsame
      ext u; simp only [Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun ⟨i, hi⟩ => hi ▸ inTuple_iff.mp (hsame.1 i),
        fun ⟨j, hj⟩ => hj ▸ inTuple_iff.mp (hsame.2 j)⟩
    simp [heq]
  · rw [hS, hT]
    cases hfl : (sepLookup o₁ o₂ k).1 with
    | true =>
      simp only [hfl, ↓reduceIte] at hsep
      have := intSepOk_sound hsep
      rwa [inter_comm, Finset.inter_comm] at this
    | false =>
      simp only [hfl, Bool.false_eq_true, ↓reduceIte] at hsep
      exact intSepOk_sound hsep

private noncomputable def actPtLinear (k : Fin 12) : Point →ₗ[ℝ] Point where
  toFun := actPt (a4Perm k)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

open Classical in
private lemma actPt_image_geomTet (j : Fin 12) (o : Fin 11) (k : Fin 12) :
    actPt (a4Perm j) '' (geomTet o k : Set Point) = (geomTet o (a4MulIdx j k) : Set Point) := by
  rw [← Finset.coe_image, geomTet_act]

open Classical in
private lemma actPt_injective (k : Fin 12) : Function.Injective (actPt (a4Perm k)) := by
  intro x y hxy; ext i
  simpa [actPt] using congr_fun hxy (a4Perm k i)

open Classical in
private lemma geomTet_inter_ordered (o₁ o₂ : Fin 11) (hle : o₁.val ≤ o₂.val) (k₁ k₂ : Fin 12) :
    convexHull ℝ (geomTet o₁ k₁ : Set Point) ∩ convexHull ℝ (geomTet o₂ k₂ : Set Point) =
      convexHull ℝ (↑(geomTet o₁ k₁ ∩ geomTet o₂ k₂) : Set Point) := by
  set j := a4InvIdx k₁
  have hk1 : a4MulIdx k₁ 0 = k₁ := by fin_cases k₁ <;> rfl
  have hk2 : a4MulIdx k₁ (a4MulIdx j k₂) = k₂ := by
    have : ∀ j' : Fin 12, a4MulIdx k₁ (a4MulIdx (a4InvIdx k₁) j') = j' := by
      fin_cases k₁ <;> intro j' <;> fin_cases j' <;> rfl
    exact this k₂
  have himg := congr_arg (Set.image (actPt (a4Perm k₁)))
    (base_geomTet_inter o₁ o₂ hle (a4MulIdx j k₂))
  rw [Set.image_inter (actPt_injective k₁)] at himg
  have hlin : ∀ A : Set Point,
      actPt (a4Perm k₁) '' convexHull ℝ A = convexHull ℝ (actPt (a4Perm k₁) '' A) := fun A =>
    LinearMap.image_convexHull (actPtLinear k₁) A
  rw [hlin, hlin, hlin] at himg
  change convexHull ℝ (actPt (a4Perm k₁) '' _) ∩ convexHull ℝ (actPt (a4Perm k₁) '' _) =
    convexHull ℝ (actPt (a4Perm k₁) '' _) at himg
  rw [actPt_image_geomTet, actPt_image_geomTet, Finset.coe_inter,
    Set.image_inter (actPt_injective k₁), actPt_image_geomTet, actPt_image_geomTet, hk1, hk2,
    ← Finset.coe_inter] at himg
  exact himg

open Classical in
private lemma symFacets_inter (s : Tetrahedron) (hs : s ∈ symFacets)
    (t : Tetrahedron) (ht : t ∈ symFacets) :
    convexHull ℝ (s : Set Point) ∩ convexHull ℝ (t : Set Point) =
      convexHull ℝ (↑(s ∩ t) : Set Point) := by
  obtain ⟨o₁, k₁, rfl⟩ := mem_symFacets.mp hs
  obtain ⟨o₂, k₂, rfl⟩ := mem_symFacets.mp ht
  rcases le_total o₁.val o₂.val with hle | hle
  · exact geomTet_inter_ordered o₁ o₂ hle k₁ k₂
  · rw [inter_comm, Finset.inter_comm]
    exact geomTet_inter_ordered o₂ o₁ hle k₂ k₁

/-- Explicit twin `(o', k')` for each of the 40 interior 3-faces of `baseTet 0..10`. -/
private def twinLookup : Fin 11 → Fin 4 → Fin 11 × Fin 12
  | ⟨0, _⟩ => ![(2, 10), (1, 2), (4, 2), (0, 0)]
  | ⟨1, _⟩ => ![(6, 4), (0, 1), (4, 0), (0, 0)]
  | ⟨2, _⟩ => ![(0, 7), (6, 0), (3, 0), (0, 0)]
  | ⟨3, _⟩ => ![(5, 6), (5, 0), (2, 0), (0, 0)]
  | ⟨4, _⟩ => ![(5, 0), (0, 1), (1, 0), (7, 0)]
  | ⟨5, _⟩ => ![(3, 4), (9, 4), (4, 0), (3, 0)]
  | ⟨6, _⟩ => ![(6, 8), (1, 6), (10, 0), (2, 0)]
  | ⟨7, _⟩ => ![(8, 0), (4, 1), (4, 2), (4, 0)]
  | ⟨8, _⟩ => ![(10, 1), (10, 2), (10, 0), (7, 0)]
  | ⟨9, _⟩ => ![(9, 6), (10, 0), (9, 4), (5, 6)]
  | ⟨10, _⟩ => ![(10, 8), (9, 0), (8, 0), (6, 0)]

private def isBdrySlot : Fin 11 → Fin 4 → Bool
  | 0, 3 | 1, 3 | 2, 3 | 3, 3 => true
  | _, _ => false

private lemma isBdrySlot_iff {o : Fin 11} {d : Fin 4} :
    isBdrySlot o d = true ↔ o.val < 4 ∧ d = 3 := by
  fin_cases o <;> fin_cases d <;> simp [isBdrySlot]

private lemma twin_check_ok :
    allFin 11 (fun o => allFin 4 (fun d =>
      if isBdrySlot o d then
        !(allFin 4 (fun r => !(allFin 4 (fun j => (j == d) || zEq (icoord (baseTet o j) r) 0))))
      else
        let tw := twinLookup o d
        let t : Fin 4 → Fin 27 := fun j => actV tw.2 (baseTet tw.1 j)
        allFin 4 (fun j => (j == d) || inTuple (baseTet o j) t) &&
          !(sameTupleSet (baseTet o) t))) = true := rfl

open Classical in
private lemma base_face_dichotomy (o : Fin 11) (d : Fin 4) :
    let F : Tetrahedron := ((Finset.univ.erase d).image (baseTet o)).image vpoint
    (isBdrySlot o d = true ∧ ∃ r : Fin 4, ∀ x ∈ F, x r = 0) ∨
    (isBdrySlot o d = false ∧
      ∃ o' k', geomTet o' k' ≠ geomTet o 0 ∧ F ⊆ geomTet o' k') := by
  intro F
  have h := allFin_iff.mp (allFin_iff.mp twin_check_ok o) d
  cases hb : isBdrySlot o d with
  | true =>
    left; refine ⟨rfl, ?_⟩
    simp only [hb, ↓reduceIte, Bool.not_eq_true'] at h
    obtain ⟨r, hr⟩ : ∃ r : Fin 4,
        allFin 4 (fun j => (j == d) || zEq (icoord (baseTet o j) r) 0) = true := by
      by_contra hall
      have htrue : allFin 4 (fun r =>
          !(allFin 4 (fun j => (j == d) || zEq (icoord (baseTet o j) r) 0))) = true :=
        allFin_iff.mpr fun r => by
          cases hx : allFin 4 (fun j => (j == d) || zEq (icoord (baseTet o j) r) 0) with
          | false => rfl
          | true => exact (hall ⟨r, hx⟩).elim
      rw [htrue] at h; cases h
    refine ⟨r, fun x hx => ?_⟩
    simp only [F, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true] at hx
    obtain ⟨_, ⟨j, hjd, rfl⟩, rfl⟩ := hx
    have hj := allFin_iff.mp hr j
    rw [beq_false_of_ne hjd, Bool.false_or, zEq_iff] at hj
    simp [vpoint, hj]
  | false =>
    right; refine ⟨rfl, (twinLookup o d).1, (twinLookup o d).2, ?_, ?_⟩
    · simp only [hb, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at h
      intro heq
      have hsame : sameTupleSet (baseTet o)
          (fun j => actV (twinLookup o d).2 (baseTet (twinLookup o d).1 j)) = true := by
        simp only [sameTupleSet, Bool.and_eq_true, allFin_iff]
        have hmem : ∀ u, (∃ i, baseTet o i = u) ↔
            (∃ j, actV (twinLookup o d).2 (baseTet (twinLookup o d).1 j) = u) := fun u => by
          have := Finset.ext_iff.mp heq (vpoint u)
          simp only [geomTet, idxTet, actV_zero, Finset.mem_image, Finset.mem_univ,
            true_and] at this
          constructor
          · rintro ⟨i, rfl⟩
            obtain ⟨_, ⟨j, rfl⟩, hj⟩ := this.mpr ⟨baseTet o i, ⟨i, rfl⟩, rfl⟩
            exact ⟨j, vpoint_injective hj⟩
          · rintro ⟨j, rfl⟩
            obtain ⟨_, ⟨i, rfl⟩, hi⟩ := this.mp ⟨_, ⟨j, rfl⟩, rfl⟩
            exact ⟨i, vpoint_injective hi⟩
        exact ⟨fun i => inTuple_iff.mpr ((hmem _).mp ⟨i, rfl⟩),
          fun j => inTuple_iff.mpr ((hmem _).mpr ⟨j, rfl⟩)⟩
      rw [hsame] at h; cases h.2
    · simp only [hb, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, allFin_iff] at h
      intro x hx
      simp only [F, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true] at hx
      obtain ⟨_, ⟨j, hjd, rfl⟩, rfl⟩ := hx
      have hj := h.1 j
      rw [beq_false_of_ne hjd, Bool.false_or] at hj
      obtain ⟨i, hi⟩ := inTuple_iff.mp hj
      simp only [geomTet, idxTet, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨_, ⟨i, rfl⟩, by rw [hi]⟩

open Classical in
private lemma face_of_geomTet (o : Fin 11) (k : Fin 12) {F : Tetrahedron}
    (hF : F ∈ faces3 (geomTet o k)) :
    ∃ d : Fin 4, F = (((Finset.univ.erase d).image (baseTet o)).image vpoint).image
      (actPt (a4Perm k)) := by
  obtain ⟨hFsub, hF3⟩ := mem_faces3.mp hF
  have hcard4 : (geomTet o k).card = 4 :=
    (symFacets_nondeg _ (mem_symFacets.mpr ⟨o, k, rfl⟩)).1
  obtain ⟨y, hy⟩ := Finset.card_eq_one.mp
    (by rw [Finset.card_sdiff_of_subset hFsub, hcard4, hF3] : (geomTet o k \ F).card = 1)
  have hym := Finset.mem_sdiff.mp (hy ▸ Finset.mem_singleton_self y)
  have hy_mem := hym.1
  simp only [geomTet, idxTet, Finset.mem_image, Finset.mem_univ, true_and] at hy_mem
  obtain ⟨_, ⟨d, rfl⟩, rfl⟩ := hy_mem
  refine ⟨d, ?_⟩
  have hFeq : F = (geomTet o k).erase (vpoint (actV k (baseTet o d))) := by
    ext x; constructor
    · intro hx; exact Finset.mem_erase.mpr ⟨fun h => hym.2 (h ▸ hx), hFsub hx⟩
    · intro hx; obtain ⟨hne, hxg⟩ := Finset.mem_erase.mp hx
      by_contra hnF
      exact hne (Finset.mem_singleton.mp (hy ▸ Finset.mem_sdiff.mpr ⟨hxg, hnF⟩))
  have hinj : Function.Injective (fun j : Fin 4 => vpoint (actV k (baseTet o j))) := by
    have hsurj : Finset.univ.image (fun j : Fin 4 => vpoint (actV k (baseTet o j))) =
        geomTet o k := by ext x; simp [geomTet, idxTet]
    have hci : (Finset.univ.image (fun j : Fin 4 => vpoint (actV k (baseTet o j)))).card =
        (Finset.univ : Finset (Fin 4)).card := by rw [hsurj, hcard4]; simp
    exact fun i j hij =>
      Finset.injOn_of_card_image_eq hci (Finset.mem_univ i) (Finset.mem_univ j) hij
  rw [hFeq]
  ext x
  simp only [geomTet, idxTet, Finset.mem_erase, Finset.mem_image, Finset.mem_univ, true_and,
    and_true]
  constructor
  · rintro ⟨hne, _, ⟨j, rfl⟩, rfl⟩
    exact ⟨vpoint (baseTet o j), ⟨baseTet o j, ⟨j, fun h => hne (by rw [h]), rfl⟩, rfl⟩,
      (vpoint_actV k _).symm⟩
  · rintro ⟨_, ⟨_, ⟨j, hjd, rfl⟩, rfl⟩, rfl⟩
    rw [← vpoint_actV]
    exact ⟨fun h => hjd (hinj h), _, ⟨j, rfl⟩, rfl⟩

private lemma symFacets_std (s : Tetrahedron) (hs : s ∈ symFacets) (x : Point) (hx : x ∈ s) :
    x ∈ stdSimplex ℝ (Fin 4) := by
  obtain ⟨o, k, rfl⟩ := mem_symFacets.mp hs
  simp only [geomTet, idxTet, Finset.mem_image, Finset.mem_univ, true_and] at hx
  obtain ⟨u, _, rfl⟩ := hx
  exact vpoint_mem_stdSimplex u

open Classical in
private lemma symFacets_twin (s : Tetrahedron) (hs : s ∈ symFacets) (F : Tetrahedron)
    (hF : F ∈ faces3 s) (hnot : ¬ ∃ r : Fin 4, ∀ x ∈ F, x r = 0) :
    ∃ s' ∈ symFacets, s' ≠ s ∧ F ⊆ s' := by
  obtain ⟨o, k, rfl⟩ := mem_symFacets.mp hs
  obtain ⟨d, rfl⟩ := face_of_geomTet o k hF
  rcases base_face_dichotomy o d with ⟨_, r, hr⟩ | ⟨_, o', k', hne, hsub⟩
  · exfalso; refine hnot ⟨a4Perm k r, fun x hx => ?_⟩
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    simpa [actPt] using hr y hy
  · refine ⟨geomTet o' (a4MulIdx k k'), mem_symFacets.mpr ⟨_, _, rfl⟩, ?_, ?_⟩
    · intro heq; apply hne
      have hk0 : a4MulIdx k 0 = k := by fin_cases k <;> rfl
      have hgo : (geomTet o 0).image (actPt (a4Perm k)) = geomTet o k := by
        rw [geomTet_act, hk0]
      rw [← geomTet_act k o' k', ← hgo] at heq
      ext x; have hx := Finset.ext_iff.mp heq (actPt (a4Perm k) x)
      simp only [Finset.mem_image] at hx
      exact ⟨fun h => by
          obtain ⟨y, hy, hyx⟩ := hx.mp ⟨x, h, rfl⟩; rwa [actPt_injective k hyx] at hy,
        fun h => by
          obtain ⟨y, hy, hyx⟩ := hx.mpr ⟨x, h, rfl⟩; rwa [actPt_injective k hyx] at hy⟩
    · rw [← geomTet_act k o' k']
      exact Finset.image_subset_image hsub

open Classical in
private lemma symFacets_isTriangulation : IsTriangulation symFacets :=
  ⟨symFacets_nondeg, symFacets_inter,
    union_convexHull_eq_stdSimplex ⟨geomTet 0 0, mem_symFacets.mpr ⟨0, 0, rfl⟩⟩
      symFacets_nondeg symFacets_inter symFacets_std symFacets_twin⟩

open Classical in
private lemma mem_mod2Boundary_of_geomTet (o : Fin 11) (k : Fin 12) (d : Fin 4) :
    let F := (((Finset.univ.erase d).image (baseTet o)).image vpoint).image (actPt (a4Perm k))
    F ∈ mod2Boundary symFacets ↔ isBdrySlot o d = true := by
  intro F
  have hk0 : a4MulIdx k 0 = k := by fin_cases k <;> rfl
  have hFsub : F ⊆ geomTet o k := by
    rw [← hk0, ← geomTet_act k o 0]
    refine Finset.image_subset_image (Finset.image_subset_image fun u hu => ?_)
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hu
    simp only [idxTet, actV_zero]
    exact Finset.mem_image_of_mem (baseTet o) (Finset.mem_univ j)
  have hinj0 : Function.Injective (baseTet o) := by
    have hcard4 : (geomTet o 0).card = 4 := (symFacets_nondeg _ (mem_symFacets.mpr ⟨o, 0, rfl⟩)).1
    have hsurj : Finset.univ.image (fun j : Fin 4 => vpoint (baseTet o j)) = geomTet o 0 := by
      ext u; simp [geomTet, idxTet, actV_zero]
    have hci : (Finset.univ.image (fun j : Fin 4 => vpoint (baseTet o j))).card =
        (Finset.univ : Finset (Fin 4)).card := by rw [hsurj, hcard4]; simp
    exact fun i j hij => Finset.injOn_of_card_image_eq hci
      (Finset.mem_univ i) (Finset.mem_univ j) (congr_arg vpoint hij)
  have hF3 : F.card = 3 := by
    rw [Finset.card_image_of_injective _ (actPt_injective k),
      Finset.card_image_of_injective _ vpoint_injective,
      Finset.card_image_of_injective _ hinj0, Finset.card_erase_of_mem (Finset.mem_univ d)]
    simp
  have hpos : 0 < (symFacets.filter fun s => F ⊆ s).card :=
    Finset.card_pos.mpr ⟨geomTet o k, Finset.mem_filter.mpr
      ⟨mem_symFacets.mpr ⟨o, k, rfl⟩, hFsub⟩⟩
  rcases base_face_dichotomy o d with ⟨hb, r, hr⟩ | ⟨hb, o', k', hne, hsub⟩
  · simp only [hb, iff_true, mem_mod2Boundary, hF3, true_and]
    have hle := bdry_face_deg_le_one symFacets_nondeg symFacets_inter symFacets_std F hF3
      (a4Perm k r) fun x hx => by
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
        simpa [actPt] using hr y hy
    rw [le_antisymm hle hpos]
  · simp only [hb, Bool.false_eq_true, iff_false, mem_mod2Boundary, hF3, true_and]
    have hne' : geomTet o' (a4MulIdx k k') ≠ geomTet o k := fun heq => hne (by
      have hk0 : a4MulIdx k 0 = k := by fin_cases k <;> rfl
      have hgo : (geomTet o 0).image (actPt (a4Perm k)) = geomTet o k := by
        rw [geomTet_act, hk0]
      rw [← geomTet_act k o' k', ← hgo] at heq
      ext x; have hx := Finset.ext_iff.mp heq (actPt (a4Perm k) x)
      simp only [Finset.mem_image] at hx
      exact ⟨fun h => by
          obtain ⟨y, hy, hyx⟩ := hx.mp ⟨x, h, rfl⟩; rwa [actPt_injective k hyx] at hy,
        fun h => by
          obtain ⟨y, hy, hyx⟩ := hx.mpr ⟨x, h, rfl⟩; rwa [actPt_injective k hyx] at hy⟩)
    have hsub' : F ⊆ geomTet o' (a4MulIdx k k') := by
      rw [← geomTet_act k o' k']; exact Finset.image_subset_image hsub
    have hge2 : 2 ≤ (symFacets.filter fun s => F ⊆ s).card :=
      Finset.one_lt_card.mpr ⟨geomTet o' (a4MulIdx k k'),
        Finset.mem_filter.mpr ⟨mem_symFacets.mpr ⟨_, _, rfl⟩, hsub'⟩,
        geomTet o k, Finset.mem_filter.mpr ⟨mem_symFacets.mpr ⟨o, k, rfl⟩, hFsub⟩, hne'⟩
    omega

open Classical in
private lemma symFacets_bdry_le_one (s : Tetrahedron) (hs : s ∈ symFacets) :
    ((mod2Boundary symFacets).filter fun F => F ⊆ s).card ≤ 1 := by
  obtain ⟨o, k, rfl⟩ := mem_symFacets.mp hs
  by_cases ho : o.val < 4
  · set F₃ := (((Finset.univ.erase (3 : Fin 4)).image (baseTet o)).image vpoint).image
      (actPt (a4Perm k))
    have hsub : ((mod2Boundary symFacets).filter fun F => F ⊆ geomTet o k) ⊆ {F₃} := by
      intro F hF
      obtain ⟨hFb, hFs⟩ := Finset.mem_filter.mp hF
      obtain ⟨d, rfl⟩ := face_of_geomTet o k (mem_faces3.mpr ⟨hFs, (mem_mod2Boundary.mp hFb).1⟩)
      have hb := isBdrySlot_iff.mp ((mem_mod2Boundary_of_geomTet o k d).mp hFb)
      rw [hb.2]; exact Finset.mem_singleton_self F₃
    exact (Finset.card_le_card hsub).trans (by simp)
  · have hemp : ((mod2Boundary symFacets).filter fun F => F ⊆ geomTet o k) = ∅ := by
      refine Finset.eq_empty_iff_forall_notMem.mpr fun F hF => ?_
      obtain ⟨hFb, hFs⟩ := Finset.mem_filter.mp hF
      obtain ⟨d, rfl⟩ := face_of_geomTet o k (mem_faces3.mpr ⟨hFs, (mem_mod2Boundary.mp hFb).1⟩)
      exact ho (isBdrySlot_iff.mp ((mem_mod2Boundary_of_geomTet o k d).mp hFb)).1
    simp [hemp]

private def apexWitnessK : Fin 4 → Fin 12
  | ⟨0, _⟩ => 10 | 1 => 4 | 2 => 0 | 3 => 0

private lemma apex_witness_ok :
    allFin 4 (fun o =>
      let o11 : Fin 11 := ⟨o.val, by omega⟩
      let ap := baseTet o11 3
      let kw := apexWitnessK o
      let bface : Fin 3 → Fin 27 := fun j => actV kw (baseTet 0 j.castSucc)
      ((ap == bface 0) || (ap == bface 1) || (ap == bface 2)) &&
        !(allFin 3 (fun j =>
          let u := baseTet o11 j.castSucc
          (u == bface 0) || (u == bface 1) || (u == bface 2)))) = true := rfl

open Classical in
private lemma symFacets_apex_on_bdry (s : Tetrahedron) (hs : s ∈ symFacets)
    (F : Tetrahedron) (hFb : F ∈ mod2Boundary symFacets) (hFs : F ⊆ s)
    (p : Point) (hp : p ∈ s \ F) :
    ∃ T₀ ∈ mod2Boundary symFacets, T₀ ≠ F ∧ p ∈ T₀ := by
  obtain ⟨o, k, rfl⟩ := mem_symFacets.mp hs
  obtain ⟨d, rfl⟩ := face_of_geomTet o k (mem_faces3.mpr ⟨hFs, (mem_mod2Boundary.mp hFb).1⟩)
  obtain ⟨ho, rfl⟩ := isBdrySlot_iff.mp ((mem_mod2Boundary_of_geomTet o k d).mp hFb)
  obtain ⟨hps, hpnF⟩ := Finset.mem_sdiff.mp hp
  have hp_eq : p = actPt (a4Perm k) (vpoint (baseTet o 3)) := by
    simp only [geomTet, idxTet, Finset.mem_image, Finset.mem_univ, true_and] at hps
    obtain ⟨_, ⟨j, rfl⟩, rfl⟩ := hps
    by_cases hj3 : j = 3
    · rw [hj3, vpoint_actV]
    · exfalso; apply hpnF; rw [vpoint_actV]
      exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _
        (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hj3, Finset.mem_univ j⟩)))
  set kw := apexWitnessK ⟨o.val, ho⟩
  have hw := allFin_iff.mp apex_witness_ok ⟨o.val, ho⟩
  rw [Bool.and_eq_true, Bool.not_eq_true'] at hw
  set T₀ := (((Finset.univ.erase (3 : Fin 4)).image (baseTet 0)).image vpoint).image
    (actPt (a4Perm (a4MulIdx k kw)))
  have hT₀b : T₀ ∈ mod2Boundary symFacets :=
    (mem_mod2Boundary_of_geomTet 0 (a4MulIdx k kw) 3).mpr rfl
  have hmem_bf : ∀ j : Fin 3,
      actPt (a4Perm k) (vpoint (actV kw (baseTet 0 j.castSucc))) ∈ T₀ := fun j => by
    have heq : actPt (a4Perm k) (vpoint (actV kw (baseTet 0 j.castSucc))) =
        actPt (a4Perm (a4MulIdx k kw)) (vpoint (baseTet 0 j.castSucc)) := by
      rw [← vpoint_actV, actV_mul, vpoint_actV]
    rw [heq]
    exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _
      (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨Fin.ne_of_lt j.isLt, Finset.mem_univ _⟩)))
  have ho_eq : (⟨o.val, by omega⟩ : Fin 11) = o := Fin.ext rfl
  refine ⟨T₀, hT₀b, ?_, ?_⟩
  · intro heq
    have hall : allFin 3 (fun j : Fin 3 =>
        let u := baseTet o j.castSucc
        (u == actV kw (baseTet 0 0)) || (u == actV kw (baseTet 0 1)) ||
          (u == actV kw (baseTet 0 2))) = true := allFin_iff.mpr fun j => by
      have hinF : actPt (a4Perm k) (vpoint (baseTet o j.castSucc)) ∈ T₀ := by
        rw [heq]
        exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _
          (Finset.mem_image_of_mem _
            (Finset.mem_erase.mpr ⟨Fin.ne_of_lt j.isLt, Finset.mem_univ _⟩)))
      simp only [T₀, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true] at hinF
      obtain ⟨_, ⟨_, ⟨i, hi3, rfl⟩, rfl⟩, hpt⟩ := hinF
      have hpt' : actPt (a4Perm k) (vpoint (actV kw (baseTet 0 i))) =
          actPt (a4Perm k) (vpoint (baseTet o j.castSucc)) := by
        rwa [← vpoint_actV, ← actV_mul, vpoint_actV] at hpt
      have hu : baseTet o j.castSucc = actV kw (baseTet 0 i) :=
        (vpoint_injective (actPt_injective k hpt')).symm
      fin_cases i
      · exact Bool.or_eq_true_iff.mpr
          (Or.inl (Bool.or_eq_true_iff.mpr (Or.inl (beq_iff_eq.mpr hu))))
      · exact Bool.or_eq_true_iff.mpr
          (Or.inl (Bool.or_eq_true_iff.mpr (Or.inr (beq_iff_eq.mpr hu))))
      · exact Bool.or_eq_true_iff.mpr (Or.inr (beq_iff_eq.mpr hu))
      · exact absurd (rfl : (3 : Fin 4) = 3) hi3
    have h2 := hw.2
    rw [show baseTet ⟨o.val, _⟩ = baseTet o from congr_arg baseTet ho_eq] at h2
    have h2' : allFin 3 (fun j : Fin 3 =>
        let u := baseTet o j.castSucc
        (u == actV kw (baseTet 0 0)) || (u == actV kw (baseTet 0 1)) ||
          (u == actV kw (baseTet 0 2))) = false := h2
    rw [hall] at h2'; cases h2'
  · rw [hp_eq]
    have h1 := hw.1; simp only [ho_eq, Bool.or_eq_true, beq_iff_eq] at h1
    rcases h1 with (h | h) | h
    · rw [h]; exact hmem_bf 0
    · rw [h]; exact hmem_bf 1
    · rw [h]; exact hmem_bf 2

open Classical in
private lemma symFacets_not_isShellable : ¬ IsShellable symFacets :=
  not_isShellable_of_no_free_facet symFacets
    (fun s hs => (symFacets_nondeg s hs).1)
    (face_deg_le_two symFacets_nondeg symFacets_inter symFacets_std)
    ⟨_, (mem_mod2Boundary_of_geomTet 0 0 3).mpr rfl⟩
    symFacets_bdry_le_one
    symFacets_apex_on_bdry


end Witness

open Classical in
/-- **Affirmative answer to MathOverflow 19944** (X.M. Du, 2010): there exists an unshellable
triangulation of the regular tetrahedron `stdSimplex ℝ (Fin 4)` invariant under the tetrahedral
rotation group `T₁₂ ≅ A₄` of even coordinate permutations. -/
theorem mathoverflow_19944 :
    ∃ facets : Finset Tetrahedron, IsTriangulation facets ∧
      (∀ g : Equiv.Perm (Fin 4), Equiv.Perm.sign g = 1 →
        ∀ s ∈ facets, s.image (fun x i => x (g.symm i)) ∈ facets) ∧
      ¬ IsShellable facets :=
  ⟨symFacets, symFacets_isTriangulation, symFacets_a4_invariant, symFacets_not_isShellable⟩

end Mathoverflow19944

theorem OMA.solution : type_of% @OMA.S_mo_19944.main :=
  Mathoverflow19944.mathoverflow_19944
