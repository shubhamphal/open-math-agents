import OMAStatements.S_oeis_a224287

namespace OeisA224287

/-! ## Core definitions and Grassmannian building blocks -/

/-- The number of inversions of `w`, equal to the length of any reduced word for `w`. -/
def inversionCount {n : ℕ} (w : Equiv.Perm (Fin n)) : ℕ :=
  (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ w p.2 < w p.1).card

/-- The one-based adjacent transposition `sᵢ` swapping `i - 1` and `i` in `Fin n`. -/
def simpleTransposition (n i : ℕ) : Equiv.Perm (Fin n) :=
  if h : 0 < i ∧ i < n then
    Equiv.swap ⟨i - 1, by omega⟩ ⟨i, h.2⟩
  else 1

/-- Bottom-to-top, left-to-right column reading word of a semistandard Young tableau. -/
def columnWord {D : YoungDiagram} (T : SemistandardYoungTableau D) : List ℕ :=
  (List.range D.card).flatMap fun j =>
    (List.range (D.colLen j)).reverse.map fun i => T i j

/-- A semistandard Young tableau `T` is an Edelman--Greene tableau for `w` if its column reading
word is a reduced word for `w`. -/
def IsEdelmanGreene {n : ℕ} (w : Equiv.Perm (Fin n)) {D : YoungDiagram}
    (T : SemistandardYoungTableau D) : Prop :=
  let word := columnWord T
  word.length = inversionCount w ∧
    (∀ i ∈ word, 0 < i ∧ i < n) ∧
    (word.map (simpleTransposition n)).prod = w

/-- A permutation `w` is multiplicity-free if each shape `D` admits at most one Edelman--Greene
tableau for `w`. -/
def MultiplicityFree {n : ℕ} (w : Equiv.Perm (Fin n)) : Prop :=
  ∀ D : YoungDiagram,
    Set.Subsingleton {T : SemistandardYoungTableau D | IsEdelmanGreene w T}

/-- Classical permutation pattern containment via an order embedding of positions. -/
def ContainsPattern {n k : ℕ} (w : Equiv.Perm (Fin n)) (v : Equiv.Perm (Fin k)) : Prop :=
  ∃ f : Fin k ↪o Fin n, ∀ i j, v i < v j ↔ w (f i) < w (f j)

/-- Direct sum `u ⊕ v` in `Equiv.Perm (Fin (m + n))` acting as `u` on `{0, …, m - 1}` and as
`v` shifted by `m` on `{m, …, m + n - 1}`. -/
def directSumPerm {m n : ℕ} (u : Equiv.Perm (Fin m)) (v : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin (m + n)) where
  toFun x :=
    if h : x.1 < m then
      ⟨(u ⟨x.1, h⟩).1, by have := (u ⟨x.1, h⟩).2; omega⟩
    else
      ⟨m + (v ⟨x.1 - m, by omega⟩).1, by have := (v ⟨x.1 - m, by omega⟩).2; omega⟩
  invFun x :=
    if h : x.1 < m then
      ⟨(u.symm ⟨x.1, h⟩).1, by have := (u.symm ⟨x.1, h⟩).2; omega⟩
    else
      ⟨m + (v.symm ⟨x.1 - m, by omega⟩).1, by have := (v.symm ⟨x.1 - m, by omega⟩).2; omega⟩
  left_inv x := by
    ext
    by_cases h : x.1 < m
    · have hu : (u ⟨x.1, h⟩).1 < m := (u ⟨x.1, h⟩).2
      simp [h, hu]
    · have hv : ¬ m + (v ⟨x.1 - m, by omega⟩).1 < m := by omega
      have hsub : m + (v ⟨x.1 - m, by omega⟩).1 - m = (v ⟨x.1 - m, by omega⟩).1 := by omega
      simp only [h, hv, ↓reduceDIte, hsub, Fin.eta, Equiv.symm_apply_apply]
      omega
  right_inv x := by
    ext
    by_cases h : x.1 < m
    · have hu : (u.symm ⟨x.1, h⟩).1 < m := (u.symm ⟨x.1, h⟩).2
      simp [h, hu]
    · have hv : ¬ m + (v.symm ⟨x.1 - m, by omega⟩).1 < m := by omega
      have hsub : m + (v.symm ⟨x.1 - m, by omega⟩).1 - m =
          (v.symm ⟨x.1 - m, by omega⟩).1 := by omega
      simp only [h, hv, ↓reduceDIte, hsub, Fin.eta, Equiv.apply_symm_apply]
      omega

/-- Rectangular Grassmannian permutation of partition `(b^a)` in `Equiv.Perm (Fin (a + b))`. -/
def rectPerm (a b : ℕ) : Equiv.Perm (Fin (a + b)) where
  toFun x :=
    if hx : x.1 < a then ⟨x.1 + b, by omega⟩ else ⟨x.1 - a, by have := x.2; omega⟩
  invFun x :=
    if hx : x.1 < b then ⟨x.1 + a, by omega⟩ else ⟨x.1 - b, by have := x.2; omega⟩
  left_inv x := by
    ext
    by_cases h : x.1 < a
    · have g : ¬ x.1 + b < b := by omega
      simp only [h, g, ↓reduceDIte]; omega
    · have g : x.1 - a < b := by have := x.2; omega
      simp only [h, g, ↓reduceDIte]; omega
  right_inv x := by
    ext
    by_cases h : x.1 < b
    · have g : ¬ x.1 + a < a := by omega
      simp only [h, g, ↓reduceDIte]; omega
    · have g : x.1 - b < a := by have := x.2; omega
      simp only [h, g, ↓reduceDIte]; omega

/-- Two-step fat-hook Grassmannian permutation of partition `((y₁ + y₂)^{x₂}, y₁^{x₁})` in
`Equiv.Perm (Fin (x₁ + x₂ + y₁ + y₂))`. -/
def fatHookPerm (x₁ x₂ y₁ y₂ : ℕ) : Equiv.Perm (Fin (x₁ + x₂ + y₁ + y₂)) where
  toFun x :=
    if h1 : x.1 < x₁ then ⟨x.1 + y₁, by have := x.2; omega⟩
    else if h2 : x.1 < x₁ + x₂ then ⟨x.1 + y₁ + y₂, by have := x.2; omega⟩
    else if h3 : x.1 < x₁ + x₂ + y₁ then ⟨x.1 - (x₁ + x₂), by have := x.2; omega⟩
    else ⟨x.1 - x₂, by have := x.2; omega⟩
  invFun x :=
    if h1 : x.1 < y₁ then ⟨x.1 + x₁ + x₂, by have := x.2; omega⟩
    else if h2 : x.1 < y₁ + x₁ then ⟨x.1 - y₁, by have := x.2; omega⟩
    else if h3 : x.1 < y₁ + x₁ + y₂ then ⟨x.1 + x₂, by have := x.2; omega⟩
    else ⟨x.1 - (y₁ + y₂), by have := x.2; omega⟩
  left_inv x := by
    ext
    by_cases h1 : x.1 < x₁
    · have g1 : ¬ x.1 + y₁ < y₁ := by omega
      have g2 : x.1 + y₁ < y₁ + x₁ := by omega
      simp only [h1, g1, g2, ↓reduceDIte]; omega
    · by_cases h2 : x.1 < x₁ + x₂
      · have g1 : ¬ x.1 + y₁ + y₂ < y₁ := by omega
        have g2 : ¬ x.1 + y₁ + y₂ < y₁ + x₁ := by omega
        have g3 : ¬ x.1 + y₁ + y₂ < y₁ + x₁ + y₂ := by omega
        simp only [h1, h2, g1, g2, g3, ↓reduceDIte]; omega
      · by_cases h3 : x.1 < x₁ + x₂ + y₁
        · have g1 : x.1 - (x₁ + x₂) < y₁ := by omega
          simp only [h1, h2, h3, g1, ↓reduceDIte]; omega
        · have g1 : ¬ x.1 - x₂ < y₁ := by omega
          have g2 : ¬ x.1 - x₂ < y₁ + x₁ := by omega
          have g3 : x.1 - x₂ < y₁ + x₁ + y₂ := by have := x.2; omega
          simp only [h1, h2, h3, g1, g2, g3, ↓reduceDIte]; omega
  right_inv x := by
    ext
    by_cases h1 : x.1 < y₁
    · have g1 : ¬ x.1 + x₁ + x₂ < x₁ := by omega
      have g2 : ¬ x.1 + x₁ + x₂ < x₁ + x₂ := by omega
      have g3 : x.1 + x₁ + x₂ < x₁ + x₂ + y₁ := by omega
      simp only [h1, g1, g2, g3, ↓reduceDIte]; omega
    · by_cases h2 : x.1 < y₁ + x₁
      · have g1 : x.1 - y₁ < x₁ := by omega
        simp only [h1, h2, g1, ↓reduceDIte]; omega
      · by_cases h3 : x.1 < y₁ + x₁ + y₂
        · have g1 : ¬ x.1 + x₂ < x₁ := by omega
          have g2 : ¬ x.1 + x₂ < x₁ + x₂ := by omega
          have g3 : ¬ x.1 + x₂ < x₁ + x₂ + y₁ := by omega
          simp only [h1, h2, h3, g1, g2, g3, ↓reduceDIte]; omega
        · have g1 : ¬ x.1 - (y₁ + y₂) < x₁ := by omega
          have g2 : x.1 - (y₁ + y₂) < x₁ + x₂ := by have := x.2; omega
          simp only [h1, h2, h3, g1, g2, ↓reduceDIte]; omega

/-! ## Inversions, reduced words, and direct-sum splitting -/

private def natBlt (x y : ℕ) : Bool :=
  if x < y then true else false

private def natBle (x y : ℕ) : Bool :=
  if x ≤ y then true else false

@[simp] private lemma natBlt_eq_true {x y : ℕ} : natBlt x y = true ↔ x < y := by
  simp [natBlt]

@[simp] private lemma natBlt_eq_false {x y : ℕ} : natBlt x y = false ↔ ¬ x < y := by
  simp [natBlt]

@[simp] private lemma natBle_eq_true {x y : ℕ} : natBle x y = true ↔ x ≤ y := by
  simp [natBle]

private def invSet {n : ℕ} (w : Equiv.Perm (Fin n)) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ w p.2 < w p.1

private lemma mem_invSet {n : ℕ} {w : Equiv.Perm (Fin n)} {p : Fin n × Fin n} :
    p ∈ invSet w ↔ p.1 < p.2 ∧ w p.2 < w p.1 := by
  simp [invSet]

private lemma card_invSet {n : ℕ} (w : Equiv.Perm (Fin n)) :
    (invSet w).card = inversionCount w := rfl

private lemma fin_val_eq_card_lt {n : ℕ} (x : Fin n) :
    x.1 = (Finset.univ.filter fun y : Fin n => y < x).card := by
  have hbij : (Finset.univ.filter fun y : Fin n => y < x).card = (Finset.range x.1).card := by
    refine Finset.card_bij (fun y _ => y.1) (fun y hy => ?_) (fun _ _ _ _ h => Fin.ext h)
      (fun k hk => ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      exact Finset.mem_range.2 hy
    · have hk' : k < x.1 := Finset.mem_range.1 hk
      exact ⟨⟨k, by omega⟩, by simp [← Fin.val_fin_lt, hk'], rfl⟩
  rw [hbij, Finset.card_range]

private lemma perm_val_eq_inv_cards {n : ℕ} (w : Equiv.Perm (Fin n)) (x : Fin n) :
    (w x).1 = (Finset.univ.filter fun y : Fin n => y < x ∧ (y, x) ∉ invSet w).card +
      (Finset.univ.filter fun y : Fin n => x < y ∧ (x, y) ∈ invSet w).card := by
  rw [fin_val_eq_card_lt (w x)]
  have himg : (Finset.univ.filter fun z : Fin n => z < w x).card =
      (Finset.univ.filter fun y : Fin n => w y < w x).card := by
    refine Finset.card_bij (fun z _ => w.symm z) (fun z hz => ?_)
      (fun _ _ _ _ h => w.symm.injective h) (fun y hy => ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      simpa using hz
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      exact ⟨w y, hy, w.symm_apply_apply y⟩
  rw [himg, ← Finset.card_union_of_disjoint]
  · congr 1
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, mem_invSet]
    rcases lt_trichotomy y x with hlt | rfl | hgt
    · constructor
      · intro hwy
        exact Or.inl ⟨hlt, fun ⟨_, h⟩ => lt_asymm hwy h⟩
      · rintro (⟨_, h⟩ | ⟨h, _⟩)
        · have hne : w y ≠ w x := fun heq => (ne_of_lt hlt) (w.injective heq)
          exact lt_of_le_of_ne (not_lt.1 fun hlt' => h ⟨hlt, hlt'⟩) hne
        · exact absurd h (lt_asymm hlt)
    · simp
    · constructor
      · intro hwy
        exact Or.inr ⟨hgt, hgt, hwy⟩
      · rintro (⟨h, _⟩ | ⟨_, _, hwy⟩)
        · exact absurd h (lt_asymm hgt)
        · exact hwy
  · refine Finset.disjoint_filter.2 fun y _ h1 h2 => lt_asymm h1.1 h2.1

private lemma perm_eq_of_lt_iff {n : ℕ} {u v : Equiv.Perm (Fin n)}
    (h : ∀ i j, u i < u j ↔ v i < v j) : u = v := by
  ext x
  have hset : invSet u = invSet v := by
    ext ⟨i, j⟩
    simp [mem_invSet, h]
  rw [perm_val_eq_inv_cards u x, perm_val_eq_inv_cards v x, hset]

private lemma perm_eq_of_invSet_eq {n : ℕ} {u v : Equiv.Perm (Fin n)}
    (h : invSet u = invSet v) : u = v := by
  ext x
  rw [perm_val_eq_inv_cards u x, perm_val_eq_inv_cards v x, h]

private lemma swap_adj_lt_iff {n i : ℕ} (hi : 0 < i ∧ i < n) (x y : Fin n)
    (hnot : ¬ (x = ⟨i - 1, by omega⟩ ∧ y = ⟨i, hi.2⟩))
    (hnot' : ¬ (x = ⟨i, hi.2⟩ ∧ y = ⟨i - 1, by omega⟩)) :
    Equiv.swap (⟨i - 1, by omega⟩ : Fin n) ⟨i, hi.2⟩ x <
      Equiv.swap (⟨i - 1, by omega⟩ : Fin n) ⟨i, hi.2⟩ y ↔ x < y := by
  set p : Fin n := ⟨i - 1, by omega⟩
  set q : Fin n := ⟨i, hi.2⟩
  by_cases hxp : x = p
  · have hyq : y ≠ q := fun h => hnot ⟨hxp, h⟩
    by_cases hyp : y = p
    · subst hxp; subst hyp; simp
    · rw [hxp, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hyp hyq]
      simp only [← Fin.val_fin_lt, p, q]
      have : y.1 ≠ i - 1 := fun h => hyp (Fin.ext h)
      have : y.1 ≠ i := fun h => hyq (Fin.ext h)
      omega
  · by_cases hxq : x = q
    · have hyp : y ≠ p := fun h => hnot' ⟨hxq, h⟩
      by_cases hyq : y = q
      · subst hxq; subst hyq; simp
      · rw [hxq, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hyp hyq]
        simp only [← Fin.val_fin_lt, p, q]
        have : y.1 ≠ i - 1 := fun h => hyp (Fin.ext h)
        have : y.1 ≠ i := fun h => hyq (Fin.ext h)
        omega
    · rw [Equiv.swap_apply_of_ne_of_ne hxp hxq]
      by_cases hyp : y = p
      · rw [hyp, Equiv.swap_apply_left]
        simp only [← Fin.val_fin_lt, p, q]
        have : x.1 ≠ i - 1 := fun h => hxp (Fin.ext h)
        have : x.1 ≠ i := fun h => hxq (Fin.ext h)
        omega
      · by_cases hyq : y = q
        · rw [hyq, Equiv.swap_apply_right]
          simp only [← Fin.val_fin_lt, p, q]
          have : x.1 ≠ i - 1 := fun h => hxp (Fin.ext h)
          have : x.1 ≠ i := fun h => hxq (Fin.ext h)
          omega
        · rw [Equiv.swap_apply_of_ne_of_ne hyp hyq]

private lemma invSet_mul_left_add {n i : ℕ} (hi : 0 < i ∧ i < n) (w : Equiv.Perm (Fin n))
    (hab : w.symm ⟨i - 1, by omega⟩ < w.symm ⟨i, hi.2⟩) :
    invSet (simpleTransposition n i * w) =
      insert (w.symm ⟨i - 1, by omega⟩, w.symm ⟨i, hi.2⟩) (invSet w) ∧
    (w.symm ⟨i - 1, by omega⟩, w.symm ⟨i, hi.2⟩) ∉ invSet w := by
  set p : Fin n := ⟨i - 1, by omega⟩
  set q : Fin n := ⟨i, hi.2⟩
  set a : Fin n := w.symm p
  set b : Fin n := w.symm q
  have hwa : w a = p := w.apply_symm_apply p
  have hwb : w b = q := w.apply_symm_apply q
  have hpq : p < q := by simp [← Fin.val_fin_lt, p, q]; omega
  refine ⟨?_, ?_⟩
  · ext ⟨x, y⟩
    simp only [mem_invSet, Finset.mem_insert, Prod.mk.injEq, Equiv.Perm.coe_mul,
      simpleTransposition, dif_pos hi]
    by_cases hxy : x = a ∧ y = b
    · rcases hxy with ⟨rfl, rfl⟩
      simp only [true_and, true_or, iff_true, hab, Function.comp_apply, hwa, hwb]
      change Equiv.swap p q q < Equiv.swap p q p
      rw [Equiv.swap_apply_right, Equiv.swap_apply_left]
      exact hpq
    · simp only [hxy, false_or]
      refine and_congr_right fun hlt => ?_
      apply swap_adj_lt_iff hi (w y) (w x)
      · rintro ⟨h1, h2⟩
        have hy : y = a := w.injective (h1.trans hwa.symm)
        have hx : x = b := w.injective (h2.trans hwb.symm)
        subst hy; subst hx
        exact lt_asymm hab hlt
      · rintro ⟨h1, h2⟩
        exact hxy ⟨w.injective (h2.trans hwa.symm), w.injective (h1.trans hwb.symm)⟩
  · simp only [mem_invSet, hwa, hwb, not_and, not_lt]
    exact fun _ => le_of_lt hpq

private lemma invSet_mul_left_erase {n i : ℕ} (hi : 0 < i ∧ i < n) (w : Equiv.Perm (Fin n))
    (hba : w.symm ⟨i, hi.2⟩ < w.symm ⟨i - 1, by omega⟩) :
    invSet (simpleTransposition n i * w) =
      (invSet w).erase (w.symm ⟨i, hi.2⟩, w.symm ⟨i - 1, by omega⟩) ∧
    (w.symm ⟨i, hi.2⟩, w.symm ⟨i - 1, by omega⟩) ∈ invSet w := by
  have hmul : simpleTransposition n i * (simpleTransposition n i * w) = w := by
    ext x
    simp [simpleTransposition, hi]
  set w' := simpleTransposition n i * w
  have hs1 : w'.symm ⟨i - 1, by omega⟩ = w.symm ⟨i, hi.2⟩ := by
    apply w'.injective
    rw [w'.apply_symm_apply]
    simp [w', simpleTransposition, hi]
  have hs2 : w'.symm ⟨i, hi.2⟩ = w.symm ⟨i - 1, by omega⟩ := by
    apply w'.injective
    rw [w'.apply_symm_apply]
    simp [w', simpleTransposition, hi]
  have hlt' : w'.symm ⟨i - 1, by omega⟩ < w'.symm ⟨i, hi.2⟩ := by rwa [hs1, hs2]
  obtain ⟨hins, hnot⟩ := invSet_mul_left_add hi w' hlt'
  have hmul' : simpleTransposition n i * w' = w := hmul
  rw [hmul', hs1, hs2] at hins
  rw [hs1, hs2] at hnot
  rw [hins]
  exact ⟨(Finset.erase_insert hnot).symm, Finset.mem_insert_self _ _⟩

private lemma inversionCount_mul_simple_le {n : ℕ} (i : ℕ) (w : Equiv.Perm (Fin n)) :
    inversionCount (simpleTransposition n i * w) ≤ inversionCount w + 1 := by
  by_cases hi : 0 < i ∧ i < n
  · set a := w.symm ⟨i - 1, by omega⟩
    set b := w.symm ⟨i, hi.2⟩
    have hne : a ≠ b := fun h => by
      have := congrArg (fun z : Fin n => z.1) (w.symm.injective h)
      dsimp at this
      omega
    rcases lt_or_gt_of_ne hne with hab | hba
    · obtain ⟨hins, hnot⟩ := invSet_mul_left_add hi w hab
      rw [← card_invSet, hins, Finset.card_insert_of_notMem hnot, card_invSet]
    · obtain ⟨her, hmem⟩ := invSet_mul_left_erase hi w hba
      rw [← card_invSet, her, Finset.card_erase_of_mem hmem, card_invSet]
      omega
  · have hs : simpleTransposition n i = 1 := by simp [simpleTransposition, hi]
    rw [hs, one_mul]
    omega

private lemma inversionCount_prod_le {n : ℕ} :
    ∀ word : List ℕ, inversionCount (word.map (simpleTransposition n)).prod ≤ word.length
  | [] => by
    have hempty : invSet (1 : Equiv.Perm (Fin n)) = ∅ := by
      ext ⟨x, y⟩
      simp only [mem_invSet, Equiv.Perm.coe_one, id_eq, Finset.notMem_empty, iff_false, not_and]
      exact fun h1 h2 => lt_asymm h1 h2
    simp [← card_invSet, hempty]
  | i :: rest => by
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    exact (inversionCount_mul_simple_le i _).trans
      (Nat.add_le_add_right (inversionCount_prod_le rest) 1)

private def IsReducedWord {n : ℕ} (w : Equiv.Perm (Fin n)) (word : List ℕ) : Prop :=
  word.length = inversionCount w ∧
    (∀ i ∈ word, 0 < i ∧ i < n) ∧
    (word.map (simpleTransposition n)).prod = w

private lemma isReducedWord_cons_iff {n : ℕ} {w : Equiv.Perm (Fin n)} {i : ℕ} {rest : List ℕ}
    (hi : 0 < i ∧ i < n) :
    IsReducedWord w (i :: rest) ↔
      let v := (rest.map (simpleTransposition n)).prod
      IsReducedWord v rest ∧
        v.symm ⟨i - 1, by omega⟩ < v.symm ⟨i, hi.2⟩ ∧
        simpleTransposition n i * v = w := by
  set v := (rest.map (simpleTransposition n)).prod
  constructor
  · rintro ⟨hlen, hmem, hprod⟩
    simp only [List.map_cons, List.prod_cons] at hprod
    simp only [List.length_cons] at hlen
    have hv_le : inversionCount v ≤ rest.length := inversionCount_prod_le rest
    have hw_le : inversionCount w ≤ inversionCount v + 1 := by
      rw [← hprod]; exact inversionCount_mul_simple_le i v
    have hv_eq : rest.length = inversionCount v := by omega
    have hrest : IsReducedWord v rest :=
      ⟨hv_eq, fun j hj => hmem j (List.mem_cons_of_mem i hj), rfl⟩
    have hne : v.symm ⟨i - 1, by omega⟩ ≠ v.symm ⟨i, hi.2⟩ := fun h => by
      have := congrArg (fun z : Fin n => z.1) (v.symm.injective h)
      dsimp at this; omega
    rcases lt_or_gt_of_ne hne with hab | hba
    · exact ⟨hrest, hab, hprod⟩
    · obtain ⟨her, hmem'⟩ := invSet_mul_left_erase hi v hba
      have hcard : inversionCount w = inversionCount v - 1 := by
        rw [← hprod, ← card_invSet, her, Finset.card_erase_of_mem hmem', card_invSet]
      have hpos : 0 < inversionCount v := Finset.card_pos.2 ⟨_, hmem'⟩
      omega
  · rintro ⟨⟨hlen, hmem, _⟩, hab, hprod⟩
    obtain ⟨hins, hnot⟩ := invSet_mul_left_add hi v hab
    have hcard : inversionCount w = inversionCount v + 1 := by
      rw [← hprod, ← card_invSet, hins, Finset.card_insert_of_notMem hnot, card_invSet]
    refine ⟨by simp [hlen, hcard], ?_, by simpa using hprod⟩
    intro j hj
    rcases List.mem_cons.1 hj with rfl | hj'
    · exact hi
    · exact hmem j hj'

private lemma directSumPerm_apply_lt {m n : ℕ} (u : Equiv.Perm (Fin m)) (v : Equiv.Perm (Fin n))
    {x : Fin (m + n)} (hx : x.1 < m) :
    (directSumPerm u v x).1 = (u ⟨x.1, hx⟩).1 := by
  simp [directSumPerm, hx]

private lemma directSumPerm_apply_ge {m n : ℕ} (u : Equiv.Perm (Fin m)) (v : Equiv.Perm (Fin n))
    {x : Fin (m + n)} (hx : m ≤ x.1) :
    (directSumPerm u v x).1 = m + (v ⟨x.1 - m, by omega⟩).1 := by
  have hnot : ¬ x.1 < m := by omega
  simp [directSumPerm, hnot]

private lemma directSumPerm_symm {m n : ℕ} (u : Equiv.Perm (Fin m)) (v : Equiv.Perm (Fin n)) :
    (directSumPerm u v).symm = directSumPerm u.symm v.symm := rfl

private lemma inversionCount_directSumPerm {m n : ℕ} (u : Equiv.Perm (Fin m))
    (v : Equiv.Perm (Fin n)) :
    inversionCount (directSumPerm u v) = inversionCount u + inversionCount v := by
  rw [← card_invSet, ← card_invSet, ← card_invSet]
  set s1 := (invSet (directSumPerm u v)).filter fun p => p.2.1 < m
  set s2 := (invSet (directSumPerm u v)).filter fun p => m ≤ p.1.1
  have hunion : invSet (directSumPerm u v) = s1 ∪ s2 := by
    ext ⟨x, y⟩
    simp only [s1, s2, Finset.mem_union, Finset.mem_filter, mem_invSet]
    constructor
    · rintro ⟨hxy, hw⟩
      by_cases hy : y.1 < m
      · exact Or.inl ⟨⟨hxy, hw⟩, hy⟩
      · by_cases hx : x.1 < m
        · have hwx : (directSumPerm u v x).1 < m := by
            rw [directSumPerm_apply_lt u v hx]; exact (u ⟨x.1, hx⟩).2
          have hwy : m ≤ (directSumPerm u v y).1 := by
            rw [directSumPerm_apply_ge u v (by omega)]; omega
          exact absurd hw (by simp [← Fin.val_fin_lt]; omega)
        · exact Or.inr ⟨⟨hxy, hw⟩, by omega⟩
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  have hdisj : Disjoint s1 s2 :=
    Finset.disjoint_filter.2 fun ⟨x, y⟩ hmem hy hx => by
      have hxy : x.1 < y.1 := (mem_invSet.1 hmem).1
      dsimp only at hy hx
      omega
  rw [hunion, Finset.card_union_of_disjoint hdisj]
  congr 1
  · refine Finset.card_bij (fun p hp =>
        have hy : p.2.1 < m := (Finset.mem_filter.1 hp).2
        have hx : p.1.1 < m := lt_trans (mem_invSet.1 (Finset.mem_filter.1 hp).1).1 hy
        (⟨p.1.1, hx⟩, ⟨p.2.1, hy⟩))
      (fun ⟨x, y⟩ hp => ?_) (fun ⟨x1, y1⟩ _ ⟨x2, y2⟩ _ h => ?_) (fun ⟨a, b⟩ hab => ?_)
    · simp only [s1, Finset.mem_filter, mem_invSet] at hp ⊢
      rcases hp with ⟨⟨hxy, hw⟩, hy⟩
      have hx : x.1 < m := lt_trans hxy hy
      simp only [← Fin.val_fin_lt] at hxy hw ⊢
      rw [directSumPerm_apply_lt u v hx, directSumPerm_apply_lt u v hy] at hw
      exact ⟨hxy, hw⟩
    · simp only [Prod.mk.injEq, Fin.mk.injEq] at h
      exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)
    · simp only [mem_invSet, ← Fin.val_fin_lt] at hab
      refine ⟨(⟨a.1, by omega⟩, ⟨b.1, by omega⟩), ?_, by simp⟩
      simp only [s1, Finset.mem_filter, mem_invSet, ← Fin.val_fin_lt]
      rw [directSumPerm_apply_lt u v (x := ⟨b.1, by omega⟩) b.2,
        directSumPerm_apply_lt u v (x := ⟨a.1, by omega⟩) a.2]
      exact ⟨hab, b.2⟩
  · refine Finset.card_bij (fun p hp =>
        have hx : m ≤ p.1.1 := (Finset.mem_filter.1 hp).2
        have hy : m ≤ p.2.1 :=
          le_of_lt (lt_of_le_of_lt hx (mem_invSet.1 (Finset.mem_filter.1 hp).1).1)
        (⟨p.1.1 - m, by omega⟩, ⟨p.2.1 - m, by omega⟩))
      (fun p hp => by
        rcases p with ⟨x, y⟩
        simp only [s2, Finset.mem_filter, mem_invSet] at hp ⊢
        rcases hp with ⟨⟨hxy, hw⟩, hx⟩
        have hy : m ≤ y.1 := by have : x.1 < y.1 := hxy; omega
        simp only [← Fin.val_fin_lt] at hxy hw ⊢
        rw [directSumPerm_apply_ge u v hx, directSumPerm_apply_ge u v hy] at hw
        omega)
      (fun p1 h1 p2 h2 h => by
        rcases p1 with ⟨x1, y1⟩; rcases p2 with ⟨x2, y2⟩
        have hx1 : m ≤ x1.1 := (Finset.mem_filter.1 h1).2
        have hy1 : m ≤ y1.1 :=
          le_of_lt (lt_of_le_of_lt hx1 (mem_invSet.1 (Finset.mem_filter.1 h1).1).1)
        have hx2 : m ≤ x2.1 := (Finset.mem_filter.1 h2).2
        have hy2 : m ≤ y2.1 :=
          le_of_lt (lt_of_le_of_lt hx2 (mem_invSet.1 (Finset.mem_filter.1 h2).1).1)
        obtain ⟨he1, he2⟩ := Prod.mk.inj h
        have he1' : x1.1 - m = x2.1 - m := congrArg Fin.val he1
        have he2' : y1.1 - m = y2.1 - m := congrArg Fin.val he2
        have eq1 : x1.1 = x2.1 := by
          calc x1.1 = (x1.1 - m) + m := (Nat.sub_add_cancel hx1).symm
            _ = (x2.1 - m) + m := by rw [he1']
            _ = x2.1 := Nat.sub_add_cancel hx2
        have eq2 : y1.1 = y2.1 := by
          calc y1.1 = (y1.1 - m) + m := (Nat.sub_add_cancel hy1).symm
            _ = (y2.1 - m) + m := by rw [he2']
            _ = y2.1 := Nat.sub_add_cancel hy2
        exact Prod.ext (Fin.ext eq1) (Fin.ext eq2))
      (fun p hab => by
        rcases p with ⟨a, b⟩
        simp only [mem_invSet, ← Fin.val_fin_lt] at hab
        refine ⟨(⟨m + a.1, by omega⟩, ⟨m + b.1, by omega⟩), ?_, ?_⟩
        · simp only [s2, Finset.mem_filter, mem_invSet, ← Fin.val_fin_lt]
          have hma : m ≤ m + a.1 := by omega
          have hmb : m ≤ m + b.1 := by omega
          rw [directSumPerm_apply_ge u v (x := ⟨m + b.1, by omega⟩) hmb,
            directSumPerm_apply_ge u v (x := ⟨m + a.1, by omega⟩) hma]
          have ha' : (⟨m + a.1 - m, by omega⟩ : Fin n) = a := Fin.ext (by dsimp; omega)
          have hb' : (⟨m + b.1 - m, by omega⟩ : Fin n) = b := Fin.ext (by dsimp; omega)
          rw [ha', hb']
          exact ⟨⟨by omega, by omega⟩, hma⟩
        · exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega)))

private lemma simple_mul_directSumPerm_lt {m n i : ℕ} (hi : 0 < i ∧ i < m)
    (u : Equiv.Perm (Fin m)) (v : Equiv.Perm (Fin n)) :
    simpleTransposition (m + n) i * directSumPerm u v =
      directSumPerm (simpleTransposition m i * u) v := by
  have hi' : 0 < i ∧ i < m + n := ⟨hi.1, by omega⟩
  ext x
  simp only [Equiv.Perm.coe_mul, Function.comp_apply]
  by_cases hx : x.1 < m
  · rw [directSumPerm_apply_lt _ v hx]
    simp only [simpleTransposition, dif_pos hi', dif_pos hi, Equiv.Perm.coe_mul,
      Function.comp_apply]
    set y : Fin m := u ⟨x.1, hx⟩
    have hdy : directSumPerm u v x = ⟨y.1, by omega⟩ := Fin.ext (directSumPerm_apply_lt u v hx)
    rw [hdy]
    by_cases h1 : y.1 = i - 1
    · have hy1 : y = ⟨i - 1, by omega⟩ := Fin.ext h1
      have hy1' : (⟨y.1, by omega⟩ : Fin (m + n)) = ⟨i - 1, by omega⟩ := Fin.ext h1
      rw [hy1', Equiv.swap_apply_left, hy1, Equiv.swap_apply_left]
    · by_cases h2 : y.1 = i
      · have hy2 : y = ⟨i, hi.2⟩ := Fin.ext h2
        have hy2' : (⟨y.1, by omega⟩ : Fin (m + n)) = ⟨i, hi'.2⟩ := Fin.ext h2
        rw [hy2', Equiv.swap_apply_right, hy2, Equiv.swap_apply_right]
      · rw [Equiv.swap_apply_of_ne_of_ne (fun h => h1 (congrArg Fin.val h))
              (fun h => h2 (congrArg Fin.val h)),
            Equiv.swap_apply_of_ne_of_ne (fun h => h1 (congrArg Fin.val h))
              (fun h => h2 (congrArg Fin.val h))]
  · have hx' : m ≤ x.1 := by omega
    rw [directSumPerm_apply_ge _ v hx']
    have hval : (directSumPerm u v x).1 = m + (v ⟨x.1 - m, by omega⟩).1 :=
      directSumPerm_apply_ge u v hx'
    simp only [simpleTransposition, dif_pos hi']
    rw [Equiv.swap_apply_of_ne_of_ne
      (fun h => by have : (directSumPerm u v x).1 = i - 1 := congrArg Fin.val h; omega)
      (fun h => by have : (directSumPerm u v x).1 = i := congrArg Fin.val h; omega), hval]

private lemma simple_mul_directSumPerm_gt {m n i : ℕ} (hi : m < i ∧ i < m + n)
    (u : Equiv.Perm (Fin m)) (v : Equiv.Perm (Fin n)) :
    simpleTransposition (m + n) i * directSumPerm u v =
      directSumPerm u (simpleTransposition n (i - m) * v) := by
  have hi' : 0 < i ∧ i < m + n := ⟨by omega, hi.2⟩
  have him : 0 < i - m ∧ i - m < n := ⟨by omega, by omega⟩
  ext x
  simp only [Equiv.Perm.coe_mul, Function.comp_apply]
  by_cases hx : x.1 < m
  · rw [directSumPerm_apply_lt u _ hx]
    have hval : (directSumPerm u v x).1 = (u ⟨x.1, hx⟩).1 := directSumPerm_apply_lt u v hx
    have hlt : (u ⟨x.1, hx⟩).1 < m := (u ⟨x.1, hx⟩).2
    simp only [simpleTransposition, dif_pos hi']
    rw [Equiv.swap_apply_of_ne_of_ne
      (fun h => by have : (directSumPerm u v x).1 = i - 1 := congrArg Fin.val h; omega)
      (fun h => by have : (directSumPerm u v x).1 = i := congrArg Fin.val h; omega), hval]
  · have hx' : m ≤ x.1 := by omega
    rw [directSumPerm_apply_ge u _ hx']
    simp only [simpleTransposition, dif_pos hi', dif_pos him, Equiv.Perm.coe_mul,
      Function.comp_apply]
    set y : Fin n := v ⟨x.1 - m, by omega⟩
    have hdy : directSumPerm u v x = ⟨m + y.1, by omega⟩ :=
      Fin.ext (directSumPerm_apply_ge u v hx')
    rw [hdy]
    by_cases h1 : y.1 = i - m - 1
    · have hy1 : y = ⟨i - m - 1, by omega⟩ := Fin.ext h1
      have hy1' : (⟨m + y.1, by omega⟩ : Fin (m + n)) = ⟨i - 1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hy1', Equiv.swap_apply_left, hy1, Equiv.swap_apply_left]
      dsimp; omega
    · by_cases h2 : y.1 = i - m
      · have hy2 : y = ⟨i - m, him.2⟩ := Fin.ext h2
        have hy2' : (⟨m + y.1, by omega⟩ : Fin (m + n)) = ⟨i, hi'.2⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hy2', Equiv.swap_apply_right, hy2, Equiv.swap_apply_right]
        dsimp; omega
      · rw [Equiv.swap_apply_of_ne_of_ne
              (fun h => by have : m + y.1 = i - 1 := congrArg Fin.val h; omega)
              (fun h => by have : m + y.1 = i := congrArg Fin.val h; omega),
            Equiv.swap_apply_of_ne_of_ne (fun h => h1 (congrArg Fin.val h))
              (fun h => h2 (congrArg Fin.val h))]

private lemma isReducedWord_directSum_split {m n : ℕ} :
    ∀ (word : List ℕ) (u : Equiv.Perm (Fin m)) (v : Equiv.Perm (Fin n)),
      IsReducedWord (directSumPerm u v) word →
        m ∉ word ∧
        IsReducedWord u (word.filter fun i => natBlt (i) (m)) ∧
        IsReducedWord v ((word.filter fun i => natBlt (m) (i)).map (· - m))
  | [], u, v, ⟨hlen, _, hprod⟩ => by
    simp only [List.length_nil] at hlen
    rw [inversionCount_directSumPerm] at hlen
    have hu1 : u = 1 := by
      apply perm_eq_of_invSet_eq
      have h0 : (invSet u).card = 0 := by rw [card_invSet]; omega
      rw [Finset.card_eq_zero.1 h0]
      ext ⟨x, y⟩
      simp only [mem_invSet, Equiv.Perm.coe_one, id_eq, Finset.notMem_empty, false_iff, not_and]
      exact fun h1 h2 => lt_asymm h1 h2
    have hv1 : v = 1 := by
      apply perm_eq_of_invSet_eq
      have h0 : (invSet v).card = 0 := by rw [card_invSet]; omega
      rw [Finset.card_eq_zero.1 h0]
      ext ⟨x, y⟩
      simp only [mem_invSet, Equiv.Perm.coe_one, id_eq, Finset.notMem_empty, false_iff, not_and]
      exact fun h1 h2 => lt_asymm h1 h2
    subst hu1; subst hv1
    refine ⟨by simp, ?_, ?_⟩
    · refine ⟨?_, by simp, by simp⟩
      simp only [List.filter_nil, List.length_nil]
      symm; exact (by omega : inversionCount (1 : Equiv.Perm (Fin m)) = 0)
    · refine ⟨?_, by simp, by simp⟩
      simp only [List.filter_nil, List.map_nil, List.length_nil]
      symm; exact (by omega : inversionCount (1 : Equiv.Perm (Fin n)) = 0)
  | i :: rest, u, v, hred => by
    have hi : 0 < i ∧ i < m + n := hred.2.1 i List.mem_cons_self
    have hinv : simpleTransposition (m + n) i * (simpleTransposition (m + n) i *
        directSumPerm u v) = directSumPerm u v := by
      ext x; simp [simpleTransposition, hi]
    rcases lt_trichotomy i m with hlt | rfl | hgt
    · set u' := simpleTransposition m i * u
      have hstep : simpleTransposition (m + n) i * directSumPerm u v = directSumPerm u' v :=
        simple_mul_directSumPerm_lt ⟨hi.1, hlt⟩ u v
      have hprod_rest : (rest.map (simpleTransposition (m + n))).prod = directSumPerm u' v := by
        have hp := hred.2.2
        simp only [List.map_cons, List.prod_cons] at hp
        rw [← hstep, ← hp]
        ext x; simp [simpleTransposition, hi]
      obtain ⟨hrest, hab, _⟩ := (isReducedWord_cons_iff hi).1 hred
      rw [hprod_rest] at hrest hab
      obtain ⟨hnotm, hu', hv'⟩ := isReducedWord_directSum_split rest u' v hrest
      have hne_m : i ≠ m := ne_of_lt hlt
      have hnot_gt : ¬ m < i := by omega
      refine ⟨by rw [List.mem_cons]; rintro (rfl | hm); exacts [hne_m rfl, hnotm hm], ?_,
        by simpa [List.filter_cons, natBlt_eq_false.2 hnot_gt] using hv'⟩
      simp only [List.filter_cons, natBlt_eq_true.2 hlt, ↓reduceIte]
      apply (isReducedWord_cons_iff ⟨hi.1, hlt⟩).2
      rw [hu'.2.2]
      refine ⟨hu', ?_, ?_⟩
      · have ha : ((directSumPerm u' v).symm ⟨i - 1, by omega⟩).1 =
            (u'.symm ⟨i - 1, by omega⟩).1 :=
          directSumPerm_apply_lt u'.symm v.symm (by dsimp; omega)
        have hb : ((directSumPerm u' v).symm ⟨i, hi.2⟩).1 =
            (u'.symm ⟨i, hlt⟩).1 :=
          directSumPerm_apply_lt u'.symm v.symm hlt
        simp only [← Fin.val_fin_lt] at hab ⊢
        omega
      · ext x; simp [u', simpleTransposition, hi.1, hlt]
    · exfalso
      set w := directSumPerm u v
      have hlt_symm : w.symm ⟨i - 1, by omega⟩ < w.symm ⟨i, hi.2⟩ := by
        have ha : (w.symm ⟨i - 1, by omega⟩).1 < i := by
          rw [directSumPerm_symm, directSumPerm_apply_lt u.symm v.symm (by dsimp; omega)]
          exact (u.symm ⟨i - 1, by omega⟩).2
        have hb : i ≤ (w.symm ⟨i, hi.2⟩).1 := by
          rw [directSumPerm_symm, directSumPerm_apply_ge u.symm v.symm (by dsimp; omega)]
          omega
        simp only [← Fin.val_fin_lt]; omega
      obtain ⟨hins, hnot⟩ := invSet_mul_left_add hi w hlt_symm
      have hcard : inversionCount (simpleTransposition (i + n) i * w) = inversionCount w + 1 := by
        rw [← card_invSet, hins, Finset.card_insert_of_notMem hnot, card_invSet]
      have hprod_rest : (rest.map (simpleTransposition (i + n))).prod =
          simpleTransposition (i + n) i * w := by
        have hp := hred.2.2
        simp only [List.map_cons, List.prod_cons] at hp
        rw [← hp]; ext x; simp [simpleTransposition, hi]
      have hle := inversionCount_prod_le (n := i + n) rest
      rw [hprod_rest, hcard] at hle
      have hlen := hred.1
      simp only [List.length_cons] at hlen
      omega
    · set v' := simpleTransposition n (i - m) * v
      have hstep : simpleTransposition (m + n) i * directSumPerm u v = directSumPerm u v' :=
        simple_mul_directSumPerm_gt ⟨hgt, hi.2⟩ u v
      have hprod_rest : (rest.map (simpleTransposition (m + n))).prod = directSumPerm u v' := by
        have hp := hred.2.2
        simp only [List.map_cons, List.prod_cons] at hp
        rw [← hstep, ← hp]
        ext x; simp [simpleTransposition, hi]
      obtain ⟨hrest, hab, _⟩ := (isReducedWord_cons_iff hi).1 hred
      rw [hprod_rest] at hrest hab
      obtain ⟨hnotm, hu', hv'⟩ := isReducedWord_directSum_split rest u v' hrest
      have hne_m : i ≠ m := ne_of_gt hgt
      have hnot_lt : ¬ i < m := by omega
      have him : 0 < i - m ∧ i - m < n := ⟨by omega, by omega⟩
      refine ⟨by rw [List.mem_cons]; rintro (rfl | hm); exacts [hne_m rfl, hnotm hm],
        by simpa [List.filter_cons, natBlt_eq_false.2 hnot_lt] using hu', ?_⟩
      simp only [List.filter_cons, natBlt_eq_true.2 hgt, ↓reduceIte, List.map_cons]
      apply (isReducedWord_cons_iff him).2
      rw [hv'.2.2]
      refine ⟨hv', ?_, ?_⟩
      · have ha : ((directSumPerm u v').symm ⟨i - 1, by omega⟩).1 =
            m + (v'.symm ⟨i - 1 - m, by omega⟩).1 :=
          directSumPerm_apply_ge u.symm v'.symm (by dsimp; omega)
        have hb : ((directSumPerm u v').symm ⟨i, hi.2⟩).1 =
            m + (v'.symm ⟨i - m, him.2⟩).1 :=
          directSumPerm_apply_ge u.symm v'.symm (by dsimp; omega)
        have heq : (⟨i - 1 - m, by omega⟩ : Fin n) = ⟨i - m - 1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [heq] at ha
        simp only [← Fin.val_fin_lt] at hab ⊢
        omega
      · ext x; simp [v', simpleTransposition, him]

private lemma isReducedWord_directSum_of_merge {m n : ℕ} :
    ∀ (word : List ℕ) (u : Equiv.Perm (Fin m)) (v : Equiv.Perm (Fin n)),
      (∀ i ∈ word, (0 < i ∧ i < m) ∨ (m < i ∧ i < m + n)) →
      IsReducedWord u (word.filter fun i => natBlt (i) (m)) →
      IsReducedWord v ((word.filter fun i => natBlt (m) (i)).map (· - m)) →
      IsReducedWord (directSumPerm u v) word
  | [], u, v, _, hu, hv => by
    simp only [List.filter_nil, List.map_nil] at hu hv
    have hu1 : u = 1 := by simpa using hu.2.2.symm
    have hv1 : v = 1 := by simpa using hv.2.2.symm
    have hlen : inversionCount (directSumPerm u v) = 0 := by
      rw [inversionCount_directSumPerm, ← hu.1, ← hv.1]; rfl
    refine ⟨by simp [hlen], by simp, ?_⟩
    subst hu1; subst hv1
    ext x
    simp only [List.map_nil, List.prod_nil, Equiv.Perm.coe_one, id_eq]
    by_cases hx : x.1 < m
    · rw [directSumPerm_apply_lt 1 1 hx]; rfl
    · rw [directSumPerm_apply_ge 1 1 (by omega)]
      change x.1 = m + (x.1 - m); omega
  | i :: rest, u, v, hbounds, hu, hv => by
    have hrest_b : ∀ j ∈ rest, (0 < j ∧ j < m) ∨ (m < j ∧ j < m + n) :=
      fun j hj => hbounds j (List.mem_cons_of_mem i hj)
    rcases hbounds i List.mem_cons_self with hi | hi
    · have hnot_gt : ¬ m < i := by omega
      simp only [List.filter_cons, natBlt_eq_true.2 hi.2, ↓reduceIte] at hu
      simp only [List.filter_cons, natBlt_eq_false.2 hnot_gt] at hv
      obtain ⟨hu', hab, hprod⟩ := (isReducedWord_cons_iff hi).1 hu
      set u' := ((rest.filter fun j => natBlt (j) (m)).map (simpleTransposition m)).prod
      have hih := isReducedWord_directSum_of_merge rest u' v hrest_b hu' hv
      have hi' : 0 < i ∧ i < m + n := ⟨hi.1, by omega⟩
      apply (isReducedWord_cons_iff hi').2
      rw [hih.2.2]
      refine ⟨hih, ?_, ?_⟩
      · have ha : ((directSumPerm u' v).symm ⟨i - 1, by omega⟩).1 =
            (u'.symm ⟨i - 1, by omega⟩).1 :=
          directSumPerm_apply_lt u'.symm v.symm (by dsimp; omega)
        have hb : ((directSumPerm u' v).symm ⟨i, hi'.2⟩).1 =
            (u'.symm ⟨i, hi.2⟩).1 :=
          directSumPerm_apply_lt u'.symm v.symm hi.2
        simp only [← Fin.val_fin_lt] at hab ⊢; omega
      · rw [simple_mul_directSumPerm_lt hi u' v, hprod]
    · have hnot_lt : ¬ i < m := by omega
      have him : 0 < i - m ∧ i - m < n := ⟨by omega, by omega⟩
      simp only [List.filter_cons, natBlt_eq_false.2 hnot_lt] at hu
      simp only [List.filter_cons, natBlt_eq_true.2 hi.1, ↓reduceIte, List.map_cons] at hv
      obtain ⟨hv', hab, hprod⟩ := (isReducedWord_cons_iff him).1 hv
      set v' := (((rest.filter fun j => natBlt (m) (j)).map (· - m)).map
        (simpleTransposition n)).prod
      have hih := isReducedWord_directSum_of_merge rest u v' hrest_b hu hv'
      have hi' : 0 < i ∧ i < m + n := ⟨by omega, hi.2⟩
      apply (isReducedWord_cons_iff hi').2
      rw [hih.2.2]
      refine ⟨hih, ?_, ?_⟩
      · have ha : ((directSumPerm u v').symm ⟨i - 1, by omega⟩).1 =
            m + (v'.symm ⟨i - 1 - m, by omega⟩).1 :=
          directSumPerm_apply_ge u.symm v'.symm (by dsimp; omega)
        have hb : ((directSumPerm u v').symm ⟨i, hi'.2⟩).1 =
            m + (v'.symm ⟨i - m, him.2⟩).1 :=
          directSumPerm_apply_ge u.symm v'.symm (by dsimp; omega)
        have heq : (⟨i - 1 - m, by omega⟩ : Fin n) = ⟨i - m - 1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [heq] at ha
        simp only [← Fin.val_fin_lt] at hab ⊢; omega
      · rw [simple_mul_directSumPerm_gt hi u v', hprod]

/-! ## Column reading words, skew tableaux, and direct-sum tableau decomposition -/

private lemma colLen_eq_zero_of_ge_card (D : YoungDiagram) {j : ℕ} (hj : D.card ≤ j) :
    D.colLen j = 0 := by
  by_contra hne
  have hmem : (0, j) ∈ D := D.mem_iff_lt_colLen.2 (Nat.pos_of_ne_zero hne)
  have hrow : j < D.rowLen 0 := D.mem_iff_lt_rowLen.1 hmem
  have hsub : D.row 0 ⊆ D.cells := Finset.filter_subset _ _
  have hle : D.rowLen 0 ≤ D.card := by
    rw [D.rowLen_eq_card]; exact Finset.card_le_card hsub
  omega

private lemma mem_columnWord_of_mem {D : YoungDiagram} (T : SemistandardYoungTableau D)
    {i j : ℕ} (hij : (i, j) ∈ D) : T i j ∈ columnWord T := by
  have hj : j < D.card := by
    by_contra hge
    have h0 := colLen_eq_zero_of_ge_card D (j := j) (by omega)
    have hi := D.mem_iff_lt_colLen.1 hij
    omega
  have hi : i < D.colLen j := D.mem_iff_lt_colLen.1 hij
  simp only [columnWord, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_reverse]
  exact ⟨j, hj, i, hi, rfl⟩

private def skewCells (D₁ D : YoungDiagram) : List (ℕ × ℕ) :=
  (List.range D.card).flatMap fun j =>
    ((List.range (D.colLen j)).reverse.filter fun i => natBle (D₁.colLen j) (i)).map
      fun i => (i, j)

private lemma skewCells_eq_of_le (D₁ D : YoungDiagram) (_hle : D₁ ≤ D) {N : ℕ} (hN : D.card ≤ N) :
    skewCells D₁ D = (List.range N).flatMap fun j =>
      ((List.range (D.colLen j)).reverse.filter fun i => natBle (D₁.colLen j) (i)).map
        fun i => (i, j) := by
  have hsplit : List.range N = List.range D.card ++
      (List.range (N - D.card)).map (D.card + ·) := by
    have h1 : D.card + (N - D.card) = N := by omega
    conv_lhs => rw [← h1, List.range_add]
  rw [hsplit, List.flatMap_append]
  suffices htail : ((List.range (N - D.card)).map (D.card + ·)).flatMap
      (fun j => ((List.range (D.colLen j)).reverse.filter
        fun i => natBle (D₁.colLen j) (i)).map fun i => (i, j)) = [] by
    rw [htail, List.append_nil]; rfl
  rw [List.flatMap_eq_nil_iff]
  intro j hj
  simp only [List.mem_map, List.mem_range] at hj
  rcases hj with ⟨k, _, rfl⟩
  rw [colLen_eq_zero_of_ge_card D (by omega)]
  simp

private lemma mem_skewCells_iff {D₁ D : YoungDiagram} (_hle : D₁ ≤ D) {p : ℕ × ℕ} :
    p ∈ skewCells D₁ D ↔ p ∈ D ∧ p ∉ D₁ := by
  rcases p with ⟨i, j⟩
  simp only [skewCells, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
    List.mem_reverse, natBle_eq_true, Prod.mk.injEq, D.mem_iff_lt_colLen,
    D₁.mem_iff_lt_colLen, not_lt]
  constructor
  · rintro ⟨j', _, i', ⟨hi, hge⟩, rfl, rfl⟩
    exact ⟨hi, hge⟩
  · rintro ⟨hi, hge⟩
    have hj : j < D.card := by
      by_contra h
      have := colLen_eq_zero_of_ge_card D (j := j) (by omega)
      omega
    exact ⟨j, hj, i, ⟨hi, hge⟩, rfl, rfl⟩

private lemma nodup_skewCells (D₁ D : YoungDiagram) : (skewCells D₁ D).Nodup := by
  unfold skewCells
  rw [List.nodup_flatMap]
  refine ⟨fun j _ => ?_, ?_⟩
  · refine List.Nodup.map (fun _ _ h => (Prod.mk.inj h).1) ?_
    exact (List.nodup_reverse.2 List.nodup_range).filter _
  · refine List.nodup_range.pairwise_of_forall_ne fun j1 _ j2 _ hne => ?_
    intro p hp1 hp2
    simp only [List.mem_map] at hp1 hp2
    rcases hp1 with ⟨i1, _, rfl⟩
    rcases hp2 with ⟨i2, _, heq⟩
    exact hne (Prod.mk.inj heq).2.symm

private lemma filter_reverse_range_ge (a b : ℕ) (h : a ≤ b) :
    ((List.range b).reverse.filter fun i => natBle (a) (i)) =
      (List.range (b - a)).reverse.map (a + ·) := by
  have hb : a + (b - a) = b := by omega
  conv_lhs => rw [← hb, List.range_add, List.reverse_append, List.filter_append]
  have h1 : ((List.range (b - a)).map (a + ·)).reverse.filter (fun i => natBle (a) (i)) =
      ((List.range (b - a)).map (a + ·)).reverse := by
    rw [List.filter_eq_self]
    intro x hx
    simp only [List.mem_reverse, List.mem_map, List.mem_range] at hx
    rcases hx with ⟨k, _, rfl⟩
    simp
  have h2 : (List.range a).reverse.filter (fun i => natBle (a) (i)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro x hx
    simp only [List.mem_reverse, List.mem_range] at hx
    simp; omega
  rw [h1, h2, List.append_nil, List.map_reverse]

private lemma filter_reverse_range_lt (a b : ℕ) (h : a ≤ b) :
    ((List.range b).reverse.filter fun i => natBlt (i) (a)) = (List.range a).reverse := by
  have hb : a + (b - a) = b := by omega
  conv_lhs => rw [← hb, List.range_add, List.reverse_append, List.filter_append]
  have h1 : ((List.range (b - a)).map (a + ·)).reverse.filter (fun i => natBlt (i) (a)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro x hx
    simp only [List.mem_reverse, List.mem_map, List.mem_range] at hx
    rcases hx with ⟨k, _, rfl⟩
    simp
  have h2 : (List.range a).reverse.filter (fun i => natBlt (i) (a)) = (List.range a).reverse := by
    rw [List.filter_eq_self]
    intro x hx
    simp only [List.mem_reverse, List.mem_range] at hx
    simpa using hx
  rw [h1, h2, List.nil_append]

private def skewOrder (p q : ℕ × ℕ) : Prop :=
  p.2 < q.2 ∨ (p.2 = q.2 ∧ q.1 < p.1)

private instance instDecidableSkewOrder (p q : ℕ × ℕ) : Decidable (skewOrder p q) :=
  inferInstanceAs (Decidable (_ ∨ _))

private lemma pairwise_skewCells (D₁ D : YoungDiagram) :
    (skewCells D₁ D).Pairwise skewOrder := by
  unfold skewCells
  rw [List.pairwise_flatMap]
  refine ⟨fun j _ => ?_, ?_⟩
  · rw [List.pairwise_map]
    refine (List.Pairwise.filter _ ?_).imp fun {a b} hab => Or.inr ⟨rfl, hab⟩
    rw [List.pairwise_reverse]
    exact List.pairwise_lt_range
  · refine (List.pairwise_lt_range.imp fun {j1 j2} hlt => ?_)
    intro p hp q hq
    simp only [List.mem_map] at hp hq
    rcases hp with ⟨i1, _, rfl⟩
    rcases hq with ⟨i2, _, rfl⟩
    exact Or.inl hlt

private lemma skewCells_idx_lt_iff {D₁ D : YoungDiagram} {k1 k2 : Fin (skewCells D₁ D).length} :
    k1 < k2 ↔ skewOrder (skewCells D₁ D)[k1.1] (skewCells D₁ D)[k2.1] := by
  have hpw := List.pairwise_iff_getElem.1 (pairwise_skewCells D₁ D)
  constructor
  · intro hlt; exact hpw k1.1 k2.1 k1.2 k2.2 hlt
  · intro hord
    rcases lt_trichotomy k1 k2 with h | rfl | h
    · exact h
    · rcases hord with h1 | ⟨_, h2⟩ <;> exact absurd (by assumption) (lt_irrefl _)
    · have hrev := hpw k2.1 k1.1 k2.2 k1.2 h
      rcases hord with h1 | ⟨he1, h2⟩ <;> rcases hrev with h3 | ⟨he2, h4⟩
      · exact absurd h1 (lt_asymm h3)
      · omega
      · omega
      · exact absurd h2 (lt_asymm h4)

private structure IsSkewEG {n : ℕ} (w : Equiv.Perm (Fin n)) (D₁ D : YoungDiagram)
    (S : ℕ → ℕ → ℕ) : Prop where
  le : D₁ ≤ D
  row_weak : ∀ {i j1 j2}, j1 < j2 → (i, j1) ∈ D → (i, j1) ∉ D₁ → (i, j2) ∈ D →
    S i j1 ≤ S i j2
  col_strict : ∀ {i1 i2 j}, i1 < i2 → (i1, j) ∈ D → (i1, j) ∉ D₁ → (i2, j) ∈ D →
    S i1 j < S i2 j
  zeros : ∀ {i j}, ¬ ((i, j) ∈ D ∧ (i, j) ∉ D₁) → S i j = 0
  reduced : IsReducedWord w ((skewCells D₁ D).map fun p => S p.1 p.2)

private lemma columnWord_eq_skewCells_bot {D : YoungDiagram} (T : SemistandardYoungTableau D) :
    columnWord T = (skewCells ⊥ D).map fun p => T p.1 p.2 := by
  have hcol : ∀ j, (⊥ : YoungDiagram).colLen j = 0 := fun j => by
    by_contra hne
    have hm : (0, j) ∈ (⊥ : YoungDiagram) :=
      YoungDiagram.mem_iff_lt_colLen.2 (Nat.pos_of_ne_zero hne)
    exact Finset.notMem_empty (0, j) hm
  have hbot : ∀ j i, natBle ((⊥ : YoungDiagram).colLen j) i = true := fun j i => by
    rw [hcol j]; simp [natBle]
  simp only [columnWord, skewCells, hbot, List.filter_true, List.map_flatMap, List.map_map]
  rfl

private lemma eg_directSum_decompose {m n : ℕ} {u : Equiv.Perm (Fin m)} {v : Equiv.Perm (Fin n)}
    {D : YoungDiagram} {T : SemistandardYoungTableau D}
    (hT : IsEdelmanGreene (directSumPerm u v) T) :
    ∃ (D₁ : YoungDiagram) (T₁ : SemistandardYoungTableau D₁) (S : ℕ → ℕ → ℕ),
      D₁ ≤ D ∧
      IsEdelmanGreene u T₁ ∧
      IsSkewEG v D₁ D S ∧
      (∀ i j, T i j = if (i, j) ∈ D₁ then T₁ i j
        else if (i, j) ∈ D then m + S i j else 0) := by
  obtain ⟨hnotm, hu, hv⟩ := isReducedWord_directSum_split (columnWord T) u v hT
  have hne_m : ∀ {i j}, (i, j) ∈ D → T i j ≠ m := fun hij heq =>
    hnotm (heq ▸ mem_columnWord_of_mem T hij)
  let D₁ : YoungDiagram :=
    { cells := D.cells.filter fun c => T c.1 c.2 < m
      isLowerSet := by
        rintro ⟨i2, j2⟩ ⟨i1, j1⟩ ⟨hi : i1 ≤ i2, hj : j1 ≤ j2⟩ hmem
        simp only [Finset.mem_coe, Finset.mem_filter] at hmem ⊢
        have h1 : (i1, j1) ∈ D := D.up_left_mem hi hj hmem.1
        have h2 : (i1, j2) ∈ D := D.up_left_mem hi (le_refl _) hmem.1
        refine ⟨h1, lt_of_le_of_lt ((T.row_weak_of_le hj h2).trans (T.col_weak hi hmem.1)) hmem.2⟩ }
  have hle : D₁ ≤ D := fun c hc => (Finset.mem_filter.1 hc).1
  have hmem_D₁ : ∀ {i j}, (i, j) ∈ D₁ ↔ (i, j) ∈ D ∧ T i j < m := by
    intro i j; exact Finset.mem_filter
  let T₁ : SemistandardYoungTableau D₁ :=
    { entry := fun i j => if (i, j) ∈ D₁ then T i j else 0
      row_weak' := fun {i j1 j2} hj hc2 => by
        have hc1 : (i, j1) ∈ D₁ := D₁.up_left_mem (le_refl _) (le_of_lt hj) hc2
        simp only [hc1, hc2, ↓reduceIte]
        exact T.row_weak hj (hle hc2)
      col_strict' := fun {i1 i2 j} hi hc2 => by
        have hc1 : (i1, j) ∈ D₁ := D₁.up_left_mem (le_of_lt hi) (le_refl _) hc2
        simp only [hc1, hc2, ↓reduceIte]
        exact T.col_strict hi (hle hc2)
      zeros' := fun hnc => if_neg hnc }
  have hcard_le : D₁.card ≤ D.card := Finset.card_le_card hle
  have hcol_le : ∀ j, D₁.colLen j ≤ D.colLen j := fun j => by
    by_contra hgt
    have : (D.colLen j, j) ∈ D₁ := D₁.mem_iff_lt_colLen.2 (by omega)
    exact absurd (D.mem_iff_lt_colLen.1 (hle this)) (lt_irrefl _)
  have hfilt_lt : (columnWord T).filter (fun x => natBlt (x) (m)) = columnWord T₁ := by
    have hcw1 : columnWord T₁ = (List.range D.card).flatMap fun j =>
        (List.range (D₁.colLen j)).reverse.map fun i => T₁ i j := by
      have hsplit : List.range D.card = List.range D₁.card ++
          (List.range (D.card - D₁.card)).map (D₁.card + ·) := by
        have h1 : D₁.card + (D.card - D₁.card) = D.card := by omega
        conv_lhs => rw [← h1, List.range_add]
      rw [hsplit, List.flatMap_append]
      suffices ht : ((List.range (D.card - D₁.card)).map (D₁.card + ·)).flatMap
          (fun j => (List.range (D₁.colLen j)).reverse.map fun i => T₁ i j) = [] by
        rw [ht, List.append_nil]; rfl
      rw [List.flatMap_eq_nil_iff]
      intro j hj
      simp only [List.mem_map, List.mem_range] at hj
      rcases hj with ⟨k, _, rfl⟩
      rw [colLen_eq_zero_of_ge_card D₁ (by omega)]; simp
    rw [hcw1, columnWord, List.filter_flatMap]
    refine List.flatMap_congr fun j _ => ?_
    rw [List.filter_map]
    have hpred : ((List.range (D.colLen j)).reverse.filter
        ((fun x => natBlt (x) (m)) ∘ fun i => T i j)) =
        (List.range (D₁.colLen j)).reverse := by
      rw [← filter_reverse_range_lt (D₁.colLen j) (D.colLen j) (hcol_le j)]
      refine List.filter_congr fun i hi => ?_
      simp only [List.mem_reverse, List.mem_range] at hi
      have hmemD : (i, j) ∈ D := D.mem_iff_lt_colLen.2 hi
      rw [Function.comp_apply, Bool.eq_iff_iff]
      simp only [natBlt_eq_true, ← D₁.mem_iff_lt_colLen, hmem_D₁]
      exact ⟨fun h => ⟨hmemD, h⟩, fun h => h.2⟩
    rw [hpred]
    refine List.map_congr_left fun i hi => ?_
    simp only [List.mem_reverse, List.mem_range] at hi
    have hmem1 : (i, j) ∈ D₁ := D₁.mem_iff_lt_colLen.2 hi
    exact (if_pos hmem1).symm
  let S : ℕ → ℕ → ℕ := fun i j => if (i, j) ∈ D ∧ (i, j) ∉ D₁ then T i j - m else 0
  have hgt_of_skew : ∀ {i j}, (i, j) ∈ D → (i, j) ∉ D₁ → m < T i j := by
    intro i j hij hn1
    have hnot_lt : ¬ T i j < m := fun h => hn1 (hmem_D₁.2 ⟨hij, h⟩)
    have hne : T i j ≠ m := hne_m hij
    omega
  have hfilt_gt : ((columnWord T).filter (fun x => natBlt (m) (x))).map (· - m) =
      (skewCells D₁ D).map fun p => S p.1 p.2 := by
    rw [columnWord, skewCells, List.filter_flatMap, List.map_flatMap, List.map_flatMap]
    refine List.flatMap_congr fun j _ => ?_
    rw [List.filter_map, List.map_map, List.map_map]
    have hpred : ((List.range (D.colLen j)).reverse.filter
        ((fun x => natBlt (m) (x)) ∘ fun i => T i j)) =
        ((List.range (D.colLen j)).reverse.filter fun i => natBle (D₁.colLen j) (i)) := by
      refine List.filter_congr fun i hi => ?_
      simp only [List.mem_reverse, List.mem_range] at hi
      have hmemD : (i, j) ∈ D := D.mem_iff_lt_colLen.2 hi
      rw [Function.comp_apply, Bool.eq_iff_iff]; simp only [natBlt_eq_true, natBle_eq_true]
      constructor
      · intro hgt
        by_contra hlt
        have h1 : (i, j) ∈ D₁ := D₁.mem_iff_lt_colLen.2 (by omega)
        have := (hmem_D₁.1 h1).2
        omega
      · intro hge
        have hn1 : (i, j) ∉ D₁ := by rw [D₁.mem_iff_lt_colLen]; omega
        exact hgt_of_skew hmemD hn1
    rw [hpred]
    refine List.map_congr_left fun i hi => ?_
    simp only [List.mem_filter, List.mem_reverse, List.mem_range, natBle_eq_true] at hi
    have hmemD : (i, j) ∈ D := D.mem_iff_lt_colLen.2 hi.1
    have hn1 : (i, j) ∉ D₁ := by rw [D₁.mem_iff_lt_colLen]; omega
    simp [S, hmemD, hn1]
  rw [hfilt_lt] at hu
  rw [hfilt_gt] at hv
  refine ⟨D₁, T₁, S, hle, hu, ?_, ?_⟩
  · refine ⟨hle, ?_, ?_, ?_, hv⟩
    · intro i j1 j2 hj hd1 hn1 hd2
      have hn2 : (i, j2) ∉ D₁ := fun h => hn1 (D₁.up_left_mem (le_refl _) (le_of_lt hj) h)
      have := T.row_weak hj hd2
      dsimp only [S]
      rw [if_pos ⟨hd1, hn1⟩, if_pos ⟨hd2, hn2⟩]
      omega
    · intro i1 i2 j hi hd1 hn1 hd2
      have hn2 : (i2, j) ∉ D₁ := fun h => hn1 (D₁.up_left_mem (le_of_lt hi) (le_refl _) h)
      have := T.col_strict hi hd2
      have := hgt_of_skew hd1 hn1
      dsimp only [S]
      rw [if_pos ⟨hd1, hn1⟩, if_pos ⟨hd2, hn2⟩]
      omega
    · intro i j hn; exact if_neg hn
  · intro i j
    by_cases h1 : (i, j) ∈ D₁
    · rw [if_pos h1]; exact (if_pos h1).symm
    · by_cases hd : (i, j) ∈ D
      · have hgt := hgt_of_skew hd h1
        rw [if_neg h1, if_pos hd]
        dsimp only [S]
        rw [if_pos ⟨hd, h1⟩]; omega
      · simp [h1, hd, T.zeros hd]

/-! ## Grassmannian permutations and strand-crossing coordinates -/

private noncomputable def grassPerm (r s : ℕ) (c : Fin r → ℕ) (hc : Monotone c)
    (hcs : ∀ t, c t ≤ s) :
    Equiv.Perm (Fin (r + s)) where
  toFun x :=
    if hx : x.1 < r then
      ⟨x.1 + c ⟨x.1, hx⟩, by have := hcs ⟨x.1, hx⟩; omega⟩
    else
      let q := x.1 - r
      let k := (Finset.univ.filter fun t : Fin r => c t ≤ q).card
      ⟨q + k, by
        have hk : k ≤ r := (Finset.card_le_univ _).trans (by simp)
        omega⟩
  invFun y :=
    if h : ∃ t : Fin r, t.1 + c t = y.1 then
      ⟨(Classical.choose h).1, by have := (Classical.choose h).2; omega⟩
    else
      let k := (Finset.univ.filter fun t : Fin r => t.1 + c t < y.1).card
      ⟨r + (y.1 - k), by
        have hsub : y.1 < k + s := by
          by_cases hk : k < r
          · have hge : y.1 ≤ k + c ⟨k, hk⟩ := by
              by_contra hlt
              have hsub' : (Finset.univ.filter fun t : Fin r => t.1 ≤ k) ⊆
                  (Finset.univ.filter fun t : Fin r => t.1 + c t < y.1) := by
                intro t ht
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
                have hct : c t ≤ c ⟨k, hk⟩ := hc ht
                omega
              have hcard : (Finset.univ.filter fun t : Fin r => t.1 ≤ k).card = k + 1 := by
                have heq : (Finset.univ.filter fun t : Fin r => t.1 ≤ k) =
                    insert ⟨k, hk⟩ (Finset.univ.filter fun t : Fin r => t < ⟨k, hk⟩) := by
                  ext t
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                    Fin.ext_iff, ← Fin.val_fin_lt]
                  omega
                rw [heq, Finset.card_insert_of_notMem (by simp), ← fin_val_eq_card_lt ⟨k, hk⟩]
              have := Finset.card_le_card hsub'
              omega
            have hne : k + c ⟨k, hk⟩ ≠ y.1 := fun he => h ⟨⟨k, hk⟩, he⟩
            have := hcs ⟨k, hk⟩
            omega
          · have hkr : k = r := by
              have : k ≤ r := (Finset.card_le_univ _).trans (by simp)
              omega
            omega
        have hk_le : k ≤ y.1 := by
          by_cases h0 : k = 0
          · omega
          · have hpos : 0 < k := Nat.pos_of_ne_zero h0
            have hsub' : (Finset.univ.filter fun t : Fin r => t.1 + c t < y.1) ⊆
                (Finset.univ.filter fun t : Fin r => t.1 < y.1) :=
              fun t ht => by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢; omega
            have hcard : (Finset.univ.filter fun t : Fin r => t.1 < y.1).card ≤ y.1 := by
              calc (Finset.univ.filter fun t : Fin r => t.1 < y.1).card
                  ≤ (Finset.range y.1).card := by
                    refine Finset.card_le_card_of_injOn Fin.val (fun t ht =>
                        Finset.mem_range.2 (Finset.mem_filter.1 ht).2)
                      (fun _ _ _ _ he => Fin.ext he)
                _ = y.1 := Finset.card_range y.1
            exact (Finset.card_le_card hsub').trans hcard
        omega⟩
  left_inv x := by
    ext
    by_cases hx : x.1 < r
    · have hex : ∃ t : Fin r, t.1 + c t = x.1 + c ⟨x.1, hx⟩ := ⟨⟨x.1, hx⟩, rfl⟩
      simp only [hx, ↓reduceDIte, hex]
      have hch := Classical.choose_spec hex
      set t := Classical.choose hex
      rcases lt_trichotomy t.1 x.1 with hlt | heq | hgt
      · have : c t ≤ c ⟨x.1, hx⟩ := hc (le_of_lt hlt); omega
      · exact heq
      · have : c ⟨x.1, hx⟩ ≤ c t := hc (le_of_lt hgt); omega
    · set q := x.1 - r
      set k := (Finset.univ.filter fun t : Fin r => c t ≤ q).card
      have hset : ∀ t : Fin r, c t ≤ q ↔ t.1 < k := by
        intro t
        constructor
        · intro hct
          have hsub : (Finset.univ.filter fun u : Fin r => u.1 ≤ t.1) ⊆
              (Finset.univ.filter fun u : Fin r => c u ≤ q) := by
            intro u hu
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
            exact (hc hu).trans hct
          have hcard : (Finset.univ.filter fun u : Fin r => u.1 ≤ t.1).card = t.1 + 1 := by
            have heq : (Finset.univ.filter fun u : Fin r => u.1 ≤ t.1) =
                insert t (Finset.univ.filter fun u : Fin r => u < t) := by
              ext u
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                Fin.ext_iff, ← Fin.val_fin_lt]
              omega
            rw [heq, Finset.card_insert_of_notMem (by simp), ← fin_val_eq_card_lt t]
          have := Finset.card_le_card hsub
          omega
        · intro hlt
          by_contra hgt
          have hsub : (Finset.univ.filter fun u : Fin r => c u ≤ q) ⊆
              (Finset.univ.filter fun u : Fin r => u < t) := by
            intro u hu
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
            by_contra hge
            have : c t ≤ c u := hc (not_lt.1 hge)
            omega
          have := Finset.card_le_card hsub
          rw [← fin_val_eq_card_lt t] at this
          omega
      have hno : ¬ ∃ t : Fin r, t.1 + c t = q + k := by
        rintro ⟨t, ht⟩
        by_cases htk : t.1 < k
        · have := (hset t).2 htk; omega
        · have : ¬ c t ≤ q := fun h => htk ((hset t).1 h); omega
      have hfeq : (Finset.univ.filter fun t : Fin r => t.1 + c t < q + k) =
          (Finset.univ.filter fun t : Fin r => c t ≤ q) := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hlt
          by_contra hgt
          have hge : k ≤ t.1 := not_lt.1 fun h => hgt ((hset t).2 h)
          omega
        · intro hle
          have := (hset t).1 hle; omega
      simp only [hx, ↓reduceDIte]
      rw [dif_neg hno]
      dsimp only
      rw [hfeq]
      change r + (q + k - k) = x.1
      omega
  right_inv y := by
    ext
    by_cases h : ∃ t : Fin r, t.1 + c t = y.1
    · set t := Classical.choose h
      have ht := Classical.choose_spec h
      dsimp only
      rw [dif_pos h, dif_pos t.2]
      exact ht
    · set k := (Finset.univ.filter fun t : Fin r => t.1 + c t < y.1).card
      have hset : ∀ t : Fin r, t.1 + c t < y.1 ↔ t.1 < k := by
        intro t
        constructor
        · intro hlt
          have hsub : (Finset.univ.filter fun u : Fin r => u.1 ≤ t.1) ⊆
              (Finset.univ.filter fun u : Fin r => u.1 + c u < y.1) := by
            intro u hu
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
            have := hc hu; omega
          have hcard : (Finset.univ.filter fun u : Fin r => u.1 ≤ t.1).card = t.1 + 1 := by
            have heq : (Finset.univ.filter fun u : Fin r => u.1 ≤ t.1) =
                insert t (Finset.univ.filter fun u : Fin r => u < t) := by
              ext u
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                Fin.ext_iff, ← Fin.val_fin_lt]; omega
            rw [heq, Finset.card_insert_of_notMem (by simp), ← fin_val_eq_card_lt t]
          have := Finset.card_le_card hsub; omega
        · intro hlt
          by_contra hge
          have hsub : (Finset.univ.filter fun u : Fin r => u.1 + c u < y.1) ⊆
              (Finset.univ.filter fun u : Fin r => u < t) := by
            intro u hu
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
            by_contra hle
            have := hc (not_lt.1 hle); omega
          have := Finset.card_le_card hsub
          rw [← fin_val_eq_card_lt t] at this; omega
      have hk_le : k ≤ y.1 := by
        by_cases hk0 : k = 0
        · omega
        · have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
          have hkr : k - 1 < r := by
            have : k ≤ r := (Finset.card_le_univ _).trans (by simp); omega
          have := (hset ⟨k - 1, hkr⟩).2 (by dsimp; omega)
          dsimp at this; omega
      set q := y.1 - k
      have hfeq : (Finset.univ.filter fun t : Fin r => c t ≤ q) =
          (Finset.univ.filter fun t : Fin r => t.1 + c t < y.1) := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hle
          by_contra hge
          have htk : k ≤ t.1 := not_lt.1 fun hlt => hge ((hset t).2 hlt)
          let tk : Fin r := ⟨k, lt_of_le_of_lt htk t.2⟩
          have hck : c tk ≤ y.1 - k := le_trans (hc (Fin.le_def.2 htk)) hle
          have hne : k + c tk ≠ y.1 := fun he => h ⟨tk, he⟩
          have hlt' : tk.1 + c tk < y.1 := show k + c tk < y.1 by omega
          exact lt_irrefl k ((hset tk).1 hlt')
        · intro hlt
          have htk : t.1 < k := (hset t).1 hlt
          let tk : Fin r := ⟨k - 1, by
            have : k ≤ r := (Finset.card_le_univ _).trans (by simp); omega⟩
          have hck : c t ≤ c tk := hc (Fin.le_def.2 (show t.1 ≤ k - 1 by omega))
          have hlt' : k - 1 + c tk < y.1 := (hset tk).2 (show k - 1 < k by omega)
          change c t ≤ y.1 - k; omega
      have hnot : ¬ r + q < r := by omega
      have hsub : r + q - r = q := by omega
      dsimp only
      rw [dif_neg h, dif_neg hnot]
      dsimp only
      rw [hsub, hfeq]
      dsimp only [q]; omega

private lemma mem_invSet_grassPerm {r s : ℕ} {c : Fin r → ℕ} {hc : Monotone c}
    {hcs : ∀ t, c t ≤ s} {x y : Fin (r + s)} :
    (x, y) ∈ invSet (grassPerm r s c hc hcs) ↔
      ∃ hx : x.1 < r, r ≤ y.1 ∧ y.1 - r < c ⟨x.1, hx⟩ := by
  set u := grassPerm r s c hc hcs
  have hlow : ∀ q < s, ∀ t : Fin r,
      q + (Finset.univ.filter fun z : Fin r => c z ≤ q).card < t.1 + c t ↔ q < c t := by
    intro q _ t
    set k := (Finset.univ.filter fun z : Fin r => c z ≤ q).card
    constructor
    · intro hlt
      by_contra hge
      have hsub : (Finset.univ.filter fun z : Fin r => z.1 ≤ t.1) ⊆
          (Finset.univ.filter fun z : Fin r => c z ≤ q) := fun z hz => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
        exact (hc hz).trans (by omega)
      have hcard : (Finset.univ.filter fun z : Fin r => z.1 ≤ t.1).card = t.1 + 1 := by
        have heq : (Finset.univ.filter fun z : Fin r => z.1 ≤ t.1) =
            insert t (Finset.univ.filter fun z : Fin r => z < t) := by
          ext z; simp [Fin.ext_iff, ← Fin.val_fin_lt]; omega
        rw [heq, Finset.card_insert_of_notMem (by simp), ← fin_val_eq_card_lt t]
      have := Finset.card_le_card hsub; omega
    · intro hlt
      have hsub : (Finset.univ.filter fun z : Fin r => c z ≤ q) ⊆
          (Finset.univ.filter fun z : Fin r => z < t) := fun z hz => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
        by_contra hge
        have := hc (not_lt.1 hge); omega
      have := Finset.card_le_card hsub
      rw [← fin_val_eq_card_lt t] at this; omega
  rw [mem_invSet]
  constructor
  · rintro ⟨hxy, huy⟩
    simp only [← Fin.val_fin_lt] at hxy huy
    by_cases hx : x.1 < r
    · by_cases hy : y.1 < r
      · have hux : (u x).1 = x.1 + c ⟨x.1, hx⟩ := by simp [u, grassPerm, hx]
        have huy' : (u y).1 = y.1 + c ⟨y.1, hy⟩ := by simp [u, grassPerm, hy]
        have : c ⟨x.1, hx⟩ ≤ c ⟨y.1, hy⟩ := hc (le_of_lt hxy)
        omega
      · refine ⟨hx, by omega, ?_⟩
        have hux : (u x).1 = x.1 + c ⟨x.1, hx⟩ := by simp [u, grassPerm, hx]
        have huy' : (u y).1 = (y.1 - r) +
            (Finset.univ.filter fun z : Fin r => c z ≤ y.1 - r).card := by
          simp [u, grassPerm, hy]
        rw [hux, huy'] at huy
        exact (hlow (y.1 - r) (by omega) ⟨x.1, hx⟩).1 huy
    · have hy : ¬ y.1 < r := by omega
      have hux : (u x).1 = (x.1 - r) +
          (Finset.univ.filter fun z : Fin r => c z ≤ x.1 - r).card := by
        simp [u, grassPerm, hx]
      have huy' : (u y).1 = (y.1 - r) +
          (Finset.univ.filter fun z : Fin r => c z ≤ y.1 - r).card := by
        simp [u, grassPerm, hy]
      have hsub : (Finset.univ.filter fun z : Fin r => c z ≤ x.1 - r) ⊆
          (Finset.univ.filter fun z : Fin r => c z ≤ y.1 - r) := fun z hz => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢; omega
      have := Finset.card_le_card hsub; omega
  · rintro ⟨hx, hy, hq⟩
    have hny : ¬ y.1 < r := by omega
    refine ⟨by simp [← Fin.val_fin_lt]; omega, ?_⟩
    simp only [← Fin.val_fin_lt]
    have hux : (u x).1 = x.1 + c ⟨x.1, hx⟩ := by simp [u, grassPerm, hx]
    have huy' : (u y).1 = (y.1 - r) +
        (Finset.univ.filter fun z : Fin r => c z ≤ y.1 - r).card := by
      simp [u, grassPerm, hny]
    rw [hux, huy']
    exact (hlow (y.1 - r) (by omega) ⟨x.1, hx⟩).2 hq

private def grassCells {r : ℕ} (c : Fin r → ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range r).biUnion fun t =>
    if ht : t < r then (Finset.range (c ⟨t, ht⟩)).map
      ⟨fun q => (t, q), fun _ _ h => (Prod.mk.inj h).2⟩
    else ∅

private lemma mem_grassCells {r : ℕ} {c : Fin r → ℕ} {t q : ℕ} :
    (t, q) ∈ grassCells c ↔ ∃ ht : t < r, q < c ⟨t, ht⟩ := by
  simp only [grassCells, Finset.mem_biUnion, Finset.mem_range]
  constructor
  · rintro ⟨t', ht', hm⟩
    simp only [ht', ↓reduceDIte, Finset.mem_map, Finset.mem_range] at hm
    rcases hm with ⟨q', hq', he⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact ⟨ht', hq'⟩
  · rintro ⟨ht, hq⟩
    refine ⟨t, ht, ?_⟩
    simp only [ht, ↓reduceDIte, Finset.mem_map, Finset.mem_range]
    exact ⟨q, hq, rfl⟩

private lemma inversionCount_grassPerm (r s : ℕ) (c : Fin r → ℕ) (hc : Monotone c)
    (hcs : ∀ t, c t ≤ s) :
    inversionCount (grassPerm r s c hc hcs) = (grassCells c).card := by
  rw [← card_invSet]
  refine Finset.card_bij (fun p _ => (p.1.1, p.2.1 - r))
    (fun p hp => by
      obtain ⟨hx, _, hq⟩ := mem_invSet_grassPerm.1 hp
      exact mem_grassCells.2 ⟨hx, hq⟩)
    (fun p1 h1 p2 h2 heq => by
      obtain ⟨_, hy1, _⟩ := mem_invSet_grassPerm.1 h1
      obtain ⟨_, hy2, _⟩ := mem_invSet_grassPerm.1 h2
      obtain ⟨he1, he2⟩ := Prod.mk.inj heq
      have he2' : p1.2.1 - r = p2.2.1 - r := he2
      exact Prod.ext (Fin.ext he1) (Fin.ext (by omega)))
    (fun p htq => by
      rcases p with ⟨t, q⟩
      obtain ⟨ht, hq⟩ := mem_grassCells.1 htq
      have hqs : q < s := lt_of_lt_of_le hq (hcs ⟨t, ht⟩)
      refine ⟨(⟨t, by omega⟩, ⟨r + q, by omega⟩), ?_, by dsimp; congr 1; omega⟩
      refine mem_invSet_grassPerm.2 ⟨ht, by dsimp; omega, ?_⟩
      change r + q - r < c ⟨t, ht⟩; omega)

private lemma card_grassCells {r : ℕ} (c : Fin r → ℕ) :
    (grassCells c).card = Finset.univ.sum c := by
  unfold grassCells
  rw [Finset.card_biUnion]
  · calc (Finset.range r).sum (fun t =>
          (if ht : t < r then (Finset.range (c ⟨t, ht⟩)).map
            ⟨fun q => (t, q), fun _ _ h => (Prod.mk.inj h).2⟩ else ∅).card)
        = (Finset.range r).sum (fun t => if ht : t < r then c ⟨t, ht⟩ else 0) := by
          refine Finset.sum_congr rfl fun t ht => ?_
          have ht' : t < r := Finset.mem_range.1 ht
          simp [ht']
      _ = Finset.univ.sum c := by
          refine Finset.sum_bij (fun t ht => ⟨t, Finset.mem_range.1 ht⟩)
            (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Fin.val h)
            (fun t _ => ⟨t.1, Finset.mem_range.2 t.2, rfl⟩) (fun t ht => ?_)
          simp [Finset.mem_range.1 ht]
  · intro t1 ht1 t2 ht2 hne
    have h1 : t1 < r := Finset.mem_range.1 ht1
    have h2 : t2 < r := Finset.mem_range.1 ht2
    simp only [h1, h2, ↓reduceDIte, Finset.disjoint_left, Finset.mem_map]
    rintro _ ⟨q1, _, rfl⟩ ⟨q2, _, heq⟩
    exact hne (Prod.mk.inj heq).1.symm

private lemma rectPerm_eq_grassPerm (a b : ℕ) :
    rectPerm a b = grassPerm a b (fun _ => b) (fun _ _ _ => le_refl b) (fun _ => le_refl b) := by
  ext x
  by_cases hx : x.1 < a
  · simp [rectPerm, grassPerm, hx]
  · have hnb : ¬ b ≤ x.1 - a := by have := x.2; omega
    simp [rectPerm, grassPerm, hx, hnb]

private def fatHookC (x₁ x₂ y₁ y₂ : ℕ) (t : Fin (x₁ + x₂)) : ℕ :=
  if t.1 < x₁ then y₁ else y₁ + y₂

private lemma fatHookC_mono (x₁ x₂ y₁ y₂ : ℕ) : Monotone (fatHookC x₁ x₂ y₁ y₂) := by
  intro t1 t2 hle
  have : t1.1 ≤ t2.1 := hle
  unfold fatHookC
  split_ifs <;> omega

private lemma fatHookC_le (x₁ x₂ y₁ y₂ : ℕ) (t : Fin (x₁ + x₂)) :
    fatHookC x₁ x₂ y₁ y₂ t ≤ y₁ + y₂ := by
  unfold fatHookC; split_ifs <;> omega

private lemma fatHookPerm_eq_grassPerm (x₁ x₂ y₁ y₂ : ℕ) (x : Fin (x₁ + x₂ + y₁ + y₂)) :
    (fatHookPerm x₁ x₂ y₁ y₂ x).1 =
      (grassPerm (x₁ + x₂) (y₁ + y₂) (fatHookC x₁ x₂ y₁ y₂)
        (fatHookC_mono x₁ x₂ y₁ y₂) (fatHookC_le x₁ x₂ y₁ y₂)
        ⟨x.1, by have := x.2; omega⟩).1 := by
  by_cases h1 : x.1 < x₁
  · have hr : x.1 < x₁ + x₂ := by omega
    simp [fatHookPerm, grassPerm, fatHookC, h1, hr]
  · by_cases h2 : x.1 < x₁ + x₂
    · simp only [fatHookPerm, grassPerm, fatHookC, Equiv.coe_fn_mk, h1, h2,
        ↓reduceDIte, ↓reduceIte]
      omega
    · by_cases h3 : x.1 < x₁ + x₂ + y₁
      · have hfilt : (Finset.univ.filter fun t : Fin (x₁ + x₂) =>
            fatHookC x₁ x₂ y₁ y₂ t ≤ x.1 - (x₁ + x₂)) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro t _; simp only [fatHookC]; split_ifs <;> omega
        simp only [fatHookPerm, grassPerm, Equiv.coe_fn_mk, h1, h2, h3, ↓reduceDIte]
        rw [hfilt, Finset.card_empty, add_zero]
      · have hcard : (Finset.univ.filter fun t : Fin (x₁ + x₂) =>
            fatHookC x₁ x₂ y₁ y₂ t ≤ x.1 - (x₁ + x₂)).card = x₁ := by
          have heq : (Finset.univ.filter fun t : Fin (x₁ + x₂) =>
              fatHookC x₁ x₂ y₁ y₂ t ≤ x.1 - (x₁ + x₂)) =
              (Finset.univ.filter fun t : Fin (x₁ + x₂) => t.1 < x₁) := by
            refine Finset.filter_congr fun t _ => ?_
            simp only [fatHookC]
            split_ifs with ht
            · simp only [ht, iff_true]; omega
            · simp only [ht, iff_false]; have := x.2; omega
          rw [heq]
          refine (Finset.card_bij (fun t _ => t.1)
            (fun t ht => Finset.mem_range.2 (Finset.mem_filter.1 ht).2)
            (fun _ _ _ _ h => Fin.ext h) (fun k hk => ?_)).trans (Finset.card_range x₁)
          have hk' := Finset.mem_range.1 hk
          exact ⟨⟨k, by omega⟩, by simp [hk'], rfl⟩
        simp only [fatHookPerm, grassPerm, Equiv.coe_fn_mk, h1, h2, h3, ↓reduceDIte]
        rw [hcard]; have := x.2; omega

/-- Forward strand-crossing trace of any reduced word of a Grassmannian permutation: steps are in
bijection with `grassCells c`, with step letter `t + q + 1`, decreasing in `q` for fixed `t`, and
increasing in `t` for fixed `q`. -/
private lemma grassPerm_strand_trace {r s : ℕ} (c : Fin r → ℕ) (hc : Monotone c)
    (hcs : ∀ t, c t ≤ s) {word : List ℕ}
    (hred : IsReducedWord (grassPerm r s c hc hcs) word) :
    ∃ τ : Fin word.length → ℕ × ℕ,
      (∀ k, τ k ∈ grassCells c) ∧
      Function.Injective τ ∧
      (∀ p ∈ grassCells c, ∃ k, τ k = p) ∧
      (∀ k : Fin word.length, word[k.1] = (τ k).1 + (τ k).2 + 1) ∧
      (∀ k1 k2 : Fin word.length, (τ k1).1 = (τ k2).1 → (τ k1).2 < (τ k2).2 → k2 < k1) ∧
      (∀ k1 k2 : Fin word.length, (τ k1).2 = (τ k2).2 → (τ k1).1 < (τ k2).1 → k1 < k2) := by
  set u := grassPerm r s c hc hcs
  let suffPerm : ℕ → Equiv.Perm (Fin (r + s)) := fun m =>
    ((word.drop m).map (simpleTransposition (r + s))).prod
  have hstep : ∀ (k : ℕ) (hk : k < word.length),
      let v := suffPerm (k + 1)
      let i := word[k]
      ∃ hi : 0 < i ∧ i < r + s,
        v.symm ⟨i - 1, by omega⟩ < v.symm ⟨i, hi.2⟩ ∧
        invSet (suffPerm k) =
          insert (v.symm ⟨i - 1, by omega⟩, v.symm ⟨i, hi.2⟩) (invSet v) ∧
        (v.symm ⟨i - 1, by omega⟩, v.symm ⟨i, hi.2⟩) ∉ invSet v := by
    have hdrop_red : ∀ m, m ≤ word.length →
        IsReducedWord (suffPerm m) (word.drop m) := by
      intro m hm
      induction m with
      | zero => simpa [suffPerm, hred.2.2] using hred
      | succ m ih =>
        have hlt : m < word.length := by omega
        have hih := ih (le_of_lt hlt)
        have hcons : word.drop m = word[m] :: word.drop (m + 1) := List.drop_eq_getElem_cons hlt
        rw [hcons] at hih
        have hi : 0 < word[m] ∧ word[m] < r + s := hih.2.1 word[m] List.mem_cons_self
        exact ((isReducedWord_cons_iff hi).1 hih).1
    intro k hk
    have hkr := hdrop_red k (le_of_lt hk)
    have hcons : word.drop k = word[k] :: word.drop (k + 1) := List.drop_eq_getElem_cons hk
    have hi : 0 < word[k] ∧ word[k] < r + s := hred.2.1 word[k] (List.getElem_mem hk)
    have hkr' : IsReducedWord (suffPerm k) (word[k] :: word.drop (k + 1)) :=
      hcons ▸ hkr
    obtain ⟨_, hab, hprod⟩ := (isReducedWord_cons_iff hi).1 hkr'
    obtain ⟨hins, hnot⟩ := invSet_mul_left_add hi (suffPerm (k + 1)) hab
    rw [hprod] at hins
    exact ⟨hi, hab, hins, hnot⟩
  let pairAt : Fin word.length → Fin (r + s) × Fin (r + s) := fun k =>
    let hi := (hstep k.1 k.2).choose
    let v := suffPerm (k.1 + 1)
    (v.symm ⟨word[k.1] - 1, by omega⟩, v.symm ⟨word[k.1], hi.2⟩)
  have hinv_eq : ∀ m, m ≤ word.length →
      invSet (suffPerm m) =
        (Finset.univ.filter fun k : Fin word.length => m ≤ k.1).image pairAt := by
    intro m hm
    obtain ⟨d, hd⟩ : ∃ d, word.length - m = d := ⟨_, rfl⟩
    induction d generalizing m with
    | zero =>
      have hm_eq : m = word.length := by omega
      subst hm_eq
      have hfilt : (Finset.univ.filter fun k : Fin word.length => word.length ≤ k.1) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro k _; exact not_le.2 k.2
      rw [hfilt, Finset.image_empty]
      rw [Finset.eq_empty_iff_forall_notMem]
      rintro ⟨x, y⟩ hm
      simp only [suffPerm, List.drop_length, List.map_nil, List.prod_nil, mem_invSet,
        Equiv.Perm.coe_one, id_eq] at hm
      exact lt_asymm hm.1 hm.2
    | succ d ih =>
      have hk : m < word.length := by omega
      have hspec := (hstep m hk).choose_spec
      have hins : invSet (suffPerm m) = insert (pairAt ⟨m, hk⟩) (invSet (suffPerm (m + 1))) :=
        hspec.2.1
      rw [hins, ih (m + 1) (by omega) (by omega)]
      have hfilt : (Finset.univ.filter fun k : Fin word.length => m ≤ k.1) =
          insert ⟨m, hk⟩ (Finset.univ.filter fun k : Fin word.length => m + 1 ≤ k.1) := by
        ext k; simp [Fin.ext_iff]; omega
      rw [hfilt, Finset.image_insert]
  have hmem_inv : ∀ m, m ≤ word.length → ∀ (p : Fin (r + s) × Fin (r + s)),
      p ∈ invSet (suffPerm m) ↔ ∃ k : Fin word.length, m ≤ k.1 ∧ pairAt k = p := by
    intro m hm p
    rw [hinv_eq m hm, Finset.mem_image]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hpair_u : ∀ k : Fin word.length, pairAt k ∈ invSet u := by
    intro k
    have hu_eq : suffPerm 0 = u := by simpa [suffPerm] using hred.2.2
    rw [← hu_eq, hmem_inv 0 (Nat.zero_le _)]
    exact ⟨k, Nat.zero_le _, rfl⟩
  have hsub_u : ∀ m, m ≤ word.length → invSet (suffPerm m) ⊆ invSet u := by
    intro m hm p hp
    obtain ⟨k, _, rfl⟩ := (hmem_inv m hm p).1 hp
    exact hpair_u k
  have hpair_inj : Function.Injective pairAt := by
    intro k1 k2 heq
    rcases lt_trichotomy k1 k2 with hlt | h | hgt
    · have hnot := (hstep k1.1 k1.2).choose_spec.2.2
      have hmem : pairAt k1 ∈ invSet (suffPerm (k1.1 + 1)) :=
        (hmem_inv (k1.1 + 1) (by omega) _).2 ⟨k2, by have : k1.1 < k2.1 := hlt; omega, heq.symm⟩
      exact absurd hmem hnot
    · exact h
    · have hnot := (hstep k2.1 k2.2).choose_spec.2.2
      have hmem : pairAt k2 ∈ invSet (suffPerm (k2.1 + 1)) :=
        (hmem_inv (k2.1 + 1) (by omega) _).2 ⟨k1, by have : k2.1 < k1.1 := hgt; omega, heq⟩
      exact absurd hmem hnot
  let τ : Fin word.length → ℕ × ℕ := fun k => ((pairAt k).1.1, (pairAt k).2.1 - r)
  have hτ_mem : ∀ k, τ k ∈ grassCells c := fun k => by
    obtain ⟨hx, _, hq⟩ := mem_invSet_grassPerm.1 (hpair_u k)
    exact mem_grassCells.2 ⟨hx, hq⟩
  have hpr : ∀ k, (pairAt k).1.1 < r ∧ r ≤ (pairAt k).2.1 := fun k => by
    obtain ⟨hx, hy, _⟩ := mem_invSet_grassPerm.1 (hpair_u k); exact ⟨hx, hy⟩
  have hτ_inj : Function.Injective τ := fun k1 k2 heq => by
    apply hpair_inj
    have hy1 := (hpr k1).2; have hy2 := (hpr k2).2
    have h1 : (pairAt k1).1.1 = (pairAt k2).1.1 := (Prod.mk.inj heq).1
    have h2 : (pairAt k1).2.1 - r = (pairAt k2).2.1 - r := (Prod.mk.inj heq).2
    exact Prod.ext (Fin.ext h1) (Fin.ext (by omega))
  have hτ_surj : ∀ p ∈ grassCells c, ∃ k, τ k = p := by
    intro ⟨t, q⟩ hp
    obtain ⟨ht, hq⟩ := mem_grassCells.1 hp
    have hqs : q < s := lt_of_lt_of_le hq (hcs ⟨t, ht⟩)
    have hmu : ((⟨t, by omega⟩ : Fin (r + s)), ⟨r + q, by omega⟩) ∈ invSet u :=
      mem_invSet_grassPerm.2 ⟨ht, by dsimp; omega, by change r + q - r < c ⟨t, ht⟩; omega⟩
    have hu_eq : suffPerm 0 = u := by simpa [suffPerm] using hred.2.2
    rw [← hu_eq, hmem_inv 0 (Nat.zero_le _)] at hmu
    obtain ⟨k, _, hk⟩ := hmu
    refine ⟨k, ?_⟩
    simp only [τ, hk, Prod.mk.injEq, true_and]; omega
  have hsame_t : ∀ k1 k2 : Fin word.length,
      (τ k1).1 = (τ k2).1 → (τ k1).2 < (τ k2).2 → k2 < k1 := by
    intro k1 k2 ht hq
    by_contra hge
    have hle : k1.1 ≤ k2.1 := by simp [← Fin.val_fin_lt] at hge; omega
    have hne : k1 ≠ k2 := fun h => by rw [h] at hq; exact lt_irrefl _ hq
    have hklt : k1.1 + 1 ≤ k2.1 := by have : k1.1 ≠ k2.1 := fun h => hne (Fin.ext h); omega
    set v := suffPerm (k1.1 + 1)
    have hi := (hstep k1.1 k1.2).choose
    have hx_eq : (pairAt k1).1 = (pairAt k2).1 := Fin.ext ht
    obtain ⟨_, hy1, _⟩ := mem_invSet_grassPerm.1 (hpair_u k1)
    obtain ⟨_, hy2, _⟩ := mem_invSet_grassPerm.1 (hpair_u k2)
    have hmem2 : pairAt k2 ∈ invSet v := (hmem_inv _ (by omega) _).2 ⟨k2, hklt, rfl⟩
    have hvy2 : v (pairAt k2).2 < v (pairAt k1).1 := by
      have := (mem_invSet.1 hmem2).2; rwa [← hx_eq] at this
    have hvx1 : v (pairAt k1).1 = ⟨word[k1.1] - 1, by omega⟩ := v.apply_symm_apply _
    have hvy1 : v (pairAt k1).2 = ⟨word[k1.1], hi.2⟩ := v.apply_symm_apply _
    have hy12 : (pairAt k1).2 < (pairAt k2).2 := by
      have hq' : (pairAt k1).2.1 - r < (pairAt k2).2.1 - r := hq
      rw [← Fin.val_fin_lt]; omega
    have hinv12 : ((pairAt k1).2, (pairAt k2).2) ∈ invSet v := by
      refine mem_invSet.2 ⟨hy12, ?_⟩
      have hvy2' : (v (pairAt k2).2).1 < word[k1.1] - 1 := by
        have : (v (pairAt k2).2).1 < (v (pairAt k1).1).1 := hvy2; rwa [hvx1] at this
      rw [← Fin.val_fin_lt, hvy1]; change (v (pairAt k2).2).1 < word[k1.1]; omega
    obtain ⟨hx', _, _⟩ := mem_invSet_grassPerm.1 (hsub_u _ (by omega) hinv12)
    exact absurd hx' (not_lt.2 hy1)
  have hsame_q : ∀ k1 k2 : Fin word.length,
      (τ k1).2 = (τ k2).2 → (τ k1).1 < (τ k2).1 → k1 < k2 := by
    intro k1 k2 hq ht
    have hy_eq : (pairAt k1).2 = (pairAt k2).2 := by
      have := (hpr k1).2; have := (hpr k2).2
      have hq' : (pairAt k1).2.1 - r = (pairAt k2).2.1 - r := hq
      exact Fin.ext (by omega)
    set v := suffPerm (k1.1 + 1)
    have hi := (hstep k1.1 k1.2).choose
    have hx2 : (pairAt k2).1.1 < r := (hpr k2).1
    have hy1 : r ≤ (pairAt k1).2.1 := (hpr k1).2
    have hx12 : (pairAt k1).1 < (pairAt k2).1 := ht
    have hnot12 : ((pairAt k1).1, (pairAt k2).1) ∉ invSet v := fun hm => by
      have hr2 : r ≤ (pairAt k2).1.1 := (mem_invSet_grassPerm.1 (hsub_u _ (by omega) hm)).2.1
      omega
    have hvx1 : v (pairAt k1).1 = ⟨word[k1.1] - 1, by omega⟩ := v.apply_symm_apply _
    have hvy1 : v (pairAt k1).2 = ⟨word[k1.1], hi.2⟩ := v.apply_symm_apply _
    have hv12 : v (pairAt k1).1 < v (pairAt k2).1 := by
      have hne : v (pairAt k1).1 ≠ v (pairAt k2).1 := fun h =>
        (ne_of_lt hx12) (v.injective h)
      exact lt_of_le_of_ne (not_lt.1 fun hlt => hnot12 (mem_invSet.2 ⟨hx12, hlt⟩)) hne
    have hne2 : v (pairAt k2).1 ≠ v (pairAt k1).2 := fun h => by
      have : (pairAt k2).1.1 = (pairAt k1).2.1 := congrArg Fin.val (v.injective h)
      omega
    have hmem2 : pairAt k2 ∈ invSet v := by
      rw [mem_invSet, ← hy_eq]
      refine ⟨by rw [← Fin.val_fin_lt]; omega, ?_⟩
      have hne_val : (v (pairAt k2).1).1 ≠ word[k1.1] :=
        fun h => hne2 (Fin.ext (by rw [hvy1]; exact h))
      have hv12' : word[k1.1] - 1 < (v (pairAt k2).1).1 := by
        have : (v (pairAt k1).1).1 < (v (pairAt k2).1).1 := hv12
        rwa [hvx1] at this
      rw [← Fin.val_fin_lt, hvy1]; change word[k1.1] < (v (pairAt k2).1).1; omega
    obtain ⟨k', hk', heq'⟩ := (hmem_inv _ (by omega) _).1 hmem2
    have hkk : k' = k2 := hpair_inj heq'
    subst hkk
    rw [← Fin.val_fin_lt]; omega
  have hword : ∀ k : Fin word.length, word[k.1] = (τ k).1 + (τ k).2 + 1 := by
    intro k
    set v := suffPerm (k.1 + 1)
    have hi := (hstep k.1 k.2).choose
    set x := (pairAt k).1
    obtain ⟨hx, hy, hqk⟩ := mem_invSet_grassPerm.1 (hpair_u k)
    have hx' : x.1 < r := hx
    have hvx : (v x).1 = word[k.1] - 1 := by
      have : v x = ⟨word[k.1] - 1, by omega⟩ := v.apply_symm_apply _
      rw [this]
    have hcalc := perm_val_eq_inv_cards v x
    rw [hvx] at hcalc
    have hc1 : (Finset.univ.filter fun z : Fin (r + s) =>
        z < x ∧ (z, x) ∉ invSet v).card = x.1 := by
      have heq : (Finset.univ.filter fun z : Fin (r + s) => z < x ∧ (z, x) ∉ invSet v) =
          (Finset.univ.filter fun z : Fin (r + s) => z < x) := by
        ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_left_iff_imp]
        intro _ hm
        obtain ⟨_, hrx, _⟩ := mem_invSet_grassPerm.1 (hsub_u _ (by omega) hm)
        have hrx' : r ≤ x.1 := hrx; omega
      rw [heq, ← fin_val_eq_card_lt x]
    have hc2 : (Finset.univ.filter fun z : Fin (r + s) => x < z ∧ (x, z) ∈ invSet v).card =
        (pairAt k).2.1 - r := by
      refine (Finset.card_bij (fun z _ => z.1 - r) (fun z hz => ?_)
        (fun z1 hz1 z2 hz2 he => ?_) (fun q' hq' => ?_)).trans
        (Finset.card_range ((pairAt k).2.1 - r))
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
        obtain ⟨k', hk', heq'⟩ := (hmem_inv _ (by omega) _).1 hz.2
        apply Finset.mem_range.2
        by_contra hge
        have hpk2 : (pairAt k').2 = z := (Prod.mk.inj heq').2
        have hpk1 : (pairAt k').1 = x := (Prod.mk.inj heq').1
        have hteq : (τ k).1 = (τ k').1 := by change x.1 = (pairAt k').1.1; rw [hpk1]
        have hlt_or : (τ k).2 = (τ k').2 ∨ (τ k).2 < (τ k').2 := by
          change (pairAt k).2.1 - r = (pairAt k').2.1 - r ∨
            (pairAt k).2.1 - r < (pairAt k').2.1 - r
          rw [hpk2]; omega
        rcases hlt_or with heq_q | hlt_q
        · have : k = k' := hτ_inj (Prod.ext hteq heq_q)
          subst this; omega
        · have : k' < k := hsame_t k k' hteq hlt_q
          rw [← Fin.val_fin_lt] at this; omega
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz1 hz2
        have hr1 : r ≤ z1.1 := (mem_invSet_grassPerm.1 (hsub_u _ (by omega) hz1.2)).2.1
        have hr2 : r ≤ z2.1 := (mem_invSet_grassPerm.1 (hsub_u _ (by omega) hz2.2)).2.1
        have he' : z1.1 - r = z2.1 - r := he; exact Fin.ext (by omega)
      · have hqlt : q' < (pairAt k).2.1 - r := Finset.mem_range.1 hq'
        have hmem_gc : (x.1, q') ∈ grassCells c := mem_grassCells.2 ⟨hx, lt_trans hqlt hqk⟩
        obtain ⟨k', hk'⟩ := hτ_surj (x.1, q') hmem_gc
        have h1 : (τ k').1 = x.1 := (Prod.mk.inj hk').1
        have h2 : (τ k').2 = q' := (Prod.mk.inj hk').2
        have hlt_k : k < k' := hsame_t k' k h1 (by rw [h2]; exact hqlt)
        have hqs : q' < s := lt_of_lt_of_le (lt_trans hqlt hqk) (hcs ⟨x.1, hx⟩)
        have hpk' : pairAt k' = (x, ⟨r + q', by omega⟩) := by
          have hy' : r ≤ (pairAt k').2.1 := (hpr k').2
          have h2' : (pairAt k').2.1 - r = q' := h2
          exact Prod.ext (Fin.ext h1) (Fin.ext (by change (pairAt k').2.1 = r + q'; omega))
        refine ⟨⟨r + q', by omega⟩, ?_, by dsimp; omega⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨by rw [← Fin.val_fin_lt]; change x.1 < r + q'; omega, ?_⟩
        exact (hmem_inv _ (by omega) _).2 ⟨k', by rw [← Fin.val_fin_lt] at hlt_k; omega, hpk'⟩
    rw [hc1, hc2] at hcalc
    have hpos : 0 < word[k.1] := hi.1
    change word[k.1] = x.1 + ((pairAt k).2.1 - r) + 1; omega
  exact ⟨τ, hτ_mem, hτ_inj, hτ_surj, hword, hsame_t, hsame_q⟩

/-- Converse strand-crossing criterion: any word indexed by a bijection with `grassCells c` obeying
the two strand precedence rules is a reduced word for `grassPerm r s c hc hcs`. -/
private lemma grassPerm_isReducedWord_of_trace {r s : ℕ} (c : Fin r → ℕ) (hc : Monotone c)
    (hcs : ∀ t, c t ≤ s) {word : List ℕ} (τ : Fin word.length → ℕ × ℕ)
    (hmem : ∀ k, τ k ∈ grassCells c)
    (hinj : Function.Injective τ)
    (hsurj : ∀ p ∈ grassCells c, ∃ k, τ k = p)
    (hword : ∀ k : Fin word.length, word[k.1] = (τ k).1 + (τ k).2 + 1)
    (hsame_t : ∀ k1 k2 : Fin word.length, (τ k1).1 = (τ k2).1 → (τ k1).2 < (τ k2).2 → k2 < k1)
    (hsame_q : ∀ k1 k2 : Fin word.length, (τ k1).2 = (τ k2).2 → (τ k1).1 < (τ k2).1 → k1 < k2) :
    IsReducedWord (grassPerm r s c hc hcs) word := by
  have hlen : word.length = inversionCount (grassPerm r s c hc hcs) := by
    rw [inversionCount_grassPerm]
    refine (Finset.card_fin word.length).symm.trans
      (Finset.card_bij (fun k _ => τ k) (fun k _ => hmem k)
        (fun _ _ _ _ h => hinj h) fun p hp => ?_)
    obtain ⟨k, rfl⟩ := hsurj p hp
    exact ⟨k, Finset.mem_univ k, rfl⟩
  have hbounds : ∀ k : Fin word.length, 0 < word[k.1] ∧ word[k.1] < r + s := fun k => by
    obtain ⟨ht, hq⟩ := mem_grassCells.1 (hmem k)
    have := hcs ⟨(τ k).1, ht⟩
    rw [hword k]; omega
  let pairOf : Fin word.length → Fin (r + s) × Fin (r + s) := fun k =>
    have hgc := mem_grassCells.1 (hmem k)
    have ht : (τ k).1 < r := hgc.1
    have hqs : (τ k).2 < s := lt_of_lt_of_le hgc.2 (hcs ⟨(τ k).1, ht⟩)
    (⟨(τ k).1, by omega⟩, ⟨r + (τ k).2, by omega⟩)
  have hsuff : ∀ m (hm : m ≤ word.length),
      invSet ((word.drop m).map (simpleTransposition (r + s))).prod =
        (Finset.univ.filter fun k : Fin word.length => m ≤ k.1).image pairOf := by
    intro m hm
    obtain ⟨d, hd⟩ : ∃ d, word.length - m = d := ⟨_, rfl⟩
    induction d generalizing m with
    | zero =>
      have hm_eq : m = word.length := by omega
      subst hm_eq
      have hfilt : (Finset.univ.filter fun k : Fin word.length => word.length ≤ k.1) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro k _; exact not_le.2 k.2
      rw [hfilt, Finset.image_empty, List.drop_length]
      rw [Finset.eq_empty_iff_forall_notMem]
      rintro ⟨x, y⟩ hm
      simp only [List.map_nil, List.prod_nil, mem_invSet, Equiv.Perm.coe_one, id_eq] at hm
      exact lt_asymm hm.1 hm.2
    | succ d ih =>
      have hmk : m < word.length := by omega
      set km : Fin word.length := ⟨m, hmk⟩
      set v := ((word.drop (m + 1)).map (simpleTransposition (r + s))).prod
      have hih : invSet v =
          (Finset.univ.filter fun k : Fin word.length => m + 1 ≤ k.1).image pairOf :=
        ih (m + 1) (by omega) (by omega)
      have hmv : ∀ p, p ∈ invSet v ↔ ∃ k : Fin word.length, m + 1 ≤ k.1 ∧ pairOf k = p := by
        intro p; rw [hih, Finset.mem_image]; simp
      obtain ⟨ht, hq⟩ := mem_grassCells.1 (hmem km)
      have hqs : (τ km).2 < s := lt_of_lt_of_le hq (hcs ⟨(τ km).1, ht⟩)
      set a : Fin (r + s) := ⟨(τ km).1, by omega⟩
      set b : Fin (r + s) := ⟨r + (τ km).2, by omega⟩
      have hva : (v a).1 = (τ km).1 + (τ km).2 := by
        rw [perm_val_eq_inv_cards v a]
        have h1 : (Finset.univ.filter fun z : Fin (r + s) => z < a ∧ (z, a) ∉ invSet v).card =
            (τ km).1 := by
          have heq : (Finset.univ.filter fun z : Fin (r + s) => z < a ∧ (z, a) ∉ invSet v) =
              (Finset.univ.filter fun z : Fin (r + s) => z < a) := by
            ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_left_iff_imp]
            intro _ hm'
            obtain ⟨k', _, hk'⟩ := (hmv _).1 hm'
            have : r + (τ k').2 = (τ km).1 := congrArg (fun p => p.2.1) hk'
            omega
          rw [heq, ← fin_val_eq_card_lt a]
        have h2 : (Finset.univ.filter fun z : Fin (r + s) => a < z ∧ (a, z) ∈ invSet v).card =
            (τ km).2 := by
          refine (Finset.card_bij (fun z _ => z.1 - r) (fun z hz => ?_)
            (fun z1 hz1 z2 hz2 he => ?_) (fun q' hq' => ?_)).trans (Finset.card_range (τ km).2)
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
            obtain ⟨k', hk', hk'eq⟩ := (hmv _).1 hz.2
            have ht' : (τ k').1 = (τ km).1 := congrArg (fun p => p.1.1) hk'eq
            have hz' : z.1 = r + (τ k').2 := (congrArg (fun p => p.2.1) hk'eq).symm
            rw [Finset.mem_range, hz']
            have hsub : r + (τ k').2 - r = (τ k').2 := by omega
            rw [hsub]
            by_contra hge
            rcases eq_or_lt_of_le (not_lt.1 hge) with heq' | hlt'
            · have : km = k' := hinj (Prod.ext ht'.symm heq')
              have : m = k'.1 := congrArg Fin.val this; omega
            · have : k' < km := hsame_t km k' ht'.symm hlt'
              simp only [← Fin.val_fin_lt, km] at this; omega
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz1 hz2
            obtain ⟨k1, _, h1'⟩ := (hmv _).1 hz1.2
            obtain ⟨k2, _, h2'⟩ := (hmv _).1 hz2.2
            have : r + (τ k1).2 = z1.1 := congrArg (fun p => p.2.1) h1'
            have : r + (τ k2).2 = z2.1 := congrArg (fun p => p.2.1) h2'
            have he' : z1.1 - r = z2.1 - r := he; exact Fin.ext (by omega)
          · have hqlt : q' < (τ km).2 := Finset.mem_range.1 hq'
            obtain ⟨k', hk'⟩ := hsurj ((τ km).1, q') (mem_grassCells.2 ⟨ht, lt_trans hqlt hq⟩)
            have h1' : (τ k').1 = (τ km).1 := (Prod.mk.inj hk').1
            have h2' : (τ k').2 = q' := (Prod.mk.inj hk').2
            have hlt_k : km < k' := hsame_t k' km h1' (by rw [h2']; exact hqlt)
            have hqs' : q' < s := lt_of_lt_of_le (lt_trans hqlt hq) (hcs ⟨(τ km).1, ht⟩)
            refine ⟨⟨r + q', by omega⟩, ?_, by dsimp; omega⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨by rw [← Fin.val_fin_lt]; change (τ km).1 < r + q'; omega,
              (hmv _).2 ⟨k', ?_, ?_⟩⟩
            · rw [← Fin.val_fin_lt] at hlt_k; change m < k'.1 at hlt_k; omega
            · exact Prod.ext (Fin.ext h1')
                (Fin.ext (by change r + (τ k').2 = r + q'; omega))
        rw [h1, h2]
      have hvb : (v b).1 = (τ km).1 + (τ km).2 + 1 := by
        rw [perm_val_eq_inv_cards v b]
        have h2 : (Finset.univ.filter fun z : Fin (r + s) =>
            b < z ∧ (b, z) ∈ invSet v).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro z _ ⟨_, hm'⟩
          obtain ⟨k', _, hk'⟩ := (hmv _).1 hm'
          have h1' : (τ k').1 = r + (τ km).2 := congrArg (fun p => p.1.1) hk'
          have h2' : (τ k').1 < r := (mem_grassCells.1 (hmem k')).1
          omega
        have h1 : (Finset.univ.filter fun z : Fin (r + s) => z < b ∧ (z, b) ∉ invSet v).card =
            ((τ km).1 + 1) + (τ km).2 := by
          set f1 := Finset.univ.filter fun z : Fin (r + s) => z.1 ≤ (τ km).1
          set f2 := Finset.univ.filter fun z : Fin (r + s) => r ≤ z.1 ∧ z.1 < r + (τ km).2
          have heq : (Finset.univ.filter fun z : Fin (r + s) => z < b ∧ (z, b) ∉ invSet v) =
              f1 ∪ f2 := by
            ext z
            simp only [f1, f2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
              ← Fin.val_fin_lt, b]
            constructor
            · rintro ⟨hzb, hnot⟩
              by_cases hzr : z.1 < r
              · left
                by_contra hgt
                have hlt_t : (τ km).1 < z.1 := by omega
                have hcz : (τ km).2 < c ⟨z.1, hzr⟩ :=
                  lt_of_lt_of_le hq (hc (le_of_lt hlt_t))
                obtain ⟨k', hk'⟩ := hsurj (z.1, (τ km).2) (mem_grassCells.2 ⟨hzr, hcz⟩)
                have h1' : (τ k').1 = z.1 := (Prod.mk.inj hk').1
                have h2' : (τ k').2 = (τ km).2 := (Prod.mk.inj hk').2
                have hlt_k : km < k' := hsame_q km k' h2'.symm (by rw [h1']; exact hlt_t)
                refine hnot ((hmv _).2 ⟨k', ?_, ?_⟩)
                · rw [← Fin.val_fin_lt] at hlt_k; change m < k'.1 at hlt_k; omega
                · exact Prod.ext (Fin.ext h1')
                    (Fin.ext (by change r + (τ k').2 = r + (τ km).2; omega))
              · right; exact ⟨by omega, hzb⟩
            · rintro (hle | ⟨hrz, hlt⟩)
              · refine ⟨by omega, fun hm' => ?_⟩
                obtain ⟨k', hk', hk'eq⟩ := (hmv _).1 hm'
                have ht' : (τ k').1 = z.1 := congrArg (fun p => p.1.1) hk'eq
                have hq' : (τ k').2 = (τ km).2 := by
                  have : r + (τ k').2 = r + (τ km).2 := congrArg (fun p => p.2.1) hk'eq; omega
                rcases eq_or_lt_of_le hle with heq_t | hlt_t
                · have : k' = km := hinj (Prod.ext (ht'.trans heq_t) hq')
                  have : k'.1 = m := congrArg Fin.val this; omega
                · have : k' < km := hsame_q k' km hq' (by omega)
                  simp only [← Fin.val_fin_lt, km] at this; omega
              · refine ⟨hlt, fun hm' => ?_⟩
                obtain ⟨k', _, hk'eq⟩ := (hmv _).1 hm'
                have ht' : (τ k').1 = z.1 := congrArg (fun p => p.1.1) hk'eq
                have : (τ k').1 < r := (mem_grassCells.1 (hmem k')).1
                omega
          have hdisj : Disjoint f1 f2 :=
            Finset.disjoint_filter.2 fun z _ h1' h2' => by omega
          rw [heq, Finset.card_union_of_disjoint hdisj]
          congr 1
          · refine (Finset.card_bij (fun z _ => z.1) (fun z hz => ?_)
              (fun _ _ _ _ he => Fin.ext he) (fun t' ht' => ?_)).trans
              (Finset.card_range ((τ km).1 + 1))
            · simp only [f1, Finset.mem_filter, Finset.mem_univ, true_and] at hz
              exact Finset.mem_range.2 (by omega)
            · have ht'' := Finset.mem_range.1 ht'
              exact ⟨⟨t', by omega⟩, by simp [f1]; omega, rfl⟩
          · refine (Finset.card_bij (fun z _ => z.1 - r) (fun z hz => ?_)
              (fun z1 hz1 z2 hz2 he => ?_) (fun q' hq' => ?_)).trans
              (Finset.card_range (τ km).2)
            · simp only [f2, Finset.mem_filter, Finset.mem_univ, true_and] at hz
              exact Finset.mem_range.2 (by omega)
            · simp only [f2, Finset.mem_filter, Finset.mem_univ, true_and] at hz1 hz2
              exact Fin.ext (by omega)
            · have hq'' := Finset.mem_range.1 hq'
              exact ⟨⟨r + q', by omega⟩, by simp [f2]; omega, by dsimp; omega⟩
        rw [h1, h2]; omega
      have hi : 0 < word[m] ∧ word[m] < r + s := hbounds km
      have hsymm1 : v.symm ⟨word[m] - 1, by omega⟩ = a :=
        v.injective (by
          rw [v.apply_symm_apply]; exact Fin.ext (by dsimp; rw [hva, hword km]; omega))
      have hsymm2 : v.symm ⟨word[m], hi.2⟩ = b :=
        v.injective (by rw [v.apply_symm_apply]; exact Fin.ext (by dsimp; rw [hvb, hword km]))
      have hab : v.symm ⟨word[m] - 1, by omega⟩ < v.symm ⟨word[m], hi.2⟩ := by
        rw [hsymm1, hsymm2]; simp [← Fin.val_fin_lt, a, b]; omega
      have hcons : word.drop m = word[m] :: word.drop (m + 1) := List.drop_eq_getElem_cons hmk
      rw [hcons, List.map_cons, List.prod_cons, (invSet_mul_left_add hi v hab).1,
        hsymm1, hsymm2, hih]
      have hfilt : (Finset.univ.filter fun k : Fin word.length => m ≤ k.1) =
          insert km (Finset.univ.filter fun k : Fin word.length => m + 1 ≤ k.1) := by
        ext k; simp [Fin.ext_iff, km]; omega
      rw [hfilt, Finset.image_insert]
  refine ⟨hlen, fun i hi => ?_, ?_⟩
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hi
    exact hbounds ⟨k, hk⟩
  · apply perm_eq_of_invSet_eq
    have h0 := hsuff 0 (Nat.zero_le _)
    simp only [List.drop_zero] at h0
    rw [h0]
    ext ⟨x, y⟩
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Nat.zero_le, mem_invSet_grassPerm]
    constructor
    · rintro ⟨k, hke⟩
      obtain ⟨ht, hq⟩ := mem_grassCells.1 (hmem k)
      have hx : x.1 = (τ k).1 := (congrArg (fun p => p.1.1) hke).symm
      have hy : y.1 = r + (τ k).2 := (congrArg (fun p => p.2.1) hke).symm
      refine ⟨by omega, by omega, ?_⟩
      have heq_t : (⟨x.1, by omega⟩ : Fin r) = ⟨(τ k).1, ht⟩ := Fin.ext hx
      rw [heq_t]; omega
    · rintro ⟨hx, hy, hq⟩
      obtain ⟨k, hk⟩ := hsurj (x.1, y.1 - r) (mem_grassCells.2 ⟨hx, hq⟩)
      have h1 : (τ k).1 = x.1 := (Prod.mk.inj hk).1
      have h2 : (τ k).2 = y.1 - r := (Prod.mk.inj hk).2
      exact ⟨k, Prod.ext (Fin.ext h1) (Fin.ext (by change r + (τ k).2 = y.1; omega))⟩

/-! ## Extracted `Q`- and `T`-tableaux of a Grassmannian skew Edelman--Greene tableau -/

private structure SkewTraceData {r : ℕ} (c : Fin r → ℕ) (D₁ D : YoungDiagram)
    (S : ℕ → ℕ → ℕ) where
  tFun : ℕ → ℕ → ℕ
  qFun : ℕ → ℕ → ℕ
  entry_eq : ∀ {i j}, (i, j) ∈ D → (i, j) ∉ D₁ → S i j = tFun i j + qFun i j + 1
  mem_gc : ∀ {i j}, (i, j) ∈ D → (i, j) ∉ D₁ → (tFun i j, qFun i j) ∈ grassCells c
  inj : ∀ {p1 p2 : ℕ × ℕ}, p1 ∈ D → p1 ∉ D₁ → p2 ∈ D → p2 ∉ D₁ →
    tFun p1.1 p1.2 = tFun p2.1 p2.2 → qFun p1.1 p1.2 = qFun p2.1 p2.2 → p1 = p2
  surj : ∀ {t q}, (t, q) ∈ grassCells c →
    ∃ p : ℕ × ℕ, p ∈ D ∧ p ∉ D₁ ∧ tFun p.1 p.2 = t ∧ qFun p.1 p.2 = q
  same_t : ∀ {p1 p2 : ℕ × ℕ}, p1 ∈ D → p1 ∉ D₁ → p2 ∈ D → p2 ∉ D₁ →
    tFun p1.1 p1.2 = tFun p2.1 p2.2 → qFun p1.1 p1.2 < qFun p2.1 p2.2 → skewOrder p2 p1
  same_q : ∀ {p1 p2 : ℕ × ℕ}, p1 ∈ D → p1 ∉ D₁ → p2 ∈ D → p2 ∉ D₁ →
    qFun p1.1 p1.2 = qFun p2.1 p2.2 → tFun p1.1 p1.2 < tFun p2.1 p2.2 → skewOrder p1 p2
  q_col_strict : ∀ {i1 i2 j}, i1 < i2 → (i1, j) ∈ D → (i1, j) ∉ D₁ → (i2, j) ∈ D →
    qFun i1 j < qFun i2 j
  q_row_weak : ∀ {i j1 j2}, j1 < j2 → (i, j1) ∈ D → (i, j1) ∉ D₁ → (i, j2) ∈ D →
    qFun i j1 ≤ qFun i j2
  t_row_strict : ∀ {i j1 j2}, j1 < j2 → (i, j1) ∈ D → (i, j1) ∉ D₁ → (i, j2) ∈ D →
    tFun i j1 < tFun i j2
  t_col_weak : ∀ {i1 i2 j}, i1 < i2 → (i1, j) ∈ D → (i1, j) ∉ D₁ → (i2, j) ∈ D →
    tFun i1 j ≤ tFun i2 j

private lemma skew_trace_of_isSkewEG {r s : ℕ} (c : Fin r → ℕ) (hc : Monotone c)
    (hcs : ∀ t, c t ≤ s) {D₁ D : YoungDiagram} {S : ℕ → ℕ → ℕ}
    (hS : IsSkewEG (grassPerm r s c hc hcs) D₁ D S) :
    Nonempty (SkewTraceData c D₁ D S) := by
  set L := skewCells D₁ D
  set word := L.map fun p => S p.1 p.2
  obtain ⟨τ, hmem, hinj, hsurj, hword, hsame_t, hsame_q⟩ :=
    grassPerm_strand_trace c hc hcs hS.reduced
  have hlen : word.length = L.length := List.length_map _
  have hnodup : L.Nodup := nodup_skewCells D₁ D
  let idxOf : ∀ p : ℕ × ℕ, p ∈ D ∧ p ∉ D₁ → Fin word.length := fun p hp =>
    have hm : p ∈ L := (mem_skewCells_iff hS.le).2 hp
    ⟨L.idxOf p, by rw [hlen]; exact List.idxOf_lt_length_iff.2 hm⟩
  have hget_idx : ∀ (p : ℕ × ℕ) (hp : p ∈ D ∧ p ∉ D₁),
      L[(idxOf p hp).1]'(hlen ▸ (idxOf p hp).2) = p := fun p hp =>
    List.getElem_idxOf (hlen ▸ (idxOf p hp).2)
  let tFun : ℕ → ℕ → ℕ := fun i j =>
    if hp : (i, j) ∈ D ∧ (i, j) ∉ D₁ then (τ (idxOf (i, j) hp)).1 else 0
  let qFun : ℕ → ℕ → ℕ := fun i j =>
    if hp : (i, j) ∈ D ∧ (i, j) ∉ D₁ then (τ (idxOf (i, j) hp)).2 else 0
  have hentry : ∀ {i j}, (i, j) ∈ D → (i, j) ∉ D₁ → S i j = tFun i j + qFun i j + 1 := by
    intro i j hd hn
    have hp : (i, j) ∈ D ∧ (i, j) ∉ D₁ := ⟨hd, hn⟩
    set k := idxOf (i, j) hp
    have hw := hword k
    have hwk : word[k.1] = S i j := by
      simp only [word, List.getElem_map]
      rw [hget_idx (i, j) hp]
    simp only [tFun, qFun, dif_pos hp]
    exact hwk.symm.trans hw
  have hmgc : ∀ {i j}, (i, j) ∈ D → (i, j) ∉ D₁ → (tFun i j, qFun i j) ∈ grassCells c := by
    intro i j hd hn
    have hp : (i, j) ∈ D ∧ (i, j) ∉ D₁ := ⟨hd, hn⟩
    simpa [tFun, qFun, dif_pos hp] using hmem (idxOf (i, j) hp)
  have hinj' : ∀ {p1 p2 : ℕ × ℕ}, p1 ∈ D → p1 ∉ D₁ → p2 ∈ D → p2 ∉ D₁ →
      tFun p1.1 p1.2 = tFun p2.1 p2.2 → qFun p1.1 p1.2 = qFun p2.1 p2.2 → p1 = p2 := by
    intro p1 p2 hd1 hn1 hd2 hn2 ht hq
    have hp1 : p1 ∈ D ∧ p1 ∉ D₁ := ⟨hd1, hn1⟩
    have hp2 : p2 ∈ D ∧ p2 ∉ D₁ := ⟨hd2, hn2⟩
    simp only [tFun, qFun, dif_pos hp1, dif_pos hp2] at ht hq
    have hk : idxOf p1 hp1 = idxOf p2 hp2 := hinj (Prod.ext ht hq)
    have h1 := hget_idx p1 hp1
    have h2 := hget_idx p2 hp2
    simp only [hk] at h1
    exact h1.symm.trans h2
  have hsurj' : ∀ {t q}, (t, q) ∈ grassCells c →
      ∃ p : ℕ × ℕ, p ∈ D ∧ p ∉ D₁ ∧ tFun p.1 p.2 = t ∧ qFun p.1 p.2 = q := by
    intro t q hgc
    obtain ⟨k, hk⟩ := hsurj (t, q) hgc
    have hkL : k.1 < L.length := hlen ▸ k.2
    set p := L[k.1]'hkL
    have hp : p ∈ D ∧ p ∉ D₁ := (mem_skewCells_iff hS.le).1 (List.getElem_mem hkL)
    have hidx : idxOf p hp = k := by
      ext
      exact List.Nodup.idxOf_getElem hnodup k.1 hkL
    refine ⟨p, hp.1, hp.2, ?_, ?_⟩
    · simp [tFun, dif_pos hp, hidx, hk]
    · simp [qFun, dif_pos hp, hidx, hk]
  have hst' : ∀ {p1 p2 : ℕ × ℕ}, p1 ∈ D → p1 ∉ D₁ → p2 ∈ D → p2 ∉ D₁ →
      tFun p1.1 p1.2 = tFun p2.1 p2.2 → qFun p1.1 p1.2 < qFun p2.1 p2.2 → skewOrder p2 p1 := by
    intro p1 p2 hd1 hn1 hd2 hn2 ht hq
    have hp1 : p1 ∈ D ∧ p1 ∉ D₁ := ⟨hd1, hn1⟩
    have hp2 : p2 ∈ D ∧ p2 ∉ D₁ := ⟨hd2, hn2⟩
    simp only [tFun, qFun, dif_pos hp1, dif_pos hp2] at ht hq
    have hlt := hsame_t (idxOf p1 hp1) (idxOf p2 hp2) ht hq
    have hltL : (⟨(idxOf p2 hp2).1, hlen ▸ (idxOf p2 hp2).2⟩ : Fin L.length) <
        ⟨(idxOf p1 hp1).1, hlen ▸ (idxOf p1 hp1).2⟩ := hlt
    have hord := skewCells_idx_lt_iff.1 hltL
    change skewOrder (L[(idxOf p2 hp2).1]'(hlen ▸ (idxOf p2 hp2).2))
      (L[(idxOf p1 hp1).1]'(hlen ▸ (idxOf p1 hp1).2)) at hord
    rwa [hget_idx p2 hp2, hget_idx p1 hp1] at hord
  have hsq' : ∀ {p1 p2 : ℕ × ℕ}, p1 ∈ D → p1 ∉ D₁ → p2 ∈ D → p2 ∉ D₁ →
      qFun p1.1 p1.2 = qFun p2.1 p2.2 → tFun p1.1 p1.2 < tFun p2.1 p2.2 → skewOrder p1 p2 := by
    intro p1 p2 hd1 hn1 hd2 hn2 hq ht
    have hp1 : p1 ∈ D ∧ p1 ∉ D₁ := ⟨hd1, hn1⟩
    have hp2 : p2 ∈ D ∧ p2 ∉ D₁ := ⟨hd2, hn2⟩
    simp only [tFun, qFun, dif_pos hp1, dif_pos hp2] at hq ht
    have hlt := hsame_q (idxOf p1 hp1) (idxOf p2 hp2) hq ht
    have hltL : (⟨(idxOf p1 hp1).1, hlen ▸ (idxOf p1 hp1).2⟩ : Fin L.length) <
        ⟨(idxOf p2 hp2).1, hlen ▸ (idxOf p2 hp2).2⟩ := hlt
    have hord := skewCells_idx_lt_iff.1 hltL
    change skewOrder (L[(idxOf p1 hp1).1]'(hlen ▸ (idxOf p1 hp1).2))
      (L[(idxOf p2 hp2).1]'(hlen ▸ (idxOf p2 hp2).2)) at hord
    rwa [hget_idx p1 hp1, hget_idx p2 hp2] at hord
  have hq_col : ∀ {i1 i2 j}, i1 < i2 → (i1, j) ∈ D → (i1, j) ∉ D₁ → (i2, j) ∈ D →
      qFun i1 j < qFun i2 j := by
    intro i1 i2 j hi hd1 hn1 hd2
    have hn2 : (i2, j) ∉ D₁ := fun h => hn1 (D₁.up_left_mem (le_of_lt hi) (le_refl _) h)
    have hsc := hS.col_strict hi hd1 hn1 hd2
    rw [hentry hd1 hn1, hentry hd2 hn2] at hsc
    by_contra hge
    have hle_q : qFun i2 j ≤ qFun i1 j := not_lt.1 hge
    have hlt_t : tFun i1 j < tFun i2 j := by omega
    obtain ⟨ht1, hq1⟩ := mem_grassCells.1 (hmgc hd1 hn1)
    obtain ⟨p, hpd, hpn, hpt, hpq⟩ :=
      hsurj' (mem_grassCells.2 ⟨ht1, lt_of_le_of_lt hle_q hq1⟩)
    have ho2 : skewOrder p (i2, j) :=
      hsq' hpd hpn hd2 hn2 hpq (by rw [hpt]; exact hlt_t)
    rcases eq_or_lt_of_le hle_q with heq_q | hlt_q
    · have hpeq : p = (i1, j) :=
        hinj' hpd hpn hd1 hn1 hpt (hpq.trans heq_q)
      rw [hpeq] at ho2
      rcases ho2 with h | ⟨_, h⟩ <;> omega
    · have ho1 : skewOrder (i1, j) p :=
        hst' hpd hpn hd1 hn1 hpt (by rw [hpq]; exact hlt_q)
      rcases ho1 with h1 | ⟨he1, h1⟩ <;> rcases ho2 with h2 | ⟨he2, h2⟩ <;> omega
  have hq_row_step : ∀ i j, (i, j) ∈ D → (i, j) ∉ D₁ → (i, j + 1) ∈ D →
      qFun i j ≤ qFun i (j + 1) := by
    intro i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro j hd1 hn1 hd2
      have hn2 : (i, j + 1) ∉ D₁ := fun h => hn1 (D₁.up_left_mem (le_refl _) (by omega) h)
      have hrw := hS.row_weak (show j < j + 1 by omega) hd1 hn1 hd2
      rw [hentry hd1 hn1, hentry hd2 hn2] at hrw
      by_contra hgt
      have hlt_q : qFun i (j + 1) < qFun i j := by omega
      have hlt_t : tFun i j < tFun i (j + 1) := by omega
      obtain ⟨ht1, hq1⟩ := mem_grassCells.1 (hmgc hd1 hn1)
      obtain ⟨⟨i', j'⟩, hpd, hpn, hpt, hpq⟩ :=
        hsurj' (mem_grassCells.2 ⟨ht1, lt_trans hlt_q hq1⟩)
      have ho1 : skewOrder (i, j) (i', j') :=
        hst' hpd hpn hd1 hn1 hpt (by dsimp at hpq ⊢; rw [hpq]; exact hlt_q)
      have ho2 : skewOrder (i', j') (i, j + 1) :=
        hsq' hpd hpn hd2 hn2 hpq (by dsimp at hpt ⊢; rw [hpt]; exact hlt_t)
      have hcases : (j' = j ∧ i' < i) ∨ (j' = j + 1 ∧ i < i') := by
        rcases ho1 with h1 | ⟨he1, h1⟩ <;> rcases ho2 with h2 | ⟨he2, h2⟩
        · dsimp at h1 h2; omega
        · right; dsimp at h1 he2 h2; exact ⟨he2, h2⟩
        · left; dsimp at he1 h1 h2; exact ⟨he1.symm, h1⟩
        · dsimp at he1 he2; omega
      rcases hcases with ⟨hj', hlt_i⟩ | ⟨hj', hgt_i⟩
      · rw [hj'] at hpd hpn hpq
        have hd2' : (i', j + 1) ∈ D := D.up_left_mem (le_of_lt hlt_i) (le_refl _) hd2
        have hn2' : (i', j + 1) ∉ D₁ := fun h => hpn (D₁.up_left_mem (le_refl _) (by omega) h)
        have h1 : qFun i' j ≤ qFun i' (j + 1) := ih i' hlt_i j hpd hpn hd2'
        have h2 : qFun i' (j + 1) < qFun i (j + 1) := hq_col hlt_i hd2' hn2' hd2
        dsimp at hpq; omega
      · rw [hj'] at hpd hpq
        have h2 : qFun i (j + 1) < qFun i' (j + 1) := hq_col hgt_i hd2 hn2 hpd
        dsimp at hpq; omega
  have hq_row : ∀ {i j1 j2}, j1 < j2 → (i, j1) ∈ D → (i, j1) ∉ D₁ → (i, j2) ∈ D →
      qFun i j1 ≤ qFun i j2 := by
    intro i j1 j2 hj hd1 hn1 hd2
    obtain ⟨d, rfl⟩ : ∃ d, j2 = j1 + (d + 1) := ⟨j2 - j1 - 1, by omega⟩
    induction d with
    | zero => exact hq_row_step i j1 hd1 hn1 hd2
    | succ d ih =>
      have hdm : (i, j1 + (d + 1)) ∈ D := D.up_left_mem (le_refl _) (by omega) hd2
      have hnm : (i, j1 + (d + 1)) ∉ D₁ := fun h => hn1 (D₁.up_left_mem (le_refl _) (by omega) h)
      exact (ih (by omega) hdm).trans (hq_row_step i (j1 + (d + 1)) hdm hnm hd2)
  have ht_row : ∀ {i j1 j2}, j1 < j2 → (i, j1) ∈ D → (i, j1) ∉ D₁ → (i, j2) ∈ D →
      tFun i j1 < tFun i j2 := by
    intro i j1 j2 hj hd1 hn1 hd2
    have hn2 : (i, j2) ∉ D₁ := fun h => hn1 (D₁.up_left_mem (le_refl _) (le_of_lt hj) h)
    have hrw := hS.row_weak hj hd1 hn1 hd2
    rw [hentry hd1 hn1, hentry hd2 hn2] at hrw
    by_contra hge
    rcases eq_or_lt_of_le (not_lt.1 hge) with heq_t | hlt_t
    · rcases eq_or_lt_of_le (show qFun i j1 ≤ qFun i j2 by omega) with heq_q | hlt_q
      · have := hinj' hd1 hn1 hd2 hn2 heq_t.symm heq_q
        exact (ne_of_lt hj) (Prod.mk.inj this).2
      · have ho := hst' hd1 hn1 hd2 hn2 heq_t.symm hlt_q
        rcases ho with h | ⟨h, _⟩ <;> dsimp at h <;> omega
    · have hlt_q : qFun i j1 < qFun i j2 := by omega
      obtain ⟨ht2, hq2⟩ := mem_grassCells.1 (hmgc hd2 hn2)
      obtain ⟨p, hpd, hpn, hpt, hpq⟩ :=
        hsurj' (mem_grassCells.2 ⟨ht2, lt_trans hlt_q hq2⟩)
      have ho1 : skewOrder (i, j2) p :=
        hst' hpd hpn hd2 hn2 hpt (by rw [hpq]; exact hlt_q)
      have ho2 : skewOrder p (i, j1) :=
        hsq' hpd hpn hd1 hn1 hpq (by rw [hpt]; exact hlt_t)
      rcases ho1 with h1 | ⟨he1, _⟩ <;> rcases ho2 with h2 | ⟨he2, _⟩ <;>
        dsimp at * <;> omega
  have ht_col_step : ∀ j i, (i, j) ∈ D → (i, j) ∉ D₁ → (i + 1, j) ∈ D →
      tFun i j ≤ tFun (i + 1) j := by
    intro j
    induction j using Nat.strong_induction_on with
    | h j ih =>
      intro i hd1 hn1 hd2
      have hn2 : (i + 1, j) ∉ D₁ := fun h => hn1 (D₁.up_left_mem (by omega) (le_refl _) h)
      have hsc := hS.col_strict (show i < i + 1 by omega) hd1 hn1 hd2
      rw [hentry hd1 hn1, hentry hd2 hn2] at hsc
      by_contra hgt
      have hlt_t : tFun (i + 1) j < tFun i j := by omega
      have hlt_q : qFun i j < qFun (i + 1) j := by omega
      obtain ⟨ht2, hq2⟩ := mem_grassCells.1 (hmgc hd2 hn2)
      obtain ⟨⟨i', j'⟩, hpd, hpn, hpt, hpq⟩ :=
        hsurj' (mem_grassCells.2 ⟨ht2, lt_trans hlt_q hq2⟩)
      have ho1 : skewOrder (i + 1, j) (i', j') :=
        hst' hpd hpn hd2 hn2 hpt (by dsimp at hpq ⊢; rw [hpq]; exact hlt_q)
      have ho2 : skewOrder (i', j') (i, j) :=
        hsq' hpd hpn hd1 hn1 hpq (by dsimp at hpt ⊢; rw [hpt]; exact hlt_t)
      rcases ho1 with h1 | ⟨he1, h1⟩ <;> rcases ho2 with h2 | ⟨he2, h2⟩ <;>
        dsimp at * <;> omega
  have ht_col : ∀ {i1 i2 j}, i1 < i2 → (i1, j) ∈ D → (i1, j) ∉ D₁ → (i2, j) ∈ D →
      tFun i1 j ≤ tFun i2 j := by
    intro i1 i2 j hi hd1 hn1 hd2
    obtain ⟨d, rfl⟩ : ∃ d, i2 = i1 + (d + 1) := ⟨i2 - i1 - 1, by omega⟩
    induction d with
    | zero => exact ht_col_step j i1 hd1 hn1 hd2
    | succ d ih =>
      have hdm : (i1 + (d + 1), j) ∈ D := D.up_left_mem (by omega) (le_refl _) hd2
      have hnm : (i1 + (d + 1), j) ∉ D₁ := fun h => hn1 (D₁.up_left_mem (by omega) (le_refl _) h)
      exact (ih (by omega) hdm).trans (ht_col_step j (i1 + (d + 1)) hdm hnm hd2)
  exact ⟨⟨tFun, qFun, hentry, hmgc, hinj', hsurj', hst', hsq', hq_col, hq_row, ht_row, ht_col⟩⟩

private def skewSet (D₁ D : YoungDiagram) : Finset (ℕ × ℕ) :=
  D.cells \ D₁.cells

private lemma mem_skewSet {D₁ D : YoungDiagram} {p : ℕ × ℕ} :
    p ∈ skewSet D₁ D ↔ p ∈ D ∧ p ∉ D₁ := Finset.mem_sdiff

private def conjWeight {r : ℕ} (c : Fin r → ℕ) (q : ℕ) : ℕ :=
  (Finset.univ.filter fun t : Fin r => q < c t).card

private lemma skewTrace_q_lt {r s : ℕ} {c : Fin r → ℕ} (hcs : ∀ t, c t ≤ s)
    {D₁ D : YoungDiagram} {S : ℕ → ℕ → ℕ} (tr : SkewTraceData c D₁ D S)
    {i j : ℕ} (hd : (i, j) ∈ D) (hn : (i, j) ∉ D₁) : tr.qFun i j < s := by
  obtain ⟨ht, hq⟩ := mem_grassCells.1 (tr.mem_gc hd hn)
  exact lt_of_lt_of_le hq (hcs ⟨tr.tFun i j, ht⟩)

private lemma skewTrace_t_lt {r : ℕ} {c : Fin r → ℕ}
    {D₁ D : YoungDiagram} {S : ℕ → ℕ → ℕ} (tr : SkewTraceData c D₁ D S)
    {i j : ℕ} (hd : (i, j) ∈ D) (hn : (i, j) ∉ D₁) : tr.tFun i j < r :=
  (mem_grassCells.1 (tr.mem_gc hd hn)).1

private lemma skewTrace_q_count {r : ℕ} {c : Fin r → ℕ}
    {D₁ D : YoungDiagram} {S : ℕ → ℕ → ℕ} (tr : SkewTraceData c D₁ D S) (q : ℕ) :
    ((skewSet D₁ D).filter fun p => tr.qFun p.1 p.2 = q).card = conjWeight c q := by
  unfold conjWeight
  refine Finset.card_bij (fun p hp =>
      have hm := mem_skewSet.1 (Finset.mem_filter.1 hp).1
      ⟨tr.tFun p.1 p.2, skewTrace_t_lt tr hm.1 hm.2⟩)
    (fun p hp => ?_) (fun p1 h1 p2 h2 he => ?_) (fun t ht => ?_)
  · obtain ⟨hm, hq⟩ := Finset.mem_filter.1 hp
    obtain ⟨hd, hn⟩ := mem_skewSet.1 hm
    obtain ⟨_, hqc⟩ := mem_grassCells.1 (tr.mem_gc hd hn)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rwa [← hq]
  · obtain ⟨hm1, hq1⟩ := Finset.mem_filter.1 h1
    obtain ⟨hm2, hq2⟩ := Finset.mem_filter.1 h2
    exact tr.inj (mem_skewSet.1 hm1).1 (mem_skewSet.1 hm1).2
      (mem_skewSet.1 hm2).1 (mem_skewSet.1 hm2).2 (congrArg Fin.val he) (hq1.trans hq2.symm)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
    obtain ⟨p, hd, hn, hpt, hpq⟩ := tr.surj (mem_grassCells.2 ⟨t.2, ht⟩)
    exact ⟨p, Finset.mem_filter.2 ⟨mem_skewSet.2 ⟨hd, hn⟩, hpq⟩, Fin.ext hpt⟩

private lemma skewTrace_t_count {r : ℕ} {c : Fin r → ℕ}
    {D₁ D : YoungDiagram} {S : ℕ → ℕ → ℕ} (tr : SkewTraceData c D₁ D S) (t : Fin r) :
    ((skewSet D₁ D).filter fun p => tr.tFun p.1 p.2 = t.1).card = c t := by
  refine (Finset.card_bij (fun (p : ℕ × ℕ) _ => tr.qFun p.1 p.2) (fun p hp => ?_)
    (fun p1 h1 p2 h2 he => ?_) (fun q hq => ?_)).trans (Finset.card_range (c t))
  · obtain ⟨hm, ht⟩ := Finset.mem_filter.1 hp
    obtain ⟨hd, hn⟩ := mem_skewSet.1 hm
    obtain ⟨ht', hqc⟩ := mem_grassCells.1 (tr.mem_gc hd hn)
    have hteq : (⟨tr.tFun p.1 p.2, ht'⟩ : Fin r) = t := Fin.ext ht
    rw [hteq] at hqc
    exact Finset.mem_range.2 hqc
  · obtain ⟨hm1, ht1⟩ := Finset.mem_filter.1 h1
    obtain ⟨hm2, ht2⟩ := Finset.mem_filter.1 h2
    exact tr.inj (mem_skewSet.1 hm1).1 (mem_skewSet.1 hm1).2
      (mem_skewSet.1 hm2).1 (mem_skewSet.1 hm2).2 (ht1.trans ht2.symm) he
  · obtain ⟨p, hd, hn, hpt, hpq⟩ := tr.surj (mem_grassCells.2 ⟨t.2, Finset.mem_range.1 hq⟩)
    exact ⟨p, Finset.mem_filter.2 ⟨mem_skewSet.2 ⟨hd, hn⟩, hpt⟩, hpq⟩

private lemma skewTrace_t_eq_from_q {r : ℕ} {c : Fin r → ℕ} (hc : Monotone c)
    {D₁ D : YoungDiagram} {S : ℕ → ℕ → ℕ} (tr : SkewTraceData c D₁ D S)
    {i j : ℕ} (hd : (i, j) ∈ D) (hn : (i, j) ∉ D₁) :
    tr.tFun i j + ((skewSet D₁ D).filter fun p =>
      tr.qFun p.1 p.2 = tr.qFun i j ∧ j ≤ p.2).card = r := by
  obtain ⟨ht0, hq0⟩ := mem_grassCells.1 (tr.mem_gc hd hn)
  suffices hcard : ((skewSet D₁ D).filter fun p =>
      tr.qFun p.1 p.2 = tr.qFun i j ∧ j ≤ p.2).card = r - tr.tFun i j by omega
  refine (Finset.card_bij (fun (p : ℕ × ℕ) _ => tr.tFun p.1 p.2 - tr.tFun i j) (fun p hp => ?_)
    (fun p1 h1 p2 h2 he => ?_) (fun d hd' => ?_)).trans (Finset.card_range (r - tr.tFun i j))
  · obtain ⟨hm, hq, hj⟩ := Finset.mem_filter.1 hp
    obtain ⟨hpd, hpn⟩ := mem_skewSet.1 hm
    have hpt := skewTrace_t_lt tr hpd hpn
    have hge : tr.tFun i j ≤ tr.tFun p.1 p.2 := by
      by_contra hlt
      rcases tr.same_q hpd hpn hd hn hq (not_le.1 hlt) with h | ⟨hej, h⟩
      · exact absurd h (not_lt.2 hj)
      · have hej' : p.2 = j := hej
        have hpd' : (p.1, j) ∈ D := by rwa [← hej']
        have hqc : tr.qFun i j < tr.qFun p.1 j := tr.q_col_strict h hd hn hpd'
        have hq' : tr.qFun p.1 j = tr.qFun i j := (congrArg (tr.qFun p.1) hej').symm.trans hq
        omega
    exact Finset.mem_range.2 (by omega)
  · obtain ⟨hm1, hq1, hj1⟩ := Finset.mem_filter.1 h1
    obtain ⟨hm2, hq2, hj2⟩ := Finset.mem_filter.1 h2
    obtain ⟨hd1, hn1⟩ := mem_skewSet.1 hm1
    obtain ⟨hd2, hn2⟩ := mem_skewSet.1 hm2
    have hge1 : tr.tFun i j ≤ tr.tFun p1.1 p1.2 := by
      by_contra hlt
      rcases tr.same_q hd1 hn1 hd hn hq1 (not_le.1 hlt) with h | ⟨hej, h⟩
      · exact absurd h (not_lt.2 hj1)
      · have hej' : p1.2 = j := hej
        have hd1' : (p1.1, j) ∈ D := by rwa [← hej']
        have hqc : tr.qFun i j < tr.qFun p1.1 j := tr.q_col_strict h hd hn hd1'
        have hq' : tr.qFun p1.1 j = tr.qFun i j := (congrArg (tr.qFun p1.1) hej').symm.trans hq1
        omega
    have hge2 : tr.tFun i j ≤ tr.tFun p2.1 p2.2 := by
      by_contra hlt
      rcases tr.same_q hd2 hn2 hd hn hq2 (not_le.1 hlt) with h | ⟨hej, h⟩
      · exact absurd h (not_lt.2 hj2)
      · have hej' : p2.2 = j := hej
        have hd2' : (p2.1, j) ∈ D := by rwa [← hej']
        have hqc : tr.qFun i j < tr.qFun p2.1 j := tr.q_col_strict h hd hn hd2'
        have hq' : tr.qFun p2.1 j = tr.qFun i j := (congrArg (tr.qFun p2.1) hej').symm.trans hq2
        omega
    exact tr.inj hd1 hn1 hd2 hn2 (by omega) (hq1.trans hq2.symm)
  · have hdlt := Finset.mem_range.1 hd'
    set t' := tr.tFun i j + d
    have ht' : t' < r := by omega
    have hqc' : tr.qFun i j < c ⟨t', ht'⟩ :=
      lt_of_lt_of_le hq0 (hc (show tr.tFun i j ≤ t' by omega))
    obtain ⟨p, hpd, hpn, hpt, hpq⟩ := tr.surj (mem_grassCells.2 ⟨ht', hqc'⟩)
    refine ⟨p, Finset.mem_filter.2 ⟨mem_skewSet.2 ⟨hpd, hpn⟩, hpq, ?_⟩, by rw [hpt]; omega⟩
    rcases eq_or_lt_of_le (show tr.tFun i j ≤ t' by omega) with heq | hlt
    · have : p = (i, j) := tr.inj hpd hpn hd hn (hpt.trans heq.symm) hpq
      rw [this]
    · rcases tr.same_q hd hn hpd hpn hpq.symm (by rw [hpt]; exact hlt) with h | ⟨he, _⟩ <;>
        dsimp at * <;> omega

private lemma skewTrace_eq_of_q_eq {r : ℕ} {c : Fin r → ℕ} (hc : Monotone c)
    {D₁ D : YoungDiagram} {S₁ S₂ : ℕ → ℕ → ℕ}
    (h1 : ∀ {i j}, ¬ ((i, j) ∈ D ∧ (i, j) ∉ D₁) → S₁ i j = 0)
    (h2 : ∀ {i j}, ¬ ((i, j) ∈ D ∧ (i, j) ∉ D₁) → S₂ i j = 0)
    (tr₁ : SkewTraceData c D₁ D S₁) (tr₂ : SkewTraceData c D₁ D S₂)
    (hq : ∀ {i j}, (i, j) ∈ D → (i, j) ∉ D₁ → tr₁.qFun i j = tr₂.qFun i j) :
    S₁ = S₂ := by
  funext i j
  by_cases hp : (i, j) ∈ D ∧ (i, j) ∉ D₁
  · rcases hp with ⟨hd, hn⟩
    have hfeq : ((skewSet D₁ D).filter fun p => tr₁.qFun p.1 p.2 = tr₁.qFun i j ∧ j ≤ p.2) =
        ((skewSet D₁ D).filter fun p => tr₂.qFun p.1 p.2 = tr₂.qFun i j ∧ j ≤ p.2) := by
      refine Finset.filter_congr fun p hpm => ?_
      obtain ⟨hpd, hpn⟩ := mem_skewSet.1 hpm
      rw [hq hpd hpn, hq hd hn]
    have he1 := skewTrace_t_eq_from_q hc tr₁ hd hn
    have he2 := skewTrace_t_eq_from_q hc tr₂ hd hn
    rw [hfeq] at he1
    have ht : tr₁.tFun i j = tr₂.tFun i j := by omega
    rw [tr₁.entry_eq hd hn, tr₂.entry_eq hd hn, ht, hq hd hn]
  · rw [h1 hp, h2 hp]

private lemma skewTrace_q_eq_from_t {r : ℕ} {c : Fin r → ℕ}
    {D₁ D : YoungDiagram} {S : ℕ → ℕ → ℕ} (tr : SkewTraceData c D₁ D S)
    {i j : ℕ} (hd : (i, j) ∈ D) (hn : (i, j) ∉ D₁) :
    tr.qFun i j = ((skewSet D₁ D).filter fun p =>
      tr.tFun p.1 p.2 = tr.tFun i j ∧ skewOrder (i, j) p).card := by
  obtain ⟨ht0, hq0⟩ := mem_grassCells.1 (tr.mem_gc hd hn)
  symm
  refine (Finset.card_bij (fun (p : ℕ × ℕ) _ => tr.qFun p.1 p.2) (fun p hp => ?_)
    (fun p1 h1 p2 h2 he => ?_) (fun q' hq' => ?_)).trans (Finset.card_range (tr.qFun i j))
  · obtain ⟨hm, ht, hord⟩ := Finset.mem_filter.1 hp
    obtain ⟨hpd, hpn⟩ := mem_skewSet.1 hm
    apply Finset.mem_range.2
    by_contra hge
    rcases eq_or_lt_of_le (not_lt.1 hge) with heq | hlt
    · have : p = (i, j) := tr.inj hpd hpn hd hn ht heq.symm
      subst this
      rcases hord with h | ⟨_, h⟩ <;> exact lt_irrefl _ h
    · have ho := tr.same_t hd hn hpd hpn ht.symm hlt
      rcases hord with h1 | ⟨he1, h1⟩ <;> rcases ho with h2 | ⟨he2, h2⟩ <;> omega
  · obtain ⟨hm1, ht1, _⟩ := Finset.mem_filter.1 h1
    obtain ⟨hm2, ht2, _⟩ := Finset.mem_filter.1 h2
    exact tr.inj (mem_skewSet.1 hm1).1 (mem_skewSet.1 hm1).2
      (mem_skewSet.1 hm2).1 (mem_skewSet.1 hm2).2 (ht1.trans ht2.symm) he
  · have hqlt := Finset.mem_range.1 hq'
    obtain ⟨p, hpd, hpn, hpt, hpq⟩ := tr.surj (mem_grassCells.2 ⟨ht0, lt_trans hqlt hq0⟩)
    refine ⟨p, Finset.mem_filter.2 ⟨mem_skewSet.2 ⟨hpd, hpn⟩, hpt, ?_⟩, hpq⟩
    exact tr.same_t hpd hpn hd hn hpt (by rw [hpq]; exact hqlt)

private lemma skewTrace_eq_of_t_eq {r : ℕ} {c : Fin r → ℕ}
    {D₁ D : YoungDiagram} {S₁ S₂ : ℕ → ℕ → ℕ}
    (h1 : ∀ {i j}, ¬ ((i, j) ∈ D ∧ (i, j) ∉ D₁) → S₁ i j = 0)
    (h2 : ∀ {i j}, ¬ ((i, j) ∈ D ∧ (i, j) ∉ D₁) → S₂ i j = 0)
    (tr₁ : SkewTraceData c D₁ D S₁) (tr₂ : SkewTraceData c D₁ D S₂)
    (ht : ∀ {i j}, (i, j) ∈ D → (i, j) ∉ D₁ → tr₁.tFun i j = tr₂.tFun i j) :
    S₁ = S₂ := by
  funext i j
  by_cases hp : (i, j) ∈ D ∧ (i, j) ∉ D₁
  · rcases hp with ⟨hd, hn⟩
    have hq1 := skewTrace_q_eq_from_t tr₁ hd hn
    have hq2 := skewTrace_q_eq_from_t tr₂ hd hn
    have hfeq : ((skewSet D₁ D).filter fun p =>
        tr₁.tFun p.1 p.2 = tr₁.tFun i j ∧ skewOrder (i, j) p) =
        ((skewSet D₁ D).filter fun p =>
        tr₂.tFun p.1 p.2 = tr₂.tFun i j ∧ skewOrder (i, j) p) := by
      refine Finset.filter_congr fun p hpm => ?_
      obtain ⟨hpd, hpn⟩ := mem_skewSet.1 hpm
      rw [ht hpd hpn, ht hd hn]
    rw [tr₁.entry_eq hd hn, tr₂.entry_eq hd hn, ht hd hn, hq1, hq2, hfeq]
  · rw [h1 hp, h2 hp]

/-- Suffix-Yamanouchi lattice inequality for `qFun`: for every `q ≥ 1` and every upper set `U` in
`skewOrder`, the number of `q`'s in `U` is at most the number of `(q - 1)`'s in `U`. -/
private lemma skewTrace_q_suffix_le {r : ℕ} {c : Fin r → ℕ}
    {D₁ D : YoungDiagram} {S : ℕ → ℕ → ℕ} (tr : SkewTraceData c D₁ D S)
    {q : ℕ} (hq : 0 < q) (P : ℕ × ℕ → Prop) [DecidablePred P]
    (hup : ∀ {p1 p2}, skewOrder p1 p2 → P p1 → P p2) :
    ((skewSet D₁ D).filter fun p => P p ∧ tr.qFun p.1 p.2 = q).card ≤
      ((skewSet D₁ D).filter fun p => P p ∧ tr.qFun p.1 p.2 = q - 1).card := by
  have hprev : ∀ p, p ∈ (skewSet D₁ D).filter (fun p => P p ∧ tr.qFun p.1 p.2 = q) →
      ∃ p', p' ∈ (skewSet D₁ D).filter (fun p' => P p' ∧ tr.qFun p'.1 p'.2 = q - 1) ∧
        tr.tFun p'.1 p'.2 = tr.tFun p.1 p.2 := by
    intro p hp
    obtain ⟨hm, hP, hqp⟩ := Finset.mem_filter.1 hp
    obtain ⟨hd, hn⟩ := mem_skewSet.1 hm
    obtain ⟨ht, hqc⟩ := mem_grassCells.1 (tr.mem_gc hd hn)
    have hgc' : (tr.tFun p.1 p.2, q - 1) ∈ grassCells c := mem_grassCells.2 ⟨ht, by omega⟩
    obtain ⟨p', hd', hn', hpt', hpq'⟩ := tr.surj hgc'
    have hq_lt : tr.qFun p'.1 p'.2 < tr.qFun p.1 p.2 := by rw [hpq', hqp]; omega
    have hord : skewOrder p p' := tr.same_t hd' hn' hd hn hpt' hq_lt
    exact ⟨p', Finset.mem_filter.2 ⟨mem_skewSet.2 ⟨hd', hn'⟩, hup hord hP, hpq'⟩, hpt'⟩
  refine Finset.card_le_card_of_injOn
    (fun p => if hp : p ∈ (skewSet D₁ D).filter (fun p => P p ∧ tr.qFun p.1 p.2 = q)
      then (hprev p hp).choose else (0, 0))
    (fun p hp => by
      have hp' : p ∈ (skewSet D₁ D).filter (fun p => P p ∧ tr.qFun p.1 p.2 = q) := hp
      dsimp only; rw [dif_pos hp']; exact (hprev p hp').choose_spec.1)
    (fun p1 h1 p2 h2 he => ?_)
  have h1' : p1 ∈ (skewSet D₁ D).filter (fun p => P p ∧ tr.qFun p.1 p.2 = q) := h1
  have h2' : p2 ∈ (skewSet D₁ D).filter (fun p => P p ∧ tr.qFun p.1 p.2 = q) := h2
  dsimp only at he
  rw [dif_pos h1', dif_pos h2'] at he
  have hs1 := (hprev p1 h1).choose_spec.2
  have hs2 := (hprev p2 h2).choose_spec.2
  rw [he] at hs1
  obtain ⟨hm1, _, hq1⟩ := Finset.mem_filter.1 h1
  obtain ⟨hm2, _, hq2⟩ := Finset.mem_filter.1 h2
  exact tr.inj (mem_skewSet.1 hm1).1 (mem_skewSet.1 hm1).2
    (mem_skewSet.1 hm2).1 (mem_skewSet.1 hm2).2 (hs1.symm.trans hs2) (hq1.trans hq2.symm)

/-- Suffix-lattice inequality for `tFun`: for every `t + 1 < r` and every upper set `U` in
`skewOrder`, the number of `t`'s in `U` is at most the number of `(t + 1)`'s in `U`. -/
private lemma skewTrace_t_suffix_le {r : ℕ} {c : Fin r → ℕ} (hc : Monotone c)
    {D₁ D : YoungDiagram} {S : ℕ → ℕ → ℕ} (tr : SkewTraceData c D₁ D S)
    {t : ℕ} (ht : t + 1 < r) (P : ℕ × ℕ → Prop) [DecidablePred P]
    (hup : ∀ {p1 p2}, skewOrder p1 p2 → P p1 → P p2) :
    ((skewSet D₁ D).filter fun p => P p ∧ tr.tFun p.1 p.2 = t).card ≤
      ((skewSet D₁ D).filter fun p => P p ∧ tr.tFun p.1 p.2 = t + 1).card := by
  have hnext : ∀ p, p ∈ (skewSet D₁ D).filter (fun p => P p ∧ tr.tFun p.1 p.2 = t) →
      ∃ p', p' ∈ (skewSet D₁ D).filter (fun p' => P p' ∧ tr.tFun p'.1 p'.2 = t + 1) ∧
        tr.qFun p'.1 p'.2 = tr.qFun p.1 p.2 := by
    intro p hp
    obtain ⟨hm, hP, htp⟩ := Finset.mem_filter.1 hp
    obtain ⟨hd, hn⟩ := mem_skewSet.1 hm
    obtain ⟨ht0, hqc⟩ := mem_grassCells.1 (tr.mem_gc hd hn)
    have hqc' : tr.qFun p.1 p.2 < c ⟨t + 1, ht⟩ :=
      lt_of_lt_of_le hqc (hc (show tr.tFun p.1 p.2 ≤ t + 1 by omega))
    obtain ⟨p', hd', hn', hpt', hpq'⟩ := tr.surj (mem_grassCells.2 ⟨ht, hqc'⟩)
    have hord : skewOrder p p' := tr.same_q hd hn hd' hn' hpq'.symm (by rw [htp, hpt']; omega)
    exact ⟨p', Finset.mem_filter.2 ⟨mem_skewSet.2 ⟨hd', hn'⟩, hup hord hP, hpt'⟩, hpq'⟩
  refine Finset.card_le_card_of_injOn
    (fun p => if hp : p ∈ (skewSet D₁ D).filter (fun p => P p ∧ tr.tFun p.1 p.2 = t)
      then (hnext p hp).choose else (0, 0))
    (fun p hp => by
      have hp' : p ∈ (skewSet D₁ D).filter (fun p => P p ∧ tr.tFun p.1 p.2 = t) := hp
      dsimp only; rw [dif_pos hp']; exact (hnext p hp').choose_spec.1)
    (fun p1 h1 p2 h2 he => ?_)
  have h1' : p1 ∈ (skewSet D₁ D).filter (fun p => P p ∧ tr.tFun p.1 p.2 = t) := h1
  have h2' : p2 ∈ (skewSet D₁ D).filter (fun p => P p ∧ tr.tFun p.1 p.2 = t) := h2
  dsimp only at he
  rw [dif_pos h1', dif_pos h2'] at he
  have hs1 := (hnext p1 h1).choose_spec.2
  have hs2 := (hnext p2 h2).choose_spec.2
  rw [he] at hs1
  obtain ⟨hm1, _, ht1⟩ := Finset.mem_filter.1 h1
  obtain ⟨hm2, _, ht2⟩ := Finset.mem_filter.1 h2
  exact tr.inj (mem_skewSet.1 hm1).1 (mem_skewSet.1 hm1).2
    (mem_skewSet.1 hm2).1 (mem_skewSet.1 hm2).2 (ht1.trans ht2.symm) (hs1.symm.trans hs2)

/-- Northeast pinning: for every cell `(i, j) ∈ D` in a column `j ≥ a` where `D₁.colLen a = 0`,
`tr.qFun i j = i`. -/
private lemma skewTrace_q_eq_row_of_ge {r : ℕ} {c : Fin r → ℕ}
    {D₁ D : YoungDiagram} {S : ℕ → ℕ → ℕ} (tr : SkewTraceData c D₁ D S)
    {a : ℕ} (ha : ∀ {i j}, a ≤ j → (i, j) ∉ D₁)
    {i j : ℕ} (hd : (i, j) ∈ D) (hj : a ≤ j) :
    tr.qFun i j = i := by
  induction i using Nat.strong_induction_on generalizing j with
  | h i ih =>
    have hge : i ≤ tr.qFun i j := by
      rcases i with _ | i'
      · exact Nat.zero_le _
      · have hd' : (i', j) ∈ D := D.up_left_mem (by omega) (le_refl _) hd
        have heq := ih i' (by omega) hd' hj
        have hlt := tr.q_col_strict (show i' < i' + 1 by omega) hd' (ha hj) hd
        omega
    by_contra hne
    have hgt : i < tr.qFun i j := by omega
    set jmax := D.rowLen i - 1
    have hj_rl : j < D.rowLen i := D.mem_iff_lt_rowLen.1 hd
    have hjm_ge : j ≤ jmax := by omega
    have hdm : (i, jmax) ∈ D := D.mem_iff_lt_rowLen.2 (by omega)
    have hq_max : i < tr.qFun i jmax :=
      lt_of_lt_of_le hgt (if h : j < jmax then tr.q_row_weak h hd (ha hj) hdm
        else le_of_eq (by congr 1; omega))
    set q := tr.qFun i jmax
    let P : ℕ × ℕ → Prop := fun p => p = (i, jmax) ∨ skewOrder (i, jmax) p
    let : DecidablePred P := fun p =>
      by dsimp only [P]; infer_instance
    have hup : ∀ {p1 p2}, skewOrder p1 p2 → P p1 → P p2 := by
      intro p1 p2 h12 hp1
      right
      rcases hp1 with rfl | h01
      · exact h12
      · rcases h01 with h1 | ⟨he1, h1⟩ <;> rcases h12 with h2 | ⟨he2, h2⟩
        · exact Or.inl (lt_trans h1 h2)
        · exact Or.inl (he2 ▸ h1)
        · exact Or.inl (he1.symm ▸ h2)
        · exact Or.inr ⟨he1.trans he2, lt_trans h2 h1⟩
    have hle := skewTrace_q_suffix_le tr (show 0 < q by omega) P hup
    have hpos : 0 < ((skewSet D₁ D).filter fun p => P p ∧ tr.qFun p.1 p.2 = q).card :=
      Finset.card_pos.2 ⟨(i, jmax), Finset.mem_filter.2
        ⟨mem_skewSet.2 ⟨hdm, ha (by omega)⟩, Or.inl rfl, rfl⟩⟩
    obtain ⟨⟨i', j'⟩, hp'⟩ := Finset.card_pos.1 (lt_of_lt_of_le hpos hle)
    obtain ⟨hm', hP', hq'⟩ := Finset.mem_filter.1 hp'
    obtain ⟨hd', _⟩ := mem_skewSet.1 hm'
    dsimp at hq'
    rcases hP' with heq | hord
    · cases heq; omega
    · have hlt_i : i' < i ∧ a ≤ j' := by
        rcases hord with h1 | ⟨he1, h1⟩
        · dsimp at h1
          refine ⟨?_, by omega⟩
          by_contra hge_i
          have hrl := D.rowLen_anti i i' (not_lt.1 hge_i)
          have hlt_r := D.mem_iff_lt_rowLen.1 hd'
          omega
        · dsimp at he1 h1; exact ⟨h1, by omega⟩
      have := ih i' hlt_i.1 hd' hlt_i.2
      omega

/-- Rectangular Young diagram with `b` rows and `a` columns (`rectPerm a b` has shape `(b, a)`). -/
private def rectDiagram (b a : ℕ) : YoungDiagram where
  cells := Finset.range b ×ˢ Finset.range a
  isLowerSet := by
    rintro ⟨i2, j2⟩ ⟨i1, j1⟩ ⟨hi : i1 ≤ i2, hj : j1 ≤ j2⟩ hmem
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range] at hmem ⊢
    exact ⟨by omega, by omega⟩

private lemma mem_rectDiagram {b a i j : ℕ} :
    (i, j) ∈ rectDiagram b a ↔ i < b ∧ j < a := by
  change (i, j) ∈ Finset.range b ×ˢ Finset.range a ↔ i < b ∧ j < a
  simp

private lemma rectPerm_eg_unique {a b : ℕ} {D₁ : YoungDiagram}
    {T₁ : SemistandardYoungTableau D₁} (hT : IsEdelmanGreene (rectPerm a b) T₁) :
    D₁ = rectDiagram b a ∧ ∀ {i j}, (i, j) ∈ D₁ → T₁ i j = i + j + 1 := by
  let S : ℕ → ℕ → ℕ := fun i j => T₁ i j
  have hred : IsReducedWord (grassPerm a b (fun _ => b) (fun _ _ _ => le_refl b)
      (fun _ => le_refl b)) ((skewCells ⊥ D₁).map fun p => S p.1 p.2) := by
    rw [← rectPerm_eq_grassPerm a b, ← columnWord_eq_skewCells_bot T₁]
    exact hT
  have hS : IsSkewEG (grassPerm a b (fun _ => b) (fun _ _ _ => le_refl b)
      (fun _ => le_refl b)) ⊥ D₁ S :=
    ⟨bot_le, fun hj _ _ hd2 => T₁.row_weak hj hd2,
      fun hi _ _ hd2 => T₁.col_strict hi hd2,
      fun hn => T₁.zeros fun hd => hn ⟨hd, Finset.notMem_empty _⟩, hred⟩
  obtain ⟨tr⟩ := skew_trace_of_isSkewEG _ _ _ hS
  have hq_eq : ∀ {i j}, (i, j) ∈ D₁ → tr.qFun i j = i := fun hd =>
    skewTrace_q_eq_row_of_ge tr (a := 0) (fun _ => Finset.notMem_empty _) hd (Nat.zero_le _)
  have hrl : ∀ i < b, D₁.rowLen i = a := by
    intro i hib
    have hcnt := skewTrace_q_count tr i
    have hcw : conjWeight (fun _ : Fin a => b) i = a := by simp [conjWeight, hib]
    have hfeq : ((skewSet ⊥ D₁).filter fun p => tr.qFun p.1 p.2 = i) = D₁.row i := by
      ext ⟨i', j'⟩
      simp only [Finset.mem_filter, mem_skewSet, YoungDiagram.mem_row_iff]
      constructor
      · rintro ⟨⟨hd, _⟩, hq⟩; exact ⟨hd, (hq_eq hd).symm.trans hq⟩
      · rintro ⟨hd, rfl⟩; exact ⟨⟨hd, Finset.notMem_empty _⟩, hq_eq hd⟩
    rw [hfeq, ← D₁.rowLen_eq_card, hcw] at hcnt
    exact hcnt
  have hd_eq : D₁ = rectDiagram b a := by
    ext ⟨i, j⟩
    change (i, j) ∈ D₁ ↔ (i, j) ∈ rectDiagram b a
    rw [mem_rectDiagram]
    constructor
    · intro hd
      have hib : i < b := by
        have := skewTrace_q_lt (fun _ : Fin a => le_refl b) tr hd (Finset.notMem_empty _)
        rwa [hq_eq hd] at this
      exact ⟨hib, by rw [← hrl i hib]; exact D₁.mem_iff_lt_rowLen.1 hd⟩
    · rintro ⟨hib, hja⟩
      exact D₁.mem_iff_lt_rowLen.2 (by rw [hrl i hib]; exact hja)
  refine ⟨hd_eq, fun {i j} hd => ?_⟩
  obtain ⟨hib, hja⟩ := mem_rectDiagram.1 (hd_eq ▸ hd)
  have hteq := skewTrace_t_eq_from_q (fun _ _ _ => le_refl b) tr hd (Finset.notMem_empty _)
  have hcard : ((skewSet ⊥ D₁).filter fun p =>
      tr.qFun p.1 p.2 = tr.qFun i j ∧ j ≤ p.2).card = a - j := by
    rw [hq_eq hd]
    refine (Finset.card_bij (fun p _ => p.2 - j) (fun p hp => ?_)
      (fun p1 h1 p2 h2 he => ?_) (fun d hd' => ?_)).trans (Finset.card_range (a - j))
    · obtain ⟨hm, hq, hjle⟩ := Finset.mem_filter.1 hp
      obtain ⟨hpd, _⟩ := mem_skewSet.1 hm
      obtain ⟨_, hpj⟩ := mem_rectDiagram.1 (hd_eq ▸ hpd)
      exact Finset.mem_range.2 (by omega)
    · obtain ⟨hm1, hq1, hj1⟩ := Finset.mem_filter.1 h1
      obtain ⟨hm2, hq2, hj2⟩ := Finset.mem_filter.1 h2
      have hi1 := (hq_eq (mem_skewSet.1 hm1).1).symm.trans hq1
      have hi2 := (hq_eq (mem_skewSet.1 hm2).1).symm.trans hq2
      exact Prod.ext (hi1.trans hi2.symm) (by omega)
    · have hdlt := Finset.mem_range.1 hd'
      have hdm : (i, j + d) ∈ D₁ := hd_eq.symm ▸ mem_rectDiagram.2 ⟨hib, by omega⟩
      exact ⟨(i, j + d), Finset.mem_filter.2
        ⟨mem_skewSet.2 ⟨hdm, Finset.notMem_empty _⟩, hq_eq hdm, by omega⟩, by dsimp; omega⟩
  rw [hcard] at hteq
  have hent := tr.entry_eq hd (Finset.notMem_empty _)
  change T₁ i j = _ at hent
  rw [hent, hq_eq hd]; omega

/-! ## Stembridge uniqueness for `rectPerm a b ⊕ fatHookPerm x₁ x₂ y₁ y₂` -/

/-- A weakly increasing sequence on `Fin L` is uniquely determined by its level multiplicities. -/
private lemma mono_row_unique {L : ℕ} {f g : ℕ → ℕ} {j0 : ℕ}
    (hf : ∀ {j1 j2}, j0 ≤ j1 → j1 < j2 → j2 < j0 + L → f j1 ≤ f j2)
    (hg : ∀ {j1 j2}, j0 ≤ j1 → j1 < j2 → j2 < j0 + L → g j1 ≤ g j2)
    (hcnt : ∀ v, ((Finset.range L).filter fun d => f (j0 + d) = v).card =
      ((Finset.range L).filter fun d => g (j0 + d) = v).card) :
    ∀ d < L, f (j0 + d) = g (j0 + d) := by
  have hle_cnt : ∀ v, ((Finset.range L).filter fun d => f (j0 + d) ≤ v).card =
      ((Finset.range L).filter fun d => g (j0 + d) ≤ v).card := by
    intro v
    induction v with
    | zero => simpa using hcnt 0
    | succ v ih =>
      have hsplit : ∀ h : ℕ → ℕ,
          ((Finset.range L).filter fun d => h (j0 + d) ≤ v + 1) =
            ((Finset.range L).filter fun d => h (j0 + d) ≤ v) ∪
            ((Finset.range L).filter fun d => h (j0 + d) = v + 1) := fun h => by
        ext d; simp; omega
      have hdisj : ∀ h : ℕ → ℕ, Disjoint
          ((Finset.range L).filter fun d => h (j0 + d) ≤ v)
          ((Finset.range L).filter fun d => h (j0 + d) = v + 1) := fun h =>
        Finset.disjoint_filter.2 fun _ _ h1 h2 => by omega
      rw [hsplit f, hsplit g, Finset.card_union_of_disjoint (hdisj f),
        Finset.card_union_of_disjoint (hdisj g), ih, hcnt (v + 1)]
  have hsymm : ∀ {f' g' : ℕ → ℕ},
      (∀ {j1 j2}, j0 ≤ j1 → j1 < j2 → j2 < j0 + L → f' j1 ≤ f' j2) →
      (∀ {j1 j2}, j0 ≤ j1 → j1 < j2 → j2 < j0 + L → g' j1 ≤ g' j2) →
      (∀ v, ((Finset.range L).filter fun d => f' (j0 + d) ≤ v).card =
        ((Finset.range L).filter fun d => g' (j0 + d) ≤ v).card) →
      ∀ d < L, g' (j0 + d) ≤ f' (j0 + d) := by
    intro f' g' hf' hg' hlc d hd
    by_contra hgt
    have hlt : f' (j0 + d) < g' (j0 + d) := by omega
    have h1 : d + 1 ≤ ((Finset.range L).filter fun e => f' (j0 + e) ≤ f' (j0 + d)).card := by
      calc d + 1 = (Finset.range (d + 1)).card := (Finset.card_range _).symm
        _ ≤ ((Finset.range L).filter fun e => f' (j0 + e) ≤ f' (j0 + d)).card := by
          refine Finset.card_le_card fun e he => ?_
          have he' : e ≤ d := by have := Finset.mem_range.1 he; omega
          refine Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), ?_⟩
          rcases eq_or_lt_of_le he' with rfl | hlt'
          · exact le_refl _
          · exact hf' (by omega) (by omega) (by omega)
    have h2 : ((Finset.range L).filter fun e => g' (j0 + e) ≤ f' (j0 + d)).card ≤ d := by
      calc ((Finset.range L).filter fun e => g' (j0 + e) ≤ f' (j0 + d)).card
          ≤ (Finset.range d).card := by
            refine Finset.card_le_card fun e he => ?_
            obtain ⟨heL, hge⟩ := Finset.mem_filter.1 he
            have heL' := Finset.mem_range.1 heL
            apply Finset.mem_range.2
            by_contra hde
            rcases eq_or_lt_of_le (not_lt.1 hde) with rfl | hlt'
            · omega
            · have := hg' (by omega) (show j0 + d < j0 + e by omega) (by omega)
              omega
        _ = d := Finset.card_range d
    rw [hlc (f' (j0 + d))] at h1
    omega
  intro d hd
  exact le_antisymm (hsymm hg hf (fun v => (hle_cnt v).symm) d hd) (hsymm hf hg hle_cnt d hd)

/-- Universal bottom-alignment lemma for anti-Yamanouchi skew fillings: on rows `i ≥ i₀` beneath
the entire inner boundary (`∀ j < a, gcol j ≤ i₀`), every entry equals `m - bcol j + i`. -/
private lemma antiYam_eq_of_ge {a m i₀ : ℕ} {gcol bcol : ℕ → ℕ}
    (hb_anti : ∀ {j1 j2}, j1 ≤ j2 → j2 < a → bcol j2 ≤ bcol j1)
    (hg_le : ∀ j < a, gcol j ≤ i₀)
    {F : Finset (ℕ × ℕ)}
    (hmem_F : ∀ {i j}, (i, j) ∈ F ↔ j < a ∧ gcol j ≤ i ∧ i < bcol j)
    {B : ℕ → ℕ → ℕ}
    (hB_lt : ∀ {i j}, (i, j) ∈ F → B i j < m)
    (hB_row : ∀ {i j1 j2}, j1 < j2 → (i, j1) ∈ F → (i, j2) ∈ F → B i j1 ≤ B i j2)
    (hB_col : ∀ {i1 i2 j}, i1 < i2 → (i1, j) ∈ F → (i2, j) ∈ F → B i1 j < B i2 j)
    (hB_anti : ∀ {i j}, (i, j) ∈ F → ∀ v, v + 1 < m →
      (F.filter fun p => (p.2 < j ∨ (p.2 = j ∧ i ≤ p.1)) ∧ B p.1 p.2 = v).card ≤
        (F.filter fun p => (p.2 < j ∨ (p.2 = j ∧ i ≤ p.1)) ∧ B p.1 p.2 = v + 1).card) :
    ∀ {j i}, j < a → i₀ ≤ i → i < bcol j → B i j = m + i - bcol j := by
  have hB_ub : ∀ {j i}, (i, j) ∈ F → B i j + (bcol j - i) ≤ m := by
    intro j i hij
    obtain ⟨hja, hgi, hib⟩ := hmem_F.1 hij
    obtain ⟨d, hd⟩ : ∃ d, bcol j - 1 - i = d := ⟨_, rfl⟩
    induction d generalizing i with
    | zero =>
      have : i = bcol j - 1 := by omega
      have := hB_lt hij; omega
    | succ d ih =>
      have hnext : (i + 1, j) ∈ F := hmem_F.2 ⟨hja, by omega, by omega⟩
      have h1 := ih hnext (by omega)
      have h2 := hB_col (show i < i + 1 by omega) hij hnext
      omega
  intro j
  induction j using Nat.strong_induction_on with
  | h j ihj =>
    intro i hja hi0 hib
    obtain ⟨d, hd⟩ : ∃ d, bcol j - 1 - i = d := ⟨_, rfl⟩
    induction d generalizing i with
    | zero =>
      have hi_eq : i = bcol j - 1 := by omega
      have hij : (i, j) ∈ F := hmem_F.2 ⟨hja, (hg_le j hja).trans hi0, hib⟩
      have hub := hB_ub hij
      by_contra hne
      set v := B i j
      have hv_lt : v + 1 < m := by omega
      have hpref := hB_anti hij v hv_lt
      have hsub_col : (F.filter fun p => p.2 < j ∧ B p.1 p.2 = v + 1).card ≤
          (F.filter fun p => p.2 < j ∧ B p.1 p.2 = v).card := by
        refine Finset.card_le_card_of_injOn (fun p => (p.1 - 1, p.2)) (fun ⟨i', j'⟩ hp => ?_)
          (fun ⟨i1, j1⟩ h1 ⟨i2, j2⟩ h2 he => ?_)
        · obtain ⟨hm', hj', hbv⟩ := Finset.mem_filter.1 hp
          dsimp at hj' hbv ⊢
          obtain ⟨hja', hgi', hib'⟩ := hmem_F.1 hm'
          have hij' : (i, j') ∈ F :=
            hmem_F.2 ⟨hja', (hg_le j' hja').trans hi0,
              lt_of_lt_of_le hib (hb_anti (le_of_lt hj') hja)⟩
          have hrw : B i j' ≤ v := hB_row hj' hij' hij
          have hgt_i : i < i' := by
            by_contra hle_i
            rcases eq_or_lt_of_le (not_lt.1 hle_i) with rfl | hlt_i
            · omega
            · have := hB_col hlt_i hm' hij'; omega
          have hi'1_ge : i₀ ≤ i' - 1 := by omega
          have hm1 : (i' - 1, j') ∈ F :=
            hmem_F.2 ⟨hja', (hg_le j' hja').trans hi'1_ge, by omega⟩
          have heq1 := ihj j' hj' hja' (by omega) hib'
          have heq2 := ihj j' hj' hja' hi'1_ge (by omega)
          exact Finset.mem_filter.2 ⟨hm1, hj', by dsimp; omega⟩
        · obtain ⟨hm1, hj1, hbv1⟩ := Finset.mem_filter.1 h1
          obtain ⟨hm2, hj2, hbv2⟩ := Finset.mem_filter.1 h2
          dsimp at *
          have hij1 : (i, j1) ∈ F := hmem_F.2 ⟨by omega, (hg_le j1 (by omega)).trans hi0,
            lt_of_lt_of_le hib (hb_anti (le_of_lt hj1) hja)⟩
          have h1gt : 0 < i1 := by
            by_contra h0
            have hi10 : i1 = 0 := by omega
            subst hi10
            have h1' : B 0 j1 ≤ B i j1 :=
              if h : 0 < i then le_of_lt (hB_col h hm1 hij1)
              else le_of_eq (by congr 1; omega)
            have h2' : B i j1 ≤ v := hB_row hj1 hij1 hij
            omega
          have hj_eq : j1 = j2 := (Prod.mk.inj he).2
          subst hj_eq
          have h2gt : 0 < i2 := by
            by_contra h0
            have hi20 : i2 = 0 := by omega
            subst hi20
            have h1' : B 0 j1 ≤ B i j1 :=
              if h : 0 < i then le_of_lt (hB_col h hm2 hij1)
              else le_of_eq (by congr 1; omega)
            have h2' : B i j1 ≤ v := hB_row hj1 hij1 hij
            omega
          have hi_eq' : i1 - 1 = i2 - 1 := (Prod.mk.inj he).1
          exact Prod.ext (by omega) rfl
      have hcur_v : (F.filter fun p =>
          (p.2 < j ∨ (p.2 = j ∧ i ≤ p.1)) ∧ B p.1 p.2 = v) =
          insert (i, j) (F.filter fun p => p.2 < j ∧ B p.1 p.2 = v) := by
        ext ⟨i', j'⟩
        simp only [Finset.mem_filter, Finset.mem_insert, Prod.mk.injEq]
        constructor
        · rintro ⟨hm', (hj' | ⟨rfl, hle_i⟩), hbv⟩
          · exact Or.inr ⟨hm', hj', hbv⟩
          · have := (hmem_F.1 hm').2.2; left; exact ⟨by omega, rfl⟩
        · rintro (⟨rfl, rfl⟩ | ⟨hm', hj', hbv⟩)
          · exact ⟨hij, Or.inr ⟨rfl, le_refl _⟩, rfl⟩
          · exact ⟨hm', Or.inl hj', hbv⟩
      have hcur_v1 : (F.filter fun p =>
          (p.2 < j ∨ (p.2 = j ∧ i ≤ p.1)) ∧ B p.1 p.2 = v + 1) =
          (F.filter fun p => p.2 < j ∧ B p.1 p.2 = v + 1) := by
        ext ⟨i', j'⟩
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hm', (hj' | ⟨rfl, hle_i⟩), hbv⟩
          · exact ⟨hm', hj', hbv⟩
          · have : i' = i := by have := (hmem_F.1 hm').2.2; omega
            subst this; omega
        · rintro ⟨hm', hj', hbv⟩; exact ⟨hm', Or.inl hj', hbv⟩
      rw [hcur_v, Finset.card_insert_of_notMem (by simp), hcur_v1] at hpref
      omega
    | succ d ihd =>
      have hij : (i, j) ∈ F := hmem_F.2 ⟨hja, (hg_le j hja).trans hi0, hib⟩
      have hnext_eq : B (i + 1) j = m + (i + 1) - bcol j :=
        ihd (by omega) (by omega) (by omega)
      have hnext : (i + 1, j) ∈ F :=
        hmem_F.2 ⟨hja, (hg_le j hja).trans (by omega), by omega⟩
      have hlt_next : B i j < B (i + 1) j := hB_col (by omega) hij hnext
      have hub : B i j ≤ m + i - bcol j := by omega
      by_contra hne
      set v := B i j
      have hv_lt : v + 1 < B (i + 1) j := by omega
      have hvm : v + 1 < m := by have := hB_lt hnext; omega
      have hpref := hB_anti hij v hvm
      have hsub_col : (F.filter fun p => p.2 < j ∧ B p.1 p.2 = v + 1).card ≤
          (F.filter fun p => p.2 < j ∧ B p.1 p.2 = v).card := by
        refine Finset.card_le_card_of_injOn (fun p => (p.1 - 1, p.2)) (fun ⟨i', j'⟩ hp => ?_)
          (fun ⟨i1, j1⟩ h1 ⟨i2, j2⟩ h2 he => ?_)
        · obtain ⟨hm', hj', hbv⟩ := Finset.mem_filter.1 hp
          dsimp at hj' hbv ⊢
          obtain ⟨hja', _, hib'⟩ := hmem_F.1 hm'
          have hij' : (i, j') ∈ F :=
            hmem_F.2 ⟨hja', (hg_le j' hja').trans hi0,
              lt_of_lt_of_le hib (hb_anti (le_of_lt hj') hja)⟩
          have hrw : B i j' ≤ v := hB_row hj' hij' hij
          have hgt_i : i < i' := by
            by_contra hle_i
            rcases eq_or_lt_of_le (not_lt.1 hle_i) with rfl | hlt_i
            · omega
            · have := hB_col hlt_i hm' hij'; omega
          have hi'1_ge : i₀ ≤ i' - 1 := by omega
          have hm1 : (i' - 1, j') ∈ F :=
            hmem_F.2 ⟨hja', (hg_le j' hja').trans hi'1_ge, by omega⟩
          have heq1 := ihj j' hj' hja' (by omega) hib'
          have heq2 := ihj j' hj' hja' hi'1_ge (by omega)
          exact Finset.mem_filter.2 ⟨hm1, hj', by dsimp; omega⟩
        · obtain ⟨hm1, hj1, hbv1⟩ := Finset.mem_filter.1 h1
          obtain ⟨hm2, hj2, hbv2⟩ := Finset.mem_filter.1 h2
          dsimp at *
          have hj_eq : j1 = j2 := (Prod.mk.inj he).2
          subst hj_eq
          have hij1 : (i, j1) ∈ F := hmem_F.2 ⟨by omega, (hg_le j1 (by omega)).trans hi0,
            lt_of_lt_of_le hib (hb_anti (le_of_lt hj1) hja)⟩
          have hpos : ∀ ix, (ix, j1) ∈ F → B ix j1 = v + 1 → 0 < ix := fun ix hmx hbx => by
            by_contra h0
            have hix : ix = 0 := by omega
            subst hix
            have h1' : B 0 j1 ≤ B i j1 :=
              if h : 0 < i then le_of_lt (hB_col h hmx hij1)
              else le_of_eq (by congr 1; omega)
            have h2' : B i j1 ≤ v := hB_row hj1 hij1 hij
            omega
          have := hpos i1 hm1 hbv1
          have := hpos i2 hm2 hbv2
          have := (Prod.mk.inj he).1
          exact Prod.ext (by omega) rfl
      have hcur_v : (F.filter fun p =>
          (p.2 < j ∨ (p.2 = j ∧ i ≤ p.1)) ∧ B p.1 p.2 = v) =
          insert (i, j) (F.filter fun p => p.2 < j ∧ B p.1 p.2 = v) := by
        ext ⟨i', j'⟩
        simp only [Finset.mem_filter, Finset.mem_insert, Prod.mk.injEq]
        constructor
        · rintro ⟨hm', (hj' | ⟨rfl, hle_i⟩), hbv⟩
          · exact Or.inr ⟨hm', hj', hbv⟩
          · rcases eq_or_lt_of_le hle_i with rfl | hlt_i
            · exact Or.inl ⟨rfl, rfl⟩
            · have := hB_col hlt_i hij hm'; omega
        · rintro (⟨rfl, rfl⟩ | ⟨hm', hj', hbv⟩)
          · exact ⟨hij, Or.inr ⟨rfl, le_refl _⟩, rfl⟩
          · exact ⟨hm', Or.inl hj', hbv⟩
      have hcur_v1 : (F.filter fun p =>
          (p.2 < j ∨ (p.2 = j ∧ i ≤ p.1)) ∧ B p.1 p.2 = v + 1) =
          (F.filter fun p => p.2 < j ∧ B p.1 p.2 = v + 1) := by
        ext ⟨i', j'⟩
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hm', (hj' | ⟨hej, hle_i⟩), hbv⟩
          · exact ⟨hm', hj', hbv⟩
          · have hej' : j' = j := hej
            have hm'' : (i', j) ∈ F := by rwa [← hej']
            have hbv' : B i' j = v + 1 := by rwa [← hej']
            rcases eq_or_lt_of_le hle_i with rfl | hlt_i
            · omega
            · have hle_n : B (i + 1) j ≤ B i' j :=
                if h : i + 1 < i' then le_of_lt (hB_col h hnext hm'')
                else le_of_eq (by congr 1; omega)
              omega
        · rintro ⟨hm', hj', hbv⟩; exact ⟨hm', Or.inl hj', hbv⟩
      rw [hcur_v, Finset.card_insert_of_notMem (by simp), hcur_v1] at hpref
      omega

private lemma conjWeight_fatHookC (x₁ x₂ y₁ y₂ q : ℕ) :
    conjWeight (fatHookC x₁ x₂ y₁ y₂) q =
      if q < y₁ then x₁ + x₂ else if q < y₁ + y₂ then x₂ else 0 := by
  unfold conjWeight fatHookC
  by_cases h1 : q < y₁
  · have heq : (Finset.univ.filter fun t : Fin (x₁ + x₂) =>
        q < if t.1 < x₁ then y₁ else y₁ + y₂) = Finset.univ := by
      ext t; simp; split_ifs <;> omega
    simp [h1, heq]
  · by_cases h2 : q < y₁ + y₂
    · simp only [h1, h2, ↓reduceIte]
      refine (Finset.card_bij (fun t _ => t.1 - x₁) (fun t ht => ?_)
        (fun t1 h1' t2 h2' he => ?_) (fun d hd => ?_)).trans (Finset.card_range x₂)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
        split_ifs at ht with hlt
        · omega
        · exact Finset.mem_range.2 (by omega)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1' h2'
        have g1 : x₁ ≤ t1.1 := by by_contra h; rw [if_pos (not_le.1 h)] at h1'; omega
        have g2 : x₁ ≤ t2.1 := by by_contra h; rw [if_pos (not_le.1 h)] at h2'; omega
        exact Fin.ext (by omega)
      · have hd' := Finset.mem_range.1 hd
        refine ⟨⟨x₁ + d, by omega⟩, ?_, by dsimp; omega⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        split_ifs <;> omega
    · simp only [h1, h2, ↓reduceIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro t _; split_ifs <;> omega

/-- Uniqueness of the `Q`-tableau for `a ≤ 2 ∨ b ≤ 2 ∨ x₂ ≤ 1 ∨ y₁ ≤ 1 ∨ y₂ ≤ 1`. -/
private lemma skew_fatHook_unique_via_Q {a b x₁ x₂ y₁ y₂ : ℕ}
    (hcase : a ≤ 2 ∨ b ≤ 2 ∨ x₂ ≤ 1 ∨ y₁ ≤ 1 ∨ y₂ ≤ 1)
    {D : YoungDiagram} (hle : rectDiagram b a ≤ D) {S₁ S₂ : ℕ → ℕ → ℕ}
    (hS₁ : IsSkewEG (grassPerm (x₁ + x₂) (y₁ + y₂) (fatHookC x₁ x₂ y₁ y₂)
      (fatHookC_mono x₁ x₂ y₁ y₂) (fatHookC_le x₁ x₂ y₁ y₂)) (rectDiagram b a) D S₁)
    (hS₂ : IsSkewEG (grassPerm (x₁ + x₂) (y₁ + y₂) (fatHookC x₁ x₂ y₁ y₂)
      (fatHookC_mono x₁ x₂ y₁ y₂) (fatHookC_le x₁ x₂ y₁ y₂)) (rectDiagram b a) D S₂) :
    S₁ = S₂ := by
  set D₁ := rectDiagram b a
  set c := fatHookC x₁ x₂ y₁ y₂
  have hc := fatHookC_mono x₁ x₂ y₁ y₂
  have hcs := fatHookC_le x₁ x₂ y₁ y₂
  obtain ⟨tr₁⟩ := skew_trace_of_isSkewEG c hc hcs hS₁
  obtain ⟨tr₂⟩ := skew_trace_of_isSkewEG c hc hcs hS₂
  have hna : ∀ {i j}, a ≤ j → (i, j) ∉ D₁ := fun hj hm => by
    have := (mem_rectDiagram.1 hm).2; omega
  have hnb : ∀ {i j}, b ≤ i → (i, j) ∉ D₁ := fun hi hm => by
    have := (mem_rectDiagram.1 hm).1; omega
  set SW : Finset (ℕ × ℕ) := (skewSet D₁ D).filter fun p => p.2 < a
  have hmem_SW : ∀ {i j}, (i, j) ∈ SW ↔ (i, j) ∈ D ∧ b ≤ i ∧ j < a := by
    intro i j
    simp only [SW, D₁, Finset.mem_filter, mem_skewSet, mem_rectDiagram]
    exact ⟨fun ⟨⟨hd, hn⟩, hj⟩ => ⟨hd, not_lt.1 fun hi => hn ⟨hi, hj⟩, hj⟩,
      fun ⟨hd, hi, hj⟩ => ⟨⟨hd, fun ⟨hi', _⟩ => not_lt.2 hi hi'⟩, hj⟩⟩
  let al : ℕ → ℕ := fun q => D.rowLen q - a
  let e : ℕ → ℕ := fun q => conjWeight c q - al q
  have hne_card : ∀ {S} (tr : SkewTraceData c D₁ D S) (q : ℕ),
      ((skewSet D₁ D).filter fun p => a ≤ p.2 ∧ tr.qFun p.1 p.2 = q).card = al q := by
    intro S tr q
    refine (Finset.card_bij (fun p _ => p.2 - a) (fun p hp => ?_)
      (fun p1 h1 p2 h2 he => ?_) (fun d hd => ?_)).trans (Finset.card_range (al q))
    · obtain ⟨hm, hja, hq⟩ := Finset.mem_filter.1 hp
      have hpd := (mem_skewSet.1 hm).1
      have hiq : p.1 = q := (skewTrace_q_eq_row_of_ge tr hna hpd hja).symm.trans hq
      subst hiq
      have := D.mem_iff_lt_rowLen.1 hpd
      exact Finset.mem_range.2 (by dsimp [al]; omega)
    · obtain ⟨hm1, hj1, hq1⟩ := Finset.mem_filter.1 h1
      obtain ⟨hm2, hj2, hq2⟩ := Finset.mem_filter.1 h2
      have hi1 := (skewTrace_q_eq_row_of_ge tr hna (mem_skewSet.1 hm1).1 hj1).symm.trans hq1
      have hi2 := (skewTrace_q_eq_row_of_ge tr hna (mem_skewSet.1 hm2).1 hj2).symm.trans hq2
      exact Prod.ext (hi1.trans hi2.symm) (by omega)
    · have hd' := Finset.mem_range.1 hd
      have hdm : (q, a + d) ∈ D := D.mem_iff_lt_rowLen.2 (by dsimp [al] at hd'; omega)
      exact ⟨(q, a + d), Finset.mem_filter.2 ⟨mem_skewSet.2 ⟨hdm, hna (by omega)⟩, by omega,
        skewTrace_q_eq_row_of_ge tr hna hdm (by omega)⟩, by dsimp; omega⟩
  have hsw_card : ∀ {S} (tr : SkewTraceData c D₁ D S) (q : ℕ),
      (SW.filter fun p => tr.qFun p.1 p.2 = q).card = e q ∧ al q ≤ conjWeight c q := by
    intro S tr q
    have htot := skewTrace_q_count tr q
    have hsplit : ((skewSet D₁ D).filter fun p => tr.qFun p.1 p.2 = q) =
        (SW.filter fun p => tr.qFun p.1 p.2 = q) ∪
        ((skewSet D₁ D).filter fun p => a ≤ p.2 ∧ tr.qFun p.1 p.2 = q) := by
      ext p; simp only [SW, Finset.mem_union, Finset.mem_filter]; constructor
      · rintro ⟨hm, hq⟩
        by_cases hj : p.2 < a
        · exact Or.inl ⟨⟨hm, hj⟩, hq⟩
        · exact Or.inr ⟨hm, by omega, hq⟩
      · rintro (⟨⟨hm, _⟩, hq⟩ | ⟨hm, _, hq⟩) <;> exact ⟨hm, hq⟩
    have hdisj : Disjoint (SW.filter fun p => tr.qFun p.1 p.2 = q)
        ((skewSet D₁ D).filter fun p => a ≤ p.2 ∧ tr.qFun p.1 p.2 = q) :=
      Finset.disjoint_left.2 fun p h1 h2 => by
        have := (Finset.mem_filter.1 (Finset.mem_filter.1 h1).1).2
        have := (Finset.mem_filter.1 h2).2.1; omega
    rw [hsplit, Finset.card_union_of_disjoint hdisj, hne_card tr q] at htot
    exact ⟨by dsimp [e]; omega, by omega⟩
  have hsw_anti : ∀ {S} (tr : SkewTraceData c D₁ D S) {q : ℕ}, 0 < q →
      conjWeight c q = conjWeight c (q - 1) →
      ∀ (i j : ℕ), (SW.filter fun p => (p.2 < j ∨ (p.2 = j ∧ i ≤ p.1)) ∧
        tr.qFun p.1 p.2 = q - 1).card ≤
      (SW.filter fun p => (p.2 < j ∨ (p.2 = j ∧ i ≤ p.1)) ∧
        tr.qFun p.1 p.2 = q).card := by
    intro S tr q hq hcw i j
    let P : ℕ × ℕ → Prop := fun p => a ≤ p.2 ∨ ¬ (p.2 < j ∨ (p.2 = j ∧ i ≤ p.1))
    let : DecidablePred P := fun p =>
      by dsimp only [P]; infer_instance
    have hup : ∀ {p1 p2}, skewOrder p1 p2 → P p1 → P p2 := by
      intro p1 p2 h12 hp1
      by_cases h2a : a ≤ p2.2
      · exact Or.inl h2a
      · right
        rcases hp1 with h1a | hn1
        · rcases h12 with h | ⟨h, _⟩ <;> omega
        · rcases h12 with h | ⟨h, h'⟩ <;> omega
    have hsuf := skewTrace_q_suffix_le tr hq P hup
    have hcompl : ∀ r, ((skewSet D₁ D).filter fun p => P p ∧ tr.qFun p.1 p.2 = r).card +
        (SW.filter fun p => (p.2 < j ∨ (p.2 = j ∧ i ≤ p.1)) ∧ tr.qFun p.1 p.2 = r).card =
        conjWeight c r := by
      intro r
      rw [← Finset.card_union_of_disjoint, ← skewTrace_q_count tr r]
      · congr 1; ext p
        simp only [SW, P, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨hm, hp, hr⟩ | ⟨⟨hm, _⟩, _, hr⟩) <;> exact ⟨hm, hr⟩
        · rintro ⟨hm, hr⟩
          by_cases hpa : p.2 < a
          · by_cases hc' : p.2 < j ∨ (p.2 = j ∧ i ≤ p.1)
            · exact Or.inr ⟨⟨hm, hpa⟩, hc', hr⟩
            · exact Or.inl ⟨hm, Or.inr hc', hr⟩
          · exact Or.inl ⟨hm, Or.inl (by omega), hr⟩
      · refine Finset.disjoint_left.2 fun p h1 h2 => ?_
        obtain ⟨_, hp, _⟩ := Finset.mem_filter.1 h1
        obtain ⟨hm2, hc', _⟩ := Finset.mem_filter.1 h2
        have hpa : p.2 < a := (Finset.mem_filter.1 hm2).2
        rcases hp with ha' | hnc
        · omega
        · exact hnc hc'
    have h1 := hcompl q
    have h2 := hcompl (q - 1)
    omega
  -- Step 1: Inner A-region {p ∈ SW : qFun p < y₁} is uniquely fixed for both tr₁ and tr₂.
  let gcol : ℕ → ℕ := fun j => ((Finset.range y₁).filter fun q => j < e q).card
  have he_mono_A : ∀ {q1 q2}, q1 ≤ q2 → q2 < y₁ → e q1 ≤ e q2 := by
    intro q1 q2 h12 h2
    have hal : al q2 ≤ al q1 := by have := D.rowLen_anti q1 q2 h12; dsimp [al]; omega
    have hc1 : conjWeight c q1 = x₁ + x₂ := by
      rw [conjWeight_fatHookC]; simp [show q1 < y₁ by omega]
    have hc2 : conjWeight c q2 = x₁ + x₂ := by rw [conjWeight_fatHookC]; simp [h2]
    dsimp [e]; omega
  have hgcol_anti : ∀ {j1 j2}, j1 ≤ j2 → gcol j2 ≤ gcol j1 := fun h12 =>
    Finset.card_le_card fun q hq => by
      obtain ⟨hr, hlt⟩ := Finset.mem_filter.1 hq
      exact Finset.mem_filter.2 ⟨hr, lt_of_le_of_lt h12 hlt⟩
  have hA_fixed : ∀ {S} (tr : SkewTraceData c D₁ D S),
      (∀ j < a, b + gcol j ≤ D.colLen j) ∧
      (∀ {i j}, (i, j) ∈ SW → (tr.qFun i j < y₁ ↔ i < b + gcol j)) ∧
      (∀ {j i}, j < a → i < gcol j → tr.qFun (b + i) j = y₁ + i - gcol j) := by
    intro S tr
    let GA : Finset (ℕ × ℕ) :=
      (SW.filter fun p => tr.qFun p.1 p.2 < y₁).image fun p => (p.1 - b, p.2)
    let acol : ℕ → ℕ := fun j =>
      (SW.filter fun p => p.2 = j ∧ tr.qFun p.1 p.2 < y₁).card
    have hacol_mem : ∀ {i j}, (i, j) ∈ SW → (tr.qFun i j < y₁ ↔ i < b + acol j) := by
      intro i j hij
      obtain ⟨hd, hbi, hja⟩ := hmem_SW.1 hij
      have hlow : ∀ {i1 i2}, b ≤ i1 → i1 ≤ i2 → (i2, j) ∈ D →
          tr.qFun i2 j < y₁ → tr.qFun i1 j < y₁ := by
        intro i1 i2 hb1 h12 hd2 hlt
        rcases eq_or_lt_of_le h12 with rfl | hlt'
        · exact hlt
        · exact lt_trans (tr.q_col_strict hlt' (D.up_left_mem (le_of_lt hlt') (le_refl _) hd2)
            (hnb hb1) hd2) hlt
      constructor
      · intro hlt
        have hsub : (i - b) + 1 ≤ acol j := by
          calc (i - b) + 1 = (Finset.range ((i - b) + 1)).card := (Finset.card_range _).symm
            _ ≤ acol j := by
              refine Finset.card_le_card_of_injOn (fun d => (b + d, j)) (fun d hd' => ?_)
                (fun _ _ _ _ he => by have := (Prod.mk.inj he).1; omega)
              have hd'' : d < (i - b) + 1 := Finset.mem_range.1 hd'
              have hdm : (b + d, j) ∈ D := D.up_left_mem (by omega) (le_refl _) hd
              exact Finset.mem_filter.2 ⟨hmem_SW.2 ⟨hdm, by omega, hja⟩, rfl,
                hlow (Nat.le_add_right b d) (show b + d ≤ i by omega) hd hlt⟩
        omega
      · intro hlt
        by_contra hge
        have hsub : acol j ≤ i - b := by
          calc acol j ≤ (Finset.range (i - b)).card := by
                refine Finset.card_le_card_of_injOn (fun p => p.1 - b) (fun ⟨i', j'⟩ hp => ?_)
                  (fun ⟨i1, j1⟩ h1 ⟨i2, j2⟩ h2 he => ?_)
                · obtain ⟨hm', hj', hq'⟩ := Finset.mem_filter.1 hp
                  dsimp at hj' hq' ⊢; subst hj'
                  obtain ⟨hd', hbi', _⟩ := hmem_SW.1 hm'
                  apply Finset.mem_range.2
                  by_contra hge'
                  have := hlow hbi (by omega) hd' hq'; omega
                · obtain ⟨hm1, hj1, _⟩ := Finset.mem_filter.1 h1
                  obtain ⟨hm2, hj2, _⟩ := Finset.mem_filter.1 h2
                  dsimp at *; subst hj1; subst hj2
                  have := (hmem_SW.1 hm1).2.1; have := (hmem_SW.1 hm2).2.1
                  exact Prod.ext (by omega) rfl
            _ = i - b := Finset.card_range _
        omega
    have hacol_le : ∀ j < a, b + acol j ≤ D.colLen j := by
      intro j hja
      by_cases h0 : acol j = 0
      · rw [h0, add_zero]
        by_cases ha0 : a = 0
        · omega
        · by_cases hb0 : b = 0
          · simp [hb0]
          · have hbm : b - 1 < b := Nat.sub_lt (Nat.pos_of_ne_zero hb0) Nat.one_pos
            have := D.mem_iff_lt_colLen.1 (hle (mem_rectDiagram.2 ⟨hbm, hja⟩)); omega
      · obtain ⟨⟨i', j'⟩, hp⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero h0)
        obtain ⟨hm', hj', _⟩ := Finset.mem_filter.1 hp
        dsimp at hj'; rw [hj'] at hm'
        by_contra hgt
        have hcd : D.colLen j < b + acol j := by omega
        have hbd : b ≤ D.colLen j := by
          have := D.mem_iff_lt_colLen.1 (hmem_SW.1 hm').1
          have := (hmem_SW.1 hm').2.1; omega
        have hsub : acol j ≤ D.colLen j - b := by
          calc acol j ≤ (Finset.range (D.colLen j - b)).card := by
                refine Finset.card_le_card_of_injOn (fun p => p.1 - b) (fun ⟨ix, jx⟩ hpx => ?_)
                  (fun ⟨i1, j1⟩ h1 ⟨i2, j2⟩ h2 he => ?_)
                · obtain ⟨hmx, hjx, _⟩ := Finset.mem_filter.1 hpx
                  dsimp at hjx ⊢; subst hjx
                  have := D.mem_iff_lt_colLen.1 (hmem_SW.1 hmx).1
                  have := (hmem_SW.1 hmx).2.1
                  exact Finset.mem_range.2 (by omega)
                · obtain ⟨hm1, hj1, _⟩ := Finset.mem_filter.1 h1
                  obtain ⟨hm2, hj2, _⟩ := Finset.mem_filter.1 h2
                  dsimp at *; subst hj1; subst hj2
                  have := (hmem_SW.1 hm1).2.1; have := (hmem_SW.1 hm2).2.1
                  exact Prod.ext (by omega) rfl
            _ = D.colLen j - b := Finset.card_range _
        omega
    have hacol_anti : ∀ {j1 j2}, j1 ≤ j2 → j2 < a → acol j2 ≤ acol j1 := by
      intro j1 j2 h12 hj2
      by_cases h0 : acol j2 = 0
      · omega
      · have hi2 : (b + (acol j2 - 1), j2) ∈ D :=
          D.mem_iff_lt_colLen.2 (by have := hacol_le j2 hj2; omega)
        have hi1 : (b + (acol j2 - 1), j1) ∈ D := D.up_left_mem (le_refl _) h12 hi2
        have hq2 : tr.qFun (b + (acol j2 - 1)) j2 < y₁ :=
          (hacol_mem (hmem_SW.2 ⟨hi2, by omega, hj2⟩)).2 (by omega)
        have hq1 : tr.qFun (b + (acol j2 - 1)) j1 < y₁ :=
          lt_of_le_of_lt (if h : j1 < j2 then tr.q_row_weak h hi1 (hnb (by omega)) hi2
            else le_of_eq (by congr 1; omega)) hq2
        have := (hacol_mem (hmem_SW.2 ⟨hi1, by omega, by omega⟩)).1 hq1
        omega
    have hmem_GA : ∀ {i j}, (i, j) ∈ GA ↔ j < a ∧ 0 ≤ i ∧ i < acol j := by
      intro i j
      simp only [GA, Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨⟨i', j'⟩, ⟨hm', hq'⟩, he⟩
        obtain ⟨hi, hj⟩ := Prod.mk.inj he; dsimp at hi hj; subst hj
        obtain ⟨_, hbi', hja'⟩ := hmem_SW.1 hm'
        have := (hacol_mem hm').1 hq'
        exact ⟨hja', by omega⟩
      · rintro ⟨hja, hlt⟩
        have hd : (b + i, j) ∈ D := D.mem_iff_lt_colLen.2 (by have := hacol_le j hja; omega)
        have hm : (b + i, j) ∈ SW := hmem_SW.2 ⟨hd, by omega, hja⟩
        exact ⟨(b + i, j), ⟨hm, (hacol_mem hm).2 (by omega)⟩, Prod.ext (by dsimp; omega) rfl⟩
    have hA_val : ∀ {j i}, j < a → i < acol j → tr.qFun (b + i) j = y₁ + i - acol j := by
      refine fun {j i} hja hlt =>
        antiYam_eq_of_ge (a := a) (m := y₁) (i₀ := 0) (gcol := fun _ => 0) (bcol := acol)
          hacol_anti (fun _ _ => le_refl 0) hmem_GA (B := fun i' j' => tr.qFun (b + i') j')
          (fun {i' j'} hm => ?_) (fun {i' j1 j2} hj hm1 hm2 => ?_)
          (fun {i1 i2 j'} hi hm1 hm2 => ?_) (fun {i' j'} _ v hv => ?_) hja (Nat.zero_le i) hlt
      · obtain ⟨hja', _, hlt'⟩ := hmem_GA.1 hm
        have hd : (b + i', j') ∈ D := D.mem_iff_lt_colLen.2 (by have := hacol_le j' hja'; omega)
        exact (hacol_mem (hmem_SW.2 ⟨hd, by omega, hja'⟩)).2 (by omega)
      · obtain ⟨hj1, _, h1⟩ := hmem_GA.1 hm1
        obtain ⟨hj2, _, h2⟩ := hmem_GA.1 hm2
        exact tr.q_row_weak hj
          (D.mem_iff_lt_colLen.2 (by have := hacol_le j1 hj1; omega)) (hnb (by omega))
          (D.mem_iff_lt_colLen.2 (by have := hacol_le j2 hj2; omega))
      · obtain ⟨hja', _, h2⟩ := hmem_GA.1 hm2
        have := hacol_le j' hja'
        exact tr.q_col_strict (by omega)
          (D.mem_iff_lt_colLen.2 (by omega)) (hnb (by omega))
          (D.mem_iff_lt_colLen.2 (by omega))
      · have hcw : conjWeight c (v + 1) = conjWeight c v := by
          rw [conjWeight_fatHookC, conjWeight_fatHookC]
          simp [hv, show v < y₁ by omega]
        have hanti := hsw_anti tr (show 0 < v + 1 by omega) hcw (b + i') j'
        have hbij : ∀ u < y₁,
            (GA.filter fun p => (p.2 < j' ∨ (p.2 = j' ∧ i' ≤ p.1)) ∧
              tr.qFun (b + p.1) p.2 = u).card =
            (SW.filter fun p => (p.2 < j' ∨ (p.2 = j' ∧ b + i' ≤ p.1)) ∧
              tr.qFun p.1 p.2 = u).card := by
          intro u hu
          refine Finset.card_bij (fun p _ => (b + p.1, p.2)) (fun ⟨ix, jx⟩ hp => ?_)
            (fun ⟨i1, j1⟩ _ ⟨i2, j2⟩ _ he =>
              Prod.ext (by have := (Prod.mk.inj he).1; dsimp at this; omega) (Prod.mk.inj he).2)
            (fun ⟨ix, jx⟩ hp => ?_)
          · obtain ⟨hmg, hord, hqu⟩ := Finset.mem_filter.1 hp
            obtain ⟨hjax, _, hltx⟩ := hmem_GA.1 hmg
            have hdx : (b + ix, jx) ∈ D :=
              D.mem_iff_lt_colLen.2 (by have := hacol_le jx hjax; omega)
            refine Finset.mem_filter.2 ⟨hmem_SW.2 ⟨hdx, by omega, hjax⟩, ?_, hqu⟩
            dsimp at hord ⊢; omega
          · obtain ⟨hms, hord, hqu⟩ := Finset.mem_filter.1 hp
            dsimp at hord hqu
            obtain ⟨_, hbix, hjax⟩ := hmem_SW.1 hms
            have hltx := (hacol_mem hms).1 (hqu ▸ hu)
            refine ⟨(ix - b, jx), Finset.mem_filter.2
              ⟨hmem_GA.2 ⟨hjax, Nat.zero_le _, by omega⟩, by dsimp; omega, ?_⟩,
              Prod.ext (by dsimp; omega) rfl⟩
            dsimp; rwa [show b + (ix - b) = ix by omega]
        rw [hbij v (by omega), hbij (v + 1) hv]
        simpa using hanti
    have he_eq : ∀ q < y₁, e q = ((Finset.range a).filter fun j => y₁ ≤ q + acol j).card := by
      intro q hq
      rw [← (hsw_card tr q).1]
      refine Finset.card_bij (fun p _ => p.2) (fun ⟨ix, jx⟩ hp => ?_)
        (fun ⟨i1, j1⟩ h1 ⟨i2, j2⟩ h2 he => ?_) (fun j hj => ?_)
      · obtain ⟨hms, hqu⟩ := Finset.mem_filter.1 hp; dsimp at hqu ⊢
        obtain ⟨_, hbix, hjax⟩ := hmem_SW.1 hms
        have hltx : ix - b < acol jx := by
          have := (hacol_mem hms).1 (hqu ▸ hq); omega
        have hv := hA_val hjax hltx
        rw [show b + (ix - b) = ix by omega, hqu] at hv
        exact Finset.mem_filter.2 ⟨Finset.mem_range.2 hjax, by omega⟩
      · obtain ⟨hm1, hq1⟩ := Finset.mem_filter.1 h1
        obtain ⟨hm2, hq2⟩ := Finset.mem_filter.1 h2
        dsimp at *; subst he
        rcases lt_trichotomy i1 i2 with h | rfl | h
        · have := tr.q_col_strict h (hmem_SW.1 hm1).1 (hnb (hmem_SW.1 hm1).2.1) (hmem_SW.1 hm2).1
          omega
        · rfl
        · have := tr.q_col_strict h (hmem_SW.1 hm2).1 (hnb (hmem_SW.1 hm2).2.1) (hmem_SW.1 hm1).1
          omega
      · obtain ⟨hja, hle_q⟩ := Finset.mem_filter.1 hj
        have hja' := Finset.mem_range.1 hja
        have hac_le : acol j ≤ y₁ := by
          by_cases h0 : acol j = 0
          · omega
          · have hv := hA_val hja' (Nat.pos_of_ne_zero h0)
            have : acol j ≤ y₁ := by
              by_contra hgt
              have h1 := hA_val hja' (show 1 < acol j by omega)
              have hd0 : (b, j) ∈ D := D.mem_iff_lt_colLen.2 (by have := hacol_le j hja'; omega)
              have hd1 : (b + 1, j) ∈ D :=
                D.mem_iff_lt_colLen.2 (by have := hacol_le j hja'; omega)
              have := tr.q_col_strict (show b < b + 1 by omega) hd0 (hnb (by omega)) hd1
              omega
            exact this
        set ix := acol j + q - y₁
        have hix : ix < acol j := by omega
        have hdx : (b + ix, j) ∈ D := D.mem_iff_lt_colLen.2 (by have := hacol_le j hja'; omega)
        refine ⟨(b + ix, j), Finset.mem_filter.2 ⟨hmem_SW.2 ⟨hdx, by omega, hja'⟩, ?_⟩, rfl⟩
        dsimp; rw [hA_val hja' hix]; omega
    have hacol_eq : ∀ j < a, acol j = gcol j := by
      intro j hja
      have hiff : ∀ q < y₁, j < e q ↔ y₁ ≤ q + acol j := by
        intro q hq
        rw [he_eq q hq]
        constructor
        · intro hlt
          by_contra hgt
          have hsub : ((Finset.range a).filter fun j' => y₁ ≤ q + acol j').card ≤ j := by
            calc ((Finset.range a).filter fun j' => y₁ ≤ q + acol j').card
                ≤ (Finset.range j).card := by
                  refine Finset.card_le_card fun j' hj' => ?_
                  obtain ⟨hj'a, hle'⟩ := Finset.mem_filter.1 hj'
                  apply Finset.mem_range.2
                  by_contra hge'
                  have := hacol_anti (not_lt.1 hge') (Finset.mem_range.1 hj'a)
                  omega
              _ = j := Finset.card_range j
          omega
        · intro hle'
          calc j < j + 1 := by omega
            _ = (Finset.range (j + 1)).card := (Finset.card_range _).symm
            _ ≤ ((Finset.range a).filter fun j' => y₁ ≤ q + acol j').card := by
              refine Finset.card_le_card fun j' hj' => ?_
              have hj'' := Finset.mem_range.1 hj'
              refine Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), ?_⟩
              have := hacol_anti (show j' ≤ j by omega) hja; omega
      have hac_le : acol j ≤ y₁ := by
        by_cases hy0 : y₁ = 0
        · have hempty : SW.filter (fun p => p.2 = j ∧ tr.qFun p.1 p.2 < y₁) = ∅ :=
            Finset.filter_eq_empty_iff.2 fun _ _ ⟨_, hlt⟩ => by omega
          have : acol j = 0 := by dsimp [acol]; rw [hempty]; rfl
          omega
        · by_cases h1 : acol j ≤ 1
          · omega
          · by_contra hgt
            have hd0 : (b, j) ∈ D := D.mem_iff_lt_colLen.2 (by have := hacol_le j hja; omega)
            have hd1 : (b + 1, j) ∈ D := D.mem_iff_lt_colLen.2 (by have := hacol_le j hja; omega)
            have h0v := hA_val hja (show 0 < acol j by omega)
            have h1v := hA_val hja (show 1 < acol j by omega)
            have := tr.q_col_strict (show b < b + 1 by omega) hd0 (hnb (by omega)) hd1
            rw [show b + 0 = b by omega] at h0v; omega
      dsimp [gcol]
      have hfeq : ((Finset.range y₁).filter fun q => j < e q) =
          ((Finset.range y₁).filter fun q => y₁ - acol j ≤ q) :=
        Finset.filter_congr fun q hq => by
          rw [hiff q (Finset.mem_range.1 hq)]; omega
      rw [hfeq]
      refine (Finset.card_range (acol j)).symm.trans
        (Finset.card_bij (fun d _ => y₁ - acol j + d) (fun d hd => ?_)
          (fun _ _ _ _ he => by omega) (fun q hq => ?_))
      · have := Finset.mem_range.1 hd
        exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), by omega⟩
      · obtain ⟨hqy, hqge⟩ := Finset.mem_filter.1 hq
        have := Finset.mem_range.1 hqy
        exact ⟨q - (y₁ - acol j), Finset.mem_range.2 (by omega), by omega⟩
    refine ⟨fun j hja => hacol_eq j hja ▸ hacol_le j hja,
      fun {i j} hm => by rw [← hacol_eq j (hmem_SW.1 hm).2.2]; exact hacol_mem hm,
      fun {j i} hja hlt => by
        rw [← hacol_eq j hja] at hlt ⊢; exact hA_val hja hlt⟩
  obtain ⟨hgb, hA1_iff, hA1_val⟩ := hA_fixed tr₁
  obtain ⟨_, hA2_iff, hA2_val⟩ := hA_fixed tr₂
  -- Step 2: Set up the shifted B-region FB = {(i, j) : j < a ∧ gcol j ≤ i ∧ i < bcol j}.
  let bcol : ℕ → ℕ := fun j => D.colLen j - b
  have hbcol_anti : ∀ {j1 j2}, j1 ≤ j2 → j2 < a → bcol j2 ≤ bcol j1 := fun h12 _ => by
    have := D.colLen_anti _ _ h12; dsimp [bcol]; omega
  let FB : Finset (ℕ × ℕ) :=
    (Finset.range a).biUnion fun j =>
      ((Finset.range (bcol j)).filter fun i => gcol j ≤ i).map
        ⟨fun i => (i, j), fun _ _ h => (Prod.mk.inj h).1⟩
  have hmem_FB : ∀ {i j}, (i, j) ∈ FB ↔ j < a ∧ gcol j ≤ i ∧ i < bcol j := by
    intro i j
    simp only [FB, Finset.mem_biUnion, Finset.mem_range, Finset.mem_map, Finset.mem_filter]
    constructor
    · rintro ⟨j', hj', i', ⟨hi', hgi'⟩, he⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he; exact ⟨hj', hgi', hi'⟩
    · rintro ⟨hj, hgi, hi⟩; exact ⟨j, hj, i, ⟨hi, hgi⟩, rfl⟩
  have hFB_in_SW : ∀ {i j}, (i, j) ∈ FB → (b + i, j) ∈ SW := fun hm => by
    obtain ⟨hja, _, hib⟩ := hmem_FB.1 hm
    exact hmem_SW.2 ⟨D.mem_iff_lt_colLen.2 (by dsimp [bcol] at hib; omega), by omega, hja⟩
  let B₁ : ℕ → ℕ → ℕ := fun i j => tr₁.qFun (b + i) j - y₁
  let B₂ : ℕ → ℕ → ℕ := fun i j => tr₂.qFun (b + i) j - y₁
  have hB_props : ∀ {S} (tr : SkewTraceData c D₁ D S),
      (∀ {i j}, (i, j) ∈ SW → (tr.qFun i j < y₁ ↔ i < b + gcol j)) →
      let B : ℕ → ℕ → ℕ := fun i j => tr.qFun (b + i) j - y₁
      (∀ {i j}, (i, j) ∈ FB → y₁ ≤ tr.qFun (b + i) j ∧ B i j < y₂) ∧
      (∀ {i j1 j2}, j1 < j2 → (i, j1) ∈ FB → (i, j2) ∈ FB → B i j1 ≤ B i j2) ∧
      (∀ {i1 i2 j}, i1 < i2 → (i1, j) ∈ FB → (i2, j) ∈ FB → B i1 j < B i2 j) ∧
      (∀ k < y₂, (FB.filter fun p => B p.1 p.2 = k).card = e (y₁ + k) ∧ e (y₁ + k) ≤ x₂) ∧
      (∀ {i j}, (i, j) ∈ FB → ∀ v, v + 1 < y₂ →
        (FB.filter fun p => (p.2 < j ∨ (p.2 = j ∧ i ≤ p.1)) ∧ B p.1 p.2 = v).card ≤
          (FB.filter fun p => (p.2 < j ∨ (p.2 = j ∧ i ≤ p.1)) ∧ B p.1 p.2 = v + 1).card) := by
    intro S tr hAiff B
    have hge_lt : ∀ {i j}, (i, j) ∈ FB → y₁ ≤ tr.qFun (b + i) j ∧ B i j < y₂ := by
      intro i j hm
      obtain ⟨_, hgi, _⟩ := hmem_FB.1 hm
      have hsw := hFB_in_SW hm
      have hge : y₁ ≤ tr.qFun (b + i) j := not_lt.1 fun h => by have := (hAiff hsw).1 h; omega
      have hlt := skewTrace_q_lt hcs tr (hmem_SW.1 hsw).1 (hnb (by omega))
      exact ⟨hge, by dsimp [B]; omega⟩
    have hbij_B : ∀ k < y₂, ∀ P : ℕ × ℕ → Prop, [DecidablePred P] →
        (FB.filter fun p => P p ∧ B p.1 p.2 = k).card =
        (SW.filter fun p => P (p.1 - b, p.2) ∧ tr.qFun p.1 p.2 = y₁ + k).card := by
      intro k _ P _
      refine Finset.card_bij (fun p _ => (b + p.1, p.2)) (fun ⟨ix, jx⟩ hp => ?_)
        (fun ⟨i1, j1⟩ _ ⟨i2, j2⟩ _ he =>
          Prod.ext (by have := (Prod.mk.inj he).1; dsimp at this; omega) (Prod.mk.inj he).2)
        (fun ⟨ix, jx⟩ hp => ?_)
      · obtain ⟨hm, hP, hbk⟩ := Finset.mem_filter.1 hp
        have hge := (hge_lt hm).1
        refine Finset.mem_filter.2 ⟨hFB_in_SW hm, ?_, by dsimp [B] at hbk ⊢; omega⟩
        simpa [show b + ix - b = ix by omega] using hP
      · obtain ⟨hms, hP, hqk⟩ := Finset.mem_filter.1 hp
        dsimp at hP hqk
        obtain ⟨hdx, hbix, hjax⟩ := hmem_SW.1 hms
        have hgi : gcol jx ≤ ix - b := by
          by_contra hlt
          have := (hAiff hms).2 (by omega); omega
        have hltb : ix - b < bcol jx := by
          have := D.mem_iff_lt_colLen.1 hdx; dsimp [bcol]; omega
        refine ⟨(ix - b, jx), Finset.mem_filter.2 ⟨hmem_FB.2 ⟨hjax, hgi, hltb⟩, hP, ?_⟩,
          Prod.ext (by dsimp; omega) rfl⟩
        dsimp [B]; rw [show b + (ix - b) = ix by omega]; omega
    refine ⟨hge_lt, ?_, ?_, ?_, ?_⟩
    · intro i j1 j2 hj hm1 hm2
      have h1 := (hge_lt hm1).1; have h2 := (hge_lt hm2).1
      have := tr.q_row_weak hj (hmem_SW.1 (hFB_in_SW hm1)).1 (hnb (by omega))
        (hmem_SW.1 (hFB_in_SW hm2)).1
      dsimp [B]; omega
    · intro i1 i2 j hi hm1 hm2
      have h1 := (hge_lt hm1).1; have h2 := (hge_lt hm2).1
      have := tr.q_col_strict (show b + i1 < b + i2 by omega) (hmem_SW.1 (hFB_in_SW hm1)).1
        (hnb (by omega)) (hmem_SW.1 (hFB_in_SW hm2)).1
      dsimp [B]; omega
    · intro k hk
      have h1 := hbij_B k hk (fun _ => True)
      simp only [true_and] at h1
      rw [h1, (hsw_card tr (y₁ + k)).1]
      refine ⟨rfl, ?_⟩
      have hcw : conjWeight c (y₁ + k) = x₂ := by
        rw [conjWeight_fatHookC]
        have g1 : ¬ y₁ + k < y₁ := by omega
        have g2 : y₁ + k < y₁ + y₂ := by omega
        simp [g1, g2]
      dsimp [e]; omega
    · intro i j _ v hv
      have hcw : conjWeight c (y₁ + (v + 1)) = conjWeight c (y₁ + v) := by
        rw [conjWeight_fatHookC, conjWeight_fatHookC]
        have g1 : ¬ y₁ + (v + 1) < y₁ := by omega
        have g2 : y₁ + (v + 1) < y₁ + y₂ := by omega
        have g3 : ¬ y₁ + v < y₁ := by omega
        have g4 : y₁ + v < y₁ + y₂ := by omega
        simp [g1, g2, g3, g4]
      have hanti := hsw_anti tr (by omega : 0 < y₁ + (v + 1))
        (by simpa [show y₁ + (v + 1) - 1 = y₁ + v by omega] using hcw) (b + i) j
      rw [hbij_B v (by omega) (fun p => p.2 < j ∨ (p.2 = j ∧ i ≤ p.1)),
        hbij_B (v + 1) hv (fun p => p.2 < j ∨ (p.2 = j ∧ i ≤ p.1))]
      have hfeq : ∀ r, (SW.filter fun p =>
          (p.2 < j ∨ (p.2 = j ∧ i ≤ p.1 - b)) ∧ tr.qFun p.1 p.2 = r) =
          (SW.filter fun p =>
          (p.2 < j ∨ (p.2 = j ∧ b + i ≤ p.1)) ∧ tr.qFun p.1 p.2 = r) := fun r =>
        Finset.filter_congr fun p hp => by have := (hmem_SW.1 hp).2.1; omega
      rw [hfeq, hfeq]
      simpa [show y₁ + (v + 1) - 1 = y₁ + v by omega] using hanti
  obtain ⟨hB1_lt, hB1_row, hB1_col, hB1_cnt, hB1_anti⟩ := hB_props tr₁ hA1_iff
  obtain ⟨hB2_lt, hB2_row, hB2_col, hB2_cnt, hB2_anti⟩ := hB_props tr₂ hA2_iff
  -- Reduce equality S₁ = S₂ to B₁ = B₂ on FB.
  suffices hBeq : ∀ i j, (i, j) ∈ FB → B₁ i j = B₂ i j by
    refine skewTrace_eq_of_q_eq hc hS₁.zeros hS₂.zeros tr₁ tr₂ fun {i j} hd hn => ?_
    by_cases hja : j < a
    · have hbi : b ≤ i := by by_contra hlt; exact hn (mem_rectDiagram.2 ⟨by omega, hja⟩)
      have hsw : (i, j) ∈ SW := hmem_SW.2 ⟨hd, hbi, hja⟩
      by_cases hig : i < b + gcol j
      · have h1 := hA1_val hja (show i - b < gcol j by omega)
        have h2 := hA2_val hja (show i - b < gcol j by omega)
        rw [show b + (i - b) = i by omega] at h1 h2
        exact h1.trans h2.symm
      · have hfb : (i - b, j) ∈ FB :=
          hmem_FB.2 ⟨hja, by omega, by have := D.mem_iff_lt_colLen.1 hd; dsimp [bcol]; omega⟩
        have hb12 := hBeq _ _ hfb
        have h1 := (hB1_lt hfb).1; have h2 := (hB2_lt hfb).1
        dsimp [B₁, B₂] at hb12
        rw [show b + (i - b) = i by omega] at hb12 h1 h2
        omega
    · rw [skewTrace_q_eq_row_of_ge tr₁ hna hd (by omega),
        skewTrace_q_eq_row_of_ge tr₂ hna hd (by omega)]
  -- Helper: reduce B₁ = B₂ on a single row r₀ once all other rows agree.
  have hsingle_row : ∀ r₀ : ℕ,
      (∀ {i j}, (i, j) ∈ FB → i ≠ r₀ → B₁ i j = B₂ i j) →
      ∀ i j, (i, j) ∈ FB → B₁ i j = B₂ i j := by
    intro r₀ hother i j hij
    by_cases hir : i = r₀
    · subst hir
      have hex_j0 : ∃ j', j' < a ∧ gcol j' ≤ i :=
        ⟨j, (hmem_FB.1 hij).1, (hmem_FB.1 hij).2.1⟩
      let _ : DecidablePred (fun j' => j' < a ∧ gcol j' ≤ i) := fun _ => inferInstance
      set j0 := Nat.find hex_j0
      set j1 := min a (D.rowLen (b + i))
      have hrow_iff : ∀ j', (i, j') ∈ FB ↔ j0 ≤ j' ∧ j' < j1 := by
        intro j'
        rw [hmem_FB]
        constructor
        · rintro ⟨hja', hgi', hib'⟩
          have hd' : (b + i, j') ∈ D := D.mem_iff_lt_colLen.2 (by dsimp [bcol] at hib'; omega)
          have hrl' := D.mem_iff_lt_rowLen.1 hd'
          exact ⟨Nat.find_min' hex_j0 ⟨hja', hgi'⟩, by omega⟩
        · rintro ⟨h0', h1'⟩
          have hg0 : gcol j0 ≤ i := (Nat.find_spec hex_j0).2
          have hd' : (b + i, j') ∈ D := D.mem_iff_lt_rowLen.2 (by omega)
          have hcd' := D.mem_iff_lt_colLen.1 hd'
          exact ⟨by omega, (hgcol_anti h0').trans hg0, by dsimp [bcol]; omega⟩
      have hsame_cnt : ∀ v,
          ((Finset.range (j1 - j0)).filter fun d => B₁ i (j0 + d) = v).card =
          ((Finset.range (j1 - j0)).filter fun d => B₂ i (j0 + d) = v).card := by
        intro v
        by_cases hv : v < y₂
        · have htot : (FB.filter fun p => B₁ p.1 p.2 = v).card =
              (FB.filter fun p => B₂ p.1 p.2 = v).card := by
            rw [(hB1_cnt v hv).1, (hB2_cnt v hv).1]
          have hsp : ∀ B : ℕ → ℕ → ℕ,
              (FB.filter fun p => B p.1 p.2 = v).card =
                (FB.filter fun p => p.1 = i ∧ B p.1 p.2 = v).card +
                (FB.filter fun p => p.1 ≠ i ∧ B p.1 p.2 = v).card := fun B => by
            rw [← Finset.card_union_of_disjoint]
            · congr 1; ext p; simp only [Finset.mem_union, Finset.mem_filter]
              by_cases h : p.1 = i <;> simp [h]
            · exact Finset.disjoint_filter.2 fun _ _ h1 h2 => h2.1 h1.1
          have hne_eq' : (FB.filter fun p => p.1 ≠ i ∧ B₁ p.1 p.2 = v) =
              (FB.filter fun p => p.1 ≠ i ∧ B₂ p.1 p.2 = v) :=
            Finset.filter_congr fun p hp => by
              by_cases hpi : p.1 = i
              · simp [hpi]
              · simp [hpi, hother hp hpi]
          rw [hsp B₁, hsp B₂, hne_eq'] at htot
          have hreq : ∀ B : ℕ → ℕ → ℕ,
              ((Finset.range (j1 - j0)).filter fun d => B i (j0 + d) = v).card =
              (FB.filter fun p => p.1 = i ∧ B p.1 p.2 = v).card := fun B =>
            Finset.card_bij (fun d _ => (i, j0 + d)) (fun d hd => by
                obtain ⟨hdr, hbv⟩ := Finset.mem_filter.1 hd
                have := Finset.mem_range.1 hdr
                exact Finset.mem_filter.2 ⟨(hrow_iff _).2 ⟨by omega, by omega⟩, rfl, hbv⟩)
              (fun _ _ _ _ he => by have := (Prod.mk.inj he).2; omega)
              (fun ⟨ix, jx⟩ hp => by
                obtain ⟨hm, hix, hbv⟩ := Finset.mem_filter.1 hp
                dsimp at hix hbv; subst hix
                obtain ⟨h0x, h1x⟩ := (hrow_iff jx).1 hm
                exact ⟨jx - j0, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega),
                  by rwa [show j0 + (jx - j0) = jx by omega]⟩,
                  Prod.ext rfl (by dsimp; omega)⟩)
          rw [hreq B₁, hreq B₂]; omega
        · have h0 : ∀ B : ℕ → ℕ → ℕ, (∀ {ix jx}, (ix, jx) ∈ FB → B ix jx < y₂) →
              ((Finset.range (j1 - j0)).filter fun d => B i (j0 + d) = v) = ∅ := by
            intro B hlt
            rw [Finset.filter_eq_empty_iff]
            intro d hd
            have := Finset.mem_range.1 hd
            have := hlt ((hrow_iff (j0 + d)).2 ⟨by omega, by omega⟩)
            omega
          rw [h0 B₁ fun hm => (hB1_lt hm).2, h0 B₂ fun hm => (hB2_lt hm).2]
      obtain ⟨h0j, h1j⟩ := (hrow_iff j).1 hij
      have heq := mono_row_unique (L := j1 - j0) (f := B₁ i) (g := B₂ i) (j0 := j0)
        (fun hj0 hlt hj1 => hB1_row hlt ((hrow_iff _).2 ⟨hj0, by omega⟩)
          ((hrow_iff _).2 ⟨by omega, by omega⟩))
        (fun hj0 hlt hj1 => hB2_row hlt ((hrow_iff _).2 ⟨hj0, by omega⟩)
          ((hrow_iff _).2 ⟨by omega, by omega⟩))
        hsame_cnt (j - j0) (by omega)
      rwa [show j0 + (j - j0) = j by omega] at heq
    · exact hother hij hir
  -- Dispatch the five Q-cases: y₂ ≤ 1, x₂ ≤ 1, y₁ ≤ 1, a ≤ 2, b ≤ 2.
  by_cases hy₂ : y₂ ≤ 1
  · intro i j hij
    have h1 : B₁ i j < y₂ := (hB1_lt hij).2
    have h2 : B₂ i j < y₂ := (hB2_lt hij).2
    omega
  · by_cases hx₂ : x₂ ≤ 1
    · -- Each k < y₂ occurs at most once in FB; anti-Yamanouchi forces strict descent along FB.
      have huniq_x2 : ∀ (B : ℕ → ℕ → ℕ),
          (∀ {ix jx}, (ix, jx) ∈ FB → B ix jx < y₂) →
          (∀ k < y₂, (FB.filter fun p => B p.1 p.2 = k).card = e (y₁ + k) ∧ e (y₁ + k) ≤ x₂) →
          (∀ {ix jx}, (ix, jx) ∈ FB → ∀ v, v + 1 < y₂ →
            (FB.filter fun p => (p.2 < jx ∨ (p.2 = jx ∧ ix ≤ p.1)) ∧ B p.1 p.2 = v).card ≤
              (FB.filter fun p => (p.2 < jx ∨ (p.2 = jx ∧ ix ≤ p.1)) ∧ B p.1 p.2 = v + 1).card) →
          ∀ {ix jx}, (ix, jx) ∈ FB →
            B ix jx + (FB.filter fun p => p.2 < jx ∨ (p.2 = jx ∧ ix ≤ p.1)).card = y₂ := by
        intro B hlt hcnt hanti ix jx hij
        have hsub : (FB.filter fun p => p.2 < jx ∨ (p.2 = jx ∧ ix ≤ p.1)).card =
            ((Finset.range y₂).filter fun k => B ix jx ≤ k).card := by
          refine Finset.card_bij (fun p _ => B p.1 p.2) (fun p hp => ?_)
            (fun p1 h1 p2 h2 he => ?_) (fun k hk => ?_)
          · obtain ⟨hmp, hord⟩ := Finset.mem_filter.1 hp
            refine Finset.mem_filter.2 ⟨Finset.mem_range.2 (hlt hmp), ?_⟩
            by_contra hlt_k
            have hstep : ∀ u, B p.1 p.2 ≤ u → u < y₂ →
                1 ≤ (FB.filter fun q => (q.2 < p.2 ∨ (q.2 = p.2 ∧ p.1 ≤ q.1)) ∧
                  B q.1 q.2 = u).card := by
              intro u hle_u hu
              obtain ⟨d, rfl⟩ : ∃ d, u = B p.1 p.2 + d := ⟨u - B p.1 p.2, by omega⟩
              induction d with
              | zero =>
                exact Finset.card_pos.2 ⟨p, Finset.mem_filter.2 ⟨hmp, Or.inr ⟨rfl, le_refl _⟩, rfl⟩⟩
              | succ d ih =>
                exact (ih (by omega) (by omega)).trans (hanti hmp (B p.1 p.2 + d) hu)
            have h1 : 1 ≤ (FB.filter fun q => (q.2 < p.2 ∨ (q.2 = p.2 ∧ p.1 ≤ q.1)) ∧
                B q.1 q.2 = B ix jx).card := hstep (B ix jx) (by omega) (hlt hij)
            obtain ⟨q, hq⟩ := Finset.card_pos.1 h1
            obtain ⟨hmq, hqord, hqb⟩ := Finset.mem_filter.1 hq
            have hne_q : q ≠ (ix, jx) := by
              intro heq; subst heq
              have hne_p : p ≠ (ix, jx) := fun h => by subst h; omega
              rcases hord with h1' | ⟨he1, h1'⟩ <;> rcases hqord with h2' | ⟨he2, h2'⟩
              · omega
              · omega
              · omega
              · exact hne_p (Prod.ext (by omega) he1)
            have h2 : 2 ≤ (FB.filter fun r => B r.1 r.2 = B ix jx).card :=
              Finset.one_lt_card.2 ⟨q, Finset.mem_filter.2 ⟨hmq, hqb⟩,
                (ix, jx), Finset.mem_filter.2 ⟨hij, rfl⟩, hne_q⟩
            have := (hcnt (B ix jx) (hlt hij)).1
            have := (hcnt (B ix jx) (hlt hij)).2
            omega
          · obtain ⟨hm1, _⟩ := Finset.mem_filter.1 h1
            obtain ⟨hm2, _⟩ := Finset.mem_filter.1 h2
            by_contra hne
            have h2 : 2 ≤ (FB.filter fun r => B r.1 r.2 = B p1.1 p1.2).card :=
              Finset.one_lt_card.2 ⟨p1, Finset.mem_filter.2 ⟨hm1, rfl⟩,
                p2, Finset.mem_filter.2 ⟨hm2, he.symm⟩, hne⟩
            have := (hcnt (B p1.1 p1.2) (hlt hm1)).1
            have := (hcnt (B p1.1 p1.2) (hlt hm1)).2
            omega
          · obtain ⟨hky, hle_k⟩ := Finset.mem_filter.1 hk
            have hky' := Finset.mem_range.1 hky
            have hstep : ∀ d, B ix jx + d < y₂ →
                1 ≤ (FB.filter fun q => (q.2 < jx ∨ (q.2 = jx ∧ ix ≤ q.1)) ∧
                  B q.1 q.2 = B ix jx + d).card := by
              intro d hd
              induction d with
              | zero =>
                exact Finset.card_pos.2 ⟨(ix, jx),
                  Finset.mem_filter.2 ⟨hij, Or.inr ⟨rfl, le_refl _⟩, rfl⟩⟩
              | succ d ih =>
                exact (ih (by omega)).trans (hanti hij (B ix jx + d) hd)
            obtain ⟨p, hp⟩ := Finset.card_pos.1
              (by simpa [show B ix jx + (k - B ix jx) = k by omega] using
                hstep (k - B ix jx) (by omega))
            obtain ⟨hmp, hord, hbp⟩ := Finset.mem_filter.1 hp
            exact ⟨p, Finset.mem_filter.2 ⟨hmp, hord⟩, hbp⟩
        have hrcard : ((Finset.range y₂).filter fun k => B ix jx ≤ k).card = y₂ - B ix jx := by
          refine (Finset.card_bij (fun k _ => k - B ix jx) (fun k hk => ?_)
            (fun k1 h1 k2 h2 he => ?_) (fun d hd => ?_)).trans (Finset.card_range _)
          · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hk
            have := Finset.mem_range.1 h1; exact Finset.mem_range.2 (by omega)
          · have := (Finset.mem_filter.1 h1).2; have := (Finset.mem_filter.1 h2).2
            omega
          · have := Finset.mem_range.1 hd
            exact ⟨B ix jx + d, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), by omega⟩,
              by omega⟩
        have := hlt hij; omega
      intro i j hij
      have h1 := huniq_x2 B₁ (fun hm => (hB1_lt hm).2) hB1_cnt hB1_anti hij
      have h2 := huniq_x2 B₂ (fun hm => (hB2_lt hm).2) hB2_cnt hB2_anti hij
      omega
    · by_cases hy₁ : y₁ ≤ 1
      · -- gcol j ≤ y₁ ≤ 1: all rows i ≥ 1 are bottom-aligned, leaving only row 0.
        have hg1 : ∀ j < a, gcol j ≤ 1 := fun j _ =>
          ((Finset.card_filter_le _ _).trans (by rw [Finset.card_range]; exact hy₁))
        apply hsingle_row 0
        intro i j hij hne
        obtain ⟨hja, _, hib⟩ := hmem_FB.1 hij
        have h1 := antiYam_eq_of_ge hbcol_anti hg1 hmem_FB (fun hm => (hB1_lt hm).2)
          hB1_row hB1_col hB1_anti hja (show 1 ≤ i by omega) hib
        have h2 := antiYam_eq_of_ge hbcol_anti hg1 hmem_FB (fun hm => (hB2_lt hm).2)
          hB2_row hB2_col hB2_anti hja (show 1 ≤ i by omega) hib
        exact h1.trans h2.symm
      · by_cases ha : a ≤ 2
        · -- At most two columns j ∈ {0, 1}: anti-Yamanouchi after col 0 fixes col 0's values.
          have hcol0_set : ∀ k < y₂,
              (∃ i, (i, 0) ∈ FB ∧ B₁ i 0 = k) ↔ (∃ i, (i, 0) ∈ FB ∧ B₂ i 0 = k) := by
            have hcol_card : ∀ (B : ℕ → ℕ → ℕ),
                (∀ {i1 i2 j}, i1 < i2 → (i1, j) ∈ FB → (i2, j) ∈ FB → B i1 j < B i2 j) →
                ∀ j k, (FB.filter fun p => p.2 = j ∧ B p.1 p.2 = k).card ≤ 1 := by
              intro B hcol j k
              refine Finset.card_le_one.2 fun ⟨i1, j1⟩ h1 ⟨i2, j2⟩ h2 => ?_
              obtain ⟨hm1, hj1, hb1⟩ := Finset.mem_filter.1 h1
              obtain ⟨hm2, hj2, hb2⟩ := Finset.mem_filter.1 h2
              dsimp at *; subst hj1; subst hj2
              rcases lt_trichotomy i1 i2 with h | rfl | h
              · have := hcol h hm1 hm2; omega
              · rfl
              · have := hcol h hm2 hm1; omega
            have hc0_split : ∀ (B : ℕ → ℕ → ℕ),
                (∀ k < y₂, (FB.filter fun p => B p.1 p.2 = k).card = e (y₁ + k)) →
                ∀ k < y₂,
                (FB.filter fun p => p.2 = 0 ∧ B p.1 p.2 = k).card +
                (FB.filter fun p => p.2 = 1 ∧ B p.1 p.2 = k).card = e (y₁ + k) := by
              intro B hBcnt' k hk
              have hcnt := hBcnt' k hk
              have hsp : (FB.filter fun p => B p.1 p.2 = k) =
                  (FB.filter fun p => p.2 = 0 ∧ B p.1 p.2 = k) ∪
                  (FB.filter fun p => p.2 = 1 ∧ B p.1 p.2 = k) := by
                ext p; simp only [Finset.mem_union, Finset.mem_filter]
                constructor
                · rintro ⟨hm, hb⟩
                  have := (hmem_FB.1 hm).1
                  rcases (show p.2 = 0 ∨ p.2 = 1 by omega) with h0 | h1
                  · exact Or.inl ⟨hm, h0, hb⟩
                  · exact Or.inr ⟨hm, h1, hb⟩
                · rintro (⟨hm, _, hb⟩ | ⟨hm, _, hb⟩) <;> exact ⟨hm, hb⟩
              have hdisj : Disjoint (FB.filter fun p => p.2 = 0 ∧ B p.1 p.2 = k)
                  (FB.filter fun p => p.2 = 1 ∧ B p.1 p.2 = k) :=
                Finset.disjoint_filter.2 fun _ _ h1 h2 => by omega
              rw [← Finset.card_union_of_disjoint hdisj, ← hsp]
              exact hcnt
            have hc0_eq : ∀ k < y₂,
                (FB.filter fun p => p.2 = 0 ∧ B₁ p.1 p.2 = k).card =
                (FB.filter fun p => p.2 = 0 ∧ B₂ p.1 p.2 = k).card := by
              have hup_col0 : ∀ (B : ℕ → ℕ → ℕ),
                  (∀ {ix jx}, (ix, jx) ∈ FB → ∀ v, v + 1 < y₂ →
                    (FB.filter fun p => (p.2 < jx ∨ (p.2 = jx ∧ ix ≤ p.1)) ∧ B p.1 p.2 = v).card ≤
                      (FB.filter fun p => (p.2 < jx ∨ (p.2 = jx ∧ ix ≤ p.1)) ∧
                        B p.1 p.2 = v + 1).card) →
                  ∀ k1 k2, k1 < k2 → k2 < y₂ →
                    1 ≤ (FB.filter fun p => p.2 = 0 ∧ B p.1 p.2 = k1).card →
                    1 ≤ (FB.filter fun p => p.2 = 0 ∧ B p.1 p.2 = k2).card := by
                intro B hanti k1 k2 h12 hk2 hpos
                obtain ⟨⟨i0, j0⟩, hp0⟩ := Finset.card_pos.1 hpos
                obtain ⟨hm0, hj0, _⟩ := Finset.mem_filter.1 hp0
                dsimp at hj0; subst hj0
                have hgm : (gcol 0, 0) ∈ FB :=
                  hmem_FB.2 ⟨(hmem_FB.1 hm0).1, le_refl _,
                    lt_of_le_of_lt (hmem_FB.1 hm0).2.1 (hmem_FB.1 hm0).2.2⟩
                have hfeq : ∀ u, (FB.filter fun p =>
                    (p.2 < 0 ∨ (p.2 = 0 ∧ gcol 0 ≤ p.1)) ∧ B p.1 p.2 = u) =
                    (FB.filter fun p => p.2 = 0 ∧ B p.1 p.2 = u) := fun u =>
                  Finset.filter_congr fun p hp => by
                    have := (hmem_FB.1 hp).2.1
                    constructor
                    · rintro ⟨(h | ⟨h, _⟩), hb⟩ <;> [omega; exact ⟨h, hb⟩]
                    · rintro ⟨h, hb⟩; exact ⟨Or.inr ⟨h, h ▸ this⟩, hb⟩
                obtain ⟨d, rfl⟩ : ∃ d, k2 = k1 + (d + 1) := ⟨k2 - k1 - 1, by omega⟩
                induction d with
                | zero =>
                  have := hanti hgm k1 hk2
                  rw [hfeq, hfeq] at this; exact hpos.trans this
                | succ d ih =>
                  have h1 := ih (by omega) (by omega)
                  have h2 := hanti hgm (k1 + (d + 1)) hk2
                  rw [hfeq, hfeq] at h2; exact h1.trans h2
              have hsum_eq : ((Finset.range y₂).filter fun k =>
                  1 ≤ (FB.filter fun p => p.2 = 0 ∧ B₁ p.1 p.2 = k).card).card =
                  ((Finset.range y₂).filter fun k =>
                  1 ≤ (FB.filter fun p => p.2 = 0 ∧ B₂ p.1 p.2 = k).card).card := by
                have hsz : ∀ (B : ℕ → ℕ → ℕ),
                    (∀ {ix jx}, (ix, jx) ∈ FB → B ix jx < y₂) →
                    (∀ {i1 i2 j}, i1 < i2 → (i1, j) ∈ FB → (i2, j) ∈ FB → B i1 j < B i2 j) →
                    ((Finset.range y₂).filter fun k =>
                      1 ≤ (FB.filter fun p => p.2 = 0 ∧ B p.1 p.2 = k).card).card =
                    (FB.filter fun p => p.2 = 0).card := by
                  intro B hlt hcol
                  symm
                  refine Finset.card_bij (fun p _ => B p.1 p.2) (fun p hp => ?_)
                    (fun p1 h1 p2 h2 he => ?_) (fun k hk => ?_)
                  · obtain ⟨hm, hj⟩ := Finset.mem_filter.1 hp
                    exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (hlt hm),
                      Finset.card_pos.2 ⟨p, Finset.mem_filter.2 ⟨hm, hj, rfl⟩⟩⟩
                  · obtain ⟨hm1, hj1⟩ := Finset.mem_filter.1 h1
                    obtain ⟨hm2, hj2⟩ := Finset.mem_filter.1 h2
                    have hle1 := hcol_card B hcol 0 (B p1.1 p1.2)
                    have hp1 : p1 ∈ FB.filter (fun p => p.2 = 0 ∧ B p.1 p.2 = B p1.1 p1.2) :=
                      Finset.mem_filter.2 ⟨hm1, hj1, rfl⟩
                    have hp2 : p2 ∈ FB.filter (fun p => p.2 = 0 ∧ B p.1 p.2 = B p1.1 p1.2) :=
                      Finset.mem_filter.2 ⟨hm2, hj2, he.symm⟩
                    exact Finset.card_le_one.1 hle1 p1 hp1 p2 hp2
                  · obtain ⟨_, hpos⟩ := Finset.mem_filter.1 hk
                    obtain ⟨p, hp⟩ := Finset.card_pos.1 hpos
                    obtain ⟨hm, hj, hb⟩ := Finset.mem_filter.1 hp
                    exact ⟨p, Finset.mem_filter.2 ⟨hm, hj⟩, hb⟩
                rw [hsz B₁ (fun hm => (hB1_lt hm).2) hB1_col,
                  hsz B₂ (fun hm => (hB2_lt hm).2) hB2_col]
              intro k hk
              have h1le := hcol_card B₁ hB1_col 0 k
              have h2le := hcol_card B₂ hB2_col 0 k
              by_contra hne
              set S1 := (Finset.range y₂).filter fun r =>
                1 ≤ (FB.filter fun p => p.2 = 0 ∧ B₁ p.1 p.2 = r).card
              set S2 := (Finset.range y₂).filter fun r =>
                1 ≤ (FB.filter fun p => p.2 = 0 ∧ B₂ p.1 p.2 = r).card
              rcases (by omega :
                  (1 ≤ (FB.filter fun p => p.2 = 0 ∧ B₁ p.1 p.2 = k).card ∧
                    (FB.filter fun p => p.2 = 0 ∧ B₂ p.1 p.2 = k).card = 0) ∨
                  ((FB.filter fun p => p.2 = 0 ∧ B₁ p.1 p.2 = k).card = 0 ∧
                    1 ≤ (FB.filter fun p => p.2 = 0 ∧ B₂ p.1 p.2 = k).card)) with
                ⟨h1p, h2z⟩ | ⟨h1z, h2p⟩
              · have hsub : S2 ⊂ S1 := by
                  refine Finset.ssubset_iff_subset_ne.2 ⟨fun r hr => ?_, fun heq => ?_⟩
                  · obtain ⟨hry, h2r⟩ := Finset.mem_filter.1 hr
                    have hry' := Finset.mem_range.1 hry
                    refine Finset.mem_filter.2 ⟨hry, ?_⟩
                    rcases lt_trichotomy r k with hlt | rfl | hgt
                    · have := hup_col0 B₂ hB2_anti r k hlt hk h2r; omega
                    · omega
                    · exact hup_col0 B₁ hB1_anti k r hgt hry' h1p
                  · have : k ∈ S1 := Finset.mem_filter.2 ⟨Finset.mem_range.2 hk, h1p⟩
                    rw [← heq] at this
                    have := (Finset.mem_filter.1 this).2; omega
                have := Finset.card_lt_card hsub; omega
              · have hsub : S1 ⊂ S2 := by
                  refine Finset.ssubset_iff_subset_ne.2 ⟨fun r hr => ?_, fun heq => ?_⟩
                  · obtain ⟨hry, h1r⟩ := Finset.mem_filter.1 hr
                    have hry' := Finset.mem_range.1 hry
                    refine Finset.mem_filter.2 ⟨hry, ?_⟩
                    rcases lt_trichotomy r k with hlt | rfl | hgt
                    · have := hup_col0 B₁ hB1_anti r k hlt hk h1r; omega
                    · omega
                    · exact hup_col0 B₂ hB2_anti k r hgt hry' h2p
                  · have : k ∈ S2 := Finset.mem_filter.2 ⟨Finset.mem_range.2 hk, h2p⟩
                    rw [← heq] at this
                    have := (Finset.mem_filter.1 this).2; omega
                have := Finset.card_lt_card hsub; omega
            intro k hk
            have heq := hc0_eq k hk
            constructor
            · rintro ⟨i, hm, hb⟩
              have hpos : 0 < (FB.filter fun p => p.2 = 0 ∧ B₂ p.1 p.2 = k).card := by
                rw [← heq]
                exact Finset.card_pos.2 ⟨(i, 0), Finset.mem_filter.2 ⟨hm, rfl, hb⟩⟩
              obtain ⟨⟨i', j'⟩, hp'⟩ := Finset.card_pos.1 hpos
              obtain ⟨hm', hj', hb'⟩ := Finset.mem_filter.1 hp'
              dsimp at hj' hb'; subst hj'; exact ⟨i', hm', hb'⟩
            · rintro ⟨i, hm, hb⟩
              have hpos : 0 < (FB.filter fun p => p.2 = 0 ∧ B₁ p.1 p.2 = k).card := by
                rw [heq]
                exact Finset.card_pos.2 ⟨(i, 0), Finset.mem_filter.2 ⟨hm, rfl, hb⟩⟩
              obtain ⟨⟨i', j'⟩, hp'⟩ := Finset.card_pos.1 hpos
              obtain ⟨hm', hj', hb'⟩ := Finset.mem_filter.1 hp'
              dsimp at hj' hb'; subst hj'; exact ⟨i', hm', hb'⟩
          have hcol_cnt_eq : ∀ j < a, ∀ v,
              ((Finset.range (bcol j - gcol j)).filter fun d => B₁ (gcol j + d) j = v).card =
              ((Finset.range (bcol j - gcol j)).filter fun d => B₂ (gcol j + d) j = v).card := by
            intro j hja v
            have hreq : ∀ B : ℕ → ℕ → ℕ,
                ((Finset.range (bcol j - gcol j)).filter fun d => B (gcol j + d) j = v).card =
                (FB.filter fun p => p.2 = j ∧ B p.1 p.2 = v).card := fun B =>
              Finset.card_bij (fun d _ => (gcol j + d, j)) (fun d hd => by
                  obtain ⟨hdr, hb⟩ := Finset.mem_filter.1 hd
                  have := Finset.mem_range.1 hdr
                  exact Finset.mem_filter.2 ⟨hmem_FB.2 ⟨hja, by omega, by omega⟩, rfl, hb⟩)
                (fun _ _ _ _ he => by have := (Prod.mk.inj he).1; omega)
                (fun ⟨ix, jx⟩ hp => by
                  obtain ⟨hm, hjx, hb⟩ := Finset.mem_filter.1 hp
                  dsimp at hjx hb; rw [hjx] at hm hb
                  obtain ⟨_, hgix, hbix⟩ := hmem_FB.1 hm
                  exact ⟨ix - gcol j, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega),
                    by rwa [show gcol j + (ix - gcol j) = ix by omega]⟩,
                    Prod.ext (by dsimp; omega) hjx.symm⟩)
            rw [hreq B₁, hreq B₂]
            by_cases hv : v < y₂
            · have hc0 : (FB.filter fun p => p.2 = 0 ∧ B₁ p.1 p.2 = v).card =
                  (FB.filter fun p => p.2 = 0 ∧ B₂ p.1 p.2 = v).card := by
                have hle1 : ∀ B : ℕ → ℕ → ℕ,
                    (∀ {i1 i2 jx}, i1 < i2 → (i1, jx) ∈ FB → (i2, jx) ∈ FB →
                      B i1 jx < B i2 jx) →
                    (FB.filter fun p => p.2 = 0 ∧ B p.1 p.2 = v).card ≤ 1 := fun B hcol =>
                  Finset.card_le_one.2 fun ⟨i1, j1⟩ h1 ⟨i2, j2⟩ h2 => by
                    obtain ⟨hm1, hj1, hb1⟩ := Finset.mem_filter.1 h1
                    obtain ⟨hm2, hj2, hb2⟩ := Finset.mem_filter.1 h2
                    dsimp at *; subst hj1; subst hj2
                    rcases lt_trichotomy i1 i2 with h | rfl | h
                    · have := hcol h hm1 hm2; omega
                    · rfl
                    · have := hcol h hm2 hm1; omega
                have h1 := hle1 B₁ hB1_col; have h2 := hle1 B₂ hB2_col
                have hiff := hcol0_set v hv
                by_cases hex : ∃ ix, (ix, 0) ∈ FB ∧ B₁ ix 0 = v
                · obtain ⟨i1, hm1, hb1⟩ := hex
                  obtain ⟨i2, hm2, hb2⟩ := hiff.1 ⟨i1, hm1, hb1⟩
                  have hp1 : 0 < (FB.filter fun p => p.2 = 0 ∧ B₁ p.1 p.2 = v).card :=
                    Finset.card_pos.2 ⟨(i1, 0), Finset.mem_filter.2 ⟨hm1, rfl, hb1⟩⟩
                  have hp2 : 0 < (FB.filter fun p => p.2 = 0 ∧ B₂ p.1 p.2 = v).card :=
                    Finset.card_pos.2 ⟨(i2, 0), Finset.mem_filter.2 ⟨hm2, rfl, hb2⟩⟩
                  omega
                · have hex2 : ¬ ∃ ix, (ix, 0) ∈ FB ∧ B₂ ix 0 = v := fun h => hex (hiff.2 h)
                  have hz1 : (FB.filter fun p => p.2 = 0 ∧ B₁ p.1 p.2 = v) = ∅ := by
                    rw [Finset.filter_eq_empty_iff]
                    rintro ⟨ix, jx⟩ hm ⟨hjx, hbx⟩; dsimp at *; subst hjx; exact hex ⟨ix, hm, hbx⟩
                  have hz2 : (FB.filter fun p => p.2 = 0 ∧ B₂ p.1 p.2 = v) = ∅ := by
                    rw [Finset.filter_eq_empty_iff]
                    rintro ⟨ix, jx⟩ hm ⟨hjx, hbx⟩; dsimp at *; subst hjx; exact hex2 ⟨ix, hm, hbx⟩
                  rw [hz1, hz2]
              rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
              · exact hc0
              · have htot : (FB.filter fun p => B₁ p.1 p.2 = v).card =
                    (FB.filter fun p => B₂ p.1 p.2 = v).card := by
                  rw [(hB1_cnt v hv).1, (hB2_cnt v hv).1]
                have hsp : ∀ B : ℕ → ℕ → ℕ,
                    (FB.filter fun p => B p.1 p.2 = v).card =
                    (FB.filter fun p => p.2 = 0 ∧ B p.1 p.2 = v).card +
                    (FB.filter fun p => p.2 = 1 ∧ B p.1 p.2 = v).card := fun B => by
                  rw [← Finset.card_union_of_disjoint]
                  · congr 1; ext p; simp only [Finset.mem_union, Finset.mem_filter]
                    constructor
                    · rintro ⟨hm, hb⟩; have := (hmem_FB.1 hm).1
                      rcases (show p.2 = 0 ∨ p.2 = 1 by omega) with h0 | h1
                      · exact Or.inl ⟨hm, h0, hb⟩
                      · exact Or.inr ⟨hm, h1, hb⟩
                    · rintro (⟨hm, _, hb⟩ | ⟨hm, _, hb⟩) <;> exact ⟨hm, hb⟩
                  · exact Finset.disjoint_filter.2 fun _ _ h1 h2 => by omega
                rw [hsp B₁, hsp B₂, hc0] at htot; omega
            · have hz : ∀ B : ℕ → ℕ → ℕ, (∀ {ix jx}, (ix, jx) ∈ FB → B ix jx < y₂) →
                  (FB.filter fun p => p.2 = j ∧ B p.1 p.2 = v) = ∅ := fun B hlt => by
                rw [Finset.filter_eq_empty_iff]
                intro p hp ⟨_, hb⟩; have := hlt hp; omega
              rw [hz B₁ fun hm => (hB1_lt hm).2, hz B₂ fun hm => (hB2_lt hm).2]
          intro i j hij
          obtain ⟨hja, hgi, hib⟩ := hmem_FB.1 hij
          have heq := mono_row_unique (L := bcol j - gcol j)
            (f := fun ix => B₁ ix j) (g := fun ix => B₂ ix j) (j0 := gcol j)
            (fun h0 hlt h1 => le_of_lt (hB1_col hlt (hmem_FB.2 ⟨hja, h0, by omega⟩)
              (hmem_FB.2 ⟨hja, by omega, by omega⟩)))
            (fun h0 hlt h1 => le_of_lt (hB2_col hlt (hmem_FB.2 ⟨hja, h0, by omega⟩)
              (hmem_FB.2 ⟨hja, by omega, by omega⟩)))
            (hcol_cnt_eq j hja) (i - gcol j) (by omega)
          rwa [show gcol j + (i - gcol j) = i by omega] at heq
        · -- Remaining Q-case: b ≤ 2 (with y₁ ≥ 2, y₂ ≥ 2, a ≥ 3).
          have hb : b ≤ 2 := by rcases hcase with h | h | h | h | h <;> omega
          have hy1_ge : 2 ≤ y₁ := by omega
          have hgy : ∀ j < a, gcol j ≤ y₁ := fun j _ =>
            (Finset.card_filter_le _ _).trans (Finset.card_range y₁).le
          -- Show every (i, j) ∈ FB satisfies y₁ - 2 ≤ i, and if i = y₁ - 2 then B i j = 0.
          have htop_B : ∀ {S} (tr : SkewTraceData c D₁ D S),
              (∀ {ix jx}, (ix, jx) ∈ SW → (tr.qFun ix jx < y₁ ↔ ix < b + gcol jx)) →
              (∀ {jx ix}, jx < a → ix < gcol jx → tr.qFun (b + ix) jx = y₁ + ix - gcol jx) →
              ∀ {i j}, (i, j) ∈ FB →
                y₁ - 2 ≤ i ∧ (i = y₁ - 2 → tr.qFun (b + i) j - y₁ = 0) := by
            intro S tr hAiff hAval i j hij
            obtain ⟨hja, hgi, hib⟩ := hmem_FB.1 hij
            have hge_y1 : y₁ ≤ tr.qFun (b + i) j := by
              have hsw := hFB_in_SW hij
              exact not_lt.1 fun h => by have := (hAiff hsw).1 h; omega
            have hno_lt : y₁ - b ≤ i := by
              by_contra hlt
              have hbi_lt : b + i < y₁ := by omega
              by_cases hal_pos : 0 < al (y₁ - 1)
              · have hal_bi : 0 < al (b + i) :=
                  lt_of_lt_of_le hal_pos (by
                    have := D.rowLen_anti (b + i) (y₁ - 1) (by omega); dsimp [al]; omega)
                have hda : (b + i, a) ∈ D :=
                  D.mem_iff_lt_rowLen.2 (by dsimp [al] at hal_bi; omega)
                have hqa := skewTrace_q_eq_row_of_ge tr hna hda (le_refl a)
                have hrw := tr.q_row_weak hja (hmem_SW.1 (hFB_in_SW hij)).1
                  (hnb (by omega)) hda
                omega
              · have hal_y1 : al (y₁ - 1) = 0 := by omega
                have he_top : e (y₁ - 1) = x₁ + x₂ := by
                  dsimp [e]; rw [hal_y1, conjWeight_fatHookC]; simp [show y₁ - 1 < y₁ by omega]
                have hj_ge' : x₁ + x₂ ≤ j := by
                  by_contra hlt'
                  have hg_lb : y₁ - b ≤ gcol j := by
                    by_cases halb : 0 < al b
                    · have hda : (b, a) ∈ D := D.mem_iff_lt_rowLen.2 (by dsimp [al] at halb; omega)
                      have hdb : (b, j) ∈ D := D.up_left_mem (le_refl b) (le_of_lt hja) hda
                      have hqb : tr.qFun b j ≤ b :=
                        (tr.q_row_weak hja hdb (hnb (le_refl b)) hda).trans
                          (le_of_eq (skewTrace_q_eq_row_of_ge tr hna hda (le_refl a)))
                      have hgpos : 0 < gcol j := by
                        have := (hAiff (hmem_SW.2 ⟨hdb, le_refl b, hja⟩)).1 (by omega); omega
                      have hv0 := hAval hja hgpos
                      rw [Nat.add_zero] at hv0; omega
                    · calc y₁ - b = (Finset.range (y₁ - b)).card := (Finset.card_range _).symm
                        _ ≤ gcol j := by
                          refine Finset.card_le_card_of_injOn (b + ·) (fun d hd => ?_)
                            (fun _ _ _ _ he => by dsimp only at he; omega)
                          have hd' : d < y₁ - b := Finset.mem_range.1 hd
                          have hz : al (b + d) = 0 := by
                            have := D.rowLen_anti b (b + d) (Nat.le_add_right b d)
                            dsimp [al] at halb ⊢; omega
                          have hed : e (b + d) = x₁ + x₂ := by
                            dsimp [e]; rw [hz, conjWeight_fatHookC]
                            simp [show b + d < y₁ by omega]
                          refine Finset.mem_filter.2
                            ⟨Finset.mem_range.2 (show b + d < y₁ by omega), ?_⟩
                          dsimp only; rw [hed]; omega
                  omega
                -- Now j ≥ x₁ + x₂, so qFun b j = y₁, contradicting suffix-Yamanouchi at y₁.
                have hdb : (b, j) ∈ D :=
                  D.up_left_mem (by omega) (le_refl _) (hmem_SW.1 (hFB_in_SW hij)).1
                have hqb_eq : tr.qFun b j = y₁ := by
                  set jmax := min a (D.rowLen b) - 1
                  have hjm_ge : j ≤ jmax := by
                    have := D.mem_iff_lt_rowLen.1 hdb; omega
                  have hdm : (b, jmax) ∈ D := D.mem_iff_lt_rowLen.2 (by
                    have := D.mem_iff_lt_rowLen.1 hdb; omega)
                  have hgm : gcol jmax = 0 := by
                    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
                    intro q hq hlt_eq
                    have hqr : q < y₁ := Finset.mem_range.1 hq
                    have := he_mono_A (show q ≤ y₁ - 1 by omega) (show y₁ - 1 < y₁ by omega)
                    omega
                  have hqm_ge : y₁ ≤ tr.qFun b jmax := not_lt.1 fun h => by
                    have := (hAiff (hmem_SW.2 ⟨hdm, le_refl b, by omega⟩)).1 h; omega
                  have hqm_le : tr.qFun b jmax ≤ y₁ := by
                    by_contra hgt_m
                    set qm := tr.qFun b jmax
                    let P : ℕ × ℕ → Prop := fun p => p = (b, jmax) ∨ skewOrder (b, jmax) p
                    let : DecidablePred P := fun p =>
                      by dsimp only [P]; infer_instance
                    have hup : ∀ {p1 p2}, skewOrder p1 p2 → P p1 → P p2 := by
                      intro p1 p2 h12 hp1; right
                      rcases hp1 with rfl | h01
                      · exact h12
                      · rcases h01 with h1 | ⟨he1, h1⟩ <;> rcases h12 with h2 | ⟨he2, h2⟩
                        · exact Or.inl (lt_trans h1 h2)
                        · exact Or.inl (he2 ▸ h1)
                        · exact Or.inl (he1.symm ▸ h2)
                        · exact Or.inr ⟨he1.trans he2, lt_trans h2 h1⟩
                    have hsuf := skewTrace_q_suffix_le tr (show 0 < qm by omega) P hup
                    have hpos : 0 < ((skewSet D₁ D).filter fun p =>
                        P p ∧ tr.qFun p.1 p.2 = qm).card :=
                      Finset.card_pos.2 ⟨(b, jmax), Finset.mem_filter.2
                        ⟨mem_skewSet.2 ⟨hdm, hnb (le_refl b)⟩, Or.inl rfl, rfl⟩⟩
                    obtain ⟨⟨ix, jx⟩, hpx⟩ := Finset.card_pos.1 (lt_of_lt_of_le hpos hsuf)
                    obtain ⟨hmx, hPx, hqx⟩ := Finset.mem_filter.1 hpx
                    obtain ⟨hdx, hnx⟩ := mem_skewSet.1 hmx; dsimp at hqx
                    rcases hPx with heq | hord
                    · cases heq; omega
                    · have hjx_gt : jmax < jx := by
                        rcases hord with h1 | ⟨he1, h1⟩
                        · exact h1
                        · dsimp at he1 h1; subst he1
                          exact absurd (mem_rectDiagram.2 ⟨h1, by omega⟩) hnx
                      by_cases hjxa : a ≤ jx
                      · have := skewTrace_q_eq_row_of_ge tr hna hdx hjxa
                        have hix_lt : ix < y₁ := by
                          by_contra hge_ix
                          have := D.rowLen_anti (y₁ - 1) ix (by omega)
                          have := D.mem_iff_lt_rowLen.1 hdx
                          dsimp [al] at hal_y1; omega
                        omega
                      · have hrl := D.mem_iff_lt_rowLen.1 hdx
                        have hix_lt : ix < b := by
                          by_contra hge_ix
                          have := D.rowLen_anti b ix (not_lt.1 hge_ix); omega
                        exact hnx (mem_rectDiagram.2 ⟨hix_lt, by omega⟩)
                  have hgj : gcol j = 0 := by
                    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
                    intro q hq
                    have := he_mono_A (show q ≤ y₁ - 1 by have := Finset.mem_range.1 hq; omega)
                      (by omega)
                    omega
                  have hqj_ge : y₁ ≤ tr.qFun b j := not_lt.1 fun h => by
                    have := (hAiff (hmem_SW.2 ⟨hdb, le_refl b, hja⟩)).1 h; omega
                  have hqj_le : tr.qFun b j ≤ tr.qFun b jmax :=
                    if h : j < jmax then tr.q_row_weak h hdb (hnb (le_refl b)) hdm
                    else le_of_eq (by congr 1; omega)
                  omega
                -- Suffix P := {p : j ≤ p.2} has ≥ 1 copy of y₁ and 0 copies of y₁ - 1!
                have hsuf := skewTrace_q_suffix_le tr (show 0 < y₁ by omega) (fun p => j ≤ p.2)
                  (fun {p1 p2} h12 hp1 => by rcases h12 with h | ⟨h, _⟩ <;> omega)
                have hpos : 0 < ((skewSet D₁ D).filter fun p =>
                    j ≤ p.2 ∧ tr.qFun p.1 p.2 = y₁).card :=
                  Finset.card_pos.2 ⟨(b, j), Finset.mem_filter.2
                    ⟨mem_skewSet.2 ⟨hdb, hnb (le_refl b)⟩, le_refl j, hqb_eq⟩⟩
                obtain ⟨⟨ix, jx⟩, hpx⟩ := Finset.card_pos.1 (lt_of_lt_of_le hpos hsuf)
                obtain ⟨hmx, hjx, hqx⟩ := Finset.mem_filter.1 hpx
                obtain ⟨hdx, hnx⟩ := mem_skewSet.1 hmx; dsimp at hjx hqx
                by_cases hjxa : a ≤ jx
                · have hqi := skewTrace_q_eq_row_of_ge tr hna hdx hjxa
                  have hix : ix = y₁ - 1 := hqi.symm.trans hqx
                  subst hix
                  have := D.mem_iff_lt_rowLen.1 hdx
                  dsimp [al] at hal_y1; omega
                · have hix_ge : b ≤ ix := by
                    by_contra h; exact hnx (mem_rectDiagram.2 ⟨by omega, by omega⟩)
                  have hgx : gcol jx = 0 := by
                    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
                    intro q hq
                    have := he_mono_A (show q ≤ y₁ - 1 by have := Finset.mem_range.1 hq; omega)
                      (by omega)
                    omega
                  have := (hAiff (hmem_SW.2 ⟨hdx, hix_ge, by omega⟩)).1
                    (by rw [hqx]; omega)
                  omega
            refine ⟨by omega, fun hi_eq => ?_⟩
            rcases (show b = 0 ∨ b = 1 ∨ b = 2 by omega) with rfl | rfl | rfl
            · omega
            · omega
            · -- b = 2 and i = y₁ - 2, so b + i = y₁.
              have hbi_eq : 2 + i = y₁ := by omega
              by_cases hal_pos : 0 < al y₁
              · have hda : (y₁, a) ∈ D :=
                  D.mem_iff_lt_rowLen.2 (by dsimp [al] at hal_pos; omega)
                have hqa := skewTrace_q_eq_row_of_ge tr hna hda (le_refl a)
                have hdi : (y₁, j) ∈ D := hbi_eq ▸ (hmem_SW.1 (hFB_in_SW hij)).1
                have hrw := tr.q_row_weak hja hdi (hnb (by omega)) hda
                rw [hbi_eq]; omega
              · have hal_y1 : al y₁ = 0 := by omega
                set jmax := min a (D.rowLen y₁) - 1
                have hdi : (y₁, j) ∈ D := hbi_eq ▸ (hmem_SW.1 (hFB_in_SW hij)).1
                have hjm_ge : j ≤ jmax := by
                  have := D.mem_iff_lt_rowLen.1 hdi; omega
                have hdm : (y₁, jmax) ∈ D := D.mem_iff_lt_rowLen.2 (by
                  have := D.mem_iff_lt_rowLen.1 hdi; omega)
                have hqm_le : tr.qFun y₁ jmax ≤ y₁ := by
                  by_contra hgt_m
                  set qm := tr.qFun y₁ jmax
                  let P : ℕ × ℕ → Prop := fun p => p = (y₁, jmax) ∨ skewOrder (y₁, jmax) p
                  let : DecidablePred P := fun p =>
                    by dsimp only [P]; infer_instance
                  have hup : ∀ {p1 p2}, skewOrder p1 p2 → P p1 → P p2 := by
                    intro p1 p2 h12 hp1; right
                    rcases hp1 with rfl | h01
                    · exact h12
                    · rcases h01 with h1 | ⟨he1, h1⟩ <;> rcases h12 with h2 | ⟨he2, h2⟩
                      · exact Or.inl (lt_trans h1 h2)
                      · exact Or.inl (he2 ▸ h1)
                      · exact Or.inl (he1.symm ▸ h2)
                      · exact Or.inr ⟨he1.trans he2, lt_trans h2 h1⟩
                  have hsuf := skewTrace_q_suffix_le tr (show 0 < qm by omega) P hup
                  have hpos : 0 < ((skewSet D₁ D).filter fun p =>
                      P p ∧ tr.qFun p.1 p.2 = qm).card :=
                    Finset.card_pos.2 ⟨(y₁, jmax), Finset.mem_filter.2
                      ⟨mem_skewSet.2 ⟨hdm, hnb (by omega)⟩, Or.inl rfl, rfl⟩⟩
                  obtain ⟨⟨ix, jx⟩, hpx⟩ := Finset.card_pos.1 (lt_of_lt_of_le hpos hsuf)
                  obtain ⟨hmx, hPx, hqx⟩ := Finset.mem_filter.1 hpx
                  obtain ⟨hdx, hnx⟩ := mem_skewSet.1 hmx; dsimp at hqx
                  rcases hPx with heq | hord
                  · cases heq; omega
                  · by_cases hjxa : a ≤ jx
                    · have hqi := skewTrace_q_eq_row_of_ge tr hna hdx hjxa
                      have hix : ix = qm - 1 := hqi.symm.trans hqx
                      subst hix
                      have := D.rowLen_anti y₁ (qm - 1) (by omega)
                      have := D.mem_iff_lt_rowLen.1 hdx
                      dsimp [al] at hal_y1; omega
                    · have hix_ge : 2 ≤ ix := by
                        by_contra h; exact hnx (mem_rectDiagram.2 ⟨by omega, by omega⟩)
                      have hix_lt : ix < y₁ := by
                        rcases hord with h1 | ⟨he1, h1⟩
                        · dsimp at h1
                          by_contra hge_ix
                          have := D.rowLen_anti y₁ ix (not_lt.1 hge_ix)
                          have := D.mem_iff_lt_rowLen.1 hdx; omega
                        · exact h1
                      have hswx : (ix, jx) ∈ SW := hmem_SW.2 ⟨hdx, hix_ge, by omega⟩
                      have hgx : gcol jx ≤ ix - 2 := by
                        by_contra hlt_g
                        have := (hAiff hswx).2 (by omega); omega
                      -- Apply hno_lt to (ix - 2, jx) ∈ FB!
                      have hfbx : (ix - 2, jx) ∈ FB := hmem_FB.2 ⟨by omega, hgx, by
                        have := D.mem_iff_lt_colLen.1 hdx; dsimp [bcol]; omega⟩
                      -- Since ix < y₁ and qFun ix jx = qm - 1 ≥ y₁, repeat: jx ≥ jmax ≥ e(y₁-1)!
                      have : ix - 2 < y₁ - 2 := by omega
                      -- Contradicts al(y₁) = 0? If al(y₁ - 1) > 0 then qFun ix jx ≤ ix < y₁!
                      by_cases hal_prev : 0 < al (y₁ - 1)
                      · have hal_ix : 0 < al ix := lt_of_lt_of_le hal_prev (by
                          have := D.rowLen_anti ix (y₁ - 1) (by omega); dsimp [al]; omega)
                        have hda' : (ix, a) ∈ D :=
                          D.mem_iff_lt_rowLen.2 (by dsimp [al] at hal_ix; omega)
                        have hqa' := skewTrace_q_eq_row_of_ge tr hna hda' (le_refl a)
                        have hrw' := tr.q_row_weak (show jx < a by omega) hdx (hnb hix_ge) hda'
                        omega
                      · have hal_p0 : al (y₁ - 1) = 0 := by omega
                        by_cases hal_ix : 0 < al ix
                        · have hda' : (ix, a) ∈ D :=
                            D.mem_iff_lt_rowLen.2 (by dsimp [al] at hal_ix; omega)
                          have hqa' := skewTrace_q_eq_row_of_ge tr hna hda' (le_refl a)
                          have hrw' := tr.q_row_weak (show jx < a by omega) hdx (hnb hix_ge) hda'
                          omega
                        · have hjx_ge : x₁ + x₂ ≤ jx := by
                            by_contra hlt_jx
                            have hjxa : jx < a := by omega
                            have hg_lb : y₁ - 2 ≤ gcol jx := by
                              by_cases hal2 : 0 < al 2
                              · have hda2 : (2, a) ∈ D :=
                                  D.mem_iff_lt_rowLen.2 (by dsimp [al] at hal2; omega)
                                have hdb2 : (2, jx) ∈ D :=
                                  D.up_left_mem (le_refl 2) (le_of_lt hjxa) hda2
                                have hqb2 : tr.qFun 2 jx ≤ 2 :=
                                  (tr.q_row_weak hjxa hdb2 (hnb (le_refl 2)) hda2).trans
                                    (le_of_eq (skewTrace_q_eq_row_of_ge tr hna hda2 (le_refl a)))
                                have hgpos : 0 < gcol jx := by
                                  have := (hAiff (hmem_SW.2 ⟨hdb2, le_refl 2, hjxa⟩)).1 (by omega)
                                  omega
                                have hv0 := hAval hjxa hgpos
                                rw [Nat.add_zero] at hv0; omega
                              · calc y₁ - 2 = (Finset.range (y₁ - 2)).card :=
                                      (Finset.card_range _).symm
                                  _ ≤ gcol jx := by
                                    refine Finset.card_le_card_of_injOn (2 + ·) (fun d hd => ?_)
                                      (fun _ _ _ _ he => by dsimp only at he; omega)
                                    have hd' : d < y₁ - 2 := Finset.mem_range.1 hd
                                    have hz : al (2 + d) = 0 := by
                                      have := D.rowLen_anti 2 (2 + d) (Nat.le_add_right 2 d)
                                      dsimp [al] at hal2 ⊢; omega
                                    have hed : e (2 + d) = x₁ + x₂ := by
                                      dsimp [e]; rw [hz, conjWeight_fatHookC]
                                      simp [show 2 + d < y₁ by omega]
                                    refine Finset.mem_filter.2
                                      ⟨Finset.mem_range.2 (show 2 + d < y₁ by omega), ?_⟩
                                    dsimp only; rw [hed]; omega
                            have hix_ge_g : 2 + gcol jx ≤ ix := not_lt.1 fun hlt_g => by
                              have := (hAiff (hmem_SW.2 ⟨hdx, hix_ge, hjxa⟩)).2 hlt_g; omega
                            omega
                          -- Suffix {p : jx ≤ p.2} has qm - 1 ≥ y₁, hence cascades to y₁ and y₁ - 1!
                          have hcas : ∀ u, y₁ ≤ u → u ≤ qm - 1 →
                              ((skewSet D₁ D).filter fun p =>
                                jx ≤ p.2 ∧ tr.qFun p.1 p.2 = qm - 1).card ≤
                              ((skewSet D₁ D).filter fun p =>
                                jx ≤ p.2 ∧ tr.qFun p.1 p.2 = u).card := by
                            intro u hu1 hu2
                            obtain ⟨d, hd⟩ : ∃ d, qm - 1 - u = d := ⟨_, rfl⟩
                            induction d generalizing u with
                            | zero =>
                              have : u = qm - 1 := by omega
                              rw [this]
                            | succ d ih =>
                              exact (ih (u + 1) (by omega) (by omega) (by omega)).trans
                                (skewTrace_q_suffix_le tr (show 0 < u + 1 by omega)
                                  (fun p => jx ≤ p.2)
                                  (fun h12 hp1 => by rcases h12 with h | ⟨h, _⟩ <;> omega))
                          have h1' : 0 < ((skewSet D₁ D).filter fun p =>
                              jx ≤ p.2 ∧ tr.qFun p.1 p.2 = y₁ - 1).card := by
                            have hp0 : 0 < ((skewSet D₁ D).filter fun p =>
                                jx ≤ p.2 ∧ tr.qFun p.1 p.2 = qm - 1).card :=
                              Finset.card_pos.2 ⟨(ix, jx), Finset.mem_filter.2
                                ⟨mem_skewSet.2 ⟨hdx, hnx⟩, le_refl jx, hqx⟩⟩
                            exact lt_of_lt_of_le hp0 ((hcas y₁ (le_refl y₁) (by omega)).trans
                              (skewTrace_q_suffix_le tr (show 0 < y₁ by omega) (fun p => jx ≤ p.2)
                                (fun h12 hp1 => by rcases h12 with h | ⟨h, _⟩ <;> omega)))
                          obtain ⟨⟨iy, jy⟩, hpy⟩ := Finset.card_pos.1 h1'
                          obtain ⟨hmy, hjy, hqy⟩ := Finset.mem_filter.1 hpy
                          obtain ⟨hdy, hny⟩ := mem_skewSet.1 hmy; dsimp at hjy hqy
                          by_cases hjya : a ≤ jy
                          · have hqi := skewTrace_q_eq_row_of_ge tr hna hdy hjya
                            have hiy : iy = y₁ - 1 := hqi.symm.trans hqy
                            subst hiy
                            have := D.mem_iff_lt_rowLen.1 hdy
                            dsimp [al] at hal_p0; omega
                          · have hiy_ge : 2 ≤ iy := by
                              by_contra h; exact hny (mem_rectDiagram.2 ⟨by omega, by omega⟩)
                            have hgy' : gcol jy = 0 := by
                              rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
                              intro q hq
                              have := he_mono_A (show q ≤ y₁ - 1 by
                                have := Finset.mem_range.1 hq; omega) (by omega)
                              have he_t : e (y₁ - 1) = x₁ + x₂ := by
                                dsimp [e]; rw [hal_p0, conjWeight_fatHookC]
                                simp [show y₁ - 1 < y₁ by omega]
                              omega
                            have := (hAiff (hmem_SW.2 ⟨hdy, hiy_ge, by omega⟩)).1
                              (by rw [hqy]; omega)
                            omega
                have hqj_le : tr.qFun y₁ j ≤ tr.qFun y₁ jmax :=
                  if h : j < jmax then tr.q_row_weak h hdi (hnb (by omega)) hdm
                  else le_of_eq (by congr 1; omega)
                rw [hbi_eq]; omega
          apply hsingle_row (y₁ - 1)
          intro i j hij hne
          obtain ⟨hge_i, htop1⟩ := htop_B tr₁ hA1_iff hA1_val hij
          obtain ⟨_, htop2⟩ := htop_B tr₂ hA2_iff hA2_val hij
          rcases (show i = y₁ - 2 ∨ y₁ ≤ i by omega) with hi_eq | hi_ge
          · exact (htop1 hi_eq).trans (htop2 hi_eq).symm
          · obtain ⟨hja, _, hib⟩ := hmem_FB.1 hij
            have h1 := antiYam_eq_of_ge hbcol_anti hgy hmem_FB (fun hm => (hB1_lt hm).2)
              hB1_row hB1_col hB1_anti hja hi_ge hib
            have h2 := antiYam_eq_of_ge hbcol_anti hgy hmem_FB (fun hm => (hB2_lt hm).2)
              hB2_row hB2_col hB2_anti hja hi_ge hib
            exact h1.trans h2.symm

/-- Uniqueness of the `T`-tableau for the remaining case `x₁ = 1` (dual near-rectangle). -/
private lemma skew_fatHook_unique_x1_one {a b x₂ y₁ y₂ : ℕ}
    {D : YoungDiagram} {S₁ S₂ : ℕ → ℕ → ℕ}
    (hS₁ : IsSkewEG (grassPerm (1 + x₂) (y₁ + y₂) (fatHookC 1 x₂ y₁ y₂)
      (fatHookC_mono 1 x₂ y₁ y₂) (fatHookC_le 1 x₂ y₁ y₂)) (rectDiagram b a) D S₁)
    (hS₂ : IsSkewEG (grassPerm (1 + x₂) (y₁ + y₂) (fatHookC 1 x₂ y₁ y₂)
      (fatHookC_mono 1 x₂ y₁ y₂) (fatHookC_le 1 x₂ y₁ y₂)) (rectDiagram b a) D S₂) :
    S₁ = S₂ := by
  set D₁ := rectDiagram b a
  set r := 1 + x₂
  set c := fatHookC 1 x₂ y₁ y₂
  have hc := fatHookC_mono 1 x₂ y₁ y₂
  have hcs := fatHookC_le 1 x₂ y₁ y₂
  obtain ⟨tr₁⟩ := skew_trace_of_isSkewEG c hc hcs hS₁
  obtain ⟨tr₂⟩ := skew_trace_of_isSkewEG c hc hcs hS₂
  have hna : ∀ {i j}, a ≤ j → (i, j) ∉ D₁ := fun hj hm => by
    have := (mem_rectDiagram.1 hm).2; omega
  have hnb : ∀ {i j}, b ≤ i → (i, j) ∉ D₁ := fun hi hm => by
    have := (mem_rectDiagram.1 hm).1; omega
  -- (1) For i < b (hence j ≥ a), tFun i j = r + j - D.rowLen i.
  have ht_top : ∀ {S} (tr : SkewTraceData c D₁ D S) {i j},
      (i, j) ∈ D → (i, j) ∉ D₁ → i < b → tr.tFun i j = r + j - D.rowLen i := by
    intro S tr i j hd hn hib
    have hja : a ≤ j := by by_contra h; exact hn (mem_rectDiagram.2 ⟨hib, by omega⟩)
    have hub : ∀ {ix jx}, (ix, jx) ∈ D → (ix, jx) ∉ D₁ →
        tr.tFun ix jx + (D.rowLen ix - jx) ≤ r := by
      intro ix jx hdx hnx
      obtain ⟨d, hd'⟩ : ∃ d, D.rowLen ix - 1 - jx = d := ⟨_, rfl⟩
      induction d generalizing jx with
      | zero =>
        have := D.mem_iff_lt_rowLen.1 hdx
        have := skewTrace_t_lt tr hdx hnx; omega
      | succ d ih =>
        have hdn : (ix, jx + 1) ∈ D := D.mem_iff_lt_rowLen.2 (by omega)
        have hnn : (ix, jx + 1) ∉ D₁ := fun h => hnx (D₁.up_left_mem (le_refl _) (by omega) h)
        have h1 := ih hdn hnn (by omega)
        have h2 := tr.t_row_strict (show jx < jx + 1 by omega) hdx hnx hdn
        omega
    have hstrong : ∀ ix < b, ∀ jx, a ≤ jx → (ix, jx) ∈ D →
        tr.tFun ix jx = r + jx - D.rowLen ix := by
      intro ix
      induction ix using Nat.strong_induction_on with
      | h ix ihi =>
        intro hixb jx hjxa hdx
        obtain ⟨dx, hdx'⟩ : ∃ dx, D.rowLen ix - 1 - jx = dx := ⟨_, rfl⟩
        induction dx generalizing jx with
        | zero =>
          have hjx_lt : jx < D.rowLen ix := D.mem_iff_lt_rowLen.1 hdx
          have hubx := hub hdx (hna hjxa)
          by_contra hnex
          set vx := tr.tFun ix jx
          have hvx_def : tr.tFun ix jx = vx := rfl
          have hvx : vx + 1 < r := by omega
          let Px : ℕ × ℕ → Prop := fun p => p = (ix, jx) ∨ skewOrder (ix, jx) p
          let : DecidablePred Px := fun p =>
            by dsimp only [Px]; infer_instance
          have hupx : ∀ {p1 p2}, skewOrder p1 p2 → Px p1 → Px p2 := by
            intro p1 p2 h12 hp1; right
            rcases hp1 with rfl | h01
            · exact h12
            · rcases h01 with h1 | ⟨he1, h1⟩ <;> rcases h12 with h2 | ⟨he2, h2⟩
              · exact Or.inl (lt_trans h1 h2)
              · exact Or.inl (he2 ▸ h1)
              · exact Or.inl (he1.symm ▸ h2)
              · exact Or.inr ⟨he1.trans he2, lt_trans h2 h1⟩
          have hsx := skewTrace_t_suffix_le hc tr hvx Px hupx
          have hinj_vx : ((skewSet D₁ D).filter fun p =>
              Px p ∧ tr.tFun p.1 p.2 = vx + 1).card ≤
              (((skewSet D₁ D).filter fun p =>
                Px p ∧ tr.tFun p.1 p.2 = vx).erase (ix, jx)).card := by
            refine Finset.card_le_card_of_injOn (fun p => (p.1, p.2 - 1))
              (fun ⟨iy, jy⟩ hpy => ?_) (fun ⟨i1, j1⟩ h1 ⟨i2, j2⟩ h2 he => ?_)
            · obtain ⟨hmy, hPy, hty⟩ := Finset.mem_filter.1 hpy
              obtain ⟨hdy, _⟩ := mem_skewSet.1 hmy; dsimp at hty ⊢
              have hiy_lt : iy < ix ∧ jx < jy := by
                rcases hPy with heq | hord
                · cases heq; omega
                · rcases hord with h1 | ⟨he1, h1⟩
                  · dsimp at h1
                    refine ⟨?_, h1⟩
                    by_contra hge_iy
                    have := D.rowLen_anti ix iy (not_lt.1 hge_iy)
                    have := D.mem_iff_lt_rowLen.1 hdy; omega
                  · dsimp at he1 h1; subst he1
                    have hcw := tr.t_col_weak h1 hdy (hna hjxa) hdx; omega
              have hdy1 : (iy, jy - 1) ∈ D := D.up_left_mem (le_refl _) (by omega) hdy
              have he1 := ihi iy hiy_lt.1 (by omega) jy (by omega) hdy
              have he2 := ihi iy hiy_lt.1 (by omega) (jy - 1) (by omega) hdy1
              have hPx1 : Px (iy, jy - 1) := by
                right
                by_cases hej : jy - 1 = jx
                · exact Or.inr ⟨hej.symm, hiy_lt.1⟩
                · exact Or.inl (by dsimp; omega)
              refine Finset.mem_erase.2 ⟨fun he => by have := (Prod.mk.inj he).1; omega,
                Finset.mem_filter.2 ⟨mem_skewSet.2 ⟨hdy1, hna (by omega)⟩, hPx1,
                  by dsimp; omega⟩⟩
            · obtain ⟨_, hP1, ht1⟩ := Finset.mem_filter.1 h1
              obtain ⟨_, hP2, ht2⟩ := Finset.mem_filter.1 h2
              dsimp at *
              have hj1gt : jx < j1 := by
                rcases hP1 with heq | (h | ⟨he1, h⟩)
                · cases heq; omega
                · exact h
                · have he1' : j1 = jx := he1.symm
                  rw [he1'] at h1
                  have hcw := tr.t_col_weak h (mem_skewSet.1 (Finset.mem_filter.1 h1).1).1
                    (hna hjxa) hdx
                  change tr.tFun i1 j1 = vx + 1 at ht1; rw [he1'] at ht1
                  change tr.tFun i1 jx ≤ vx at hcw; omega
              have hj2gt : jx < j2 := by
                rcases hP2 with heq | (h | ⟨he2, h⟩)
                · cases heq; omega
                · exact h
                · have he2' : j2 = jx := he2.symm
                  rw [he2'] at h2
                  have hcw := tr.t_col_weak h (mem_skewSet.1 (Finset.mem_filter.1 h2).1).1
                    (hna hjxa) hdx
                  change tr.tFun i2 j2 = vx + 1 at ht2; rw [he2'] at ht2
                  change tr.tFun i2 jx ≤ vx at hcw; omega
              exact Prod.ext (Prod.mk.inj he).1 (by have := (Prod.mk.inj he).2; omega)
          have hmem_self : (ix, jx) ∈ (skewSet D₁ D).filter
              (fun p => Px p ∧ tr.tFun p.1 p.2 = vx) :=
            Finset.mem_filter.2 ⟨mem_skewSet.2 ⟨hdx, hna hjxa⟩, Or.inl rfl, rfl⟩
          have hcr := Finset.card_erase_of_mem hmem_self
          have hpos' : 0 < ((skewSet D₁ D).filter
              fun p => Px p ∧ tr.tFun p.1 p.2 = vx).card := Finset.card_pos.2 ⟨_, hmem_self⟩
          omega
        | succ dx ihd =>
          have hdn : (ix, jx + 1) ∈ D := D.mem_iff_lt_rowLen.2 (by omega)
          have hnext := ihd (jx + 1) (by omega) hdn (by omega)
          have hlt_n := tr.t_row_strict (show jx < jx + 1 by omega) hdx (hna hjxa) hdn
          by_contra hnex
          set vx := tr.tFun ix jx
          have hvx_lt : vx + 1 < tr.tFun ix (jx + 1) := by omega
          have hvx : vx + 1 < r := lt_trans hvx_lt (skewTrace_t_lt tr hdn (hna (by omega)))
          let Px : ℕ × ℕ → Prop := fun p => p = (ix, jx) ∨ skewOrder (ix, jx) p
          let : DecidablePred Px := fun p =>
            by dsimp only [Px]; infer_instance
          have hupx : ∀ {p1 p2}, skewOrder p1 p2 → Px p1 → Px p2 := by
            intro p1 p2 h12 hp1; right
            rcases hp1 with rfl | h01
            · exact h12
            · rcases h01 with h1 | ⟨he1, h1⟩ <;> rcases h12 with h2 | ⟨he2, h2⟩
              · exact Or.inl (lt_trans h1 h2)
              · exact Or.inl (he2 ▸ h1)
              · exact Or.inl (he1.symm ▸ h2)
              · exact Or.inr ⟨he1.trans he2, lt_trans h2 h1⟩
          have hsx := skewTrace_t_suffix_le hc tr hvx Px hupx
          have hinj_vx : ((skewSet D₁ D).filter fun p =>
              Px p ∧ tr.tFun p.1 p.2 = vx + 1).card ≤
              (((skewSet D₁ D).filter fun p =>
                Px p ∧ tr.tFun p.1 p.2 = vx).erase (ix, jx)).card := by
            refine Finset.card_le_card_of_injOn (fun p => (p.1, p.2 - 1))
              (fun ⟨iy, jy⟩ hpy => ?_) (fun ⟨i1, j1⟩ h1 ⟨i2, j2⟩ h2 he => ?_)
            · obtain ⟨hmy, hPy, hty⟩ := Finset.mem_filter.1 hpy
              obtain ⟨hdy, _⟩ := mem_skewSet.1 hmy; dsimp at hty ⊢
              have hiy_lt : iy < ix ∧ jx < jy := by
                rcases hPy with heq | (h1 | ⟨he1, h1⟩)
                · cases heq; omega
                · dsimp at h1
                  refine ⟨?_, h1⟩
                  by_contra hge_iy
                  have hdixy : (ix, jy) ∈ D := D.up_left_mem (not_lt.1 hge_iy) (le_refl _) hdy
                  have h1' : tr.tFun ix (jx + 1) ≤ tr.tFun ix jy :=
                    if h : jx + 1 < jy then
                      le_of_lt (tr.t_row_strict h hdn (hna (by omega)) hdixy)
                    else le_of_eq (by congr 1; omega)
                  have h2' : tr.tFun ix jy ≤ tr.tFun iy jy :=
                    if h : ix < iy then tr.t_col_weak h hdixy (hna (by omega)) hdy
                    else le_of_eq (by congr 1; omega)
                  omega
                · dsimp at he1 h1; subst he1
                  have := tr.t_col_weak h1 hdy (hna hjxa) hdx; omega
              have hdy1 : (iy, jy - 1) ∈ D := D.up_left_mem (le_refl _) (by omega) hdy
              have he1 := ihi iy hiy_lt.1 (by omega) jy (by omega) hdy
              have he2 := ihi iy hiy_lt.1 (by omega) (jy - 1) (by omega) hdy1
              have hPx1 : Px (iy, jy - 1) := by
                right
                by_cases hej : jy - 1 = jx
                · exact Or.inr ⟨hej.symm, hiy_lt.1⟩
                · exact Or.inl (by dsimp; omega)
              refine Finset.mem_erase.2 ⟨fun he => by have := (Prod.mk.inj he).1; omega,
                Finset.mem_filter.2 ⟨mem_skewSet.2 ⟨hdy1, hna (by omega)⟩, hPx1,
                  by dsimp; omega⟩⟩
            · obtain ⟨hm1, hP1, ht1⟩ := Finset.mem_filter.1 h1
              obtain ⟨hm2, hP2, ht2⟩ := Finset.mem_filter.1 h2
              dsimp at *
              have hjgt : ∀ iy jy, (iy, jy) ∈ skewSet D₁ D → Px (iy, jy) →
                  tr.tFun iy jy = vx + 1 → jx < jy := fun iy jy hmy hPy hty => by
                rcases hPy with heq | (h | ⟨he', h⟩)
                · cases heq; omega
                · exact h
                · have he'' : jy = jx := he'.symm
                  rw [he''] at hmy hty
                  have hcw := tr.t_col_weak h (mem_skewSet.1 hmy).1 (hna hjxa) hdx
                  change tr.tFun iy jx ≤ vx at hcw; omega
              have := hjgt i1 j1 hm1 hP1 ht1
              have := hjgt i2 j2 hm2 hP2 ht2
              exact Prod.ext (Prod.mk.inj he).1 (by have := (Prod.mk.inj he).2; omega)
          have hmem_self : (ix, jx) ∈ (skewSet D₁ D).filter
              (fun p => Px p ∧ tr.tFun p.1 p.2 = vx) :=
            Finset.mem_filter.2 ⟨mem_skewSet.2 ⟨hdx, hna hjxa⟩, Or.inl rfl, rfl⟩
          have hcr := Finset.card_erase_of_mem hmem_self
          have hpos' : 0 < ((skewSet D₁ D).filter
              fun p => Px p ∧ tr.tFun p.1 p.2 = vx).card := Finset.card_pos.2 ⟨_, hmem_self⟩
          omega
    exact hstrong i hib j hja hd
  -- (2) For i ≥ b, tFun i j ≤ j + 1.
  have ht_bot_ub : ∀ {S} (tr : SkewTraceData c D₁ D S) {j i},
      b ≤ i → (i, j) ∈ D → tr.tFun i j ≤ j + 1 := by
    intro S tr j
    induction j using Nat.strong_induction_on with
    | h j ihj =>
      intro i hbi hd
      by_contra hgt
      set v := tr.tFun i j
      have hv_ge : j + 2 ≤ v := by omega
      have hvr : v < r := skewTrace_t_lt tr hd (hnb hbi)
      have hcw_eq : c ⟨v - 1, by omega⟩ = c ⟨v, hvr⟩ := by
        simp only [c, fatHookC]
        have g1 : ¬ v - 1 < 1 := by omega
        have g2 : ¬ v < 1 := by omega
        simp [g1, g2]
      let P : ℕ × ℕ → Prop := fun p => skewOrder (i, j) p
      let : DecidablePred P := fun p =>
        by dsimp only [P]; infer_instance
      have hup : ∀ {p1 p2}, skewOrder p1 p2 → P p1 → P p2 := by
        intro p1 p2 h12 h01
        rcases h01 with h1 | ⟨he1, h1⟩ <;> rcases h12 with h2 | ⟨he2, h2⟩
        · exact Or.inl (lt_trans h1 h2)
        · exact Or.inl (he2 ▸ h1)
        · exact Or.inl (he1.symm ▸ h2)
        · exact Or.inr ⟨he1.trans he2, lt_trans h2 h1⟩
      have hsuf := skewTrace_t_suffix_le hc tr (by omega : (v - 1) + 1 < r) P hup
      rw [show v - 1 + 1 = v by omega] at hsuf
      have htot1 := skewTrace_t_count tr ⟨v - 1, by omega⟩
      have htot2 := skewTrace_t_count tr ⟨v, hvr⟩
      have hsp : ∀ u, ((skewSet D₁ D).filter fun p => tr.tFun p.1 p.2 = u).card =
          ((skewSet D₁ D).filter fun p => P p ∧ tr.tFun p.1 p.2 = u).card +
          ((skewSet D₁ D).filter fun p => ¬ P p ∧ tr.tFun p.1 p.2 = u).card := fun u => by
        rw [← Finset.card_union_of_disjoint]
        · congr 1; ext p; simp only [Finset.mem_union, Finset.mem_filter]
          by_cases h : P p <;> simp [h]
        · exact Finset.disjoint_filter.2 fun _ _ h1 h2 => h2.1 h1.1
      rw [hsp (v - 1)] at htot1; rw [hsp v] at htot2
      have hpref_le : ((skewSet D₁ D).filter fun p => ¬ P p ∧ tr.tFun p.1 p.2 = v).card ≤
          ((skewSet D₁ D).filter fun p => ¬ P p ∧ tr.tFun p.1 p.2 = v - 1).card := by
        omega
      have hpos : 0 < ((skewSet D₁ D).filter fun p => ¬ P p ∧ tr.tFun p.1 p.2 = v).card :=
        Finset.card_pos.2 ⟨(i, j), Finset.mem_filter.2
          ⟨mem_skewSet.2 ⟨hd, hnb hbi⟩, fun h => by rcases h with h | ⟨_, h⟩ <;> omega, rfl⟩⟩
      obtain ⟨⟨ix, jx⟩, hpx⟩ := Finset.card_pos.1 (lt_of_lt_of_le hpos hpref_le)
      obtain ⟨hmx, hnP, htx⟩ := Finset.mem_filter.1 hpx
      obtain ⟨hdx, hnx⟩ := mem_skewSet.1 hmx; dsimp at htx
      have hle_j : jx < j ∨ (jx = j ∧ i ≤ ix) := by
        simp only [P, skewOrder] at hnP; omega
      rcases hle_j with hlt_j | ⟨hej, hle_i⟩
      · have hdijx : (i, jx) ∈ D := D.up_left_mem (le_refl i) (le_of_lt hlt_j) hd
        have hub_jx : tr.tFun i jx ≤ jx + 1 := ihj jx hlt_j hbi hdijx
        by_cases hix_ge : b ≤ ix
        · have := ihj jx hlt_j hix_ge hdx; omega
        · have := tr.t_col_weak (show ix < i by omega) hdx hnx hdijx; omega
      · rw [hej] at hdx htx
        have hcw : v ≤ tr.tFun ix j :=
          if h : i < ix then tr.t_col_weak h hd (hnb hbi) hdx
          else le_of_eq (by dsimp only [v]; rw [show ix = i by omega])
        omega
  -- (3) Remaining count of t = 0 in rows i ≥ b is the same e₀ for both tr₁ and tr₂.
  have hcnt_bot_eq : ∀ u < r,
      ((skewSet D₁ D).filter fun p => b ≤ p.1 ∧ tr₁.tFun p.1 p.2 = u).card =
      ((skewSet D₁ D).filter fun p => b ≤ p.1 ∧ tr₂.tFun p.1 p.2 = u).card := by
    intro u hu
    have h1 := skewTrace_t_count tr₁ ⟨u, hu⟩
    have h2 := skewTrace_t_count tr₂ ⟨u, hu⟩
    have hsp : ∀ {S} (tr : SkewTraceData c D₁ D S),
        ((skewSet D₁ D).filter fun p => tr.tFun p.1 p.2 = u).card =
        ((skewSet D₁ D).filter fun p => p.1 < b ∧ tr.tFun p.1 p.2 = u).card +
        ((skewSet D₁ D).filter fun p => b ≤ p.1 ∧ tr.tFun p.1 p.2 = u).card := fun tr => by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext p; simp only [Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro ⟨hm, ht⟩
          by_cases hb' : p.1 < b
          · exact Or.inl ⟨hm, hb', ht⟩
          · exact Or.inr ⟨hm, by omega, ht⟩
        · rintro (⟨hm, _, ht⟩ | ⟨hm, _, ht⟩) <;> exact ⟨hm, ht⟩
      · exact Finset.disjoint_filter.2 fun _ _ h1' h2' => by omega
    have htop_eq : ((skewSet D₁ D).filter fun p => p.1 < b ∧ tr₁.tFun p.1 p.2 = u) =
        ((skewSet D₁ D).filter fun p => p.1 < b ∧ tr₂.tFun p.1 p.2 = u) :=
      Finset.filter_congr fun p hp => by
        obtain ⟨hd, hn⟩ := mem_skewSet.1 hp
        by_cases hpb : p.1 < b
        · simp [hpb, ht_top tr₁ hd hn hpb, ht_top tr₂ hd hn hpb]
        · simp [hpb]
    rw [hsp tr₁, htop_eq] at h1; rw [hsp tr₂] at h2
    omega
  set e0 := ((skewSet D₁ D).filter fun p => b ≤ p.1 ∧ tr₁.tFun p.1 p.2 = 0).card
  have hzero_iff : ∀ {S} (tr : SkewTraceData c D₁ D S),
      ((skewSet D₁ D).filter fun p => b ≤ p.1 ∧ tr.tFun p.1 p.2 = 0).card = e0 →
      ∀ {i j}, b ≤ i → (i, j) ∈ D → (tr.tFun i j = 0 ↔ j = 0 ∧ i < b + e0) := by
    intro S tr he0 i j hbi hd
    have hj0_of_z : ∀ {ix jx}, b ≤ ix → (ix, jx) ∈ D → tr.tFun ix jx = 0 → jx = 0 := by
      intro ix jx hbix hdx htz
      by_contra hne
      have hd0 : (ix, 0) ∈ D := D.up_left_mem (le_refl ix) (Nat.zero_le jx) hdx
      have := tr.t_row_strict (Nat.pos_of_ne_zero hne) hd0 (hnb hbix) hdx; omega
    constructor
    · intro htz
      have hj0 := hj0_of_z hbi hd htz; subst hj0
      refine ⟨rfl, ?_⟩
      have hsub : (i - b) + 1 ≤ e0 := by
        rw [← he0]
        calc (i - b) + 1 = (Finset.range ((i - b) + 1)).card := (Finset.card_range _).symm
          _ ≤ _ := by
            refine Finset.card_le_card_of_injOn (fun d => (b + d, 0)) (fun d hd' => ?_)
              (fun _ _ _ _ he => by have := (Prod.mk.inj he).1; omega)
            have hd'' := Finset.mem_range.1 hd'
            have hdm : (b + d, 0) ∈ D := D.up_left_mem (by omega) (le_refl 0) hd
            have hle_z : tr.tFun (b + d) 0 ≤ tr.tFun i 0 :=
              if h : b + d < i then tr.t_col_weak h hdm (hnb (by omega)) hd
              else le_of_eq (by congr 1; omega)
            exact Finset.mem_filter.2 ⟨mem_skewSet.2 ⟨hdm, hnb (by omega)⟩, Nat.le_add_right b d,
              by dsimp; omega⟩
      omega
    · rintro ⟨rfl, hlt⟩
      by_contra hnz
      have hsub : e0 ≤ i - b := by
        rw [← he0]
        calc _ ≤ (Finset.range (i - b)).card := by
              refine Finset.card_le_card_of_injOn (fun p => p.1 - b) (fun ⟨ix, jx⟩ hpx => ?_)
                (fun ⟨i1, j1⟩ h1 ⟨i2, j2⟩ h2 he => ?_)
              · obtain ⟨hmx, hbix, htx⟩ := Finset.mem_filter.1 hpx
                obtain ⟨hdx, _⟩ := mem_skewSet.1 hmx; dsimp at hbix htx ⊢
                have hjx0 := hj0_of_z hbix hdx htx; subst hjx0
                apply Finset.mem_range.2
                by_contra hge
                have hcw : tr.tFun i 0 ≤ tr.tFun ix 0 :=
                  if h : i < ix then tr.t_col_weak h hd (hnb hbi) hdx
                  else le_of_eq (by congr 1; omega)
                omega
              · obtain ⟨hm1, hb1, ht1⟩ := Finset.mem_filter.1 h1
                obtain ⟨hm2, hb2, ht2⟩ := Finset.mem_filter.1 h2
                dsimp at *
                have hj1 := hj0_of_z hb1 (mem_skewSet.1 hm1).1 ht1
                have hj2 := hj0_of_z hb2 (mem_skewSet.1 hm2).1 ht2
                subst hj1; subst hj2; exact Prod.ext (by omega) rfl
          _ = i - b := Finset.card_range _
      omega
  have hz1 : ∀ {ix jx}, b ≤ ix → (ix, jx) ∈ D → (tr₁.tFun ix jx = 0 ↔ jx = 0 ∧ ix < b + e0) :=
    hzero_iff tr₁ rfl
  have hz2 : ∀ {ix jx}, b ≤ ix → (ix, jx) ∈ D → (tr₂.tFun ix jx = 0 ↔ jx = 0 ∧ ix < b + e0) :=
    hzero_iff tr₂ (hcnt_bot_eq 0 (by omega)).symm
  -- (4) For i ≥ b + e0, tFun i j = j + 1; for b ≤ i < b + e0 and j ≥ 1, tFun i j ∈ {j, j + 1}.
  have hge_e0 : ∀ {S} (tr : SkewTraceData c D₁ D S),
      (∀ {ix jx}, b ≤ ix → (ix, jx) ∈ D → (tr.tFun ix jx = 0 ↔ jx = 0 ∧ ix < b + e0)) →
      ∀ {j i}, b + e0 ≤ i → (i, j) ∈ D → tr.tFun i j = j + 1 := by
    intro S tr hz j i hbi hd
    have hub := ht_bot_ub tr (by omega) hd
    have hlb : j + 1 ≤ tr.tFun i j := by
      induction j with
      | zero =>
        have hne : tr.tFun i 0 ≠ 0 := fun h => by have := (hz (by omega) hd).1 h; omega
        omega
      | succ j ih =>
        have hdp : (i, j) ∈ D := D.up_left_mem (le_refl i) (by omega) hd
        have := ih hdp
        have := tr.t_row_strict (show j < j + 1 by omega) hdp (hnb (by omega)) hd
        omega
    omega
  have hmid_range : ∀ {S} (tr : SkewTraceData c D₁ D S),
      (∀ {ix jx}, b ≤ ix → (ix, jx) ∈ D → (tr.tFun ix jx = 0 ↔ jx = 0 ∧ ix < b + e0)) →
      ∀ {j i}, 1 ≤ j → b ≤ i → i < b + e0 → (i, j) ∈ D →
        tr.tFun i j = j ∨ tr.tFun i j = j + 1 := by
    intro S tr hz j i hj1 hbi hlt hd
    have hub := ht_bot_ub tr hbi hd
    have hlb : j ≤ tr.tFun i j := by
      obtain ⟨d, rfl⟩ : ∃ d, j = 1 + d := ⟨j - 1, by omega⟩
      induction d with
      | zero =>
        have hne : tr.tFun i (1 + 0) ≠ 0 := fun h => by have := (hz hbi hd).1 h; omega
        exact Nat.pos_of_ne_zero hne
      | succ d ih =>
        have hdp : (i, 1 + d) ∈ D := D.up_left_mem (le_refl i) (by omega) hd
        have := ih (by omega) hdp
        have := tr.t_row_strict (by omega : 1 + d < 1 + (d + 1)) hdp (hnb hbi) hd
        omega
    omega
  -- By induction on j ≥ 1, the column slice b ≤ i < b + e0 has identical count of j (hence equal).
  let midSet : ℕ → Finset (ℕ × ℕ) := fun j =>
    (skewSet D₁ D).filter fun p => p.2 = j ∧ b ≤ p.1 ∧ p.1 < b + e0
  have hmid_eq : ∀ j, 1 ≤ j → ∀ i, b ≤ i → i < b + e0 → (i, j) ∈ D →
      tr₁.tFun i j = tr₂.tFun i j := by
    intro j hj1
    obtain ⟨d, rfl⟩ : ∃ d, j = 1 + d := ⟨j - 1, by omega⟩
    induction d with
    | zero =>
      -- All occurrences of u = 1 in b ≤ p.1 < b + e0 lie in column 1!
      have hcnt1 : ((midSet 1).filter fun p => tr₁.tFun p.1 p.2 = 1).card =
          ((midSet 1).filter fun p => tr₂.tFun p.1 p.2 = 1).card := by
        by_cases h1r : 1 < r
        · have htot := hcnt_bot_eq 1 h1r
          have hsp : ∀ {S} (tr : SkewTraceData c D₁ D S),
              (∀ {ix jx}, b ≤ ix → (ix, jx) ∈ D → (tr.tFun ix jx = 0 ↔ jx = 0 ∧ ix < b + e0)) →
              ((skewSet D₁ D).filter fun p => b ≤ p.1 ∧ tr.tFun p.1 p.2 = 1).card =
              ((midSet 1).filter fun p => tr.tFun p.1 p.2 = 1).card +
              ((skewSet D₁ D).filter fun p => b + e0 ≤ p.1 ∧ p.2 = 0).card := by
            intro S tr hz
            rw [← Finset.card_union_of_disjoint]
            · congr 1; ext ⟨ix, jx⟩
              simp only [midSet, Finset.mem_union, Finset.mem_filter]
              constructor
              · rintro ⟨hm, hbix, ht1⟩
                have hdx := (mem_skewSet.1 hm).1
                by_cases hlt : ix < b + e0
                · left
                  refine ⟨⟨hm, ?_, hbix, hlt⟩, ht1⟩
                  by_cases hj0 : jx = 0
                  · subst hj0; have := (hz hbix hdx).2 ⟨rfl, hlt⟩; omega
                  · have := hmid_range tr hz (show 1 ≤ jx by omega) hbix hlt hdx; omega
                · right
                  have := hge_e0 tr hz (by omega) hdx
                  exact ⟨hm, by omega, by omega⟩
              · rintro (⟨⟨hm, _, hbix, _⟩, ht1⟩ | ⟨hm, hge, hj0⟩)
                · exact ⟨hm, hbix, ht1⟩
                · subst hj0
                  exact ⟨hm, by omega, hge_e0 tr hz hge (mem_skewSet.1 hm).1⟩
            · exact Finset.disjoint_left.2 fun p h1 h2 => by
                have := (Finset.mem_filter.1 (Finset.mem_filter.1 h1).1).2
                have := (Finset.mem_filter.1 h2).2; omega
          rw [hsp tr₁ hz1, hsp tr₂ hz2] at htot; omega
        · have hz' : ∀ {S} (tr : SkewTraceData c D₁ D S),
              ((midSet 1).filter fun p => tr.tFun p.1 p.2 = 1) = ∅ := fun tr => by
            rw [Finset.filter_eq_empty_iff]
            intro p hp h1
            have := skewTrace_t_lt tr (mem_skewSet.1 (Finset.mem_filter.1 hp).1).1
              (mem_skewSet.1 (Finset.mem_filter.1 hp).1).2
            omega
          rw [hz' tr₁, hz' tr₂]
      set L := min (b + e0) (D.colLen 1) - b
      have hvc : ∀ v, ((Finset.range L).filter fun k => tr₁.tFun (b + k) 1 = v).card =
          ((Finset.range L).filter fun k => tr₂.tFun (b + k) 1 = v).card := by
        intro v
        have hreq : ∀ {S} (tr : SkewTraceData c D₁ D S),
            ((Finset.range L).filter fun k => tr.tFun (b + k) 1 = v).card =
            ((midSet 1).filter fun p => tr.tFun p.1 p.2 = v).card := fun tr =>
          Finset.card_bij (fun k _ => (b + k, 1)) (fun k hk => by
              obtain ⟨hkr, htv⟩ := Finset.mem_filter.1 hk
              have := Finset.mem_range.1 hkr
              have hdm : (b + k, 1) ∈ D := D.mem_iff_lt_colLen.2 (by omega)
              exact Finset.mem_filter.2 ⟨Finset.mem_filter.2
                ⟨mem_skewSet.2 ⟨hdm, hnb (by omega)⟩, rfl, by omega, by omega⟩, htv⟩)
            (fun _ _ _ _ he => by have := (Prod.mk.inj he).1; omega)
            (fun ⟨ix, jx⟩ hp => by
              obtain ⟨hmp, htv⟩ := Finset.mem_filter.1 hp
              obtain ⟨hm, hjx, hbix, hlt⟩ := Finset.mem_filter.1 hmp
              dsimp at *; subst hjx
              have := D.mem_iff_lt_colLen.1 (mem_skewSet.1 hm).1
              exact ⟨ix - b, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega),
                by rwa [show b + (ix - b) = ix by omega]⟩, Prod.ext (by omega) rfl⟩)
        by_cases hv1 : v = 1
        · subst hv1; rw [hreq tr₁, hreq tr₂, hcnt1]
        · by_cases hv2 : v = 2
          · subst hv2
            have hsum : ∀ {S} (tr : SkewTraceData c D₁ D S),
                (∀ {ix jx}, b ≤ ix → (ix, jx) ∈ D →
                  (tr.tFun ix jx = 0 ↔ jx = 0 ∧ ix < b + e0)) →
                ((midSet 1).filter fun p => tr.tFun p.1 p.2 = 1).card +
                ((midSet 1).filter fun p => tr.tFun p.1 p.2 = 2).card = (midSet 1).card := by
              intro S tr hz
              rw [← Finset.card_union_of_disjoint]
              · congr 1; ext ⟨ix, jx⟩
                simp only [Finset.mem_union, Finset.mem_filter]
                constructor
                · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
                · intro h
                  obtain ⟨hm, hjx, hbix, hlt⟩ := Finset.mem_filter.1 h
                  dsimp at hjx hbix hlt ⊢; subst hjx
                  rcases hmid_range tr hz (le_refl 1) hbix hlt (mem_skewSet.1 hm).1 with h1 | h2
                  · exact Or.inl ⟨h, h1⟩
                  · exact Or.inr ⟨h, h2⟩
              · exact Finset.disjoint_filter.2 fun _ _ h1 h2 => by omega
            have hs1 := hsum tr₁ hz1; have hs2 := hsum tr₂ hz2
            rw [hreq tr₁, hreq tr₂]; omega
          · have hz' : ∀ {S} (tr : SkewTraceData c D₁ D S),
                (∀ {ix jx}, b ≤ ix → (ix, jx) ∈ D →
                  (tr.tFun ix jx = 0 ↔ jx = 0 ∧ ix < b + e0)) →
                ((midSet 1).filter fun p => tr.tFun p.1 p.2 = v) = ∅ := fun tr hz => by
              rw [Finset.filter_eq_empty_iff]
              rintro ⟨ix, jx⟩ h htv
              obtain ⟨hm, hjx, hbix, hlt⟩ := Finset.mem_filter.1 h
              dsimp at *; subst hjx
              have := hmid_range tr hz (le_refl 1) hbix hlt (mem_skewSet.1 hm).1; omega
            rw [hreq tr₁, hreq tr₂, hz' tr₁ hz1, hz' tr₂ hz2]
      intro i hbi hlt hd
      have hci : i < D.colLen 1 := D.mem_iff_lt_colLen.1 hd
      have hL_def : L = min (b + e0) (D.colLen 1) - b := rfl
      have heq := mono_row_unique (L := L) (f := fun ix => tr₁.tFun ix 1)
        (g := fun ix => tr₂.tFun ix 1) (j0 := b)
        (fun h0 hlt' h1 => tr₁.t_col_weak hlt' (D.mem_iff_lt_colLen.2 (by omega)) (hnb h0)
          (D.mem_iff_lt_colLen.2 (by omega)))
        (fun h0 hlt' h1 => tr₂.t_col_weak hlt' (D.mem_iff_lt_colLen.2 (by omega)) (hnb h0)
          (D.mem_iff_lt_colLen.2 (by omega)))
        hvc (i - b) (show i - b < min (b + e0) (D.colLen 1) - b by omega)
      rwa [show b + (i - b) = i by omega] at heq
    | succ d ih =>
      set j := 1 + (d + 1)
      set jp := 1 + d
      have hprev_eq : ((midSet jp).filter fun p => tr₁.tFun p.1 p.2 = j) =
          ((midSet jp).filter fun p => tr₂.tFun p.1 p.2 = j) :=
        Finset.filter_congr fun ⟨ix, jx⟩ hp => by
          obtain ⟨hm, hjx, hbix, hlt⟩ := Finset.mem_filter.1 hp
          dsimp at *; subst hjx
          rw [ih (by omega) ix hbix hlt (mem_skewSet.1 hm).1]
      have hcntj : ((midSet j).filter fun p => tr₁.tFun p.1 p.2 = j).card =
          ((midSet j).filter fun p => tr₂.tFun p.1 p.2 = j).card := by
        by_cases hjr : j < r
        · have htot := hcnt_bot_eq j hjr
          have hsp : ∀ {S} (tr : SkewTraceData c D₁ D S),
              (∀ {ix jx}, b ≤ ix → (ix, jx) ∈ D →
                (tr.tFun ix jx = 0 ↔ jx = 0 ∧ ix < b + e0)) →
              ((skewSet D₁ D).filter fun p => b ≤ p.1 ∧ tr.tFun p.1 p.2 = j).card =
              ((midSet j).filter fun p => tr.tFun p.1 p.2 = j).card +
              (((midSet jp).filter fun p => tr.tFun p.1 p.2 = j).card +
                ((skewSet D₁ D).filter fun p => b + e0 ≤ p.1 ∧ p.2 = jp).card) := by
            intro S tr hz
            have hdisj2 : Disjoint ((midSet jp).filter fun p => tr.tFun p.1 p.2 = j)
                ((skewSet D₁ D).filter fun p => b + e0 ≤ p.1 ∧ p.2 = jp) :=
              Finset.disjoint_left.2 fun p h1 h2 => by
                have := (Finset.mem_filter.1 (Finset.mem_filter.1 h1).1).2
                have := (Finset.mem_filter.1 h2).2; omega
            have hdisj1 : Disjoint ((midSet j).filter fun p => tr.tFun p.1 p.2 = j)
                (((midSet jp).filter fun p => tr.tFun p.1 p.2 = j) ∪
                  ((skewSet D₁ D).filter fun p => b + e0 ≤ p.1 ∧ p.2 = jp)) :=
              Finset.disjoint_left.2 fun p h1 h2 => by
                have hj1' := (Finset.mem_filter.1 (Finset.mem_filter.1 h1).1).2.1
                rcases Finset.mem_union.1 h2 with h2a | h2b
                · have := (Finset.mem_filter.1 (Finset.mem_filter.1 h2a).1).2.1; omega
                · have := (Finset.mem_filter.1 h2b).2.2; omega
            rw [← Finset.card_union_of_disjoint hdisj2, ← Finset.card_union_of_disjoint hdisj1]
            congr 1; ext ⟨ix, jx⟩
            simp only [midSet, Finset.mem_union, Finset.mem_filter]
            constructor
            · rintro ⟨hm, hbix, htj⟩
              have hdx := (mem_skewSet.1 hm).1
              by_cases hlt : ix < b + e0
              · by_cases hj0 : jx = 0
                · subst hj0; have := (hz hbix hdx).2 ⟨rfl, hlt⟩; omega
                · rcases hmid_range tr hz (by omega) hbix hlt hdx with he1 | he2
                  · left; exact ⟨⟨hm, by omega, hbix, hlt⟩, htj⟩
                  · right; left; exact ⟨⟨hm, by omega, hbix, hlt⟩, htj⟩
              · right; right
                have := hge_e0 tr hz (by omega) hdx
                exact ⟨hm, by omega, by omega⟩
            · rintro (⟨⟨hm, _, hbix, _⟩, htj⟩ | ⟨⟨hm, _, hbix, _⟩, htj⟩ | ⟨hm, hge, hjp⟩)
              · exact ⟨hm, hbix, htj⟩
              · exact ⟨hm, hbix, htj⟩
              · subst hjp
                have := hge_e0 tr hz hge (mem_skewSet.1 hm).1
                exact ⟨hm, by omega, by omega⟩
          rw [hsp tr₁ hz1, hsp tr₂ hz2, hprev_eq] at htot; omega
        · have hz' : ∀ {S} (tr : SkewTraceData c D₁ D S),
              ((midSet j).filter fun p => tr.tFun p.1 p.2 = j) = ∅ := fun tr => by
            rw [Finset.filter_eq_empty_iff]
            intro p hp htj
            have := skewTrace_t_lt tr (mem_skewSet.1 (Finset.mem_filter.1 hp).1).1
              (mem_skewSet.1 (Finset.mem_filter.1 hp).1).2
            omega
          rw [hz' tr₁, hz' tr₂]
      set L := min (b + e0) (D.colLen j) - b
      have hvc : ∀ v, ((Finset.range L).filter fun k => tr₁.tFun (b + k) j = v).card =
          ((Finset.range L).filter fun k => tr₂.tFun (b + k) j = v).card := by
        intro v
        have hreq : ∀ {S} (tr : SkewTraceData c D₁ D S),
            ((Finset.range L).filter fun k => tr.tFun (b + k) j = v).card =
            ((midSet j).filter fun p => tr.tFun p.1 p.2 = v).card := fun tr =>
          Finset.card_bij (fun k _ => (b + k, j)) (fun k hk => by
              obtain ⟨hkr, htv⟩ := Finset.mem_filter.1 hk
              have := Finset.mem_range.1 hkr
              have hdm : (b + k, j) ∈ D := D.mem_iff_lt_colLen.2 (by omega)
              exact Finset.mem_filter.2 ⟨Finset.mem_filter.2
                ⟨mem_skewSet.2 ⟨hdm, hnb (by omega)⟩, rfl, by omega, by omega⟩, htv⟩)
            (fun _ _ _ _ he => by have := (Prod.mk.inj he).1; omega)
            (fun ⟨ix, jx⟩ hp => by
              obtain ⟨hmp, htv⟩ := Finset.mem_filter.1 hp
              obtain ⟨hm, hjx, hbix, hlt⟩ := Finset.mem_filter.1 hmp
              dsimp at *; subst hjx
              have := D.mem_iff_lt_colLen.1 (mem_skewSet.1 hm).1
              exact ⟨ix - b, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega),
                by rwa [show b + (ix - b) = ix by omega]⟩, Prod.ext (by dsimp; omega) rfl⟩)
        by_cases hvj : v = j
        · subst hvj; rw [hreq tr₁, hreq tr₂, hcntj]
        · by_cases hvj1 : v = j + 1
          · subst hvj1
            have hsum : ∀ {S} (tr : SkewTraceData c D₁ D S),
                (∀ {ix jx}, b ≤ ix → (ix, jx) ∈ D →
                  (tr.tFun ix jx = 0 ↔ jx = 0 ∧ ix < b + e0)) →
                ((midSet j).filter fun p => tr.tFun p.1 p.2 = j).card +
                ((midSet j).filter fun p => tr.tFun p.1 p.2 = j + 1).card = (midSet j).card := by
              intro S tr hz
              rw [← Finset.card_union_of_disjoint]
              · congr 1; ext ⟨ix, jx⟩
                simp only [Finset.mem_union, Finset.mem_filter]
                constructor
                · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
                · intro h
                  obtain ⟨hm, hjx, hbix, hlt⟩ := Finset.mem_filter.1 h
                  dsimp at hjx hbix hlt ⊢; subst hjx
                  rcases hmid_range tr hz (by omega) hbix hlt (mem_skewSet.1 hm).1 with h1 | h2
                  · exact Or.inl ⟨h, h1⟩
                  · exact Or.inr ⟨h, h2⟩
              · exact Finset.disjoint_filter.2 fun _ _ h1 h2 => by omega
            have hs1 := hsum tr₁ hz1; have hs2 := hsum tr₂ hz2
            rw [hreq tr₁, hreq tr₂]; omega
          · have hz' : ∀ {S} (tr : SkewTraceData c D₁ D S),
                (∀ {ix jx}, b ≤ ix → (ix, jx) ∈ D →
                  (tr.tFun ix jx = 0 ↔ jx = 0 ∧ ix < b + e0)) →
                ((midSet j).filter fun p => tr.tFun p.1 p.2 = v) = ∅ := fun tr hz => by
              rw [Finset.filter_eq_empty_iff]
              rintro ⟨ix, jx⟩ h htv
              obtain ⟨hm, hjx, hbix, hlt⟩ := Finset.mem_filter.1 h
              dsimp at *; subst hjx
              have := hmid_range tr hz (by omega) hbix hlt (mem_skewSet.1 hm).1; omega
            rw [hreq tr₁, hreq tr₂, hz' tr₁ hz1, hz' tr₂ hz2]
      intro i hbi hlt hd
      have hci := D.mem_iff_lt_colLen.1 hd
      have heq := mono_row_unique (L := L) (f := fun ix => tr₁.tFun ix j)
        (g := fun ix => tr₂.tFun ix j) (j0 := b)
        (fun h0 hlt' h1 => tr₁.t_col_weak hlt' (D.mem_iff_lt_colLen.2 (by omega)) (hnb h0)
          (D.mem_iff_lt_colLen.2 (by omega)))
        (fun h0 hlt' h1 => tr₂.t_col_weak hlt' (D.mem_iff_lt_colLen.2 (by omega)) (hnb h0)
          (D.mem_iff_lt_colLen.2 (by omega)))
        hvc (i - b) (by omega)
      rwa [show b + (i - b) = i by omega] at heq
  refine skewTrace_eq_of_t_eq hS₁.zeros hS₂.zeros tr₁ tr₂ fun {i j} hd hn => ?_
  by_cases hib : i < b
  · rw [ht_top tr₁ hd hn hib, ht_top tr₂ hd hn hib]
  · by_cases hlt : i < b + e0
    · by_cases hj0 : j = 0
      · subst hj0
        rw [(hz1 (by omega) hd).2 ⟨rfl, hlt⟩, (hz2 (by omega) hd).2 ⟨rfl, hlt⟩]
      · exact hmid_eq j (by omega) i (by omega) hlt hd
    · rw [hge_e0 tr₁ hz1 (by omega) hd, hge_e0 tr₂ hz2 (by omega) hd]

private lemma multiplicityFree_rect_fatHook_of_cond {a b x₁ x₂ y₁ y₂ : ℕ}
    (h : a ≤ 2 ∨ b ≤ 2 ∨ x₁ ≤ 1 ∨ x₂ ≤ 1 ∨ y₁ ≤ 1 ∨ y₂ ≤ 1) :
    MultiplicityFree (directSumPerm (rectPerm a b) (fatHookPerm x₁ x₂ y₁ y₂)) := by
  intro D T₁ hT₁ T₂ hT₂
  obtain ⟨D₁, U₁, S₁, hle₁, hU₁, hS₁, hrec₁⟩ := eg_directSum_decompose hT₁
  obtain ⟨D₂, U₂, S₂, _, hU₂, hS₂, hrec₂⟩ := eg_directSum_decompose hT₂
  obtain ⟨hD₁, hU₁_eq⟩ := rectPerm_eg_unique hU₁
  obtain ⟨hD₂, hU₂_eq⟩ := rectPerm_eg_unique hU₂
  subst hD₁
  have hD₂' : D₂ = rectDiagram b a := hD₂
  subst hD₂'
  have hcast : ∀ {S}, IsSkewEG (fatHookPerm x₁ x₂ y₁ y₂) (rectDiagram b a) D S →
      IsSkewEG (grassPerm (x₁ + x₂) (y₁ + y₂) (fatHookC x₁ x₂ y₁ y₂)
        (fatHookC_mono x₁ x₂ y₁ y₂) (fatHookC_le x₁ x₂ y₁ y₂)) (rectDiagram b a) D S := by
    intro S hS
    refine ⟨hS.le, hS.row_weak, hS.col_strict, hS.zeros, ?_⟩
    have hassoc : x₁ + x₂ + y₁ + y₂ = x₁ + x₂ + (y₁ + y₂) := by omega
    obtain ⟨hl, hm, hp⟩ := hS.reduced
    set g := grassPerm (x₁ + x₂) (y₁ + y₂) (fatHookC x₁ x₂ y₁ y₂)
      (fatHookC_mono x₁ x₂ y₁ y₂) (fatHookC_le x₁ x₂ y₁ y₂)
    have hfg : ∀ z : Fin (x₁ + x₂ + y₁ + y₂),
        (fatHookPerm x₁ x₂ y₁ y₂ z).1 = (g ⟨z.1, by omega⟩).1 := fun z => by
      have := fatHookPerm_eq_grassPerm x₁ x₂ y₁ y₂ z
      exact this
    have hinv_eq : inversionCount (fatHookPerm x₁ x₂ y₁ y₂) = inversionCount g := by
      rw [← card_invSet, ← card_invSet]
      refine Finset.card_bij (fun p _ => (⟨p.1.1, by omega⟩, ⟨p.2.1, by omega⟩))
        (fun ⟨z1, z2⟩ hz => by
          simp only [mem_invSet, ← Fin.val_fin_lt] at hz ⊢
          rw [← hfg z1, ← hfg z2]; exact hz)
        (fun p1 _ p2 _ he => by
          rcases p1 with ⟨z1, z2⟩; rcases p2 with ⟨w1, w2⟩
          dsimp only at he
          rcases z1 with ⟨zv1, hz1⟩; rcases z2 with ⟨zv2, hz2⟩
          rcases w1 with ⟨wv1, hw1⟩; rcases w2 with ⟨wv2, hw2⟩
          obtain ⟨h1, h2⟩ := Prod.mk.inj he
          cases h1; cases h2; rfl)
        (fun ⟨z1, z2⟩ hz => ⟨(⟨z1.1, by omega⟩, ⟨z2.1, by omega⟩), by
          simp only [mem_invSet, ← Fin.val_fin_lt] at hz ⊢
          rw [hfg ⟨z1.1, by omega⟩, hfg ⟨z2.1, by omega⟩]; exact hz, rfl⟩)
    have hprod_val : ∀ (wl : List ℕ) (z : Fin (x₁ + x₂ + (y₁ + y₂))),
        ((wl.map (simpleTransposition (x₁ + x₂ + (y₁ + y₂)))).prod z).1 =
        ((wl.map (simpleTransposition (x₁ + x₂ + y₁ + y₂))).prod ⟨z.1, by omega⟩).1 := by
      intro wl
      induction wl with
      | nil => intro z; rfl
      | cons i rest ih =>
        intro z
        simp only [List.map_cons, List.prod_cons, Equiv.Perm.coe_mul, Function.comp_apply]
        have hiz := ih z
        by_cases hi : 0 < i ∧ i < x₁ + x₂ + (y₁ + y₂)
        · have hi' : 0 < i ∧ i < x₁ + x₂ + y₁ + y₂ := ⟨hi.1, by omega⟩
          simp only [simpleTransposition, hi, hi']
          set u1 := (rest.map (simpleTransposition (x₁ + x₂ + (y₁ + y₂)))).prod z
          set u2 := (rest.map (simpleTransposition (x₁ + x₂ + y₁ + y₂))).prod ⟨z.1, by omega⟩
          change (Equiv.swap _ _ u1).1 = (Equiv.swap _ _ u2).1
          have hu12 : u1.1 = u2.1 := hiz
          by_cases h1 : u1.1 = i - 1
          · rw [show u1 = ⟨i - 1, by omega⟩ from Fin.ext h1,
              show u2 = ⟨i - 1, by omega⟩ from Fin.ext (hu12 ▸ h1),
              Equiv.swap_apply_left, Equiv.swap_apply_left]
          · by_cases h2 : u1.1 = i
            · rw [show u1 = ⟨i, hi.2⟩ from Fin.ext h2,
                show u2 = ⟨i, hi'.2⟩ from Fin.ext (hu12 ▸ h2),
                Equiv.swap_apply_right, Equiv.swap_apply_right]
            · rw [Equiv.swap_apply_of_ne_of_ne (fun e => h1 (congrArg Fin.val e))
                  (fun e => h2 (congrArg Fin.val e)),
                Equiv.swap_apply_of_ne_of_ne (fun e => h1 (hu12.trans (congrArg Fin.val e)))
                  (fun e => h2 (hu12.trans (congrArg Fin.val e))), hu12]
        · have hi' : ¬ (0 < i ∧ i < x₁ + x₂ + y₁ + y₂) := by omega
          simp [simpleTransposition, hi, hi', hiz]
    refine ⟨hl.trans hinv_eq, fun i hi => ⟨(hm i hi).1, by have := (hm i hi).2; omega⟩, ?_⟩
    ext z
    rw [hprod_val, hp, hfg]
  have hS₁' := hcast hS₁
  have hS₂' := hcast hS₂
  have hSeq : S₁ = S₂ := by
    by_cases hq : a ≤ 2 ∨ b ≤ 2 ∨ x₂ ≤ 1 ∨ y₁ ≤ 1 ∨ y₂ ≤ 1
    · exact skew_fatHook_unique_via_Q hq hle₁ hS₁' hS₂'
    · have hx1 : x₁ ≤ 1 := by rcases h with h | h | h | h | h | h <;> omega
      rcases (show x₁ = 0 ∨ x₁ = 1 by omega) with rfl | rfl
      · -- When x₁ = 0, fatHookC 0 x₂ y₁ y₂ equals fatHookC 0 x₂ (y₁ + y₂) 0 (y₂' = 0 ≤ 1)!
        have hc0 : ∀ {S}, IsSkewEG (grassPerm (0 + x₂) (y₁ + y₂) (fatHookC 0 x₂ y₁ y₂)
            (fatHookC_mono 0 x₂ y₁ y₂) (fatHookC_le 0 x₂ y₁ y₂)) (rectDiagram b a) D S →
            IsSkewEG (grassPerm (0 + x₂) ((y₁ + y₂) + 0) (fatHookC 0 x₂ (y₁ + y₂) 0)
              (fatHookC_mono 0 x₂ (y₁ + y₂) 0) (fatHookC_le 0 x₂ (y₁ + y₂) 0))
              (rectDiagram b a) D S := by
          intro S hS
          have hce : fatHookC 0 x₂ (y₁ + y₂) 0 = fatHookC 0 x₂ y₁ y₂ := by
            funext t; simp [fatHookC]
          simpa [hce] using hS
        exact skew_fatHook_unique_via_Q (Or.inr (Or.inr (Or.inr (Or.inr (Nat.zero_le 1)))))
          hle₁ (hc0 hS₁') (hc0 hS₂')
      · exact skew_fatHook_unique_x1_one hS₁' hS₂'
  ext i j
  rw [hrec₁ i j, hrec₂ i j, hSeq]
  by_cases h1 : (i, j) ∈ rectDiagram b a
  · simp [h1, hU₁_eq h1, hU₂_eq h1]
  · simp [h1]

/-! ## Universal non-multiplicity-free witness family for `a, b ≥ 3` and `x₁, x₂, y₁, y₂ ≥ 2` -/

private def witHeadLen (a b y₁ s i : ℕ) : ℕ :=
  if i < b then a
  else if i < b + y₁ - 1 then 3
  else if i < b + s - 2 then 2
  else if i = b + s - 2 then 1
  else 0

private def witTailLen (r x₂ y₁ s i : ℕ) : ℕ :=
  if i < y₁ then r - min (i + 1) 3
  else if i = y₁ then x₂ - 1
  else if i < s then x₂ - 2
  else 0

private def witRowLen (a b x₁ x₂ y₁ y₂ i : ℕ) : ℕ :=
  witHeadLen a b y₁ (y₁ + y₂) i + witTailLen (x₁ + x₂) x₂ y₁ (y₁ + y₂) i

private lemma witRowLen_anti {a b x₁ x₂ y₁ y₂ : ℕ}
    (ha : 3 ≤ a) (hx₁ : 2 ≤ x₁) (hx₂ : 2 ≤ x₂) (hy₂ : 2 ≤ y₂)
    {i1 i2 : ℕ} (hi : i1 ≤ i2) :
    witRowLen a b x₁ x₂ y₁ y₂ i2 ≤ witRowLen a b x₁ x₂ y₁ y₂ i1 := by
  have hh : witHeadLen a b y₁ (y₁ + y₂) i2 ≤ witHeadLen a b y₁ (y₁ + y₂) i1 := by
    unfold witHeadLen; split_ifs <;> omega
  have ht : witTailLen (x₁ + x₂) x₂ y₁ (y₁ + y₂) i2 ≤
      witTailLen (x₁ + x₂) x₂ y₁ (y₁ + y₂) i1 := by
    unfold witTailLen; split_ifs <;> omega
  unfold witRowLen; omega

private def witDiagram (a b x₁ x₂ y₁ y₂ : ℕ)
    (ha : 3 ≤ a) (_hb : 3 ≤ b) (hx₁ : 2 ≤ x₁) (hx₂ : 2 ≤ x₂) (_hy₁ : 2 ≤ y₁) (hy₂ : 2 ≤ y₂) :
    YoungDiagram where
  cells := (Finset.range (b + y₁ + y₂ - 1)).biUnion fun i =>
    (Finset.range (witRowLen a b x₁ x₂ y₁ y₂ i)).map
      ⟨fun j => (i, j), fun _ _ h => (Prod.mk.inj h).2⟩
  isLowerSet := by
    rintro ⟨i2, j2⟩ ⟨i1, j1⟩ ⟨hi : i1 ≤ i2, hj : j1 ≤ j2⟩ hmem
    simp only [Finset.mem_coe, Finset.mem_biUnion, Finset.mem_range, Finset.mem_map] at hmem ⊢
    obtain ⟨_, hi2, _, hj2, he⟩ := hmem
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    have hrl := witRowLen_anti (b := b) (y₁ := y₁) ha hx₁ hx₂ hy₂ hi
    exact ⟨i1, by omega, j1, by omega, rfl⟩

private lemma mem_witDiagram {a b x₁ x₂ y₁ y₂ : ℕ}
    {ha : 3 ≤ a} {hb : 3 ≤ b} {hx₁ : 2 ≤ x₁} {hx₂ : 2 ≤ x₂} {hy₁ : 2 ≤ y₁} {hy₂ : 2 ≤ y₂}
    {i j : ℕ} :
    (i, j) ∈ witDiagram a b x₁ x₂ y₁ y₂ ha hb hx₁ hx₂ hy₁ hy₂ ↔
      j < witRowLen a b x₁ x₂ y₁ y₂ i := by
  change (i, j) ∈ (Finset.range (b + y₁ + y₂ - 1)).biUnion _ ↔ _
  simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_map]
  constructor
  · rintro ⟨_, _, _, hj', he⟩; obtain ⟨rfl, rfl⟩ := Prod.mk.inj he; exact hj'
  · intro hj
    have hi : i < b + y₁ + y₂ - 1 := by
      by_contra hge
      have h0 : witRowLen a b x₁ x₂ y₁ y₂ i = 0 := by
        unfold witRowLen witHeadLen witTailLen; split_ifs <;> omega
      omega
    exact ⟨i, hi, j, hj, rfl⟩

private def witSkewT (a b x₁ x₂ y₁ y₂ : ℕ) (swap : Bool) (i j : ℕ) : ℕ :=
  let h := witHeadLen a b y₁ (y₁ + y₂) i
  let tl := witTailLen (x₁ + x₂) x₂ y₁ (y₁ + y₂) i
  if h ≤ j then (x₁ + x₂) - tl + (j - h)
  else
    let k := i - b
    if k + j < y₁ then j
    else if k = y₁ - 2 ∧ j = 2 then if swap then x₁ + 1 else x₁
    else if k = y₁ - 1 ∧ j = 1 then if swap then x₁ else x₁ + 1
    else x₁ + j

private def witQ (a b y₁ y₂ : ℕ) (swap : Bool) (i j : ℕ) : ℕ :=
  if witHeadLen a b y₁ (y₁ + y₂) i ≤ j then i
  else
    let k := i - b
    if k + j < y₁ then k + j
    else if k = y₁ - 2 ∧ j = 2 then if swap then y₁ + 1 else y₁
    else if k = y₁ - 1 ∧ j = 1 then if swap then y₁ else y₁ + 1
    else k + j + 1

private def witEntry (a b x₁ x₂ y₁ y₂ : ℕ) (swap : Bool) (i j : ℕ) : ℕ :=
  if j < witRowLen a b x₁ x₂ y₁ y₂ i then
    if i < b ∧ j < a then i + j + 1
    else (a + b) + witSkewT a b x₁ x₂ y₁ y₂ swap i j + witQ a b y₁ y₂ swap i j + 1
  else 0

private lemma witEntry_row_step {a b x₁ x₂ y₁ y₂ : ℕ}
    (ha : 3 ≤ a) (hb : 3 ≤ b) (hx₁ : 2 ≤ x₁) (hx₂ : 2 ≤ x₂) (hy₁ : 2 ≤ y₁) (hy₂ : 2 ≤ y₂)
    (swap : Bool) (i j : ℕ) (hj1 : j + 1 < witRowLen a b x₁ x₂ y₁ y₂ i) :
    witEntry a b x₁ x₂ y₁ y₂ swap i j ≤ witEntry a b x₁ x₂ y₁ y₂ swap i (j + 1) := by
  have hj0 : j < witRowLen a b x₁ x₂ y₁ y₂ i := by omega
  simp only [witEntry, hj0, hj1, ↓reduceIte]
  set h := witHeadLen a b y₁ (y₁ + y₂) i
  set tl := witTailLen (x₁ + x₂) x₂ y₁ (y₁ + y₂) i
  have hj1' : j + 1 < h + tl := hj1
  by_cases hib : i < b
  · have hha : h = a := if_pos hib
    have htl_le : tl ≤ x₁ + x₂ := by unfold tl witTailLen; split_ifs <;> omega
    by_cases hja : j < a
    · by_cases hj1a : j + 1 < a
      · simp only [hib, hja, hj1a, and_self, ↓reduceIte]; omega
      · rw [if_pos ⟨hib, hja⟩, if_neg fun hc => hj1a hc.2]; omega
    · have h0n : ¬ (i < b ∧ j < a) := fun hc => hja hc.2
      have h1n : ¬ (i < b ∧ j + 1 < a) := fun hc => hja (by have := hc.2; omega)
      have hc0 : h ≤ j := by omega
      have hc1 : h ≤ j + 1 := by omega
      simp only [h0n, h1n, ↓reduceIte, witSkewT, witQ,
        show witHeadLen a b y₁ (y₁ + y₂) i = h from rfl,
        show witTailLen (x₁ + x₂) x₂ y₁ (y₁ + y₂) i = tl from rfl,
        hc0, hc1, ↓reduceIte]; omega
  · have h1 : ¬ (i < b ∧ j < a) := fun hc => hib hc.1
    have h2 : ¬ (i < b ∧ j + 1 < a) := fun hc => hib hc.1
    simp only [h1, h2, ↓reduceIte]
    by_cases hh0 : h ≤ j
    · have hh1 : h ≤ j + 1 := by omega
      simp only [witSkewT, witQ, show witHeadLen a b y₁ (y₁ + y₂) i = h from rfl,
        hh0, hh1, ↓reduceIte]; omega
    · by_cases hh1 : h ≤ j + 1
      · have hje : j + 1 = h := by omega
        have htl_pos : 0 < tl := by omega
        have hle_tq : witSkewT a b x₁ x₂ y₁ y₂ swap i j + witQ a b y₁ y₂ swap i j ≤
            (x₁ + x₂ - tl) + i := by
          simp only [witSkewT, witQ, show witHeadLen a b y₁ (y₁ + y₂) i = h from rfl,
            hh0, ↓reduceIte]
          unfold h witHeadLen at hje; unfold tl witTailLen at htl_pos ⊢
          cases swap <;> split_ifs at * <;> omega
        have heq1 : witSkewT a b x₁ x₂ y₁ y₂ swap i (j + 1) +
            witQ a b y₁ y₂ swap i (j + 1) = (x₁ + x₂ - tl) + i := by
          simp only [witSkewT, witQ, show witHeadLen a b y₁ (y₁ + y₂) i = h from rfl,
            show witTailLen (x₁ + x₂) x₂ y₁ (y₁ + y₂) i = tl from rfl, hh1, ↓reduceIte]
          omega
        omega
      · have hj_ub : j + 1 < h := not_le.1 hh1
        have hkr : i - b < y₁ - 2 ∨ i - b = y₁ - 2 ∨ i - b = y₁ - 1 ∨ y₁ ≤ i - b := by omega
        simp only [witSkewT, witQ, show witHeadLen a b y₁ (y₁ + y₂) i = h from rfl,
          hh0, hh1, ↓reduceIte]
        rcases hkr with hk | hk | hk | hk
        · have : h ≤ y₁ - (i - b) := by unfold h witHeadLen; split_ifs <;> omega
          have c0 : i - b + j < y₁ := by omega
          have c1 : i - b + (j + 1) < y₁ := by omega
          simp only [c0, c1, ↓reduceIte]; omega
        · have : h = 3 := by unfold h witHeadLen; split_ifs <;> omega
          rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
          · have c0 : i - b + 0 < y₁ := by omega
            have c1 : i - b + (0 + 1) < y₁ := by omega
            simp only [c0, c1, ↓reduceIte]; omega
          · have c0 : y₁ - 2 + 1 < y₁ := by omega
            have c1 : ¬ y₁ - 2 + 2 < y₁ := by omega
            have c2 : (1 + 1 : ℕ) = 2 := rfl
            simp only [hk, c2, c0, c1, and_self, ↓reduceIte]
            cases swap <;> [simp only [Bool.false_eq_true, ↓reduceIte]; simp only [↓reduceIte]] <;>
              omega
        · have : h = 2 := by unfold h witHeadLen; split_ifs <;> omega
          have hjz : j = 0 := by omega
          subst hjz
          have c0 : y₁ - 1 < y₁ := by omega
          have c1 : ¬ y₁ - 1 + 1 < y₁ := by omega
          have c2 : ¬ (y₁ - 1 = y₁ - 2 ∧ (1 : ℕ) = 2) := by omega
          have c3 : (0 + 1 : ℕ) = 1 := rfl
          simp only [hk, c3, Nat.add_zero, c0, c1, c2, and_self, ↓reduceIte]
          cases swap <;> [simp only [Bool.false_eq_true, ↓reduceIte]; simp only [↓reduceIte]] <;>
            omega
        · have hn0 : ¬ i - b + j < y₁ := by omega
          have hn1 : ¬ i - b + (j + 1) < y₁ := by omega
          have ha0 : ¬ (i - b = y₁ - 2 ∧ j = 2) := by omega
          have ha1 : ¬ (i - b = y₁ - 2 ∧ j + 1 = 2) := by omega
          have hb0 : ¬ (i - b = y₁ - 1 ∧ j = 1) := by omega
          have hb1 : ¬ (i - b = y₁ - 1 ∧ j + 1 = 1) := by omega
          simp only [hn0, hn1, ha0, ha1, hb0, hb1, ↓reduceIte]; omega

private lemma witEntry_col_step {a b x₁ x₂ y₁ y₂ : ℕ}
    (ha : 3 ≤ a) (hb : 3 ≤ b) (hx₁ : 2 ≤ x₁) (hx₂ : 2 ≤ x₂) (hy₁ : 2 ≤ y₁) (hy₂ : 2 ≤ y₂)
    (swap : Bool) (i j : ℕ) (hi1 : j < witRowLen a b x₁ x₂ y₁ y₂ (i + 1)) :
    witEntry a b x₁ x₂ y₁ y₂ swap i j < witEntry a b x₁ x₂ y₁ y₂ swap (i + 1) j := by
  have hi0 : j < witRowLen a b x₁ x₂ y₁ y₂ i :=
    lt_of_lt_of_le hi1 (witRowLen_anti (b := b) (y₁ := y₁) ha hx₁ hx₂ hy₂ (Nat.le_succ i))
  simp only [witEntry, hi0, hi1, ↓reduceIte]
  set h0 := witHeadLen a b y₁ (y₁ + y₂) i
  set h1 := witHeadLen a b y₁ (y₁ + y₂) (i + 1)
  set tl0 := witTailLen (x₁ + x₂) x₂ y₁ (y₁ + y₂) i
  set tl1 := witTailLen (x₁ + x₂) x₂ y₁ (y₁ + y₂) (i + 1)
  have hh_anti : h1 ≤ h0 := by unfold h0 h1 witHeadLen; split_ifs <;> omega
  have htl_anti : tl1 ≤ tl0 := by unfold tl0 tl1 witTailLen; split_ifs <;> omega
  by_cases hja : j < a
  · by_cases hi1b : i + 1 < b
    · have hi0b : i < b := by omega
      simp only [hi0b, hi1b, hja, and_self, ↓reduceIte]; omega
    · by_cases hi0b : i < b
      · rw [if_pos ⟨hi0b, hja⟩, if_neg fun hc => hi1b hc.1]; omega
      · have h0n : ¬ (i < b ∧ j < a) := fun hc => hi0b hc.1
        have h1n : ¬ (i + 1 < b ∧ j < a) := fun hc => hi1b hc.1
        simp only [h0n, h1n, ↓reduceIte]
        have hlt_tq : witSkewT a b x₁ x₂ y₁ y₂ swap i j + witQ a b y₁ y₂ swap i j <
            witSkewT a b x₁ x₂ y₁ y₂ swap (i + 1) j + witQ a b y₁ y₂ swap (i + 1) j := by
          by_cases hc0 : h0 ≤ j
          · have hc1 : h1 ≤ j := le_trans hh_anti hc0
            have htl1_pos : 0 < tl1 := by change j < h1 + tl1 at hi1; omega
            have htl0_le : tl0 ≤ x₁ + x₂ := by unfold tl0 witTailLen; split_ifs <;> omega
            simp only [witSkewT, witQ, show witHeadLen a b y₁ (y₁ + y₂) i = h0 from rfl,
              show witHeadLen a b y₁ (y₁ + y₂) (i + 1) = h1 from rfl,
              show witTailLen (x₁ + x₂) x₂ y₁ (y₁ + y₂) i = tl0 from rfl,
              show witTailLen (x₁ + x₂) x₂ y₁ (y₁ + y₂) (i + 1) = tl1 from rfl,
              hc0, hc1, ↓reduceIte]; omega
          · by_cases hc1 : h1 ≤ j
            · have htl1_pos : 0 < tl1 := by change j < h1 + tl1 at hi1; omega
              have htl1_le : tl1 ≤ x₁ + x₂ := by unfold tl1 witTailLen; split_ifs <;> omega
              simp only [witSkewT, witQ, show witHeadLen a b y₁ (y₁ + y₂) i = h0 from rfl,
                show witHeadLen a b y₁ (y₁ + y₂) (i + 1) = h1 from rfl,
                show witTailLen (x₁ + x₂) x₂ y₁ (y₁ + y₂) (i + 1) = tl1 from rfl,
                hc0, hc1, ↓reduceIte]
              have hje : j = h1 := by
                have : h0 ≤ h1 + 1 := by unfold h0 h1 witHeadLen; split_ifs <;> omega
                omega
              have hval1 : x₁ + x₂ - tl1 =
                  if i + 1 < y₁ then 3
                  else if i + 1 = y₁ then x₁ + 1
                  else x₁ + 2 := by
                have hs1 : i + 1 < y₁ + y₂ := by
                  unfold tl1 witTailLen at htl1_pos; split_ifs at htl1_pos <;> omega
                have hm3 : min (i + 1 + 1) 3 = 3 := Nat.min_eq_right (by omega)
                unfold tl1 witTailLen at htl1_pos ⊢
                split_ifs at * <;> omega
              have hval0 : (let k := i - b
                  (if k + j < y₁ then j
                    else if k = y₁ - 2 ∧ j = 2 then if swap then x₁ + 1 else x₁
                    else if k = y₁ - 1 ∧ j = 1 then if swap then x₁ else x₁ + 1
                    else x₁ + j) +
                  (if k + j < y₁ then k + j
                    else if k = y₁ - 2 ∧ j = 2 then if swap then y₁ + 1 else y₁
                    else if k = y₁ - 1 ∧ j = 1 then if swap then y₁ else y₁ + 1
                    else k + j + 1)) < (x₁ + x₂ - tl1) + (i + 1) := by
                have hh0_val : j < h0 := not_le.1 hc0
                have hj_lt3 : j < 3 := by
                  unfold h0 witHeadLen at hh0_val; split_ifs at hh0_val <;> omega
                have hcases : (i - b + j < y₁) ∨ (i - b = y₁ - 2 ∧ j = 2) ∨
                    (i - b = y₁ - 1 ∧ j = 1) ∨
                    (¬ i - b + j < y₁ ∧ ¬ (i - b = y₁ - 2 ∧ j = 2) ∧
                      ¬ (i - b = y₁ - 1 ∧ j = 1)) := by
                  by_cases c1 : i - b + j < y₁
                  · exact Or.inl c1
                  · by_cases c2 : i - b = y₁ - 2 ∧ j = 2
                    · exact Or.inr (Or.inl c2)
                    · by_cases c3 : i - b = y₁ - 1 ∧ j = 1
                      · exact Or.inr (Or.inr (Or.inl c3))
                      · exact Or.inr (Or.inr (Or.inr ⟨c1, c2, c3⟩))
                dsimp only
                rcases hcases with c1 | c2 | c3 | ⟨c1, c2, c3⟩
                · simp only [c1, ↓reduceIte]; rw [hval1]; split_ifs <;> omega
                · have nc1 : ¬ y₁ - 2 + 2 < y₁ := by omega
                  simp only [c2.1, c2.2, nc1, and_self, ↓reduceIte, hval1]
                  cases swap <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
                    split_ifs <;> omega
                · have nc1 : ¬ y₁ - 1 + 1 < y₁ := by omega
                  have nc2 : ¬ (y₁ - 1 = y₁ - 2 ∧ (1 : ℕ) = 2) := by omega
                  simp only [c3.1, c3.2, nc1, nc2, and_self, ↓reduceIte, hval1]
                  cases swap <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
                    split_ifs <;> omega
                · have : i - b + j < y₁ + y₂ := by
                    unfold h0 witHeadLen at hh0_val; split_ifs at hh0_val <;> omega
                  simp only [c1, c2, c3, ↓reduceIte]; rw [hval1]; split_ifs <;> omega
              dsimp only at hval0 ⊢; omega
            · have hj_ub : j < h1 := not_le.1 hc1
              have hkr : i - b + 3 < y₁ ∨ i - b + 3 = y₁ ∨ i - b = y₁ - 2 ∨
                  i - b = y₁ - 1 ∨ y₁ ≤ i - b := by omega
              simp only [witSkewT, witQ, show witHeadLen a b y₁ (y₁ + y₂) i = h0 from rfl,
                show witHeadLen a b y₁ (y₁ + y₂) (i + 1) = h1 from rfl, hc0, hc1, ↓reduceIte]
              have hs1 : i + 1 - b = i - b + 1 := by omega
              simp only [hs1]
              rcases hkr with hk | hk | hk | hk | hk
              · have : h1 = 3 := by unfold h1 witHeadLen; split_ifs <;> omega
                have c0 : i - b + j < y₁ := by omega
                have c1 : i - b + 1 + j < y₁ := by omega
                simp only [c0, c1, ↓reduceIte]; omega
              · have : h1 = 3 := by unfold h1 witHeadLen; split_ifs <;> omega
                have hk1 : i - b + 1 = y₁ - 2 := by omega
                rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
                · simp only [Nat.add_zero, show i - b < y₁ by omega,
                    show i - b + 1 < y₁ by omega, ↓reduceIte]; omega
                · simp only [show i - b + 1 < y₁ by omega,
                    show i - b + 1 + 1 < y₁ by omega, ↓reduceIte]; omega
                · have c0 : i - b + 2 < y₁ := by omega
                  have c1 : ¬ y₁ - 2 + 2 < y₁ := by omega
                  simp only [hk1, c0, c1, and_self, ↓reduceIte]
                  cases swap <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
              · have : h1 = 2 := by unfold h1 witHeadLen; split_ifs <;> omega
                have hk1 : i - b + 1 = y₁ - 1 := by omega
                rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
                · simp only [Nat.add_zero, show i - b < y₁ by omega,
                    show i - b + 1 < y₁ by omega, ↓reduceIte]; omega
                · have c0 : i - b + 1 < y₁ := by omega
                  have c1 : ¬ y₁ - 1 + 1 < y₁ := by omega
                  have c2 : ¬ (y₁ - 1 = y₁ - 2 ∧ (1 : ℕ) = 2) := by omega
                  rw [if_pos c0, if_pos c0]
                  simp only [hk1, c1, c2, and_self, ↓reduceIte]
                  cases swap <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
              · by_cases hj1 : j = 1
                · subst hj1
                  have hn0 : ¬ y₁ - 1 + 1 < y₁ := by omega
                  have hn1 : ¬ y₁ - 1 + 1 + 1 < y₁ := by omega
                  have ha0 : ¬ (y₁ - 1 = y₁ - 2 ∧ (1 : ℕ) = 2) := by omega
                  have ha1 : ¬ (y₁ - 1 + 1 = y₁ - 2 ∧ (1 : ℕ) = 2) := by omega
                  have hb1 : ¬ y₁ - 1 + 1 = y₁ - 1 := by omega
                  simp only [hk, hn0, hn1, ha0, ha1, hb1, and_self, false_and, ↓reduceIte]
                  cases swap <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
                · have hn1 : ¬ i - b + 1 + j < y₁ := by omega
                  have ha0 : ¬ (i - b = y₁ - 2 ∧ j = 2) := by omega
                  have ha1 : ¬ (i - b + 1 = y₁ - 2 ∧ j = 2) := by omega
                  have hb0 : ¬ (i - b = y₁ - 1 ∧ j = 1) := by omega
                  have hb1 : ¬ (i - b + 1 = y₁ - 1 ∧ j = 1) := by omega
                  simp only [hn1, ha0, ha1, hb0, hb1, ↓reduceIte]
                  by_cases hn0 : i - b + j < y₁ <;> simp only [hn0, ↓reduceIte] <;> omega
              · have hn0 : ¬ i - b + j < y₁ := by omega
                have hn1 : ¬ i - b + 1 + j < y₁ := by omega
                have ha0 : ¬ (i - b = y₁ - 2 ∧ j = 2) := by omega
                have ha1 : ¬ (i - b + 1 = y₁ - 2 ∧ j = 2) := by omega
                have hb0 : ¬ (i - b = y₁ - 1 ∧ j = 1) := by omega
                have hb1 : ¬ (i - b + 1 = y₁ - 1 ∧ j = 1) := by omega
                simp only [hn0, hn1, ha0, ha1, hb0, hb1, ↓reduceIte]; omega
        omega
  · have h0n : ¬ (i < b ∧ j < a) := fun hc => hja hc.2
    have h1n : ¬ (i + 1 < b ∧ j < a) := fun hc => hja hc.2
    have hc0 : h0 ≤ j := by unfold h0 witHeadLen; split_ifs <;> omega
    have hc1 : h1 ≤ j := le_trans hh_anti hc0
    have htl0_le : tl0 ≤ x₁ + x₂ := by unfold tl0 witTailLen; split_ifs <;> omega
    simp only [h0n, h1n, ↓reduceIte, witSkewT, witQ,
      show witHeadLen a b y₁ (y₁ + y₂) i = h0 from rfl,
      show witHeadLen a b y₁ (y₁ + y₂) (i + 1) = h1 from rfl,
      show witTailLen (x₁ + x₂) x₂ y₁ (y₁ + y₂) i = tl0 from rfl,
      show witTailLen (x₁ + x₂) x₂ y₁ (y₁ + y₂) (i + 1) = tl1 from rfl,
      hc0, hc1, ↓reduceIte]; omega

private def witTableau (a b x₁ x₂ y₁ y₂ : ℕ)
    (ha : 3 ≤ a) (hb : 3 ≤ b) (hx₁ : 2 ≤ x₁) (hx₂ : 2 ≤ x₂) (hy₁ : 2 ≤ y₁) (hy₂ : 2 ≤ y₂)
    (swap : Bool) :
    SemistandardYoungTableau (witDiagram a b x₁ x₂ y₁ y₂ ha hb hx₁ hx₂ hy₁ hy₂) where
  entry := witEntry a b x₁ x₂ y₁ y₂ swap
  row_weak' := by
    intro i j1 j2 hj hc2
    have h2 : j2 < witRowLen a b x₁ x₂ y₁ y₂ i := mem_witDiagram.1 hc2
    have h1 : j1 < witRowLen a b x₁ x₂ y₁ y₂ i := by omega
    suffices hstep : ∀ j, j + 1 < witRowLen a b x₁ x₂ y₁ y₂ i →
        witEntry a b x₁ x₂ y₁ y₂ swap i j ≤ witEntry a b x₁ x₂ y₁ y₂ swap i (j + 1) by
      obtain ⟨d, rfl⟩ : ∃ d, j2 = j1 + (d + 1) := ⟨j2 - j1 - 1, by omega⟩
      clear hc2 hj h1
      induction d with
      | zero => exact hstep j1 h2
      | succ d ih => exact (ih (by omega)).trans (hstep _ h2)
    exact witEntry_row_step ha hb hx₁ hx₂ hy₁ hy₂ swap i
  col_strict' := by
    intro i1 i2 j hi hc2
    have h2 : j < witRowLen a b x₁ x₂ y₁ y₂ i2 := mem_witDiagram.1 hc2
    suffices hstep : ∀ i, j < witRowLen a b x₁ x₂ y₁ y₂ (i + 1) →
        witEntry a b x₁ x₂ y₁ y₂ swap i j < witEntry a b x₁ x₂ y₁ y₂ swap (i + 1) j by
      obtain ⟨d, rfl⟩ : ∃ d, i2 = i1 + (d + 1) := ⟨i2 - i1 - 1, by omega⟩
      clear hc2 hi
      induction d with
      | zero => exact hstep i1 h2
      | succ d ih =>
        have hm := witRowLen_anti (b := b) (y₁ := y₁) ha hx₁ hx₂ hy₂
          (show i1 + (d + 1) ≤ i1 + (d + 1 + 1) by omega)
        exact lt_trans (ih (by omega)) (hstep _ h2)
    exact fun i hi1 => witEntry_col_step ha hb hx₁ hx₂ hy₁ hy₂ swap i j hi1
  zeros' := fun hnc => if_neg fun h => hnc (mem_witDiagram.2 h)

private def witCellOf (a b x₁ x₂ y₁ y₂ : ℕ) (swap : Bool) (t q : ℕ) : ℕ × ℕ :=
  let r := x₁ + x₂
  let s := y₁ + y₂
  let tl := witTailLen r x₂ y₁ s q
  if r - tl ≤ t then (q, witHeadLen a b y₁ s q + (t - (r - tl)))
  else if q < y₁ then (b + q - t, t)
  else if q = y₁ then if swap then (b + y₁ - 1, 1) else (b + y₁ - 2, 2)
  else if q = y₁ + 1 then
    if t = x₁ then (b + y₁, 0)
    else if swap then (b + y₁ - 2, 2) else (b + y₁ - 1, 1)
  else (b + q - 1 - (t - x₁), t - x₁)

private lemma witCell_rt {a b x₁ x₂ y₁ y₂ : ℕ}
    (ha : 3 ≤ a) (hb : 3 ≤ b) (hx₁ : 2 ≤ x₁) (hx₂ : 2 ≤ x₂) (hy₁ : 2 ≤ y₁) (hy₂ : 2 ≤ y₂)
    (swap : Bool)
    {t q : ℕ} (hgc : (t, q) ∈ grassCells (fatHookC x₁ x₂ y₁ y₂)) :
    let p := witCellOf a b x₁ x₂ y₁ y₂ swap t q
    p ∈ witDiagram a b x₁ x₂ y₁ y₂ ha hb hx₁ hx₂ hy₁ hy₂ ∧ p ∉ rectDiagram b a ∧
      witSkewT a b x₁ x₂ y₁ y₂ swap p.1 p.2 = t ∧ witQ a b y₁ y₂ swap p.1 p.2 = q := by
  let r := x₁ + x₂
  let s := y₁ + y₂
  let c := fatHookC x₁ x₂ y₁ y₂
  let cellOf := witCellOf a b x₁ x₂ y₁ y₂ swap
  obtain ⟨ht, hq⟩ := mem_grassCells.1 hgc
  simp only [fatHookC] at hq
  have htl_pos : ∀ {qx}, r - witTailLen r x₂ y₁ s qx ≤ t → 0 < witTailLen r x₂ y₁ s qx := by
    intro qx hle; have : t < r := ht; omega
  have htl_le_r : ∀ qx, witTailLen r x₂ y₁ s qx ≤ r := fun qx => by
    unfold witTailLen; dsimp only [r, s]; split_ifs <;> omega
  have hhead_ge_a : ∀ {qx}, qx < b → a ≤ witHeadLen a b y₁ s qx := fun hqb => by
    unfold witHeadLen; rw [if_pos hqb]
  have h1 : (cellOf t q).2 < witRowLen a b x₁ x₂ y₁ y₂ (cellOf t q).1 ∧
      ¬ ((cellOf t q).1 < b ∧ (cellOf t q).2 < a) ∧
      witSkewT a b x₁ x₂ y₁ y₂ swap (cellOf t q).1 (cellOf t q).2 = t ∧
      witQ a b y₁ y₂ swap (cellOf t q).1 (cellOf t q).2 = q := by
    by_cases htl : r - witTailLen r x₂ y₁ s q ≤ t
    · have hce : cellOf t q = (q, witHeadLen a b y₁ s q + (t - (r - witTailLen r x₂ y₁ s q))) :=
        if_pos htl
      rw [hce]; dsimp only [witRowLen, witSkewT, witQ]
      have hge : witHeadLen a b y₁ (y₁ + y₂) q ≤
          witHeadLen a b y₁ s q + (t - (r - witTailLen r x₂ y₁ s q)) := Nat.le_add_right _ _
      simp only [hge, ↓reduceIte]
      have hlr := htl_le_r q
      have htp : 0 < witTailLen r x₂ y₁ s q := htl_pos htl
      refine ⟨by dsimp only [r, s] at *; omega,
        fun ⟨hqb, hlt⟩ => by have := hhead_ge_a hqb; omega,
        by dsimp only [r, s] at htl ⊢; omega, trivial⟩
    · by_cases hqy : q < y₁
      · have ht_lt : t < min (q + 1) 3 := by
          unfold witTailLen at htl; simp only [hqy, ↓reduceIte] at htl
          have : min (q + 1) 3 ≤ r := le_trans (Nat.min_le_right _ _) (by dsimp [r]; omega)
          omega
        have ht1 : t < q + 1 := (lt_min_iff.1 ht_lt).1
        have ht3 : t < 3 := (lt_min_iff.1 ht_lt).2
        have hce : cellOf t q = (b + q - t, t) := by
          dsimp only [cellOf, witCellOf]
          rw [if_neg htl, if_pos hqy]
        rw [hce]; dsimp only
        have hhd : t < witHeadLen a b y₁ s (b + q - t) := by
          unfold witHeadLen; dsimp only [s]; split_ifs <;> omega
        have hnh : ¬ witHeadLen a b y₁ (y₁ + y₂) (b + q - t) ≤ t := not_le.2 hhd
        refine ⟨by unfold witRowLen; dsimp only [s] at hhd; omega, by omega, ?_, ?_⟩
        · rw [witSkewT, if_neg hnh, if_pos (show b + q - t - b + t < y₁ by omega)]
        · rw [witQ, if_neg hnh, if_pos (show b + q - t - b + t < y₁ by omega)]; omega
      · have htx : x₁ ≤ t := by split_ifs at hq <;> omega
        have hqs : q < s := by split_ifs at hq <;> dsimp only [s] <;> omega
        by_cases hq0 : q = y₁
        · have ht_eq : t = x₁ := by
            unfold witTailLen at htl; dsimp only [r, s] at htl; split_ifs at htl; omega
          have hce : cellOf t q = if swap then (b + y₁ - 1, 1) else (b + y₁ - 2, 2) := by
            dsimp only [cellOf, witCellOf]
            rw [if_neg htl, if_neg hqy, if_pos hq0]
          rw [hce, ht_eq, hq0]
          cases swap <;> [simp only [Bool.false_eq_true, ↓reduceIte]; simp only [↓reduceIte]]
          · have hh : witHeadLen a b y₁ (y₁ + y₂) (b + y₁ - 2) = 3 := by
              unfold witHeadLen; split_ifs <;> omega
            simp only [witRowLen, witSkewT, witQ, hh, show ¬ (3 : ℕ) ≤ 2 by omega,
              show b + y₁ - 2 - b = y₁ - 2 by omega, show ¬ y₁ - 2 + 2 < y₁ by omega,
              and_self, Bool.false_eq_true, ↓reduceIte]
            exact ⟨by omega, by omega, trivial⟩
          · have hh : witHeadLen a b y₁ (y₁ + y₂) (b + y₁ - 1) = 2 := by
              unfold witHeadLen; split_ifs <;> omega
            simp only [witRowLen, witSkewT, witQ, hh, show ¬ (2 : ℕ) ≤ 1 by omega,
              show b + y₁ - 1 - b = y₁ - 1 by omega, show ¬ y₁ - 1 + 1 < y₁ by omega,
              show ¬ (y₁ - 1 = y₁ - 2 ∧ (1 : ℕ) = 2) by omega, and_self, ↓reduceIte]
            exact ⟨by omega, by omega, trivial⟩
        · by_cases hq1 : q = y₁ + 1
          · have ht_le : t ≤ x₁ + 1 := by
              unfold witTailLen at htl; dsimp only [r, s] at htl; split_ifs at htl; omega
            by_cases hte : t = x₁
            · have hce : cellOf t q = (b + y₁, 0) := by
                dsimp only [cellOf, witCellOf]
                rw [if_neg htl, if_neg hqy, if_neg hq0, if_pos hq1,
                  if_pos hte]
              rw [hce, hte, hq1]; dsimp only
              have hh : 0 < witHeadLen a b y₁ s (b + y₁) := by
                unfold witHeadLen; dsimp only [s]; split_ifs <;> omega
              have hnh : ¬ witHeadLen a b y₁ s (b + y₁) ≤ 0 := not_le.2 hh
              simp only [witRowLen, witSkewT, witQ]; dsimp only [s] at hh hnh
              rw [if_neg hnh]; split_ifs <;> omega
            · have ht1 : t = x₁ + 1 := by omega
              have hce : cellOf t q =
                  if swap then (b + y₁ - 2, 2) else (b + y₁ - 1, 1) := by
                dsimp only [cellOf, witCellOf]
                rw [if_neg htl, if_neg hqy, if_neg hq0, if_pos hq1,
                  if_neg hte]
              rw [hce, ht1, hq1]
              cases swap <;> [simp only [Bool.false_eq_true, ↓reduceIte]; simp only [↓reduceIte]]
              · have hh : witHeadLen a b y₁ (y₁ + y₂) (b + y₁ - 1) = 2 := by
                  unfold witHeadLen; split_ifs <;> omega
                simp only [witRowLen, witSkewT, witQ, hh, show ¬ (2 : ℕ) ≤ 1 by omega,
                  show b + y₁ - 1 - b = y₁ - 1 by omega, show ¬ y₁ - 1 + 1 < y₁ by omega,
                  show ¬ (y₁ - 1 = y₁ - 2 ∧ (1 : ℕ) = 2) by omega,
                  and_self, Bool.false_eq_true, ↓reduceIte]
                exact ⟨by omega, by omega, trivial⟩
              · have hh : witHeadLen a b y₁ (y₁ + y₂) (b + y₁ - 2) = 3 := by
                  unfold witHeadLen; split_ifs <;> omega
                simp only [witRowLen, witSkewT, witQ, hh, show ¬ (3 : ℕ) ≤ 2 by omega,
                  show b + y₁ - 2 - b = y₁ - 2 by omega, show ¬ y₁ - 2 + 2 < y₁ by omega,
                  and_self, ↓reduceIte]
                exact ⟨by omega, by omega, trivial⟩
          · have ht_lt2 : t - x₁ < 2 := by
              unfold witTailLen at htl; dsimp only [r, s] at htl; split_ifs at htl; omega
            have hce : cellOf t q = (b + q - 1 - (t - x₁), t - x₁) := by
              dsimp only [cellOf, witCellOf]
              rw [if_neg htl, if_neg hqy, if_neg hq0, if_neg hq1]
            rw [hce]; dsimp only
            have hh : t - x₁ < witHeadLen a b y₁ s (b + q - 1 - (t - x₁)) := by
              unfold witHeadLen; dsimp only [s]; split_ifs <;> omega
            have hnh : ¬ witHeadLen a b y₁ s (b + q - 1 - (t - x₁)) ≤ t - x₁ := not_le.2 hh
            simp only [witRowLen, witSkewT, witQ]; dsimp only [s] at hh hnh hqs
            rw [if_neg hnh]; split_ifs <;> omega
  exact ⟨mem_witDiagram.2 h1.1, fun hm => h1.2.1 (mem_rectDiagram.1 hm), h1.2.2.1, h1.2.2.2⟩

private lemma witCell_skew_rt {a b x₁ x₂ y₁ y₂ : ℕ}
    (ha : 3 ≤ a) (hb : 3 ≤ b) (hx₁ : 2 ≤ x₁) (hx₂ : 2 ≤ x₂) (hy₁ : 2 ≤ y₁) (hy₂ : 2 ≤ y₂)
    (swap : Bool)
    {i j : ℕ} (hd : (i, j) ∈ witDiagram a b x₁ x₂ y₁ y₂ ha hb hx₁ hx₂ hy₁ hy₂)
    (hn : (i, j) ∉ rectDiagram b a) :
    (witSkewT a b x₁ x₂ y₁ y₂ swap i j, witQ a b y₁ y₂ swap i j) ∈
      grassCells (fatHookC x₁ x₂ y₁ y₂) ∧
    witCellOf a b x₁ x₂ y₁ y₂ swap (witSkewT a b x₁ x₂ y₁ y₂ swap i j)
      (witQ a b y₁ y₂ swap i j) = (i, j) := by
  let r := x₁ + x₂
  let s := y₁ + y₂
  let c := fatHookC x₁ x₂ y₁ y₂
  let cellOf := witCellOf a b x₁ x₂ y₁ y₂ swap
  have hj := mem_witDiagram.1 hd
  have hn' : ¬ (i < b ∧ j < a) := fun h => hn (mem_rectDiagram.2 h)
  set tv := witSkewT a b x₁ x₂ y₁ y₂ swap i j
  set qv := witQ a b y₁ y₂ swap i j
  have hgc : ∃ _ : tv < r, qv < (if tv < x₁ then y₁ else s) := by
    by_cases hh : witHeadLen a b y₁ (y₁ + y₂) i ≤ j
    · have htl : 0 < witTailLen r x₂ y₁ s i := by unfold witRowLen at hj; dsimp [r, s]; omega
      have hlr : witTailLen r x₂ y₁ s i ≤ r := by
        unfold witTailLen; dsimp only [r, s]; split_ifs <;> omega
      have htx : tv = r - witTailLen r x₂ y₁ s i + (j - witHeadLen a b y₁ s i) := if_pos hh
      have hqx : qv = i := if_pos hh
      refine ⟨by rw [htx]; unfold witRowLen at hj; dsimp only [r, s] at *; omega, ?_⟩
      rw [htx, hqx]; unfold witTailLen at htl ⊢; dsimp only [r, s] at *; split_ifs at * <;> omega
    · have hbi : b ≤ i := not_lt.1 fun hlt => by
        have : witHeadLen a b y₁ (y₁ + y₂) i = a := if_pos hlt
        exact hn' ⟨hlt, by have := not_le.1 hh; omega⟩
      have hlh : j < witHeadLen a b y₁ (y₁ + y₂) i := not_le.1 hh
      have hj3 : j < 3 := by unfold witHeadLen at hlh; split_ifs at hlh <;> omega
      have htx : tv = if i - b + j < y₁ then j
          else if i - b = y₁ - 2 ∧ j = 2 then if swap then x₁ + 1 else x₁
          else if i - b = y₁ - 1 ∧ j = 1 then if swap then x₁ else x₁ + 1
          else x₁ + j := if_neg hh
      have hqx : qv = if i - b + j < y₁ then i - b + j
          else if i - b = y₁ - 2 ∧ j = 2 then if swap then y₁ + 1 else y₁
          else if i - b = y₁ - 1 ∧ j = 1 then if swap then y₁ else y₁ + 1
          else i - b + j + 1 := if_neg hh
      rw [htx, hqx]; dsimp only [r, s]
      by_cases p1 : i - b + j < y₁
      · rw [if_pos p1, if_pos p1]; exact ⟨by omega, by split_ifs <;> omega⟩
      · by_cases p2 : i - b = y₁ - 2 ∧ j = 2
        · rw [if_neg p1, if_neg p1, if_pos p2, if_pos p2]
          cases swap <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
            exact ⟨by omega, by split_ifs <;> omega⟩
        · by_cases p3 : i - b = y₁ - 1 ∧ j = 1
          · rw [if_neg p1, if_neg p1, if_neg p2, if_neg p2, if_pos p3, if_pos p3]
            cases swap <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
            exact ⟨by omega, by split_ifs <;> omega⟩
          · have : i - b + j + 1 < y₁ + y₂ := by
              unfold witHeadLen at hlh; split_ifs at hlh <;> omega
            have : j < 2 := by unfold witHeadLen at hlh; split_ifs at hlh <;> omega
            rw [if_neg p1, if_neg p1, if_neg p2, if_neg p2, if_neg p3, if_neg p3]
            exact ⟨by omega, by split_ifs <;> omega⟩
  refine ⟨mem_grassCells.2 ⟨hgc.1, by simpa [c, fatHookC] using hgc.2⟩, ?_⟩
  by_cases hh : witHeadLen a b y₁ (y₁ + y₂) i ≤ j
  · have htv : tv = r - witTailLen r x₂ y₁ s i + (j - witHeadLen a b y₁ s i) := by
      simp only [tv, witSkewT, r, s, hh, ↓reduceIte]
    have hqv : qv = i := by simp only [qv, witQ, hh, ↓reduceIte]
    have hge : r - witTailLen r x₂ y₁ s qv ≤ tv := by rw [htv, hqv]; omega
    dsimp only [cellOf, witCellOf]
    rw [if_pos hge, hqv, htv]
    exact Prod.ext rfl (by dsimp only [r, s] at *; omega)
  · have hbi : b ≤ i := by
      by_contra hlt
      have hlt' : i < b := not_le.1 hlt
      have hha : witHeadLen a b y₁ (y₁ + y₂) i = a := if_pos hlt'
      exact hn' ⟨hlt', by have := not_le.1 hh; omega⟩
    have hlt_h : j < witHeadLen a b y₁ (y₁ + y₂) i := not_le.1 hh
    have hj_lt3 : j < 3 := by unfold witHeadLen at hlt_h; split_ifs at hlt_h <;> omega
    have htvq : (tv < min (qv + 1) 3 ∧ qv < y₁ ∧ b + qv - tv = i ∧ tv = j) ∨
        (tv = x₁ ∧ qv = y₁ ∧ ((swap = false ∧ i = b + y₁ - 2 ∧ j = 2) ∨
          (swap = true ∧ i = b + y₁ - 1 ∧ j = 1))) ∨
        (tv = x₁ + 1 ∧ qv = y₁ + 1 ∧ ((swap = true ∧ i = b + y₁ - 2 ∧ j = 2) ∨
          (swap = false ∧ i = b + y₁ - 1 ∧ j = 1))) ∨
        (tv = x₁ + j ∧ qv = i - b + j + 1 ∧ y₁ + 1 ≤ qv ∧ qv < s ∧ j < 2 ∧
          (qv = y₁ + 1 → j = 0 ∧ i = b + y₁)) := by
      have htv' : tv = if i - b + j < y₁ then j
          else if i - b = y₁ - 2 ∧ j = 2 then if swap then x₁ + 1 else x₁
          else if i - b = y₁ - 1 ∧ j = 1 then if swap then x₁ else x₁ + 1
          else x₁ + j := by simp only [tv, witSkewT, hh, ↓reduceIte]
      have hqv' : qv = if i - b + j < y₁ then i - b + j
          else if i - b = y₁ - 2 ∧ j = 2 then if swap then y₁ + 1 else y₁
          else if i - b = y₁ - 1 ∧ j = 1 then if swap then y₁ else y₁ + 1
          else i - b + j + 1 := by simp only [qv, witQ, hh, ↓reduceIte]
      by_cases c1 : i - b + j < y₁
      · left; rw [htv', hqv', if_pos c1, if_pos c1]
        exact ⟨lt_min (by omega) hj_lt3, c1, by omega, rfl⟩
      · by_cases c2 : i - b = y₁ - 2 ∧ j = 2
        · rw [htv', hqv', if_neg c1, if_neg c1, if_pos c2, if_pos c2]
          cases swap
          · exact Or.inr (Or.inl ⟨rfl, rfl, Or.inl ⟨rfl, by omega, c2.2⟩⟩)
          · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, Or.inl ⟨rfl, by omega, c2.2⟩⟩))
        · by_cases c3 : i - b = y₁ - 1 ∧ j = 1
          · rw [htv', hqv', if_neg c1, if_neg c2, if_pos c3, if_neg c1, if_neg c2, if_pos c3]
            cases swap
            · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, Or.inr ⟨rfl, by omega, c3.2⟩⟩))
            · exact Or.inr (Or.inl ⟨rfl, rfl, Or.inr ⟨rfl, by omega, c3.2⟩⟩)
          · right; right; right
            have hj2 : j < 2 := by
              unfold witHeadLen at hlt_h; split_ifs at hlt_h <;> omega
            have hsum : i - b + j + 1 < s := by
              dsimp only [s]; unfold witHeadLen at hlt_h; split_ifs at hlt_h <;> omega
            have hj0 : i - b + j + 1 = y₁ + 1 → j = 0 := by
              intro _; by_cases hjz : j = 0; · exact hjz
              · exact absurd ⟨by omega, show j = 1 by omega⟩ c3
            rw [htv', hqv', if_neg c1, if_neg c2, if_neg c3, if_neg c1, if_neg c2, if_neg c3]
            exact ⟨rfl, rfl, by omega, hsum, hj2, fun he => ⟨hj0 he, by have := hj0 he; omega⟩⟩
    dsimp only [cellOf, witCellOf]
    rcases htvq with ⟨ht1, hqy, hi', hj'⟩ | ⟨ht1, hq1, hsw⟩ | ⟨ht1, hq1, hsw⟩ |
        ⟨ht1, hq1, hge1, hqs, hj2, heq1⟩
    · have hnt : ¬ r - witTailLen r x₂ y₁ s qv ≤ tv := by
        unfold witTailLen; rw [if_pos hqy]
        have : min (qv + 1) 3 ≤ r := le_trans (Nat.min_le_right _ _) (by dsimp only [r]; omega)
        omega
      rw [if_neg hnt, if_pos hqy]; exact Prod.ext hi' hj'
    · have hnt : ¬ r - witTailLen r x₂ y₁ s qv ≤ tv := by
        unfold witTailLen; rw [if_neg (by omega), if_pos hq1, ht1]; dsimp only [r]; omega
      rw [if_neg hnt, if_neg (by omega), if_pos hq1]
      rcases hsw with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simp
    · have hy1s : y₁ + 1 < s := by dsimp only [s]; omega
      have hnt : ¬ r - witTailLen r x₂ y₁ s qv ≤ tv := by
        unfold witTailLen
        rw [if_neg (by omega), if_neg (by omega), if_pos (hq1.symm ▸ hy1s), ht1]
        dsimp only [r]; omega
      rw [if_neg hnt, if_neg (by omega), if_neg (by omega), if_pos hq1, if_neg (by omega)]
      rcases hsw with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simp
    · have hnt : ¬ r - witTailLen r x₂ y₁ s qv ≤ tv := by
        unfold witTailLen; rw [if_neg (by omega), if_neg (by omega), if_pos hqs, ht1]
        dsimp only [r]; omega
      by_cases he1 : qv = y₁ + 1
      · obtain ⟨hjz, hie⟩ := heq1 he1
        rw [if_neg hnt, if_neg (by omega), if_neg (by omega), if_pos he1, if_pos (by omega),
          hjz, hie]
      · rw [if_neg hnt, if_neg (by omega), if_neg (by omega), if_neg he1]
        exact Prod.ext (by omega) (by omega)

private lemma witCell_ord_t {a b x₁ x₂ y₁ y₂ : ℕ}
    (ha : 3 ≤ a) (hb : 3 ≤ b) (hx₁ : 2 ≤ x₁) (hx₂ : 2 ≤ x₂) (hy₁ : 2 ≤ y₁) (hy₂ : 2 ≤ y₂)
    (swap : Bool)
    {t q1 q2 : ℕ} (h1 : (t, q1) ∈ grassCells (fatHookC x₁ x₂ y₁ y₂))
    (h2 : (t, q2) ∈ grassCells (fatHookC x₁ x₂ y₁ y₂)) (hlt : q1 < q2) :
    skewOrder (witCellOf a b x₁ x₂ y₁ y₂ swap t q2)
      (witCellOf a b x₁ x₂ y₁ y₂ swap t q1) := by
  let r := x₁ + x₂
  let s := y₁ + y₂
  let c := fatHookC x₁ x₂ y₁ y₂
  let cellOf := witCellOf a b x₁ x₂ y₁ y₂ swap
  suffices hstep : ∀ q, (t, q) ∈ grassCells c → (t, q + 1) ∈ grassCells c →
      skewOrder (cellOf t (q + 1)) (cellOf t q) by
    obtain ⟨d, rfl⟩ : ∃ d, q2 = q1 + (d + 1) := ⟨q2 - q1 - 1, by omega⟩
    clear hlt
    induction d with
    | zero => exact hstep q1 h1 h2
    | succ d ih =>
      have hmid : (t, q1 + (d + 1)) ∈ grassCells c := by
        obtain ⟨ht, hqc⟩ := mem_grassCells.1 h2
        exact mem_grassCells.2 ⟨ht, by dsimp only [c] at hqc ⊢; omega⟩
      have ho1 := hstep (q1 + (d + 1)) hmid h2
      have ho2 := ih hmid
      rcases ho1 with ha' | ⟨he1, ha'⟩ <;> rcases ho2 with hb' | ⟨he2, hb'⟩
      · exact Or.inl (lt_trans ha' hb')
      · exact Or.inl (he2 ▸ ha')
      · exact Or.inl (he1.symm ▸ hb')
      · exact Or.inr ⟨he1.trans he2, lt_trans hb' ha'⟩
  intro q hq1 hq2
  obtain ⟨ht, hqc2⟩ := mem_grassCells.1 hq2
  dsimp only [c, fatHookC] at hqc2
  have htl_anti' : witTailLen r x₂ y₁ s (q + 1) ≤ witTailLen r x₂ y₁ s q := by
    unfold witTailLen; dsimp only [r, s]; split_ifs <;> omega
  have hh_anti' : witHeadLen a b y₁ s (q + 1) ≤ witHeadLen a b y₁ s q := by
    unfold witHeadLen; dsimp only [s]; split_ifs <;> omega
  by_cases g1 : r - witTailLen r x₂ y₁ s (q + 1) ≤ t
  · have g0 : r - witTailLen r x₂ y₁ s q ≤ t := by omega
    have hc1 : cellOf t (q + 1) =
        (q + 1, witHeadLen a b y₁ s (q + 1) + (t - (r - witTailLen r x₂ y₁ s (q + 1)))) :=
      if_pos g1
    have hc0 : cellOf t q =
        (q, witHeadLen a b y₁ s q + (t - (r - witTailLen r x₂ y₁ s q))) := by
        dsimp only [cellOf, witCellOf]; exact if_pos g0
    rw [hc1, hc0]
    rcases lt_or_eq_of_le (show (q + 1, witHeadLen a b y₁ s (q + 1) +
        (t - (r - witTailLen r x₂ y₁ s (q + 1)))).2 ≤
        (q, witHeadLen a b y₁ s q + (t - (r - witTailLen r x₂ y₁ s q))).2 by
        dsimp only; omega) with hlt_c | heq_c
    · exact Or.inl hlt_c
    · exact Or.inr ⟨heq_c, by dsimp only; omega⟩
  · by_cases g0 : r - witTailLen r x₂ y₁ s q ≤ t
    · have hc0 : (cellOf t q).2 = witHeadLen a b y₁ s q + (t - (r - witTailLen r x₂ y₁ s q)) := by
        dsimp only [cellOf, witCellOf]; rw [if_pos g0]
      have hlt_c : (cellOf t (q + 1)).2 < witHeadLen a b y₁ s q := by
        have hts : t < r - witTailLen r x₂ y₁ s (q + 1) := not_le.1 g1
        have hqs : q + 1 < s := by split_ifs at hqc2 <;> dsimp only [s] <;> omega
        by_cases hq1y : q + 1 ≤ y₁
        · have hwh : 3 ≤ witHeadLen a b y₁ s q := by
            unfold witHeadLen; dsimp only [s] at *; split_ifs <;> omega
          have hlt3 : (cellOf t (q + 1)).2 < 3 := by
            by_cases pq : q + 1 < y₁
            · unfold witTailLen at hts; rw [if_pos pq] at hts
              have : min (q + 1 + 1) 3 ≤ 3 := Nat.min_le_right _ _
              dsimp only [cellOf, witCellOf, r] at hts ⊢; rw [if_neg g1, if_pos pq]; dsimp; omega
            · dsimp only [cellOf, witCellOf]
              rw [if_neg g1, if_neg pq, if_pos (by omega)]
              cases swap <;> dsimp <;> omega
          omega
        · have htx : x₁ ≤ t := by split_ifs at hqc2 <;> omega
          have ht2 : t < x₁ + 2 := by
            unfold witTailLen at hts; rw [if_neg (by omega), if_neg (by omega), if_pos hqs] at hts
            dsimp only [r] at hts; omega
          by_cases hqe : q + 1 = y₁ + 1
          · have hwh3 : 3 ≤ witHeadLen a b y₁ s q := by
              unfold witHeadLen; dsimp only [s] at *; split_ifs <;> omega
            dsimp only [cellOf, witCellOf]
            rw [if_neg g1, if_neg (by omega), if_neg (by omega), if_pos hqe]
            cases swap <;> split_ifs <;> dsimp <;> omega
          · have hwh2 : 2 ≤ witHeadLen a b y₁ s q := by
              unfold witHeadLen; dsimp only [s] at *; split_ifs <;> omega
            dsimp only [cellOf, witCellOf]
            rw [if_neg g1, if_neg (by omega), if_neg (by omega), if_neg hqe]
            dsimp; omega
      exact Or.inl (by omega)
    · have hts : t < r - witTailLen r x₂ y₁ s (q + 1) := not_le.1 g1
      have hts0 : t < r - witTailLen r x₂ y₁ s q := not_le.1 g0
      have heq1 : cellOf t (q + 1) =
          if q + 1 < y₁ then (b + (q + 1) - t, t)
          else if q + 1 = y₁ then if swap then (b + y₁ - 1, 1) else (b + y₁ - 2, 2)
          else if q + 1 = y₁ + 1 then
            if t = x₁ then (b + y₁, 0)
            else if swap then (b + y₁ - 2, 2) else (b + y₁ - 1, 1)
          else (b + (q + 1) - 1 - (t - x₁), t - x₁) := by
          dsimp only [cellOf, witCellOf]; exact if_neg g1
      have heq0 : cellOf t q =
          if q < y₁ then (b + q - t, t)
          else if q = y₁ then if swap then (b + y₁ - 1, 1) else (b + y₁ - 2, 2)
          else if q = y₁ + 1 then
            if t = x₁ then (b + y₁, 0)
            else if swap then (b + y₁ - 2, 2) else (b + y₁ - 1, 1)
          else (b + q - 1 - (t - x₁), t - x₁) := by
          dsimp only [cellOf, witCellOf]; exact if_neg g0
      rw [heq1, heq0]
      by_cases p1 : q + 1 < y₁
      · have ht_q : t < q + 1 := by
          unfold witTailLen at hts0; rw [if_pos (show q < y₁ by omega)] at hts0
          have : min (q + 1) 3 ≤ r := le_trans (Nat.min_le_right _ _) (by dsimp [r]; omega)
          exact (lt_min_iff.1 (show t < min (q + 1) 3 by omega)).1
        rw [if_pos p1, if_pos (by omega)]; exact Or.inr ⟨rfl, by dsimp; omega⟩
      · have htx : x₁ ≤ t := by split_ifs at hqc2 <;> omega
        have hqs : q + 1 < s := by split_ifs at hqc2 <;> dsimp only [s] <;> omega
        by_cases p2 : q + 1 = y₁
        · have hts0' : t < 3 := by
            unfold witTailLen at hts0; rw [if_pos (show q < y₁ by omega)] at hts0
            have : min (q + 1) 3 ≤ 3 := Nat.min_le_right _ _
            dsimp only [r] at hts0; omega
          have hte : t = x₁ := by
            unfold witTailLen at hts; rw [if_neg p1, if_pos p2] at hts
            dsimp only [r] at hts; omega
          have hqy' : q < y₁ := by omega
          rw [if_neg p1, if_pos p2, if_pos hqy']
          cases swap
          · exact Or.inr ⟨by dsimp; omega, by dsimp; omega⟩
          · exact Or.inl (by dsimp; omega)
        · by_cases p3 : q + 1 = y₁ + 1
          · have hqe : q = y₁ := by omega
            have hte : t = x₁ := by
              unfold witTailLen at hts0; rw [if_neg (by omega), if_pos hqe] at hts0
              dsimp only [r] at hts0; omega
            rw [if_neg p1, if_neg p2, if_pos p3, if_pos hte, if_neg (by omega), if_pos hqe]
            cases swap <;> exact Or.inl (by dsimp; omega)
          · by_cases p4 : q = y₁ + 1
            · have htle : t ≤ x₁ + 1 := by
                unfold witTailLen at hts0
                rw [if_neg (by omega), if_neg (by omega), if_pos (show q < s by omega)] at hts0
                dsimp only [r] at hts0; omega
              rw [if_neg p1, if_neg p2, if_neg p3, if_neg (by omega), if_neg (by omega),
                if_pos p4]
              by_cases hte : t = x₁
              · rw [if_pos hte]; exact Or.inr ⟨by dsimp; omega, by dsimp; omega⟩
              · rw [if_neg hte]
                cases swap
                · exact Or.inr ⟨by dsimp; omega, by dsimp; omega⟩
                · exact Or.inl (by dsimp; omega)
            · have htle : t - x₁ < 2 := by
                unfold witTailLen at hts; rw [if_neg p1, if_neg p2, if_pos hqs] at hts
                dsimp only [r] at hts; omega
              rw [if_neg p1, if_neg p2, if_neg p3, if_neg (by omega), if_neg (by omega),
                if_neg p4]
              exact Or.inr ⟨rfl, by dsimp; omega⟩

private lemma witCell_ord_q {a b x₁ x₂ y₁ y₂ : ℕ}
    (ha : 3 ≤ a) (hb : 3 ≤ b) (hx₁ : 2 ≤ x₁) (hx₂ : 2 ≤ x₂) (hy₁ : 2 ≤ y₁) (hy₂ : 2 ≤ y₂)
    (swap : Bool)
    {t1 t2 q : ℕ} (h1 : (t1, q) ∈ grassCells (fatHookC x₁ x₂ y₁ y₂))
    (h2 : (t2, q) ∈ grassCells (fatHookC x₁ x₂ y₁ y₂)) (hlt : t1 < t2) :
    skewOrder (witCellOf a b x₁ x₂ y₁ y₂ swap t1 q)
      (witCellOf a b x₁ x₂ y₁ y₂ swap t2 q) := by
  let r := x₁ + x₂
  let s := y₁ + y₂
  let c := fatHookC x₁ x₂ y₁ y₂
  let cellOf := witCellOf a b x₁ x₂ y₁ y₂ swap
  obtain ⟨ht1, hqc1⟩ := mem_grassCells.1 h1
  obtain ⟨ht2, hqc2⟩ := mem_grassCells.1 h2
  simp only [fatHookC] at hqc1 hqc2
  left
  by_cases g1 : r - witTailLen r x₂ y₁ s q ≤ t1
  · have g2 : r - witTailLen r x₂ y₁ s q ≤ t2 := by omega
    dsimp only [cellOf, witCellOf]
    rw [if_pos g1, if_pos g2]; dsimp only [r, s] at *; omega
  · by_cases g2 : r - witTailLen r x₂ y₁ s q ≤ t2
    · have hts1 : t1 < r - witTailLen r x₂ y₁ s q := not_le.1 g1
      have hc1 : (cellOf t1 q).2 < witHeadLen a b y₁ s q := by
        have hqs : q < s := by split_ifs at hqc2 <;> dsimp only [s] <;> omega
        by_cases hqy1 : q ≤ y₁ + 1
        · have hwh3 : 3 ≤ witHeadLen a b y₁ s q := by
            unfold witHeadLen; dsimp only [s] at *; split_ifs <;> omega
          have hlt3 : (cellOf t1 q).2 < 3 := by
            by_cases pq : q < y₁
            · unfold witTailLen at hts1; rw [if_pos pq] at hts1
              have : min (q + 1) 3 ≤ 3 := Nat.min_le_right _ _
              dsimp only [cellOf, witCellOf, r] at hts1 ⊢; rw [if_neg g1, if_pos pq]; dsimp; omega
            · dsimp only [cellOf, witCellOf]
              rw [if_neg g1, if_neg pq]
              rcases (show q = y₁ ∨ q = y₁ + 1 by omega) with hq0 | hq1
              · rw [if_pos hq0]; cases swap <;> dsimp <;> omega
              · rw [if_neg (by omega), if_pos hq1]; cases swap <;> split_ifs <;> dsimp <;> omega
          omega
        · have htx1 : x₁ ≤ t1 := by split_ifs at hqc1 <;> omega
          have ht2 : t1 < x₁ + 2 := by
            unfold witTailLen at hts1; rw [if_neg (by omega), if_neg (by omega), if_pos hqs]
              at hts1; dsimp only [r] at hts1; omega
          have hwh2 : 2 ≤ witHeadLen a b y₁ s q := by
            unfold witHeadLen; dsimp only [s] at *; split_ifs <;> omega
          dsimp only [cellOf, witCellOf]
          rw [if_neg g1, if_neg (by omega), if_neg (by omega),
            if_neg (by omega)]; dsimp; omega
      have hc2 : witHeadLen a b y₁ s q ≤ (cellOf t2 q).2 := by
        dsimp only [cellOf, witCellOf]; rw [if_pos g2]; exact Nat.le_add_right _ _
      exact lt_of_lt_of_le hc1 hc2
    · have hts2 : t2 < r - witTailLen r x₂ y₁ s q := not_le.1 g2
      dsimp only [cellOf, witCellOf]
      rw [if_neg g1, if_neg g2]
      by_cases p1 : q < y₁
      · simp only [p1, ↓reduceIte]; exact hlt
      · have htx1 : x₁ ≤ t1 := by split_ifs at hqc1 <;> omega
        have hqs : q < s := by split_ifs at hqc2 <;> dsimp only [s] <;> omega
        by_cases p2 : q = y₁
        · unfold witTailLen at hts2; rw [if_neg p1, if_pos p2] at hts2
          dsimp only [r] at hts2; omega
        · by_cases p3 : q = y₁ + 1
          · have htle : t2 ≤ x₁ + 1 := by
              unfold witTailLen at hts2; rw [if_neg p1, if_neg p2, if_pos hqs] at hts2
              dsimp only [r] at hts2; omega
            rw [if_neg p1, if_neg p2, if_pos p3, if_pos (show t1 = x₁ by omega),
              if_neg p1, if_neg p2, if_pos p3, if_neg (show t2 ≠ x₁ by omega)]
            cases swap <;> dsimp <;> omega
          · have htle : t2 - x₁ < 2 := by
              unfold witTailLen at hts2; rw [if_neg p1, if_neg p2, if_pos hqs] at hts2
              dsimp only [r] at hts2; omega
            rw [if_neg p1, if_neg p2, if_neg p3, if_neg p1, if_neg p2, if_neg p3]; omega

private lemma witTableau_isEdelmanGreene {a b x₁ x₂ y₁ y₂ : ℕ}
    (ha : 3 ≤ a) (hb : 3 ≤ b) (hx₁ : 2 ≤ x₁) (hx₂ : 2 ≤ x₂) (hy₁ : 2 ≤ y₁) (hy₂ : 2 ≤ y₂)
    (swap : Bool) :
    IsEdelmanGreene (directSumPerm (rectPerm a b) (fatHookPerm x₁ x₂ y₁ y₂))
      (witTableau a b x₁ x₂ y₁ y₂ ha hb hx₁ hx₂ hy₁ hy₂ swap) := by
  set D := witDiagram a b x₁ x₂ y₁ y₂ ha hb hx₁ hx₂ hy₁ hy₂
  set D₁ := rectDiagram b a
  set T := witTableau a b x₁ x₂ y₁ y₂ ha hb hx₁ hx₂ hy₁ hy₂ swap
  set m := a + b
  set r := x₁ + x₂
  set s := y₁ + y₂
  have hle : D₁ ≤ D := fun ⟨i, j⟩ hm => by
    obtain ⟨hib, hja⟩ := mem_rectDiagram.1 hm
    exact mem_witDiagram.2 (by unfold witRowLen witHeadLen; simp [hib]; omega)
  have hcol_le : ∀ j, D₁.colLen j ≤ D.colLen j := fun j => by
    by_contra hgt
    have : (D.colLen j, j) ∈ D₁ := D₁.mem_iff_lt_colLen.2 (by omega)
    exact lt_irrefl _ (D.mem_iff_lt_colLen.1 (hle this))
  have hlt_iff : ∀ {i j}, (i, j) ∈ D → (T i j < m ↔ (i, j) ∈ D₁) := by
    intro i j hd
    have hj := mem_witDiagram.1 hd
    rw [mem_rectDiagram]
    change witEntry a b x₁ x₂ y₁ y₂ swap i j < a + b ↔ _
    simp only [witEntry, hj, ↓reduceIte]
    split_ifs with h <;> omega
  have hbounds : ∀ x ∈ columnWord T, (0 < x ∧ x < m) ∨ (m < x ∧ x < m + (x₁ + x₂ + y₁ + y₂)) := by
    intro x hx
    simp only [columnWord, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_reverse] at hx
    obtain ⟨j, _, i, hi, rfl⟩ := hx
    have hd : (i, j) ∈ D := D.mem_iff_lt_colLen.2 hi
    have hj := mem_witDiagram.1 hd
    have hte : T i j = if i < b ∧ j < a then i + j + 1
        else (a + b) + witSkewT a b x₁ x₂ y₁ y₂ swap i j + witQ a b y₁ y₂ swap i j + 1 :=
      if_pos hj
    rw [hte]
    by_cases h1 : i < b ∧ j < a
    · left; rw [if_pos h1]; dsimp only [m]; omega
    · right; rw [if_neg h1]; dsimp only [m, r, s]
      have hgc_all : ∀ {ix jx}, jx < witRowLen a b x₁ x₂ y₁ y₂ ix → ¬ (ix < b ∧ jx < a) →
          witSkewT a b x₁ x₂ y₁ y₂ swap ix jx < x₁ + x₂ ∧
          witQ a b y₁ y₂ swap ix jx <
            (if witSkewT a b x₁ x₂ y₁ y₂ swap ix jx < x₁ then y₁ else y₁ + y₂) := by
        intro ix jx hjx hnx
        by_cases hh : witHeadLen a b y₁ (y₁ + y₂) ix ≤ jx
        · have htl : 0 < witTailLen (x₁ + x₂) x₂ y₁ (y₁ + y₂) ix := by
            unfold witRowLen at hjx; omega
          have hlr : witTailLen (x₁ + x₂) x₂ y₁ (y₁ + y₂) ix ≤ x₁ + x₂ := by
            unfold witTailLen; split_ifs <;> omega
          have htx : witSkewT a b x₁ x₂ y₁ y₂ swap ix jx =
              x₁ + x₂ - witTailLen (x₁ + x₂) x₂ y₁ (y₁ + y₂) ix +
                (jx - witHeadLen a b y₁ (y₁ + y₂) ix) := if_pos hh
          have hqx : witQ a b y₁ y₂ swap ix jx = ix := if_pos hh
          rw [htx, hqx]
          refine ⟨by unfold witRowLen at hjx; omega, ?_⟩
          unfold witTailLen at htl ⊢; split_ifs at htl ⊢ <;> omega
        · have hbix : b ≤ ix := not_lt.1 fun hlt => by
            have : witHeadLen a b y₁ (y₁ + y₂) ix = a := if_pos hlt
            exact hnx ⟨hlt, by omega⟩
          have hlh : jx < witHeadLen a b y₁ (y₁ + y₂) ix := not_le.1 hh
          have hj3 : jx < 3 := by unfold witHeadLen at hlh; split_ifs at hlh <;> omega
          rw [witSkewT, witQ, if_neg hh, if_neg hh]; dsimp only
          by_cases p1 : ix - b + jx < y₁
          · rw [if_pos p1, if_pos p1]; split_ifs <;> omega
          · by_cases p2 : ix - b = y₁ - 2 ∧ jx = 2
            · rw [if_neg p1, if_neg p1, if_pos p2, if_pos p2]
              cases swap <;> split_ifs <;> omega
            · by_cases p3 : ix - b = y₁ - 1 ∧ jx = 1
              · rw [if_neg p1, if_neg p1, if_neg p2, if_neg p2, if_pos p3, if_pos p3]
                cases swap <;> split_ifs <;> omega
              · have : ix - b + jx + 1 < y₁ + y₂ := by
                  unfold witHeadLen at hlh; split_ifs at hlh <;> omega
                have : jx < 2 := by unfold witHeadLen at hlh; split_ifs at hlh <;> omega
                rw [if_neg p1, if_neg p1, if_neg p2, if_neg p2, if_neg p3, if_neg p3]
                split_ifs <;> omega
      obtain ⟨ht_lt, hq_lt⟩ := hgc_all hj h1
      have hqs' : witQ a b y₁ y₂ swap i j < y₁ + y₂ := by split_ifs at hq_lt <;> omega
      omega
  -- Filter (< m) is the column word of T₁(i, j) = i + j + 1 on D₁ = rectDiagram b a.
  have hfilt_lt : (columnWord T).filter (fun x => natBlt (x) (m)) =
      (skewCells ⊥ D₁).map fun p => p.1 + p.2 + 1 := by
    have hbot : ∀ j, (⊥ : YoungDiagram).colLen j = 0 := fun j => by
      by_contra hne
      exact Finset.notMem_empty (0, j)
        (YoungDiagram.mem_iff_lt_colLen.2 (Nat.pos_of_ne_zero hne) : (0, j) ∈ (⊥ : YoungDiagram))
    rw [skewCells_eq_of_le ⊥ D₁ bot_le (Finset.card_le_card hle), columnWord,
      List.filter_flatMap, List.map_flatMap]
    refine List.flatMap_congr fun j _ => ?_
    have htr : ((List.range (D₁.colLen j)).reverse.filter
        fun i => natBle ((⊥ : YoungDiagram).colLen j) i) =
        (List.range (D₁.colLen j)).reverse :=
      List.filter_eq_self.2 fun i _ => by rw [hbot]; exact natBle_eq_true.2 (Nat.zero_le i)
    rw [htr, List.filter_map, List.map_map]
    have hpred : ((List.range (D.colLen j)).reverse.filter
        ((fun x => natBlt (x) (m)) ∘ fun i => T i j)) = (List.range (D₁.colLen j)).reverse := by
      rw [← filter_reverse_range_lt (D₁.colLen j) (D.colLen j) (hcol_le j)]
      refine List.filter_congr fun i hi => ?_
      simp only [List.mem_reverse, List.mem_range] at hi
      rw [Function.comp_apply, Bool.eq_iff_iff]; simp only [natBlt_eq_true,
        hlt_iff (D.mem_iff_lt_colLen.2 hi), D₁.mem_iff_lt_colLen]
    rw [hpred]
    refine List.map_congr_left fun i hi => ?_
    simp only [List.mem_reverse, List.mem_range] at hi
    have hm1 : (i, j) ∈ D₁ := D₁.mem_iff_lt_colLen.2 hi
    have hj := mem_witDiagram.1 (hle hm1)
    obtain ⟨hib, hja⟩ := mem_rectDiagram.1 hm1
    change witEntry a b x₁ x₂ y₁ y₂ swap i j = i + j + 1
    simp [witEntry, hj, hib, hja]
  have hu_red : IsReducedWord (rectPerm a b) ((columnWord T).filter fun x => natBlt (x) (m)) := by
    rw [hfilt_lt, rectPerm_eq_grassPerm]
    set L₁ := skewCells ⊥ D₁
    set w₁ := L₁.map fun p => p.1 + p.2 + 1
    have hlen1 : w₁.length = L₁.length := List.length_map _
    let τ₁ : Fin w₁.length → ℕ × ℕ := fun k =>
      let p := L₁[k.1]'(by omega)
      (p.2, p.1)
    refine grassPerm_isReducedWord_of_trace (fun _ : Fin a => b)
      (fun _ _ _ => le_refl b) (fun _ => le_refl b) τ₁ (fun k => ?_) (fun k1 k2 he => ?_)
      (fun ⟨t, q⟩ hp => ?_) (fun k => ?_) (fun k1 k2 ht hq => ?_) (fun k1 k2 hq ht => ?_)
    · have hkl : k.1 < L₁.length := hlen1 ▸ k.2
      have hp : L₁[k.1]'hkl ∈ D₁ := ((mem_skewCells_iff bot_le).1 (List.getElem_mem hkl)).1
      obtain ⟨hib, hja⟩ := mem_rectDiagram.1 hp
      exact mem_grassCells.2 ⟨hja, hib⟩
    · have hpeq : L₁[k1.1]'(by omega) = L₁[k2.1]'(by omega) :=
        Prod.ext (Prod.mk.inj he).2 (Prod.mk.inj he).1
      exact Fin.ext ((List.Nodup.getElem_inj_iff (nodup_skewCells ⊥ D₁)).1 hpeq)
    · obtain ⟨hta, hqb⟩ := mem_grassCells.1 hp
      have hm : (q, t) ∈ L₁ := (mem_skewCells_iff bot_le).2
        ⟨mem_rectDiagram.2 ⟨hqb, hta⟩, Finset.notMem_empty _⟩
      refine ⟨⟨L₁.idxOf (q, t), by rw [hlen1]; exact List.idxOf_lt_length_iff.2 hm⟩, ?_⟩
      simp [τ₁, List.getElem_idxOf]
    · simp only [w₁, List.getElem_map, τ₁]; omega
    · exact skewCells_idx_lt_iff (D₁ := ⊥) (D := D₁)
        (k1 := ⟨k2.1, hlen1 ▸ k2.2⟩) (k2 := ⟨k1.1, hlen1 ▸ k1.2⟩) |>.2 (Or.inr ⟨ht.symm, hq⟩)
    · exact skewCells_idx_lt_iff (D₁ := ⊥) (D := D₁)
        (k1 := ⟨k1.1, hlen1 ▸ k1.2⟩) (k2 := ⟨k2.1, hlen1 ▸ k2.2⟩) |>.2 (Or.inl ht)
  -- Filter (> m) shifted by m is the skew word on skewCells D₁ D with trace (witSkewT, witQ).
  have hfilt_gt : ((columnWord T).filter fun x => natBlt (m) (x)).map (· - m) =
      (skewCells D₁ D).map fun p =>
        witSkewT a b x₁ x₂ y₁ y₂ swap p.1 p.2 + witQ a b y₁ y₂ swap p.1 p.2 + 1 := by
    rw [columnWord, skewCells, List.filter_flatMap, List.map_flatMap, List.map_flatMap]
    refine List.flatMap_congr fun j _ => ?_
    rw [List.filter_map, List.map_map, List.map_map]
    have hpred : ((List.range (D.colLen j)).reverse.filter
        ((fun x => natBlt (m) (x)) ∘ fun i => T i j)) =
        ((List.range (D.colLen j)).reverse.filter fun i => natBle (D₁.colLen j) (i)) := by
      refine List.filter_congr fun i hi => ?_
      simp only [List.mem_reverse, List.mem_range] at hi
      have hd : (i, j) ∈ D := D.mem_iff_lt_colLen.2 hi
      have hne : T i j ≠ m := by
        rcases hbounds (T i j) (mem_columnWord_of_mem T hd) with h | h <;> omega
      rw [Function.comp_apply, Bool.eq_iff_iff]; simp only [natBlt_eq_true, natBle_eq_true]
      have hiff := hlt_iff hd
      rw [D₁.mem_iff_lt_colLen] at hiff
      omega
    rw [hpred]
    refine List.map_congr_left fun i hi => ?_
    simp only [List.mem_filter, List.mem_reverse, List.mem_range, natBle_eq_true] at hi
    have hd : (i, j) ∈ D := D.mem_iff_lt_colLen.2 hi.1
    have hn1 : ¬ (i < b ∧ j < a) := by
      rw [← mem_rectDiagram, D₁.mem_iff_lt_colLen]; omega
    have hj := mem_witDiagram.1 hd
    change witEntry a b x₁ x₂ y₁ y₂ swap i j - (a + b) =
      witSkewT a b x₁ x₂ y₁ y₂ swap i j + witQ a b y₁ y₂ swap i j + 1
    rw [witEntry, if_pos hj, if_neg hn1]; omega
  -- Explicit inverse cellOf (t, q) ∈ skewCells D₁ D for (witSkewT, witQ).
  let cellOf := witCellOf a b x₁ x₂ y₁ y₂ swap
  set c := fatHookC x₁ x₂ y₁ y₂
  have hcell_rt := fun {t q} h => witCell_rt ha hb hx₁ hx₂ hy₁ hy₂ swap (t := t) (q := q) h
  have hskew_rt := fun {i j} hd hn =>
    witCell_skew_rt ha hb hx₁ hx₂ hy₁ hy₂ swap (i := i) (j := j) hd hn
  have hord_t := fun {t q1 q2} h1 h2 hlt =>
    witCell_ord_t ha hb hx₁ hx₂ hy₁ hy₂ swap (t := t) (q1 := q1) (q2 := q2) h1 h2 hlt
  have hord_q := fun {t1 t2 q} h1 h2 hlt =>
    witCell_ord_q ha hb hx₁ hx₂ hy₁ hy₂ swap (t1 := t1) (t2 := t2) (q := q) h1 h2 hlt
  have hv_red_g : IsReducedWord (grassPerm r s c (fatHookC_mono x₁ x₂ y₁ y₂)
      (fatHookC_le x₁ x₂ y₁ y₂))
      (((columnWord T).filter fun x => natBlt (m) (x)).map (· - m)) := by
    rw [hfilt_gt]
    set L₂ := skewCells D₁ D
    set w₂ := L₂.map fun p =>
      witSkewT a b x₁ x₂ y₁ y₂ swap p.1 p.2 + witQ a b y₁ y₂ swap p.1 p.2 + 1
    have hlen2 : w₂.length = L₂.length := List.length_map _
    let τ₂ : Fin w₂.length → ℕ × ℕ := fun k =>
      let p := L₂[k.1]'(hlen2 ▸ k.2)
      (witSkewT a b x₁ x₂ y₁ y₂ swap p.1 p.2, witQ a b y₁ y₂ swap p.1 p.2)
    refine grassPerm_isReducedWord_of_trace c (fatHookC_mono x₁ x₂ y₁ y₂)
      (fatHookC_le x₁ x₂ y₁ y₂) τ₂ (fun k => ?_) (fun k1 k2 he => ?_) (fun ⟨t, q⟩ hp => ?_)
      (fun k => ?_) (fun k1 k2 ht hq => ?_) (fun k1 k2 hq ht => ?_)
    · have hk : k.1 < L₂.length := hlen2 ▸ k.2
      obtain ⟨hd, hn⟩ := (mem_skewCells_iff hle).1 (List.getElem_mem hk)
      exact (hskew_rt hd hn).1
    · have hk1 : k1.1 < L₂.length := hlen2 ▸ k1.2
      have hk2 : k2.1 < L₂.length := hlen2 ▸ k2.2
      obtain ⟨hd1, hn1⟩ := (mem_skewCells_iff hle).1 (List.getElem_mem hk1)
      obtain ⟨hd2, hn2⟩ := (mem_skewCells_iff hle).1 (List.getElem_mem hk2)
      have hr1 := (hskew_rt hd1 hn1).2
      have hr2 := (hskew_rt hd2 hn2).2
      have he1 : cellOf (τ₂ k1).1 (τ₂ k1).2 = L₂[k1.1]'hk1 := hr1
      have he2 : cellOf (τ₂ k2).1 (τ₂ k2).2 = L₂[k2.1]'hk2 := hr2
      have hpeq : L₂[k1.1]'hk1 = L₂[k2.1]'hk2 := by
        rw [← he1, ← he2, he]
      exact Fin.ext ((List.Nodup.getElem_inj_iff (nodup_skewCells D₁ D)).1 hpeq)
    · obtain ⟨hd, hn, hpt, hpq⟩ := hcell_rt hp
      have hm : cellOf t q ∈ L₂ := (mem_skewCells_iff hle).2 ⟨hd, hn⟩
      refine ⟨⟨L₂.idxOf (cellOf t q), by rw [hlen2]; exact List.idxOf_lt_length_iff.2 hm⟩, ?_⟩
      simp only [τ₂, List.getElem_idxOf]
      exact Prod.ext hpt hpq
    · simp only [w₂, List.getElem_map, τ₂]
    · have hk1 : k1.1 < L₂.length := hlen2 ▸ k1.2
      have hk2 : k2.1 < L₂.length := hlen2 ▸ k2.2
      obtain ⟨hd1, hn1⟩ := (mem_skewCells_iff hle).1 (List.getElem_mem hk1)
      obtain ⟨hd2, hn2⟩ := (mem_skewCells_iff hle).1 (List.getElem_mem hk2)
      obtain ⟨hg1, hr1⟩ := hskew_rt hd1 hn1
      obtain ⟨hg2, hr2⟩ := hskew_rt hd2 hn2
      have hg1' : ((τ₂ k1).1, (τ₂ k1).2) ∈ grassCells c := hg1
      have hg2' : ((τ₂ k1).1, (τ₂ k2).2) ∈ grassCells c := by rw [ht]; exact hg2
      have ho : skewOrder (cellOf (τ₂ k1).1 (τ₂ k2).2) (cellOf (τ₂ k1).1 (τ₂ k1).2) :=
        hord_t hg1' hg2' hq
      have he1 : cellOf (τ₂ k1).1 (τ₂ k1).2 = L₂[k1.1]'hk1 := hr1
      have he2 : cellOf (τ₂ k1).1 (τ₂ k2).2 = L₂[k2.1]'hk2 := by rw [ht]; exact hr2
      rw [he2, he1] at ho
      exact skewCells_idx_lt_iff (D₁ := D₁) (D := D)
        (k1 := ⟨k2.1, hlen2 ▸ k2.2⟩) (k2 := ⟨k1.1, hlen2 ▸ k1.2⟩) |>.2 ho
    · have hk1 : k1.1 < L₂.length := hlen2 ▸ k1.2
      have hk2 : k2.1 < L₂.length := hlen2 ▸ k2.2
      obtain ⟨hd1, hn1⟩ := (mem_skewCells_iff hle).1 (List.getElem_mem hk1)
      obtain ⟨hd2, hn2⟩ := (mem_skewCells_iff hle).1 (List.getElem_mem hk2)
      obtain ⟨hg1, hr1⟩ := hskew_rt hd1 hn1
      obtain ⟨hg2, hr2⟩ := hskew_rt hd2 hn2
      have hg1' : ((τ₂ k1).1, (τ₂ k1).2) ∈ grassCells c := hg1
      have hg2' : ((τ₂ k2).1, (τ₂ k1).2) ∈ grassCells c := by rw [hq]; exact hg2
      have ho : skewOrder (cellOf (τ₂ k1).1 (τ₂ k1).2) (cellOf (τ₂ k2).1 (τ₂ k1).2) :=
        hord_q hg1' hg2' ht
      have he1 : cellOf (τ₂ k1).1 (τ₂ k1).2 = L₂[k1.1]'hk1 := hr1
      have he2 : cellOf (τ₂ k2).1 (τ₂ k1).2 = L₂[k2.1]'hk2 := by rw [hq]; exact hr2
      rw [he1, he2] at ho
      exact skewCells_idx_lt_iff (D₁ := D₁) (D := D)
        (k1 := ⟨k1.1, hlen2 ▸ k1.2⟩) (k2 := ⟨k2.1, hlen2 ▸ k2.2⟩) |>.2 ho
  have hv_red : IsReducedWord (fatHookPerm x₁ x₂ y₁ y₂)
      (((columnWord T).filter fun x => natBlt (m) (x)).map (· - m)) := by
    obtain ⟨hl, hm', hp⟩ := hv_red_g
    set g := grassPerm r s c (fatHookC_mono x₁ x₂ y₁ y₂) (fatHookC_le x₁ x₂ y₁ y₂)
    have hfg : ∀ z : Fin (x₁ + x₂ + y₁ + y₂),
        (fatHookPerm x₁ x₂ y₁ y₂ z).1 = (g ⟨z.1, by omega⟩).1 := fun z =>
      fatHookPerm_eq_grassPerm x₁ x₂ y₁ y₂ z
    have hinv_eq : inversionCount g = inversionCount (fatHookPerm x₁ x₂ y₁ y₂) := by
      rw [← card_invSet, ← card_invSet]
      refine Finset.card_bij (fun p _ => (⟨p.1.1, by omega⟩, ⟨p.2.1, by omega⟩))
        (fun ⟨z1, z2⟩ hz => by
          simp only [mem_invSet, ← Fin.val_fin_lt] at hz ⊢
          rw [hfg ⟨z1.1, by omega⟩, hfg ⟨z2.1, by omega⟩]; exact hz)
        (fun p1 _ p2 _ he => by
          rcases p1 with ⟨⟨_, _⟩, ⟨_, _⟩⟩; rcases p2 with ⟨⟨_, _⟩, ⟨_, _⟩⟩
          obtain ⟨h1, h2⟩ := Prod.mk.inj he; cases h1; cases h2; rfl)
        (fun ⟨z1, z2⟩ hz => ⟨(⟨z1.1, by omega⟩, ⟨z2.1, by omega⟩), by
          simp only [mem_invSet, ← Fin.val_fin_lt] at hz ⊢
          rw [← hfg z1, ← hfg z2]; exact hz, rfl⟩)
    have hprod_val : ∀ (wl : List ℕ) (z : Fin (x₁ + x₂ + y₁ + y₂)),
        ((wl.map (simpleTransposition (x₁ + x₂ + y₁ + y₂))).prod z).1 =
        ((wl.map (simpleTransposition (r + s))).prod ⟨z.1, by omega⟩).1 := by
      intro wl
      induction wl with
      | nil => intro z; rfl
      | cons i rest ih =>
        intro z
        simp only [List.map_cons, List.prod_cons, Equiv.Perm.coe_mul, Function.comp_apply]
        have hiz := ih z
        by_cases hi : 0 < i ∧ i < x₁ + x₂ + y₁ + y₂
        · have hi' : 0 < i ∧ i < r + s := ⟨hi.1, by omega⟩
          simp only [simpleTransposition, hi, hi', and_self, ↓reduceDIte]
          set u1 := (rest.map (simpleTransposition (x₁ + x₂ + y₁ + y₂))).prod z
          set u2 := (rest.map (simpleTransposition (r + s))).prod ⟨z.1, by omega⟩
          have hu : u1.1 = u2.1 := hiz
          by_cases h1 : u1.1 = i - 1
          · rw [show u1 = ⟨i - 1, by omega⟩ from Fin.ext h1,
              show u2 = ⟨i - 1, by omega⟩ from Fin.ext (hu ▸ h1),
              Equiv.swap_apply_left, Equiv.swap_apply_left]
          · by_cases h2 : u1.1 = i
            · rw [show u1 = ⟨i, hi.2⟩ from Fin.ext h2,
                show u2 = ⟨i, hi'.2⟩ from Fin.ext (hu ▸ h2),
                Equiv.swap_apply_right, Equiv.swap_apply_right]
            · rw [Equiv.swap_apply_of_ne_of_ne (fun e => h1 (congrArg Fin.val e))
                  (fun e => h2 (congrArg Fin.val e)),
                Equiv.swap_apply_of_ne_of_ne (fun e => h1 (hu.trans (congrArg Fin.val e)))
                  (fun e => h2 (hu.trans (congrArg Fin.val e))), hu]
        · have hi' : ¬ (0 < i ∧ i < r + s) := by omega
          simp [simpleTransposition, hi, hi', hiz]
    refine ⟨hl.trans hinv_eq, fun i hi => ⟨(hm' i hi).1, by have := (hm' i hi).2; omega⟩, ?_⟩
    ext z; rw [hprod_val, hp, hfg]
  exact isReducedWord_directSum_of_merge (columnWord T) (rectPerm a b) (fatHookPerm x₁ x₂ y₁ y₂)
    hbounds hu_red hv_red

private lemma not_multiplicityFree_rect_fatHook {a b x₁ x₂ y₁ y₂ : ℕ}
    (ha : 3 ≤ a) (hb : 3 ≤ b) (hx₁ : 2 ≤ x₁) (hx₂ : 2 ≤ x₂) (hy₁ : 2 ≤ y₁) (hy₂ : 2 ≤ y₂) :
    ¬ MultiplicityFree (directSumPerm (rectPerm a b) (fatHookPerm x₁ x₂ y₁ y₂)) := by
  intro hmf
  set D := witDiagram a b x₁ x₂ y₁ y₂ ha hb hx₁ hx₂ hy₁ hy₂
  set T₁ := witTableau a b x₁ x₂ y₁ y₂ ha hb hx₁ hx₂ hy₁ hy₂ false
  set T₂ := witTableau a b x₁ x₂ y₁ y₂ ha hb hx₁ hx₂ hy₁ hy₂ true
  have heq : T₁ = T₂ := hmf D
    (witTableau_isEdelmanGreene ha hb hx₁ hx₂ hy₁ hy₂ false)
    (witTableau_isEdelmanGreene ha hb hx₁ hx₂ hy₁ hy₂ true)
  have hval : T₁ (b + y₁ - 2) 2 = T₂ (b + y₁ - 2) 2 := by rw [heq]
  have hh : witHeadLen a b y₁ (y₁ + y₂) (b + y₁ - 2) = 3 := by
    unfold witHeadLen; split_ifs <;> omega
  have hj : 2 < witRowLen a b x₁ x₂ y₁ y₂ (b + y₁ - 2) := by unfold witRowLen; omega
  have hnb : ¬ (b + y₁ - 2 < b ∧ 2 < a) := by omega
  have hsub : b + y₁ - 2 - b = y₁ - 2 := by omega
  have hnh : ¬ (3 : ℕ) ≤ 2 := by omega
  have hny : ¬ y₁ - 2 + 2 < y₁ := by omega
  have h1 : T₁ (b + y₁ - 2) 2 = (a + b) + x₁ + y₁ + 1 := by
    change witEntry a b x₁ x₂ y₁ y₂ false (b + y₁ - 2) 2 = _
    simp only [witEntry, hj, hnb, witSkewT, witQ, hh, hnh, hsub, hny, and_self,
      Bool.false_eq_true, ↓reduceIte]
  have h2 : T₂ (b + y₁ - 2) 2 = (a + b) + x₁ + y₁ + 3 := by
    change witEntry a b x₁ x₂ y₁ y₂ true (b + y₁ - 2) 2 = _
    simp only [witEntry, hj, hnb, witSkewT, witQ, hh, hnh, hsub, hny, and_self, ↓reduceIte]
    omega
  omega

/-! ## Complete classification, pattern structure, and refutation of Conjecture 3 -/

/-- Complete multiplicity-freeness criterion for the direct sum of a rectangular Grassmannian
permutation `rectPerm a b` and a two-step fat-hook Grassmannian permutation
`fatHookPerm x₁ x₂ y₁ y₂`, matching the rectangle-by-fat-hook case of Stembridge's classification
of multiplicity-free Schur-function products (*Ann. Comb.* **5** (2001), 113--121, Theorem 3.1)
via a self-contained Edelman--Greene proof. -/
theorem multiplicityFree_rect_directSum_fatHook_iff (a b x₁ x₂ y₁ y₂ : ℕ) :
    MultiplicityFree (directSumPerm (rectPerm a b) (fatHookPerm x₁ x₂ y₁ y₂)) ↔
      a ≤ 2 ∨ b ≤ 2 ∨ x₁ ≤ 1 ∨ x₂ ≤ 1 ∨ y₁ ≤ 1 ∨ y₂ ≤ 1 := by
  constructor
  · intro hmf
    by_contra hnot
    exact not_multiplicityFree_rect_fatHook
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hmf
  · exact multiplicityFree_rect_fatHook_of_cond

private lemma orderEmb_lt_iff_lt_card {k n : ℕ} (f : Fin k ↪o Fin n) (M : ℕ) (i : Fin k) :
    (f i).1 < M ↔ i.1 < (Finset.univ.filter fun x : Fin k => (f x).1 < M).card := by
  set c := (Finset.univ.filter fun x : Fin k => (f x).1 < M).card
  constructor
  · intro hlt
    have hsub : (Finset.univ.filter fun x : Fin k => x.1 ≤ i.1) ⊆
        (Finset.univ.filter fun x : Fin k => (f x).1 < M) := fun x hx => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      have hfx : (f x).1 ≤ (f i).1 := f.monotone hx
      omega
    have hcard : (Finset.univ.filter fun x : Fin k => x.1 ≤ i.1).card = i.1 + 1 := by
      have heq : (Finset.univ.filter fun x : Fin k => x.1 ≤ i.1) =
          insert i (Finset.univ.filter fun x : Fin k => x < i) := by
        ext x; simp [Fin.ext_iff, ← Fin.val_fin_lt]; omega
      rw [heq, Finset.card_insert_of_notMem (by simp), ← fin_val_eq_card_lt i]
    have := Finset.card_le_card hsub; omega
  · intro hlt
    by_contra hge
    have hsub : (Finset.univ.filter fun x : Fin k => (f x).1 < M) ⊆
        (Finset.univ.filter fun x : Fin k => x < i) := fun x hx => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      by_contra hle
      have hfx : (f i).1 ≤ (f x).1 := f.monotone (not_lt.1 hle)
      omega
    have := Finset.card_le_card hsub
    rw [← fin_val_eq_card_lt i] at this; omega

private lemma orderEmb_interval_card_le {k n : ℕ} (f : Fin k ↪o Fin n) {L R : ℕ} (hLR : L ≤ R) :
    (Finset.univ.filter fun x : Fin k => (f x).1 < R).card -
      (Finset.univ.filter fun x : Fin k => (f x).1 < L).card ≤ R - L := by
  have hsub : (Finset.univ.filter fun x : Fin k => (f x).1 < L) ⊆
      (Finset.univ.filter fun x : Fin k => (f x).1 < R) := fun x hx => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; omega
  rw [← Finset.card_sdiff_of_subset hsub]
  calc _ ≤ (Finset.range (R - L)).card := by
        refine Finset.card_le_card_of_injOn (fun x => (f x).1 - L) (fun x hx => ?_)
          (fun x1 h1 x2 h2 he => ?_)
        · obtain ⟨hR, hL⟩ := Finset.mem_sdiff.1 hx
          have hR' : (f x).1 < R := (Finset.mem_filter.1 hR).2
          have hL' : L ≤ (f x).1 :=
            not_lt.1 fun h => hL (Finset.mem_filter.2 ⟨Finset.mem_univ x, h⟩)
          exact Finset.mem_range.2 (Nat.sub_lt_left_of_lt_add hL' (by omega))
        · obtain ⟨_, hL1⟩ := Finset.mem_sdiff.1 h1
          obtain ⟨_, hL2⟩ := Finset.mem_sdiff.1 h2
          have h1' : L ≤ (f x1).1 :=
            not_lt.1 fun h => hL1 (Finset.mem_filter.2 ⟨Finset.mem_univ x1, h⟩)
          have h2' : L ≤ (f x2).1 :=
            not_lt.1 fun h => hL2 (Finset.mem_filter.2 ⟨Finset.mem_univ x2, h⟩)
          dsimp only at he
          exact f.injective (Fin.ext (by omega))
    _ = R - L := Finset.card_range _

private lemma directSum_rect_fatHook_val (a b x₁ x₂ y₁ y₂ : ℕ)
    (x : Fin ((a + b) + (x₁ + x₂ + y₁ + y₂))) :
    (directSumPerm (rectPerm a b) (fatHookPerm x₁ x₂ y₁ y₂) x).1 =
      if x.1 < a then x.1 + b
      else if x.1 < a + b then x.1 - a
      else if x.1 < a + b + x₁ then x.1 + y₁
      else if x.1 < a + b + x₁ + x₂ then x.1 + y₁ + y₂
      else if x.1 < a + b + x₁ + x₂ + y₁ then x.1 - (x₁ + x₂)
      else x.1 - x₂ := by
  by_cases hx : x.1 < a + b
  · rw [directSumPerm_apply_lt _ _ hx]
    by_cases h1 : x.1 < a <;> simp [rectPerm, Equiv.coe_fn_mk, h1, hx]
  · rw [directSumPerm_apply_ge _ _ (not_lt.1 hx)]
    have h1 : ¬ x.1 < a := by omega
    simp only [h1, hx, ↓reduceIte]
    have hbound := x.2
    by_cases h3 : x.1 < a + b + x₁
    · have h3' : x.1 - (a + b) < x₁ := by omega
      simp only [fatHookPerm, Equiv.coe_fn_mk, h3, h3', ↓reduceDIte, ↓reduceIte]; omega
    · by_cases h4 : x.1 < a + b + x₁ + x₂
      · have h3' : ¬ x.1 - (a + b) < x₁ := by omega
        have h4' : x.1 - (a + b) < x₁ + x₂ := by omega
        simp only [fatHookPerm, Equiv.coe_fn_mk, h3, h4, h3', h4', ↓reduceDIte, ↓reduceIte]; omega
      · by_cases h5 : x.1 < a + b + x₁ + x₂ + y₁
        · have h3' : ¬ x.1 - (a + b) < x₁ := by omega
          have h4' : ¬ x.1 - (a + b) < x₁ + x₂ := by omega
          have h5' : x.1 - (a + b) < x₁ + x₂ + y₁ := by omega
          simp only [fatHookPerm, Equiv.coe_fn_mk, h3, h4, h5, h3', h4', h5',
            ↓reduceDIte, ↓reduceIte]; omega
        · have h3' : ¬ x.1 - (a + b) < x₁ := by omega
          have h4' : ¬ x.1 - (a + b) < x₁ + x₂ := by omega
          have h5' : ¬ x.1 - (a + b) < x₁ + x₂ + y₁ := by omega
          simp only [fatHookPerm, Equiv.coe_fn_mk, h3, h4, h5, h3', h4', h5',
            ↓reduceDIte, ↓reduceIte]; omega

private lemma rectFatHook_val_lt_iff
    {a b x₁ x₂ y₁ y₂ c1 c2 c3 c4 c5 c6 u v p q : ℕ}
    (h12 : c1 ≤ c2) (h23 : c2 ≤ c3) (h34 : c3 ≤ c4) (h45 : c4 ≤ c5) (h56 : c5 ≤ c6)
    (hu : u < a + b + (x₁ + x₂ + y₁ + y₂)) (hv : v < a + b + (x₁ + x₂ + y₁ + y₂))
    (hp : p < c6) (hq : q < c6) (huv : u < v ↔ p < q)
    (hu1 : u < a ↔ p < c1) (hu2 : u < a + b ↔ p < c2)
    (hu3 : u < a + b + x₁ ↔ p < c3) (hu4 : u < a + b + x₁ + x₂ ↔ p < c4)
    (hu5 : u < a + b + x₁ + x₂ + y₁ ↔ p < c5)
    (hv1 : v < a ↔ q < c1) (hv2 : v < a + b ↔ q < c2)
    (hv3 : v < a + b + x₁ ↔ q < c3) (hv4 : v < a + b + x₁ + x₂ ↔ q < c4)
    (hv5 : v < a + b + x₁ + x₂ + y₁ ↔ q < c5)
    (_hd1 : c1 ≤ a) (hd2 : c2 - c1 ≤ b) (hd3 : c3 - c2 ≤ x₁)
    (hd4 : c4 - c3 ≤ x₂) (hd5 : c5 - c4 ≤ y₁) (hd6 : c6 - c5 ≤ y₂) :
    (if u < a then u + b
      else if u < a + b then u - a
      else if u < a + b + x₁ then u + y₁
      else if u < a + b + x₁ + x₂ then u + y₁ + y₂
      else if u < a + b + x₁ + x₂ + y₁ then u - (x₁ + x₂)
      else u - x₂) <
    (if v < a then v + b
      else if v < a + b then v - a
      else if v < a + b + x₁ then v + y₁
      else if v < a + b + x₁ + x₂ then v + y₁ + y₂
      else if v < a + b + x₁ + x₂ + y₁ then v - (x₁ + x₂)
      else v - x₂) ↔
    (if p < c1 then p + (c2 - c1)
      else if p < c2 then p - c1
      else if p < c3 then p + (c5 - c4)
      else if p < c4 then p + (c5 - c4) + (c6 - c5)
      else if p < c5 then p - (c3 - c2 + (c4 - c3))
      else p - (c4 - c3)) <
    (if q < c1 then q + (c2 - c1)
      else if q < c2 then q - c1
      else if q < c3 then q + (c5 - c4)
      else if q < c4 then q + (c5 - c4) + (c6 - c5)
      else if q < c5 then q - (c3 - c2 + (c4 - c3))
      else q - (c4 - c3)) := by
  have eu : ∀ (z r1 r2 r3 r4 r5 : ℕ),
      (u < a ↔ p < c1) →
      (if p < c1 then r1 else if p < c2 then r2 else if p < c3 then r3
        else if p < c4 then r4 else if p < c5 then r5 else z) =
      (if u < a then r1 else if u < a + b then r2 else if u < a + b + x₁ then r3
        else if u < a + b + x₁ + x₂ then r4 else if u < a + b + x₁ + x₂ + y₁ then r5 else z) := by
    intro z r1 r2 r3 r4 r5 _
    by_cases h1 : u < a
    · simp only [h1, hu1.1 h1, ↓reduceIte]
    · by_cases h2 : u < a + b
      · simp only [h1, (mt hu1.2 h1), h2, hu2.1 h2, ↓reduceIte]
      · by_cases h3 : u < a + b + x₁
        · simp only [h1, mt hu1.2 h1, h2, mt hu2.2 h2, h3, hu3.1 h3, ↓reduceIte]
        · by_cases h4 : u < a + b + x₁ + x₂
          · simp only [h1, mt hu1.2 h1, h2, mt hu2.2 h2, h3, mt hu3.2 h3, h4, hu4.1 h4, ↓reduceIte]
          · by_cases h5 : u < a + b + x₁ + x₂ + y₁
            · simp only [h1, mt hu1.2 h1, h2, mt hu2.2 h2, h3, mt hu3.2 h3, h4, mt hu4.2 h4,
                h5, hu5.1 h5, ↓reduceIte]
            · simp only [h1, mt hu1.2 h1, h2, mt hu2.2 h2, h3, mt hu3.2 h3, h4, mt hu4.2 h4,
                h5, mt hu5.2 h5, ↓reduceIte]
  have ev : ∀ (z r1 r2 r3 r4 r5 : ℕ),
      (if q < c1 then r1 else if q < c2 then r2 else if q < c3 then r3
        else if q < c4 then r4 else if q < c5 then r5 else z) =
      (if v < a then r1 else if v < a + b then r2 else if v < a + b + x₁ then r3
        else if v < a + b + x₁ + x₂ then r4 else if v < a + b + x₁ + x₂ + y₁ then r5 else z) := by
    intro z r1 r2 r3 r4 r5
    by_cases h1 : v < a
    · simp only [h1, hv1.1 h1, ↓reduceIte]
    · by_cases h2 : v < a + b
      · simp only [h1, mt hv1.2 h1, h2, hv2.1 h2, ↓reduceIte]
      · by_cases h3 : v < a + b + x₁
        · simp only [h1, mt hv1.2 h1, h2, mt hv2.2 h2, h3, hv3.1 h3, ↓reduceIte]
        · by_cases h4 : v < a + b + x₁ + x₂
          · simp only [h1, mt hv1.2 h1, h2, mt hv2.2 h2, h3, mt hv3.2 h3, h4, hv4.1 h4, ↓reduceIte]
          · by_cases h5 : v < a + b + x₁ + x₂ + y₁
            · simp only [h1, mt hv1.2 h1, h2, mt hv2.2 h2, h3, mt hv3.2 h3, h4, mt hv4.2 h4,
                h5, hv5.1 h5, ↓reduceIte]
            · simp only [h1, mt hv1.2 h1, h2, mt hv2.2 h2, h3, mt hv3.2 h3, h4, mt hv4.2 h4,
                h5, mt hv5.2 h5, ↓reduceIte]
  rw [eu _ _ _ _ _ _ hu1, ev]
  by_cases h1 : u < a
  · simp only [h1, ↓reduceIte]; split_ifs <;> omega
  · by_cases h2 : u < a + b
    · simp only [h1, h2, ↓reduceIte]; split_ifs <;> omega
    · by_cases h3 : u < a + b + x₁
      · simp only [h1, h2, h3, ↓reduceIte]; split_ifs <;> omega
      · by_cases h4 : u < a + b + x₁ + x₂
        · simp only [h1, h2, h3, h4, ↓reduceIte]; split_ifs <;> omega
        · by_cases h5 : u < a + b + x₁ + x₂ + y₁
          · simp only [h1, h2, h3, h4, h5, ↓reduceIte]; split_ifs <;> omega
          · simp only [h1, h2, h3, h4, h5, ↓reduceIte]; split_ifs <;> omega

private lemma containsPattern_rect_directSum_fatHook {a b x₁ x₂ y₁ y₂ k : ℕ}
    {v : Equiv.Perm (Fin k)}
    (hpat : ContainsPattern (directSumPerm (rectPerm a b) (fatHookPerm x₁ x₂ y₁ y₂)) v) :
    ∃ a' b' x₁' x₂' y₁' y₂' : ℕ,
      a' ≤ a ∧ b' ≤ b ∧ x₁' ≤ x₁ ∧ x₂' ≤ x₂ ∧ y₁' ≤ y₁ ∧ y₂' ≤ y₂ ∧
      ∃ hk : (a' + b') + (x₁' + x₂' + y₁' + y₂') = k,
        ∀ i j : Fin k, v i < v j ↔
          directSumPerm (rectPerm a' b') (fatHookPerm x₁' x₂' y₁' y₂')
            ⟨i.1, by omega⟩ <
          directSumPerm (rectPerm a' b') (fatHookPerm x₁' x₂' y₁' y₂')
            ⟨j.1, by omega⟩ := by
  obtain ⟨f, hf⟩ := hpat
  set c1 := (Finset.univ.filter fun x : Fin k => (f x).1 < a).card
  set c2 := (Finset.univ.filter fun x : Fin k => (f x).1 < a + b).card
  set c3 := (Finset.univ.filter fun x : Fin k => (f x).1 < a + b + x₁).card
  set c4 := (Finset.univ.filter fun x : Fin k => (f x).1 < a + b + x₁ + x₂).card
  set c5 := (Finset.univ.filter fun x : Fin k => (f x).1 < a + b + x₁ + x₂ + y₁).card
  set c6 := (Finset.univ.filter fun x : Fin k =>
    (f x).1 < (a + b) + (x₁ + x₂ + y₁ + y₂)).card
  have hc0 : (Finset.univ.filter fun x : Fin k => (f x).1 < 0).card = 0 := by simp
  have hc6 : c6 = k := by
    have : (Finset.univ.filter fun x : Fin k =>
        (f x).1 < (a + b) + (x₁ + x₂ + y₁ + y₂)) = Finset.univ := by
      ext x; simp
    change (Finset.univ.filter _).card = k; rw [this]; exact Finset.card_fin k
  have hmono_c : ∀ {M1 M2}, M1 ≤ M2 →
      (Finset.univ.filter fun x : Fin k => (f x).1 < M1).card ≤
      (Finset.univ.filter fun x : Fin k => (f x).1 < M2).card := fun h12 =>
    Finset.card_le_card fun x hx => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; omega
  have h12 : c1 ≤ c2 := hmono_c (by omega)
  have h23 : c2 ≤ c3 := hmono_c (by omega)
  have h34 : c3 ≤ c4 := hmono_c (by omega)
  have h45 : c4 ≤ c5 := hmono_c (by omega)
  have h56 : c5 ≤ c6 := hmono_c (by omega)
  have ha' : c1 ≤ a := by
    have := orderEmb_interval_card_le f (Nat.zero_le a); rw [hc0] at this; omega
  have hb' : c2 - c1 ≤ b := by
    have := orderEmb_interval_card_le f (show a ≤ a + b by omega); omega
  have hx1' : c3 - c2 ≤ x₁ := by
    have := orderEmb_interval_card_le f (show a + b ≤ a + b + x₁ by omega); omega
  have hx2' : c4 - c3 ≤ x₂ := by
    have := orderEmb_interval_card_le f (show a + b + x₁ ≤ a + b + x₁ + x₂ by omega); omega
  have hy1' : c5 - c4 ≤ y₁ := by
    have := orderEmb_interval_card_le f
      (show a + b + x₁ + x₂ ≤ a + b + x₁ + x₂ + y₁ by omega); omega
  have hy2' : c6 - c5 ≤ y₂ := by
    have := orderEmb_interval_card_le f
      (show a + b + x₁ + x₂ + y₁ ≤ (a + b) + (x₁ + x₂ + y₁ + y₂) by omega); omega
  refine ⟨c1, c2 - c1, c3 - c2, c4 - c3, c5 - c4, c6 - c5,
    ha', hb', hx1', hx2', hy1', hy2', by omega, fun i j => ?_⟩
  rw [hf i j]
  have hi1 := orderEmb_lt_iff_lt_card f a i
  have hi2 := orderEmb_lt_iff_lt_card f (a + b) i
  have hi3 := orderEmb_lt_iff_lt_card f (a + b + x₁) i
  have hi4 := orderEmb_lt_iff_lt_card f (a + b + x₁ + x₂) i
  have hi5 := orderEmb_lt_iff_lt_card f (a + b + x₁ + x₂ + y₁) i
  have hj1 := orderEmb_lt_iff_lt_card f a j
  have hj2 := orderEmb_lt_iff_lt_card f (a + b) j
  have hj3 := orderEmb_lt_iff_lt_card f (a + b + x₁) j
  have hj4 := orderEmb_lt_iff_lt_card f (a + b + x₁ + x₂) j
  have hj5 := orderEmb_lt_iff_lt_card f (a + b + x₁ + x₂ + y₁) j
  have hfi_lt : (f i).1 < (f j).1 ↔ i.1 < j.1 := f.lt_iff_lt
  have hfi := (f i).2; have hfj := (f j).2
  have hik := i.2; have hjk := j.2
  simp only [← Fin.val_fin_lt, directSum_rect_fatHook_val, Nat.add_sub_of_le h12,
    Nat.add_sub_of_le h23, Nat.add_sub_of_le h34, Nat.add_sub_of_le h45]
  exact rectFatHook_val_lt_iff h12 h23 h34 h45 h56 hfi hfj (hc6.symm ▸ hik) (hc6.symm ▸ hjk)
    hfi_lt hi1 hi2 hi3 hi4 hi5 hj1 hj2 hj3 hj4 hj5 ha' hb' hx1' hx2' hy1' hy2'

/-- Existence of a permutation `w₁₄` in `S₁₄` (`[4, 5, 6, 1, 2, 3, 9, 10, 13, 14, 7, 8, 11, 12]`
in one-line notation, realized as `directSumPerm (rectPerm 3 3) (fatHookPerm 2 2 2 2)`) that is not
multiplicity-free, while every pattern `v` in `S_k` with `k ≤ 13` contained in `w₁₄` is
multiplicity-free. Any forbidden-pattern basis for multiplicity-free permutations therefore
requires minimal patterns of length at least `14`. -/
theorem exists_minimal_non_multiplicityFree_14 :
    ∃ w : Equiv.Perm (Fin 14),
      ¬ MultiplicityFree w ∧
        ∀ (k : ℕ), k ≤ 13 → ∀ v : Equiv.Perm (Fin k),
          ContainsPattern w v → MultiplicityFree v := by
  refine ⟨directSumPerm (rectPerm 3 3) (fatHookPerm 2 2 2 2), ?_, ?_⟩
  · rw [multiplicityFree_rect_directSum_fatHook_iff]; omega
  · intro k hk v hpat
    obtain ⟨a', b', x₁', x₂', y₁', y₂', ha', hb', hx₁', hx₂', hy₁', hy₂', hkeq, hlt⟩ :=
      containsPattern_rect_directSum_fatHook hpat
    subst hkeq
    have hveq : v = directSumPerm (rectPerm a' b') (fatHookPerm x₁' x₂' y₁' y₂') :=
      perm_eq_of_lt_iff hlt
    rw [hveq, multiplicityFree_rect_directSum_fatHook_iff]
    omega

/-- Disproof of Conjecture 3 of Billey and Pawlowski (*J. Combin. Theory Ser. A* **127** (2014),
85--120; `arXiv:1304.7870v2`) and the OEIS A224287 conjecture: multiplicity-freeness of a
permutation is not characterized by multiplicity-freeness of its patterns of size at most `11`. -/
theorem oeis_a224287 :
    ¬ ∀ (n : ℕ) (w : Equiv.Perm (Fin n)),
      MultiplicityFree w ↔
        ∀ (k : ℕ), k ≤ 11 → ∀ v : Equiv.Perm (Fin k),
          ContainsPattern w v → MultiplicityFree v := by
  intro hall
  obtain ⟨w, hnot, hproper⟩ := exists_minimal_non_multiplicityFree_14
  exact hnot ((hall 14 w).2 fun k hk v hpat => hproper k (by omega) v hpat)

end OeisA224287

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a224287.main) :=
  OeisA224287.oeis_a224287
