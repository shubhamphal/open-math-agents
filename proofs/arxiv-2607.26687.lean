import OMAStatements.S_arxiv_2607_26687

namespace Arxiv260726687

open MeasureTheory Filter Set
open scoped Topology ENNReal BigOperators RealInnerProductSpace

universe u

/-! ## Problem definitions -/

/-- A nonempty finite symmetric completely looped `X`-decorated target graph. -/
structure Target (X : Type u) where
  sizePred : ℕ
  label : Fin (sizePred + 1) → Fin (sizePred + 1) → X
  symm : ∀ i j, label i j = label j i

/-- A finite simple undirected `X^*`-decorated test graph, with each edge oriented `e.1 < e.2`. -/
structure Test (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] where
  size : ℕ
  edges : Finset (Fin size × Fin size)
  ordered : ∀ e ∈ edges, e.1 < e.2
  label : Fin size × Fin size → X →L[ℝ] ℝ

section Defs

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Homomorphism density `t(F, G)` of an `X^*`-decorated test graph `F` in `G`. -/
noncomputable def density (F : Test X) (G : Target X) : ℝ :=
  (∑ φ : Fin F.size → Fin (G.sizePred + 1), ∏ e ∈ F.edges, F.label e (G.label (φ e.1) (φ e.2))) /
    ((G.sizePred + 1 : ℕ) : ℝ) ^ F.size

/-- Unnormalized `p`-th norm moment `‖G‖_p^p` of an `X`-decorated target graph `G`. -/
noncomputable def moment (p : ℝ) (G : Target X) : ℝ :=
  (∑ i, ∑ j, ‖G.label i j‖ ^ p) / ((G.sizePred + 1 : ℕ) : ℝ) ^ 2

/-- Homomorphism density `t(F, W)` of `F` in a measurable kernel `W : [0, 1]^2 → X`. -/
noncomputable def graphonDensity (F : Test X) (W : unitInterval × unitInterval → X) : ℝ :=
  ∫ x : Fin F.size → unitInterval, ∏ e ∈ F.edges, F.label e (W (x e.1, x e.2))

/-- An `X`-valued Bochner graphon in `⋂_{1 ≤ p < ∞} L^p([0, 1]^2; X)`. -/
def IsGraphon (W : unitInterval × unitInterval → X) : Prop := AEStronglyMeasurable W volume ∧
    (∀ᵐ z ∂volume, W z = W (z.2, z.1)) ∧
    ∀ p : ℝ, 1 ≤ p → MemLp W (ENNReal.ofReal p) volume

/-- The unbounded graphon representation property for a real Banach space `X` (Otsuka Def. 2.2). -/
def Represents (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] : Prop :=
  ∀ G : ℕ → Target X, (∀ p : ℝ, 1 ≤ p → ∃ C : ℝ, ∀ n, moment p (G n) ≤ C) →
    (∀ F : Test X, ∃ a : ℝ, Tendsto (fun n => density F (G n)) atTop (𝓝 a)) →
    ∃ W : unitInterval × unitInterval → X, IsGraphon W ∧
      ∀ F : Test X, Tendsto (fun n => density F (G n)) atTop (𝓝 (graphonDensity F W))

/-- Weak sequential completeness of a real normed space `X`. -/
def WeaklySeqComplete (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] : Prop :=
  ∀ x : ℕ → X, (∀ f : X →L[ℝ] ℝ, CauchySeq (fun n => f (x n))) →
    ∃ x₀ : X, ∀ f : X →L[ℝ] ℝ, Tendsto (fun n => f (x n)) atTop (𝓝 (f x₀))

/-- The Radon-Nikodym property for `X`, expressed via Riesz representability of bounded linear
operators `L^1([0, 1]) →L[ℝ] X` (Diestel-Uhl, Theorem III.1.5 and Corollary V.3.8). -/
def HasRNP (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] : Prop :=
  ∀ T : Lp ℝ 1 (volume : Measure unitInterval) →L[ℝ] X, ∃ g : unitInterval → X, MemLp g ⊤ volume ∧
      ∀ f : Lp ℝ 1 (volume : Measure unitInterval), T f = ∫ x, f x • g x

end Defs

/-! ## Section 1: Measure spaces on `[0, 1]`, moment bounds, and binary bit-interleaving -/

private abbrev UI : Type := unitInterval
private abbrev UI2 : Type := unitInterval × unitInterval
private noncomputable abbrev M1 : Measure UI := volume
private noncomputable abbrev M2 : Measure UI2 := volume
private abbrev H1 : Type := UI →₂[volume] ℝ
private abbrev H2 : Type := UI2 →₂[volume] ℝ
private abbrev B1 : Type := Lp ℝ 1 (volume : Measure UI)
private alias evF := Eventually.of_forall
private alias eTR := ENNReal.toReal_ofReal
private alias rnA := Real.norm_eq_abs
private alias fsL := Finset.sum_le_sum
private alias fsA := Finset.abs_sum_le_sum_abs
private alias mlL := mul_le_mul_of_nonneg_left
private alias mlR := mul_le_mul_of_nonneg_right
private alias iCA := integral_congr_ae
private alias tNU := tendsto_nhds_unique
private alias iCM := integral_const_mul
private alias iMC := integral_mul_const
private alias iFS := integral_finsetSum
private alias gFS := integrable_finsetSum
private alias tFS := tendsto_finsetSum
private alias iIC := integral_indicator_const
private alias cTL := ContinuousMap.coeFn_toLp
private alias lpM := Lp.aestronglyMeasurable
private alias iNS := real_inner_self_eq_norm_sq
private alias aIN := abs_real_inner_le_norm
private alias nII := norm_integral_le_integral_norm
private alias aII := abs_integral_le_integral_abs
private alias tDC := tendsto_integral_of_dominated_convergence
private alias t1D := tendsto_one_div_add_atTop_nhds_zero_nat
private alias m2S := memLp_two_iff_integrable_sq
private alias clC := ContinuousLinearMap.comp_apply
private alias mCl := Metric.mem_closure_iff
private alias mCS := Metric.cauchySeq_iff
private alias mTA := Metric.tendsto_atTop
private alias csC := cauchySeq_tendsto_of_complete
private alias dLR := div_le_div_of_nonneg_right
private alias lFA := le_of_forall_pos_le_add
private alias nSQ := nonneg_le_nonneg_of_sq_le_sq
private alias m1R := mul_le_of_le_one_right
private alias m1L := mul_le_of_le_one_left
private alias iNM := indicator_of_notMem
private alias iOM := indicator_of_mem
private alias fSS := Finset.sum_eq_single
private alias fSZ := Finset.sum_eq_zero
private alias mBU := measure_biUnion_finset
private alias mNT := measure_ne_top
private abbrev fProdE {m n : ℕ} : Fin m × Fin n ≃ Fin (m * n) := finProdFinEquiv

private lemma vol_UI (s : Set UI) (_hs : MeasurableSet s) :
    M1 s = volume ((Subtype.val : UI → ℝ) '' s) :=
  unitInterval.volume_apply

private lemma prob_1 : IsProbabilityMeasure M1 := inferInstance

private lemma vol_UI_sub {a b : ℝ} (ha : 0 ≤ a) (_hab : a ≤ b) (hb : b ≤ 1) :
    M1 {x : UI | a ≤ (x : ℝ) ∧ (x : ℝ) < b} = ENNReal.ofReal (b - a) := by
  rw [unitInterval.volume_apply]
  have himg : (Subtype.val : UI → ℝ) '' {x : UI | a ≤ (x : ℝ) ∧ (x : ℝ) < b} = Ico a b := by
    ext t
    simp only [mem_image, mem_ofPred, mem_Ico]
    exact ⟨fun ⟨_, hx, hxt⟩ ↦ hxt ▸ hx, fun ht ↦ ⟨⟨t, ha.trans ht.1, ht.2.le.trans hb⟩, ht, rfl⟩⟩
  rw [himg, Real.volume_Ico]

private lemma vol_pt (c : UI) : M1 {c} = 0 :=
  measure_singleton c

private lemma vol_UI_lt1 : M1 ({x : UI | (x : ℝ) < 1}ᶜ) = 0 := by
  have heq : ({x : UI | (x : ℝ) < 1}ᶜ : Set UI) = {(1 : UI)} := by
    ext x
    simp only [mem_compl_iff, mem_ofPred, not_lt, mem_singleton_iff, Subtype.ext_iff,
      Set.Icc.coe_one]
    exact ⟨fun h ↦ le_antisymm x.2.2 h, fun h ↦ h.ge⟩
  rw [heq, vol_pt]

private lemma prob_2 : IsProbabilityMeasure M2 := inferInstance

private lemma prob_pi (k : ℕ) : IsProbabilityMeasure (volume : Measure (Fin k → UI)) :=
  inferInstance

private lemma mp_swap2 : MeasurePreserving (Prod.swap : UI2 → UI2) volume volume :=
  Measure.measurePreserving_swap

private lemma mp_eval {k : ℕ} (a : Fin k) :
    MeasurePreserving (fun x : Fin k → UI ↦ x a) volume volume :=
  measurePreserving_eval (fun _ : Fin k ↦ M1) a

private lemma mp_pair {k : ℕ} {a b : Fin k} (hab : a ≠ b) :
    MeasurePreserving (fun x : Fin k → UI ↦ (x a, x b)) volume volume := by
  refine ⟨(measurable_pi_apply a).prodMk (measurable_pi_apply b), ?_⟩
  symm; refine Measure.prod_eq fun s t hs ht ↦ ?_
  rw [Measure.map_apply ((measurable_pi_apply a).prodMk (measurable_pi_apply b)) (hs.prod ht)]
  classical
  let fSet : Fin k → Set UI := fun i ↦ if i = a then s else if i = b then t else univ
  have hpre : (fun x : Fin k → UI ↦ (x a, x b)) ⁻¹' (s ×ˢ t) = univ.pi fSet := by
    ext x
    simp only [mem_preimage, mem_prod, mem_univ_pi, fSet]; constructor
    · rintro ⟨hsa, htb⟩ i; split_ifs with hia hib
      · rwa [hia]
      · rwa [hib]
      · exact mem_univ _
    · intro h; have ha := h a; have hb := h b; simp only [↓reduceIte, if_neg hab.symm] at ha hb
      exact ⟨ha, hb⟩
  rw [hpre]; change (Measure.pi fun _ : Fin k ↦ M1) (univ.pi fSet) = _
  rw [Measure.pi_pi, Finset.prod_eq_mul a b hab]
  · simp [fSet, if_neg hab.symm]
  · rintro c _ ⟨hca, hcb⟩; simp [fSet, if_neg hca, if_neg hcb, measure_univ]
  · exact fun h ↦ (h (Finset.mem_univ a)).elim
  · exact fun h ↦ (h (Finset.mem_univ b)).elim

private lemma fprod_le {ι : Type*} {s : Finset ι} {f g : ι → ℝ}
    (h0 : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]; have hfa := h0 a (Finset.mem_insert_self a s)
    have hga := hfa.trans (hfg a (Finset.mem_insert_self a s))
    have hps : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi)
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi))) hps hga

/-- Elementary AM-GM moment bound on a nonempty finite set. -/
private lemma prod_mp {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (u : ι → ℝ)
    (hu : ∀ i ∈ s, 0 ≤ u i) :
    ∏ i ∈ s, u i ≤ (∑ i ∈ s, u i ^ s.card) / (s.card : ℝ) := by
  have hcard_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
  have hw : ∀ i ∈ s, (0 : ℝ) ≤ (s.card : ℝ)⁻¹ := fun _ _ ↦ by positivity
  have hsum : ∑ _i ∈ s, (s.card : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcard_pos.ne']
  have hgm := Real.geom_mean_le_arith_mean_weighted s (fun _ ↦ (s.card : ℝ)⁻¹)
    (fun i ↦ u i ^ s.card) hw hsum (fun i hi ↦ pow_nonneg (hu i hi) _)
  have hlhs : ∏ i ∈ s, (u i ^ s.card) ^ (s.card : ℝ)⁻¹ = ∏ i ∈ s, u i := by
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [← Real.rpow_natCast (u i) s.card, ← Real.rpow_mul (hu i hi),
      mul_inv_cancel₀ hcard_pos.ne', Real.rpow_one]
  rw [hlhs, ← Finset.mul_sum, inv_mul_eq_div] at hgm; exact hgm

/-- Finite Jensen inequality for `t ↦ t ^ p` (`p ≥ 1`). -/
private lemma fin_jen {ι : Type*} (s : Finset ι) (w a : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hsum : ∑ i ∈ s, w i = 1) (ha : ∀ i ∈ s, 0 ≤ a i)
    {p : ℝ} (hp : 1 ≤ p) :
    (∑ i ∈ s, w i * a i) ^ p ≤ ∑ i ∈ s, w i * a i ^ p :=
  (convexOn_rpow hp).map_sum_le hw hsum ha

private lemma rpow_le1 {x p q : ℝ} (hx : 0 ≤ x) (hp : 0 ≤ p) (hpq : p ≤ q) :
    x ^ p ≤ 1 + x ^ q := by
  by_cases hx1 : x ≤ 1
  · linarith [Real.rpow_le_one hx hx1 hp, Real.rpow_nonneg hx q]
  · linarith [Real.rpow_le_rpow_of_exponent_le (le_of_not_ge hx1) hpq]

/-- Binary digit `k` of `x ∈ [0, 1]`. -/
private noncomputable def bBit (k : ℕ) (x : UI) : ℕ := ⌊(2 : ℝ) ^ (k + 1) * (x : ℝ)⌋₊ % 2

private lemma m_natFl {α : Type*} [MeasurableSpace α] {f : α → ℝ}
    (hf : Measurable f) (h0 : ∀ a, 0 ≤ f a) : Measurable (fun a ↦ ⌊f a⌋₊) :=
  measurable_to_countable' fun n ↦ by
    have : (fun a ↦ ⌊f a⌋₊) ⁻¹' {n} = f ⁻¹' Ico (n : ℝ) ((n : ℝ) + 1) := by
      ext a; exact Nat.floor_eq_iff (h0 a)
    rw [this]; exact measurableSet_Ico.preimage hf

private lemma m_bBit (k : ℕ) : Measurable (bBit k) := by
  have hfl : Measurable (fun x : UI ↦ ⌊(2 : ℝ) ^ (k + 1) * (x : ℝ)⌋₊) := by
    refine measurable_to_countable' fun n ↦ ?_
    have hpre : (fun x : UI ↦ ⌊(2 : ℝ) ^ (k + 1) * (x : ℝ)⌋₊) ⁻¹' {n} =
        (fun x : UI ↦ (2 : ℝ) ^ (k + 1) * (x : ℝ)) ⁻¹' Ico (n : ℝ) ((n : ℝ) + 1) := by
      ext x
      exact Nat.floor_eq_iff (mul_nonneg (by positivity) x.2.1)
    rw [hpre]; exact measurableSet_Ico.preimage (measurable_const.mul measurable_subtype_coe)
  exact (measurable_from_nat (f := fun n : ℕ ↦ n % 2)).comp hfl

private lemma bBit_le1 (k : ℕ) (x : UI) : bBit k x ≤ 1 := by
  unfold bBit; omega

private lemma sum_2pow :
    Summable (fun k : ℕ ↦ (1 : ℝ) / (2 : ℝ) ^ (k + 1)) := by
  refine ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)).mul_left (1 / 2 : ℝ)).congr fun k ↦ ?_
  simp [pow_succ', div_eq_mul_inv, mul_comm]

private lemma tsum_2pow :
    (∑' k : ℕ, (1 : ℝ) / (2 : ℝ) ^ (k + 1)) = 1 := by
  have h1 : (fun k : ℕ ↦ (1 : ℝ) / (2 : ℝ) ^ (k + 1)) =
      fun k : ℕ ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k := by
    ext k; simp [pow_succ', div_eq_mul_inv, mul_comm]
  rw [h1, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num

private lemma sum_bit (d : ℕ → ℕ) (hd : ∀ k, d k ≤ 1) :
    Summable (fun k : ℕ ↦ (d k : ℝ) / (2 : ℝ) ^ (k + 1)) :=
  Summable.of_nonneg_of_le (fun _ ↦ by positivity)
    (fun k ↦ dLR (Nat.cast_le.mpr (hd k) |>.trans (by norm_num))
      (by positivity))
    sum_2pow

private lemma tsum_bit (d : ℕ → ℕ) (hd : ∀ k, d k ≤ 1) :
    (∑' k : ℕ, (d k : ℝ) / (2 : ℝ) ^ (k + 1)) ∈ Icc (0 : ℝ) 1 := by
  refine ⟨tsum_nonneg fun _ ↦ by positivity, ?_⟩
  calc
    (∑' k : ℕ, (d k : ℝ) / (2 : ℝ) ^ (k + 1)) ≤ ∑' k : ℕ, (1 : ℝ) / (2 : ℝ) ^ (k + 1) :=
      (sum_bit d hd).tsum_le_tsum (fun k ↦ dLR
          ((Nat.cast_le.mpr (hd k)).trans (by norm_num)) (by positivity))
        sum_2pow
    _ = 1 := tsum_2pow

private lemma tail_bit (d : ℕ → ℕ) (hd : ∀ k, d k ≤ 1) (hprop : ∀ K, ∃ k, K ≤ k ∧ d k = 0) (N : ℕ) :
    (∑' j : ℕ, (d (N + j) : ℝ) / (2 : ℝ) ^ (j + 1)) < (1 : ℝ) := by
  obtain ⟨k, hNk, hdk⟩ := hprop N; set j₀ : ℕ := k - N
  have hj₀ : N + j₀ = k := by omega
  have hs1 := sum_bit (fun j ↦ d (N + j)) (fun j ↦ hd (N + j))
  have hle : ∀ j, (d (N + j) : ℝ) / (2 : ℝ) ^ (j + 1) ≤ (1 : ℝ) / (2 : ℝ) ^ (j + 1) :=
    fun j ↦ dLR
      ((Nat.cast_le.mpr (hd (N + j))).trans (by norm_num)) (by positivity)
  have hlt : (d (N + j₀) : ℝ) / (2 : ℝ) ^ (j₀ + 1) < (1 : ℝ) / (2 : ℝ) ^ (j₀ + 1) := by
    rw [hj₀, hdk, Nat.cast_zero, zero_div]; positivity
  exact (hs1.tsum_lt_tsum hle hlt sum_2pow).trans_eq tsum_2pow

private noncomputable def bDec (d : ℕ → ℕ) : UI :=
  ⟨∑' k : ℕ, ((d k % 2 : ℕ) : ℝ) / (2 : ℝ) ^ (k + 1),
    tsum_bit (fun k ↦ d k % 2) (fun _ ↦ by omega)⟩

private lemma m_bDec {α : Type*} [MeasurableSpace α] {d : ℕ → α → ℕ}
    (hd : ∀ k, Measurable (d k)) :
    Measurable (fun a ↦ bDec (fun k ↦ d k a)) := by
  refine Measurable.subtype_mk ?_
  have hterm : ∀ k : ℕ, Measurable (fun a : α ↦ ((d k a % 2 : ℕ) : ℝ) / (2 : ℝ) ^ (k + 1)) :=
    fun k ↦ (measurable_from_nat.comp
      ((measurable_from_nat (f := fun n : ℕ ↦ n % 2)).comp (hd k))).div_const _
  have htend : ∀ a : α, Tendsto
      (fun N ↦ ∑ k ∈ Finset.range N, ((d k a % 2 : ℕ) : ℝ) / (2 : ℝ) ^ (k + 1))
      atTop (𝓝 (∑' k : ℕ, ((d k a % 2 : ℕ) : ℝ) / (2 : ℝ) ^ (k + 1))) :=
    fun a ↦ (sum_bit (fun k ↦ d k a % 2) (fun _ ↦ by omega)).hasSum.tendsto_sum_nat
  exact measurable_of_tendsto_metrizable
    (fun N ↦ Finset.measurable_sum (Finset.range N) fun k _ ↦ hterm k) (tendsto_pi_nhds.mpr htend)

private lemma fl_2pow (x : UI) (N : ℕ) : (⌊(2 : ℝ) ^ N * (x : ℝ)⌋₊ : ℝ) =
      (2 : ℝ) ^ N * ∑ k ∈ Finset.range N, (bBit k x : ℝ) / (2 : ℝ) ^ (k + 1) +
        (if (x : ℝ) = 1 then (2 : ℝ) ^ N else 0) := by
  have hx0 : (0 : ℝ) ≤ (x : ℝ) := x.2.1
  by_cases hx1 : (x : ℝ) = 1
  · have hbit0 : ∀ k, bBit k x = 0 := by
      intro k; simp only [bBit, hx1, mul_one]
      have hfl : ⌊(2 : ℝ) ^ (k + 1)⌋₊ = 2 ^ (k + 1) := by
        exact_mod_cast Nat.floor_natCast (2 ^ (k + 1))
      rw [hfl, pow_succ, Nat.mul_mod_left]
    simp only [hbit0, Nat.cast_zero, zero_div, Finset.sum_const_zero, mul_zero,
      zero_add, hx1, mul_one, ↓reduceIte]
    have hfl : ⌊(2 : ℝ) ^ N⌋₊ = 2 ^ N := by exact_mod_cast Nat.floor_natCast (2 ^ N)
    simp [hfl]
  · simp only [if_neg hx1, add_zero]; have hxlt : (x : ℝ) < 1 := lt_of_le_of_ne x.2.2 hx1
    induction N with
    | zero =>
      simp only [pow_zero, one_mul, Finset.range_zero, Finset.sum_empty, mul_zero, Nat.cast_eq_zero]
      exact Nat.floor_eq_zero.mpr hxlt
    | succ m ih =>
      set q := ⌊(2 : ℝ) ^ (m + 1) * (x : ℝ)⌋₊
      have hnn1 : 0 ≤ (2 : ℝ) ^ (m + 1) * (x : ℝ) := mul_nonneg (by positivity) hx0
      have hnn0 : 0 ≤ (2 : ℝ) ^ m * (x : ℝ) := mul_nonneg (by positivity) hx0
      have hdiv : q = 2 * (q / 2) + q % 2 := by omega
      have hq2 : q / 2 = ⌊(2 : ℝ) ^ m * (x : ℝ)⌋₊ := by
        symm; refine (Nat.floor_eq_iff hnn0).mpr ⟨?_, ?_⟩
        · have h1 : (q : ℝ) ≤ (2 : ℝ) ^ (m + 1) * (x : ℝ) := Nat.floor_le hnn1
          have h2 : (2 : ℝ) * ((q / 2 : ℕ) : ℝ) ≤ (q : ℝ) := by
            exact_mod_cast (by omega : 2 * (q / 2) ≤ q)
          rw [pow_succ'] at h1; linarith
        · have h1 : (2 : ℝ) ^ (m + 1) * (x : ℝ) < (q : ℝ) + 1 := Nat.lt_floor_add_one _
          have h2 : (q : ℝ) + 1 ≤ (2 : ℝ) * (((q / 2 : ℕ) : ℝ) + 1) := by
            exact_mod_cast (by omega : q + 1 ≤ 2 * (q / 2 + 1))
          rw [pow_succ'] at h1; linarith
      have hq_cast : (q : ℝ) = 2 * (⌊(2 : ℝ) ^ m * (x : ℝ)⌋₊ : ℝ) + (bBit m x : ℝ) := by
        have : q = 2 * ⌊(2 : ℝ) ^ m * (x : ℝ)⌋₊ + bBit m x := by simpa [hq2, bBit, q] using hdiv
        exact_mod_cast this
      rw [hq_cast, ih, Finset.sum_range_succ, mul_add, pow_succ',
        mul_div_cancel₀ _ (by positivity)]
      ring

private lemma bB_ts {x : UI} (hx : (x : ℝ) < 1) :
    (∑' k : ℕ, (bBit k x : ℝ) / (2 : ℝ) ^ (k + 1)) = (x : ℝ) := by
  refine (sum_bit (fun k ↦ bBit k x) (fun k ↦ bBit_le1 k x)).hasSum.unique ?_
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun _ ↦ by positivity)]
  have hdist : ∀ N : ℕ,
      |(∑ k ∈ Finset.range N, (bBit k x : ℝ) / (2 : ℝ) ^ (k + 1)) - (x : ℝ)| ≤
        (1 / 2 : ℝ) ^ N := by
    intro N
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
    have hfl := fl_2pow x N; rw [if_neg hx.ne, add_zero] at hfl
    have hlo : (⌊(2 : ℝ) ^ N * (x : ℝ)⌋₊ : ℝ) ≤ (2 : ℝ) ^ N * (x : ℝ) :=
      Nat.floor_le (mul_nonneg h2pos.le x.2.1)
    have hhi : (2 : ℝ) ^ N * (x : ℝ) < (⌊(2 : ℝ) ^ N * (x : ℝ)⌋₊ : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    rw [hfl] at hlo hhi
    have hinv : (1 / 2 : ℝ) ^ N = (1 : ℝ) / (2 : ℝ) ^ N := one_div_pow (2 : ℝ) N; rw [hinv, abs_le]
    refine ⟨?_, ?_⟩
    · rw [← neg_div, div_le_iff₀ h2pos]; linarith
    · rw [le_div_iff₀ h2pos]; linarith
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero_norm' (evF fun N ↦ ?_)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
  simpa [rnA] using hdist N

private lemma bB_pr {x : UI} (hx : (x : ℝ) < 1) :
    ∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧ bBit k x = 0 := by
  intro K; by_contra hall
  have h1 : ∀ j : ℕ, bBit (K + j) x = 1 := by
    intro j; have hne : bBit (K + j) x ≠ 0 := fun h0 ↦ hall ⟨K + j, Nat.le_add_right K j, h0⟩
    have hle := bBit_le1 (K + j) x; omega
  have hs := sum_bit (fun k ↦ bBit k x) (fun k ↦ bBit_le1 k x)
  have hsplit : (x : ℝ) = (∑ k ∈ Finset.range K, (bBit k x : ℝ) / (2 : ℝ) ^ (k + 1)) +
      ∑' j : ℕ, (bBit (j + K) x : ℝ) / (2 : ℝ) ^ (j + K + 1) := by
    rw [← bB_ts hx]; exact (hs.sum_add_tsum_nat_add K).symm
  have htail : (∑' j : ℕ, (bBit (j + K) x : ℝ) / (2 : ℝ) ^ (j + K + 1)) =
      (1 : ℝ) / (2 : ℝ) ^ K := by
    have hfn : (fun j : ℕ ↦ (bBit (j + K) x : ℝ) / (2 : ℝ) ^ (j + K + 1)) =
        fun j : ℕ ↦ ((1 : ℝ) / (2 : ℝ) ^ K) * ((1 : ℝ) / (2 : ℝ) ^ (j + 1)) := by
      ext j
      rw [Nat.add_comm j K, h1 j, Nat.cast_one]
      have hp : (2 : ℝ) ^ (K + j + 1) = (2 : ℝ) ^ K * (2 : ℝ) ^ (j + 1) := by
        rw [← pow_add, show K + (j + 1) = K + j + 1 by omega]
      rw [hp, div_mul_div_comm, one_mul]
    rw [hfn, tsum_mul_left, tsum_2pow, mul_one]
  rw [htail] at hsplit; have hfl := fl_2pow x K; rw [if_neg hx.ne, add_zero] at hfl
  have hhi : (2 : ℝ) ^ K * (x : ℝ) < (⌊(2 : ℝ) ^ K * (x : ℝ)⌋₊ : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ K := by positivity
  have heq : (2 : ℝ) ^ K * (x : ℝ) = (⌊(2 : ℝ) ^ K * (x : ℝ)⌋₊ : ℝ) + 1 := by
    calc (2 : ℝ) ^ K * (x : ℝ) = (2 : ℝ) ^ K * ∑ k ∈ Finset.range K, (bBit k x : ℝ) / (2 : ℝ) ^ (k +
      1) + (2 : ℝ) ^ K * ((1 : ℝ) / (2 : ℝ) ^ K) := by rw [hsplit, mul_add]
      _ = (⌊(2 : ℝ) ^ K * (x : ℝ)⌋₊ : ℝ) + 1 := by rw [hfl, mul_one_div_cancel h2pos.ne']
  linarith

private lemma bB_dec {d : ℕ → ℕ} (hd : ∀ k, d k ≤ 1)
    (hprop : ∀ K, ∃ k, K ≤ k ∧ d k = 0) (k : ℕ) :
    bBit k (bDec d) = d k := by
  have hmod : ∀ j, d j % 2 = d j := fun j ↦ Nat.mod_eq_of_lt (by have := hd j; omega)
  have hval : ((bDec d : UI) : ℝ) = ∑' j : ℕ, (d j : ℝ) / (2 : ℝ) ^ (j + 1) := by simp [bDec, hmod]
  have hs := sum_bit d hd
  have hsplit : ((bDec d : UI) : ℝ) =
      (∑ j ∈ Finset.range (k + 1), (d j : ℝ) / (2 : ℝ) ^ (j + 1)) +
        ∑' j : ℕ, (d (j + (k + 1)) : ℝ) / (2 : ℝ) ^ (j + (k + 1) + 1) := by
    rw [hval]; exact (hs.sum_add_tsum_nat_add (k + 1)).symm
  set M : ℕ := ∑ j ∈ Finset.range (k + 1), d j * 2 ^ (k - j)
  have hsum_eq :
      (2 : ℝ) ^ (k + 1) * (∑ j ∈ Finset.range (k + 1), (d j : ℝ) / (2 : ℝ) ^ (j + 1)) =
        (M : ℝ) := by
    simp only [M, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    have hp : (2 : ℝ) ^ (k + 1) = (2 : ℝ) ^ (j + 1) * (2 : ℝ) ^ (k - j) := by
      rw [← pow_add]; congr 1; omega
    rw [hp]; field_simp
  set rem : ℝ :=
    (2 : ℝ) ^ (k + 1) * ∑' j : ℕ, (d (j + (k + 1)) : ℝ) / (2 : ℝ) ^ (j + (k + 1) + 1)
  have hrem_eq : rem = ∑' j : ℕ, (d (k + 1 + j) : ℝ) / (2 : ℝ) ^ (j + 1) := by
    simp only [rem, ← tsum_mul_left]; congr 1; ext j
    rw [Nat.add_comm j (k + 1)]
    have hp : (2 : ℝ) ^ (k + 1 + j + 1) = (2 : ℝ) ^ (k + 1) * (2 : ℝ) ^ (j + 1) := by
      rw [← pow_add, Nat.add_assoc]
    rw [hp]; field_simp
  have hrem0 : 0 ≤ rem := by rw [hrem_eq]; exact tsum_nonneg fun _ ↦ by positivity
  have hrem1 : rem < 1 := by rw [hrem_eq]; exact tail_bit d hd hprop (k + 1)
  have hfl : ⌊(2 : ℝ) ^ (k + 1) * ((bDec d : UI) : ℝ)⌋₊ = M := by
    have hexp : (2 : ℝ) ^ (k + 1) * ((bDec d : UI) : ℝ) = (M : ℝ) + rem := by
      rw [hsplit, mul_add, hsum_eq]
    rw [hexp]; have hM0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
    exact (Nat.floor_eq_iff (by linarith)).mpr ⟨by linarith, by linarith⟩
  have hMmod : M % 2 = d k := by
    simp only [M, Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one]
    have hdvd : 2 ∣ ∑ j ∈ Finset.range k, d j * 2 ^ (k - j) := by
      refine Finset.dvd_sum fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      have hk : k - j = (k - j - 1) + 1 := by omega
      rw [hk, pow_succ]; exact ⟨d j * 2 ^ (k - j - 1), by ring⟩
    obtain ⟨t, ht⟩ := hdvd; rw [ht]; have := hd k; omega
  simp only [bBit, hfl, hMmod]

private lemma bD_lt1 {d : ℕ → ℕ} (hd : ∀ k, d k ≤ 1)
    (hprop : ∀ K, ∃ k, K ≤ k ∧ d k = 0) :
    ((bDec d : UI) : ℝ) < 1 := by
  have hmod : ∀ j, d j % 2 = d j := fun j ↦ Nat.mod_eq_of_lt (by have := hd j; omega)
  simpa [bDec, hmod] using tail_bit d hd hprop 0

/-- Binary bit-splitting map `UI → UI × UI`. -/
private noncomputable def bSpl (x : UI) : UI2 :=
  (bDec (fun k ↦ bBit (2 * k) x), bDec (fun k ↦ bBit (2 * k + 1) x))

/-- Binary bit-merging map `UI × UI → UI`. -/
private noncomputable def bMrg (z : UI2) : UI :=
  bDec (fun m ↦ if m % 2 = 0 then bBit (m / 2) z.1 else bBit (m / 2) z.2)

private lemma m_bSpl : Measurable bSpl := (m_bDec fun k ↦ m_bBit (2 * k)).prodMk
    (m_bDec fun k ↦ m_bBit (2 * k + 1))

private lemma m_bMrg : Measurable bMrg := by
  refine m_bDec fun m ↦ ?_
  by_cases hm : m % 2 = 0
  · simp only [if_pos hm]; exact (m_bBit (m / 2)).comp measurable_fst
  · simp only [if_neg hm]; exact (m_bBit (m / 2)).comp measurable_snd

/-- Standard dyadic half-open cell `[m / 2^N, (m + 1) / 2^N)` inside `UI`. -/
private def dyCell (N m : ℕ) : Set UI :=
  {x : UI | (m : ℝ) / (2 : ℝ) ^ N ≤ (x : ℝ) ∧ (x : ℝ) < ((m + 1 : ℕ) : ℝ) / (2 : ℝ) ^ N}

private lemma ms_dyCell (N m : ℕ) : MeasurableSet (dyCell N m) :=
  (measurableSet_Ici.preimage measurable_subtype_coe).inter
    (measurableSet_Iio.preimage measurable_subtype_coe)

private lemma dj_dyCell (N : ℕ) {m₁ m₂ : ℕ} (hne : m₁ ≠ m₂) :
    Disjoint (dyCell N m₁) (dyCell N m₂) := by
  rw [disjoint_left]; intro x hx1 hx2
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · linarith [hx1.2, hx2.1,
      show ((m₁ + 1 : ℕ) : ℝ) / (2 : ℝ) ^ N ≤ (m₂ : ℝ) / (2 : ℝ) ^ N from
        dLR (Nat.cast_le.mpr hlt) h2pos.le]
  · linarith [hx2.2, hx1.1,
      show ((m₂ + 1 : ℕ) : ℝ) / (2 : ℝ) ^ N ≤ (m₁ : ℝ) / (2 : ℝ) ^ N from
        dLR (Nat.cast_le.mpr hlt) h2pos.le]

private lemma dy_slt (N : ℕ) (b : ℕ → ℕ) (hb : ∀ k < N, b k ≤ 1) :
    ∑ k ∈ Finset.range N, b k * 2 ^ (N - 1 - k) < 2 ^ N := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, show n + 1 - 1 - n = 0 by omega, pow_zero, mul_one]
    have hprev : ∑ k ∈ Finset.range n, b k * 2 ^ (n + 1 - 1 - k) =
        2 * ∑ k ∈ Finset.range n, b k * 2 ^ (n - 1 - k) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      rw [show n + 1 - 1 - k = (n - 1 - k) + 1 by omega, pow_succ]; ring
    rw [hprev, pow_succ]; have h1 := ih (fun k hk ↦ hb k (by omega)); have h2 := hb n (by omega)
    omega

/-- Dyadic cylinder `{x < 1 ∧ ∀ k < N, bBit k x = b k}` equals `dyCell N m` with measure
`2^{-N}`. -/
private lemma dy_cell_eq (N : ℕ) (b : ℕ → ℕ) (hb : ∀ k < N, b k ≤ 1) :
    let m : ℕ := ∑ k ∈ Finset.range N, b k * 2 ^ (N - 1 - k)
    {x : UI | (x : ℝ) < 1 ∧ ∀ k < N, bBit k x = b k} = dyCell N m ∧
    M1 {x : UI | (x : ℝ) < 1 ∧ ∀ k < N, bBit k x = b k} =
      ENNReal.ofReal ((1 : ℝ) / (2 : ℝ) ^ N) := by
  intro m; have hm_lt : m < 2 ^ N := dy_slt N b hb
  have hsum_m :
      (2 : ℝ) ^ N * (∑ k ∈ Finset.range N, (b k : ℝ) / (2 : ℝ) ^ (k + 1)) = (m : ℝ) := by
    simp only [m, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    have hp : (2 : ℝ) ^ N = (2 : ℝ) ^ (k + 1) * (2 : ℝ) ^ (N - 1 - k) := by
      rw [← pow_add]; congr 1; omega
    rw [hp]; field_simp
  have hset : {x : UI | (x : ℝ) < 1 ∧ ∀ k < N, bBit k x = b k} = dyCell N m := by
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
    ext x
    have hx0 : (0 : ℝ) ≤ (x : ℝ) := x.2.1; simp only [dyCell, mem_ofPred]; constructor
    · rintro ⟨hx1, hbx⟩; have hfl := fl_2pow x N
      rw [if_neg hx1.ne, add_zero,
        Finset.sum_congr rfl (fun k hk ↦ by rw [hbx k (Finset.mem_range.mp hk)]),
        hsum_m] at hfl
      have hlo : (m : ℝ) ≤ (2 : ℝ) ^ N * (x : ℝ) :=
        hfl ▸ Nat.floor_le (mul_nonneg h2pos.le hx0)
      have hhi : (2 : ℝ) ^ N * (x : ℝ) < (m : ℝ) + 1 := hfl ▸ Nat.lt_floor_add_one _
      exact ⟨(div_le_iff₀ h2pos).mpr (by linarith),
        (lt_div_iff₀ h2pos).mpr (by push_cast; linarith)⟩
    · rintro ⟨hlo, hhi⟩
      have hx1 : (x : ℝ) < 1 := lt_of_lt_of_le hhi
        ((div_le_one h2pos).mpr (by exact_mod_cast (by omega : m + 1 ≤ 2 ^ N)))
      refine ⟨hx1, ?_⟩
      have hfl_eq : ⌊(2 : ℝ) ^ N * (x : ℝ)⌋₊ = m := by
        refine (Nat.floor_eq_iff (mul_nonneg h2pos.le hx0)).mpr ⟨?_, ?_⟩
        · linarith [(div_le_iff₀ h2pos).mp hlo]
        · have := (lt_div_iff₀ h2pos).mp hhi; push_cast at this; linarith
      have hsum_eq : ∑ k ∈ Finset.range N, bBit k x * 2 ^ (N - 1 - k) = m := by
        have hfl := fl_2pow x N; rw [if_neg hx1.ne, add_zero, hfl_eq] at hfl
        have hcast : ((∑ k ∈ Finset.range N, bBit k x * 2 ^ (N - 1 - k) : ℕ) : ℝ) =
            (2 : ℝ) ^ N * ∑ k ∈ Finset.range N, (bBit k x : ℝ) / (2 : ℝ) ^ (k + 1) := by
          simp only [Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          rw [Finset.mem_range] at hk
          have hp : (2 : ℝ) ^ N = (2 : ℝ) ^ (k + 1) * (2 : ℝ) ^ (N - 1 - k) := by
            rw [← pow_add]; congr 1; omega
          rw [hp]; field_simp
        exact_mod_cast hcast.trans hfl.symm
      have huniq : ∀ (n : ℕ) (u v : ℕ → ℕ), (∀ k < n, u k ≤ 1) → (∀ k < n, v k ≤ 1) →
          ∑ k ∈ Finset.range n, u k * 2 ^ (n - 1 - k) =
            ∑ k ∈ Finset.range n, v k * 2 ^ (n - 1 - k) →
          ∀ k < n, u k = v k := by
        intro n
        induction n with
        | zero => intro _ _ _ _ _ _ hk; omega
        | succ n' ihn =>
          intro u v hu hv heq
          have hsp : ∀ w : ℕ → ℕ,
              ∑ k ∈ Finset.range (n' + 1), w k * 2 ^ (n' + 1 - 1 - k) =
                2 * (∑ k ∈ Finset.range n', w k * 2 ^ (n' - 1 - k)) + w n' := by
            intro w
            rw [Finset.sum_range_succ, show n' + 1 - 1 - n' = 0 by omega, pow_zero, mul_one,
              Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            rw [Finset.mem_range] at hk
            rw [show n' + 1 - 1 - k = (n' - 1 - k) + 1 by omega, pow_succ]; ring
          rw [hsp u, hsp v] at heq; have hun := hu n' (by omega); have hvn := hv n' (by omega)
          have hinit := ihn u v (fun k hk ↦ hu k (by omega))
            (fun k hk ↦ hv k (by omega)) (by omega)
          intro k hk; rcases eq_or_lt_of_le (by omega : k ≤ n') with rfl | hlt
          · omega
          · exact hinit k hlt
      exact huniq N (fun k ↦ bBit k x) b (fun k _ ↦ bBit_le1 k x) hb hsum_eq
  refine ⟨hset, ?_⟩
  rw [hset, dyCell, vol_UI_sub (by positivity)
    (dLR (by exact_mod_cast Nat.le_succ m) (by positivity))
    ((div_le_one (by positivity)).mpr (by exact_mod_cast (by omega : m + 1 ≤ 2 ^ N)))]
  congr 1; push_cast; ring

private lemma meas_UI_dy (μ : Measure UI) [IsProbabilityMeasure μ]
    (hdy : ∀ (N m : ℕ), m < 2 ^ N → μ (dyCell N m) = ENNReal.ofReal ((1 : ℝ) / (2 : ℝ) ^ N)) :
    μ = volume := by
  have hpre : ∀ (N k : ℕ), k ≤ 2 ^ N →
      μ {x : UI | (x : ℝ) < (k : ℝ) / (2 : ℝ) ^ N} = ENNReal.ofReal ((k : ℝ) / (2 : ℝ) ^ N) := by
    intro N k hk
    have h2 : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
    have hu : {x : UI | (x : ℝ) < (k : ℝ) / (2 : ℝ) ^ N} = ⋃ m ∈ Finset.range k, dyCell N m := by
      ext x; simp only [dyCell, mem_ofPred, mem_iUnion, Finset.mem_range]
      have hnn : 0 ≤ (2 : ℝ) ^ N * (x : ℝ) := mul_nonneg h2.le x.2.1
      refine ⟨fun hx ↦ ⟨⌊(2 : ℝ) ^ N * (x : ℝ)⌋₊,
        (Nat.floor_lt hnn).mpr (by linarith [(lt_div_iff₀ h2).mp hx]),
        (div_le_iff₀ h2).mpr (by linarith [Nat.floor_le hnn]),
        (lt_div_iff₀ h2).mpr (by
          have : (2 : ℝ) ^ N * (x : ℝ) < ((⌊(2 : ℝ) ^ N * (x : ℝ)⌋₊ + 1 : ℕ) : ℝ) := by
            exact_mod_cast Nat.lt_floor_add_one ((2 : ℝ) ^ N * (x : ℝ))
          linarith)⟩,
        fun ⟨m, hm, _, hx⟩ ↦ hx.trans_le (dLR (by exact_mod_cast hm) h2.le)⟩
    rw [hu, mBU (fun _ _ _ _ h ↦ dj_dyCell N h)
      (fun m _ ↦ ms_dyCell N m), Finset.sum_congr rfl fun m hm ↦
        hdy N m (Nat.lt_of_lt_of_le (Finset.mem_range.mp hm) hk), Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast k,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg k), mul_one_div]
  refine Measure.ext_of_Iic μ volume fun a ↦ ?_
  rcases eq_or_lt_of_le a.2.2 with ha1 | ha1
  · rw [show a = (1 : UI) from Subtype.ext ha1,
      show Iic (1 : UI) = univ from eq_univ_of_forall fun x ↦ x.2.2, measure_univ, measure_univ]
  · let q (N : ℕ) : ℝ := min 1 (((⌊(2 : ℝ) ^ N * (a : ℝ)⌋₊ + 1 : ℕ) : ℝ) / (2 : ℝ) ^ N)
    let s (N : ℕ) : Set UI := {x : UI | (x : ℝ) < q N}
    have hq_eq : ∀ N, μ (s N) = M1 (s N) := fun N ↦ by
      set k := min (2 ^ N) (⌊(2 : ℝ) ^ N * (a : ℝ)⌋₊ + 1)
      have h2 : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
      have hqk : q N = (k : ℝ) / (2 : ℝ) ^ N := by
        dsimp only [q, k]; push_cast; rw [← min_div_div_right h2.le, div_self h2.ne']
      have hvs : M1 (s N) = ENNReal.ofReal ((k : ℝ) / (2 : ℝ) ^ N) := by
        have : s N = {x : UI | 0 ≤ (x : ℝ) ∧ (x : ℝ) < (k : ℝ) / (2 : ℝ) ^ N} := by
          ext x; simp [s, hqk, x.2.1]
        rw [this, vol_UI_sub le_rfl (by positivity)
          ((div_le_one h2).mpr (by exact_mod_cast min_le_left _ _)), sub_zero]
      rw [hvs]; simpa only [s, hqk] using hpre N k (min_le_left _ _)
    have hq_anti : Antitone s := fun N M hNM x (hx : (x : ℝ) < q M) ↦ hx.trans_le <|
      min_le_min_left 1 <| by
        have h2N : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
        have h2d : (0 : ℝ) < (2 : ℝ) ^ (M - N) := by positivity
        have hpow : (2 : ℝ) ^ M = (2 : ℝ) ^ (M - N) * (2 : ℝ) ^ N := by
          rw [← pow_add, Nat.sub_add_cancel hNM]
        have hfl : ⌊(2 : ℝ) ^ M * (a : ℝ)⌋₊ + 1 ≤
            2 ^ (M - N) * (⌊(2 : ℝ) ^ N * (a : ℝ)⌋₊ + 1) :=
          Nat.succ_le_of_lt ((Nat.floor_lt (mul_nonneg (by positivity) a.2.1)).mpr (by
            push_cast; rw [hpow, mul_assoc]
            exact mul_lt_mul_of_pos_left (Nat.lt_floor_add_one _) h2d))
        have hflR : ((⌊(2 : ℝ) ^ M * (a : ℝ)⌋₊ + 1 : ℕ) : ℝ) ≤
            (2 : ℝ) ^ (M - N) * ((⌊(2 : ℝ) ^ N * (a : ℝ)⌋₊ + 1 : ℕ) : ℝ) := by exact_mod_cast hfl
        rw [div_le_div_iff₀ (by positivity) h2N]
        calc ((⌊(2 : ℝ) ^ M * (a : ℝ)⌋₊ + 1 : ℕ) : ℝ) * (2 : ℝ) ^ N
            ≤ (2 : ℝ) ^ (M - N) * ((⌊(2 : ℝ) ^ N * (a : ℝ)⌋₊ + 1 : ℕ) : ℝ) * (2 : ℝ) ^ N :=
              mlR hflR h2N.le
          _ = ((⌊(2 : ℝ) ^ N * (a : ℝ)⌋₊ + 1 : ℕ) : ℝ) * (2 : ℝ) ^ M := by rw [hpow]; ring
    have hI : (⋂ N, s N) = Iic a := by
      ext x; simp only [s, mem_iInter, mem_ofPred, mem_Iic, ← Subtype.coe_le_coe]
      refine ⟨fun hx ↦ lFA fun ε hε ↦ ?_, fun hx N ↦ lt_min (hx.trans_lt ha1) ?_⟩
      · obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
        have h2N : (1 : ℝ) / ε < (2 : ℝ) ^ N :=
          hN.trans_le (by exact_mod_cast (Nat.lt_two_pow_self (n := N)).le)
        have h1 : (1 : ℝ) / (2 : ℝ) ^ N < ε :=
          (div_lt_iff₀ (by positivity)).mpr (by linarith [(div_lt_iff₀ hε).mp h2N])
        have h2 : (x : ℝ) < ((⌊(2 : ℝ) ^ N * (a : ℝ)⌋₊ + 1 : ℕ) : ℝ) / (2 : ℝ) ^ N :=
          (hx N).trans_le (min_le_right _ _)
        have h3 := Nat.floor_le (mul_nonneg (show (0 : ℝ) ≤ (2 : ℝ) ^ N by positivity) a.2.1)
        have h4 : ((⌊(2 : ℝ) ^ N * (a : ℝ)⌋₊ + 1 : ℕ) : ℝ) / (2 : ℝ) ^ N ≤
            (a : ℝ) + 1 / (2 : ℝ) ^ N := by
          have h2p : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
          rw [div_le_iff₀ h2p, add_mul, div_mul_cancel₀ (1 : ℝ) h2p.ne']; push_cast; linarith
        linarith
      · have h2 : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
        have hlt : (2 : ℝ) ^ N * (a : ℝ) < ((⌊(2 : ℝ) ^ N * (a : ℝ)⌋₊ + 1 : ℕ) : ℝ) := by
          exact_mod_cast Nat.lt_floor_add_one ((2 : ℝ) ^ N * (a : ℝ))
        exact (lt_div_iff₀ h2).mpr (by nlinarith)
    rw [← hI, hq_anti.measure_iInter (fun _ ↦ (measurableSet_Iio.preimage
      measurable_subtype_coe).nullMeasurableSet) ⟨0, mNT μ _⟩,
      hq_anti.measure_iInter (fun _ ↦ (measurableSet_Iio.preimage
      measurable_subtype_coe).nullMeasurableSet) ⟨0, mNT _ _⟩]
    simp_rw [hq_eq]

private lemma bMS_eq {x : UI} (hx : (x : ℝ) < 1)
    (he : ∀ K, ∃ k, K ≤ k ∧ bBit (2 * k) x = 0)
    (ho : ∀ K, ∃ k, K ≤ k ∧ bBit (2 * k + 1) x = 0) :
    bMrg (bSpl x) = x := by
  have hb1 := bB_dec (fun k ↦ bBit_le1 (2 * k) x) he
  have hb2 := bB_dec (fun k ↦ bBit_le1 (2 * k + 1) x) ho
  have hdig : ∀ m, (if m % 2 = 0 then bBit (m / 2) (bSpl x).1
      else bBit (m / 2) (bSpl x).2) % 2 = bBit m x := by
    intro m
    by_cases hm : m % 2 = 0
    · rw [if_pos hm]; dsimp only [bSpl]; rw [hb1 (m / 2), show 2 * (m / 2) = m by omega]
      exact Nat.mod_eq_of_lt (by have := bBit_le1 m x; omega)
    · rw [if_neg hm]; dsimp only [bSpl]; rw [hb2 (m / 2), show 2 * (m / 2) + 1 = m by omega]
      exact Nat.mod_eq_of_lt (by have := bBit_le1 m x; omega)
  ext; simp only [bMrg, bDec, hdig, bB_ts hx]

private lemma bSM_eq {z : UI2} (hz1 : (z.1 : ℝ) < 1) (hz2 : (z.2 : ℝ) < 1) :
    bSpl (bMrg z) = z := by
  let d : ℕ → ℕ := fun m ↦ if m % 2 = 0 then bBit (m / 2) z.1 else bBit (m / 2) z.2
  have hd : ∀ m, d m ≤ 1 := fun m ↦ by dsimp only [d]; split_ifs <;> exact bBit_le1 _ _
  have hprop : ∀ K, ∃ m, K ≤ m ∧ d m = 0 := fun K ↦ by
    obtain ⟨k, hk, h0⟩ := bB_pr hz1 K; exact ⟨2 * k, by omega, by simp [d, h0]⟩
  have hbm := bB_dec hd hprop
  have he : ∀ m, bBit (2 * m) (bMrg z) % 2 = bBit m z.1 := fun m ↦ by
    have hd0 : d (2 * m) = bBit m z.1 := by
      dsimp only [d]; rw [if_pos (by omega), show 2 * m / 2 = m by omega]
    change bBit (2 * m) (bDec d) % 2 = _; rw [hbm (2 * m), hd0]
    exact Nat.mod_eq_of_lt (by have := bBit_le1 m z.1; omega)
  have ho : ∀ m, bBit (2 * m + 1) (bMrg z) % 2 = bBit m z.2 := fun m ↦ by
    have hd1 : d (2 * m + 1) = bBit m z.2 := by
      dsimp only [d]; rw [if_neg (by omega), show (2 * m + 1) / 2 = m by omega]
    change bBit (2 * m + 1) (bDec d) % 2 = _; rw [hbm (2 * m + 1), hd1]
    exact Nat.mod_eq_of_lt (by have := bBit_le1 m z.2; omega)
  refine Prod.ext ?_ ?_ <;> ext
  · simp only [bSpl, bDec, he, bB_ts hz1]
  · simp only [bSpl, bDec, ho, bB_ts hz2]

private lemma dy_bits (N m : ℕ) (hm : m < 2 ^ N) : ∃ b : ℕ → ℕ, (∀ k < N, b k ≤ 1) ∧
      ∑ k ∈ Finset.range N, b k * 2 ^ (N - 1 - k) = m := by
  refine ⟨fun k ↦ (m / 2 ^ (N - 1 - k)) % 2, fun _ _ ↦ Nat.le_of_lt_succ (Nat.mod_lt _ (by omega)),
    ?_⟩
  induction N generalizing m with
  | zero => simp at hm; simp [hm]
  | succ n ih =>
    rw [Finset.sum_range_succ]; simp only [show n + 1 - 1 - n = 0 by
      omega, pow_zero, Nat.div_one, mul_one]
    have hinit : ∑ k ∈ Finset.range n, (m / 2 ^ (n + 1 - 1 - k) % 2) * 2 ^ (n + 1 - 1 - k) =
        2 * ∑ k ∈ Finset.range n, ((m / 2) / 2 ^ (n - 1 - k) % 2) * 2 ^ (n - 1 - k) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      rw [show n + 1 - 1 - k = (n - 1 - k) + 1 by omega, pow_succ', Nat.div_div_eq_div_mul]; ring
    rw [hinit, ih (m / 2) (by rw [pow_succ] at hm; omega)]; omega

/-- Along each parity `r ∈ {0, 1}`, almost every `x ∈ UI` has infinitely many `0` binary bits
at indices `2k + r`. -/
private lemma ae_bit0 (r : ℕ) (hr : r ≤ 1) :
    ∀ᵐ x : UI ∂volume, ∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧ bBit (2 * k + r) x = 0 := by
  have hK : ∀ K : ℕ, M1
      {x : UI | (x : ℝ) < 1 ∧ ∀ k, K ≤ k → bBit (2 * k + r) x = 1} = 0 := by
    intro K; refine le_antisymm (lFA fun ε hε ↦ ?_) bot_le
    rw [zero_add]; have h1pos : (0 : ℝ≥0∞) < min ε 1 := lt_min hε zero_lt_one
    have h1ne : min ε 1 ≠ ⊤ := (lt_of_le_of_lt (min_le_right _ _) ENNReal.one_lt_top).ne
    obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one (ENNReal.toReal_pos h1pos.ne' h1ne)
      (by norm_num : (1 / 2 : ℝ) < 1)
    classical
    let N' := 2 * (K + M)
    let freeIdx : Finset (Fin N') := Finset.univ.filter fun j ↦ ¬ (j.1 % 2 = r ∧ K ≤ j.1 / 2)
    let valid : Finset (Fin N' → Fin 2) := Finset.univ.filter fun w ↦
      ∀ j : Fin N', j ∉ freeIdx → (w j).1 = 1
    have hcomp : (freeIdxᶜ).card = M := by
      have hcb : (freeIdxᶜ).card = (Finset.range M).card :=
        Finset.card_bij (fun (j : Fin N') _ ↦ j.1 / 2 - K)
        (fun j hj ↦ by
          have hj' : ¬ j ∈ freeIdx := Finset.mem_compl.mp hj
          simp only [freeIdx, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hj'
          rw [Finset.mem_range]; have : j.1 < 2 * (K + M) := j.2; omega)
        (fun j₁ hj₁ j₂ hj₂ heq ↦ by
          have h1 : ¬ j₁ ∈ freeIdx := Finset.mem_compl.mp hj₁
          have h2 : ¬ j₂ ∈ freeIdx := Finset.mem_compl.mp hj₂
          simp only [freeIdx, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at h1 h2
          have heq' : j₁.1 / 2 - K = j₂.1 / 2 - K := heq; ext; omega)
        (fun t ht ↦ by
          rw [Finset.mem_range] at ht
          refine ⟨⟨2 * (K + t) + r, by change 2 * (K + t) + r < 2 * (K + M); omega⟩, ?_,
            by dsimp; omega⟩
          rw [Finset.mem_compl]
          simp only [freeIdx, Finset.mem_filter, Finset.mem_univ, true_and, not_not]
          omega)
      simpa using hcb
    have hcard : valid.card = 2 ^ (2 * K + M) := by
      have hbij : valid.card = (Finset.univ : Finset (freeIdx → Fin 2)).card := by
        refine Finset.card_bij (fun w _ i ↦ w i.1) (fun _ _ ↦ Finset.mem_univ _)
          (fun w₁ hw₁ w₂ hw₂ heq ↦ by
            simp only [valid, Finset.mem_filter, Finset.mem_univ, true_and] at hw₁ hw₂; funext j
            by_cases hj : j ∈ freeIdx
            · exact congr_fun heq ⟨j, hj⟩
            · exact Fin.ext ((hw₁ j hj).trans (hw₂ j hj).symm))
          (fun f _ ↦ ⟨fun j ↦ if hj : j ∈ freeIdx then f ⟨j, hj⟩ else ⟨1, by omega⟩,
            by simp only [valid, Finset.mem_filter, Finset.mem_univ, true_and]; intro j hj; simp
              [dif_neg hj], by funext ⟨j, hj⟩; simp [dif_pos hj]⟩)
      rw [hbij, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
      have htot := Finset.card_add_card_compl freeIdx; rw [hcomp, Fintype.card_fin] at htot
      have : freeIdx.card = 2 * K + M := by change freeIdx.card + M = 2 * (K + M) at htot; omega
      rw [this]
    have hcov : {x : UI | (x : ℝ) < 1 ∧ ∀ k, K ≤ k → bBit (2 * k + r) x = 1} ⊆
        ⋃ w ∈ valid, {x : UI | (x : ℝ) < 1 ∧ ∀ j < N', bBit j x =
          if hj : j < N' then (w ⟨j, hj⟩).1 else 0} := by
      intro x ⟨hx1, hxk⟩
      refine mem_iUnion₂.mpr ⟨fun j ↦ ⟨bBit j.1 x, by have := bBit_le1 j.1 x; omega⟩,
        ?_, hx1, fun j hj ↦ by simp [hj]⟩
      simp only [valid, freeIdx, Finset.mem_filter, Finset.mem_univ, true_and, not_not]
      rintro j ⟨hjr, hjK⟩; simpa [show 2 * (j.1 / 2) + r = j.1 by omega] using hxk (j.1 / 2) hjK
    calc
      M1 {x : UI | (x : ℝ) < 1 ∧ ∀ k, K ≤ k → bBit (2 * k + r) x = 1}
          ≤ ∑ w ∈ valid, M1 {x : UI | (x : ℝ) < 1 ∧ ∀ j < N', bBit j x =
              if hj : j < N' then (w ⟨j, hj⟩).1 else 0} :=
            (measure_mono hcov).trans (measure_biUnion_finset_le valid _)
      _ = ∑ _w ∈ valid, ENNReal.ofReal ((1 : ℝ) / (2 : ℝ) ^ N') :=
            Finset.sum_congr rfl fun w _ ↦ (dy_cell_eq N' _
              fun j hj ↦ by simp only [dif_pos hj]; have := (w ⟨j, hj⟩).2; omega).2
      _ = ENNReal.ofReal ((1 / 2 : ℝ) ^ M) := by
            rw [Finset.sum_const, hcard, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
              ← ENNReal.ofReal_mul (by positivity)]
            congr 1
            rw [Nat.cast_pow, Nat.cast_ofNat, one_div_pow]
            have hp : (2 : ℝ) ^ N' = (2 : ℝ) ^ (2 * K + M) * (2 : ℝ) ^ M := by
              rw [← pow_add]; congr 1; dsimp [N']; omega
            rw [hp]; field_simp
      _ ≤ min ε 1 := (ENNReal.ofReal_le_ofReal hM.le).trans_eq (ENNReal.ofReal_toReal h1ne)
      _ ≤ ε := min_le_left _ _
  have hlt1 : ∀ᵐ x : UI ∂volume, (x : ℝ) < 1 := mem_ae_iff.mpr vol_UI_lt1
  have hall : ∀ K : ℕ, ∀ᵐ x : UI ∂volume, ∃ k, K ≤ k ∧ bBit (2 * k + r) x = 0 := by
    intro K
    have hnot : ∀ᵐ x : UI ∂volume, ¬ ((x : ℝ) < 1 ∧ ∀ k, K ≤ k → bBit (2 * k + r) x = 1) :=
      mem_ae_iff.mpr (by rw [compl_ofPred]; simpa [not_not] using hK K)
    filter_upwards [hlt1, hnot] with x hx1 hn
    by_contra h0
    refine hn ⟨hx1, fun k hk ↦ ?_⟩
    have hne : bBit (2 * k + r) x ≠ 0 := fun hz ↦ h0 ⟨k, hk, hz⟩
    have := bBit_le1 (2 * k + r) x; omega
  exact ae_all_iff.mpr hall

private lemma bitMS_ae : ∀ᵐ x : UI ∂volume, bMrg (bSpl x) = x := by
  filter_upwards [mem_ae_iff.mpr vol_UI_lt1,
    ae_bit0 0 (by omega), ae_bit0 1 (by omega)] with x hx1 he ho
  exact bMS_eq hx1 (by simpa using he) ho

private lemma bitSM_ae : ∀ᵐ z : UI2 ∂volume, bSpl (bMrg z) = z := by
  have h1 : ∀ᵐ x : UI ∂volume, (x : ℝ) < 1 := mem_ae_iff.mpr vol_UI_lt1
  filter_upwards [ (measurePreserving_fst (μ := M1) (ν := M1)).quasiMeasurePreserving.ae h1,
    (measurePreserving_snd (μ := M1)
      (ν := M1)).quasiMeasurePreserving.ae h1] with z hz1 hz2
  exact bSM_eq hz1 hz2

private lemma dy_spl (N M m : ℕ) (hNM : N ≤ M) :
    dyCell N m = ⋃ t ∈ Finset.range (2 ^ (M - N)), dyCell M (m * 2 ^ (M - N) + t) := by
  have hN : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
  have hM : (0 : ℝ) < (2 : ℝ) ^ M := by positivity
  have hD : (0 : ℝ) < (2 : ℝ) ^ (M - N) := by positivity
  have hpow : (2 : ℝ) ^ M = (2 : ℝ) ^ N * (2 : ℝ) ^ (M - N) := by rw [← pow_add]; congr 1; omega
  ext x
  simp only [dyCell, mem_ofPred, mem_iUnion, Finset.mem_range]; constructor
  · rintro ⟨hlo, hhi⟩
    have hlo' : (m : ℝ) * (2 : ℝ) ^ (M - N) ≤ (2 : ℝ) ^ M * (x : ℝ) := by
      have := (div_le_iff₀ hN).mp hlo; rw [hpow]; nlinarith
    have hhi' : (2 : ℝ) ^ M * (x : ℝ) < ((m : ℝ) + 1) * (2 : ℝ) ^ (M - N) := by
      have := (lt_div_iff₀ hN).mp hhi; push_cast at this; rw [hpow]; nlinarith
    have hsub0 : 0 ≤ (2 : ℝ) ^ M * (x : ℝ) - (m : ℝ) * (2 : ℝ) ^ (M - N) := by linarith
    set t := ⌊(2 : ℝ) ^ M * (x : ℝ) - (m : ℝ) * (2 : ℝ) ^ (M - N)⌋₊
    have ht : t < 2 ^ (M - N) := by
      refine (Nat.floor_lt hsub0).mpr ?_; push_cast; linarith
    refine ⟨t, ht, (div_le_iff₀ hM).mpr ?_, (lt_div_iff₀ hM).mpr ?_⟩
    · push_cast; linarith [Nat.floor_le hsub0]
    · push_cast
      linarith [Nat.lt_floor_add_one ((2 : ℝ) ^ M * (x : ℝ) - (m : ℝ) * (2 : ℝ) ^ (M - N))]
  · rintro ⟨t, ht, hlo, hhi⟩
    have ht1 : (t : ℝ) + 1 ≤ (2 : ℝ) ^ (M - N) := by
      exact_mod_cast (show t + 1 ≤ 2 ^ (M - N) by omega)
    have h1 := (div_le_iff₀ hM).mp hlo; have h2 := (lt_div_iff₀ hM).mp hhi; push_cast at h1 h2
    refine ⟨(div_le_iff₀ hN).mpr ?_, (lt_div_iff₀ hN).mpr ?_⟩
    · rw [hpow] at h1; nlinarith [show (0 : ℝ) ≤ (t : ℝ) from Nat.cast_nonneg t]
    · push_cast; rw [hpow] at h2; nlinarith

private lemma meas_UI_sm (ν : Measure UI) (c : ℝ≥0∞) (hc : c ≠ ⊤)
    (h1 : ν {(1 : UI)} = 0)
    (hdy : ∀ (N m : ℕ), m < 2 ^ N → ν (dyCell N m) = c * ENNReal.ofReal ((1 : ℝ) / (2 : ℝ) ^ N)) :
    ∀ s : Set UI, MeasurableSet s → ν s = c * M1 s := by
  have huniv : (univ : Set UI) = dyCell 0 0 ∪ {(1 : UI)} := by
    ext x
    simp only [mem_univ, mem_union, dyCell, mem_ofPred, mem_singleton_iff, Subtype.ext_iff,
      Set.Icc.coe_one, Nat.cast_zero, zero_add, Nat.cast_one, pow_zero, div_one, true_iff]
    exact (lt_or_eq_of_le x.2.2).imp_left fun h ↦ ⟨x.2.1, h⟩
  have hν_univ : ν univ = c := by
    have hd0 : ν (dyCell 0 0) = c := by simpa using hdy 0 0 (by omega)
    refine le_antisymm ?_ (hd0 ▸ measure_mono (subset_univ _))
    calc
      ν univ ≤ ν (dyCell 0 0) + ν {(1 : UI)} := huniv ▸ measure_union_le _ _
      _ = c := by rw [hd0, h1, add_zero]
  intro s _hs
  by_cases hc0 : c = 0
  · rw [hc0, zero_mul]
    exact nonpos_iff_eq_zero.mp ((measure_mono (subset_univ s)).trans (hν_univ.trans hc0).le)
  · let μ : Measure UI := c⁻¹ • ν
    have : IsProbabilityMeasure μ := ⟨by simp [μ, hν_univ, ENNReal.inv_mul_cancel hc0 hc]⟩
    have hμ : μ = volume := meas_UI_dy μ fun N m hm ↦ by
      simp [μ, hdy N m hm, ← mul_assoc, ENNReal.inv_mul_cancel hc0 hc]
    have hms : c⁻¹ * ν s = M1 s := by simpa [μ] using congr_arg (fun m : Measure UI ↦ m s) hμ
    rw [← hms, ← mul_assoc, ENNReal.mul_inv_cancel hc0 hc, one_mul]

private lemma mp_bitS : MeasurePreserving bSpl volume volume := by
  refine ⟨m_bSpl, ?_⟩
  let μ : Measure UI2 := Measure.map bSpl volume
  have hcell : ∀ (N m₁ m₂ : ℕ), m₁ < 2 ^ N → m₂ < 2 ^ N →
      μ (dyCell N m₁ ×ˢ dyCell N m₂) =
        ENNReal.ofReal ((1 : ℝ) / (2 : ℝ) ^ N) * ENNReal.ofReal ((1 : ℝ) / (2 : ℝ) ^ N) := by
    intro N m₁ m₂ hm₁ hm₂; obtain ⟨b₁, hb₁, rfl⟩ := dy_bits N m₁ hm₁
    obtain ⟨b₂, hb₂, rfl⟩ := dy_bits N m₂ hm₂; obtain ⟨hs₁, _⟩ := dy_cell_eq N b₁ hb₁
    obtain ⟨hs₂, _⟩ := dy_cell_eq N b₂ hb₂
    let b : ℕ → ℕ := fun j ↦ if j % 2 = 0 then b₁ (j / 2) else b₂ (j / 2)
    have hb : ∀ j < 2 * N, b j ≤ 1 := fun j hj ↦ by
      dsimp only [b]; split_ifs
      · exact hb₁ _ (by omega)
      · exact hb₂ _ (by omega)
    rw [Measure.map_apply m_bSpl ((ms_dyCell N _).prod (ms_dyCell N _)), ← hs₁, ← hs₂]
    have hae : (bSpl ⁻¹' ({x : UI | (x : ℝ) < 1 ∧ ∀ k < N, bBit k x = b₁ k} ×ˢ
        {x : UI | (x : ℝ) < 1 ∧ ∀ k < N, bBit k x = b₂ k}) : Set UI) =ᵐ[volume]
        {x : UI | (x : ℝ) < 1 ∧ ∀ j < 2 * N, bBit j x = b j} := by
      filter_upwards [mem_ae_iff.mpr vol_UI_lt1,
        ae_bit0 0 (by omega), ae_bit0 1 (by omega)] with x hx1 he ho
      have he' : ∀ K, ∃ k, K ≤ k ∧ bBit (2 * k) x = 0 := by simpa using he
      have hb1 := bB_dec (fun k ↦ bBit_le1 (2 * k) x) he'
      have hb2 := bB_dec (fun k ↦ bBit_le1 (2 * k + 1) x) ho
      have hl1 := bD_lt1 (fun k ↦ bBit_le1 (2 * k) x) he'
      have hl2 := bD_lt1 (fun k ↦ bBit_le1 (2 * k + 1) x) ho; apply propext
      change (((bSpl x).1 : ℝ) < 1 ∧ ∀ k < N, bBit k (bSpl x).1 = b₁ k) ∧
          (((bSpl x).2 : ℝ) < 1 ∧ ∀ k < N, bBit k (bSpl x).2 = b₂ k) ↔
          (x : ℝ) < 1 ∧ ∀ j < 2 * N, bBit j x = b j
      have h1lt : ((bSpl x).1 : ℝ) < 1 := hl1; have h2lt : ((bSpl x).2 : ℝ) < 1 := hl2
      have h1b : ∀ k, bBit k (bSpl x).1 = bBit (2 * k) x := hb1
      have h2b : ∀ k, bBit k (bSpl x).2 = bBit (2 * k + 1) x := hb2
      simp only [h1lt, h2lt, hx1, true_and, h1b, h2b]; constructor
      · rintro ⟨h1, h2⟩ j hj; dsimp only [b]
        by_cases hj2 : j % 2 = 0
        · rw [if_pos hj2, ← h1 (j / 2) (by omega)]; congr 1; omega
        · rw [if_neg hj2, ← h2 (j / 2) (by omega)]; congr 1; omega
      · intro h; refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩
        · simpa [b] using h (2 * k) (by omega)
        · have := h (2 * k + 1) (by omega); simpa [b, show (2 * k + 1) / 2 = k by omega] using this
    rw [measure_congr hae, (dy_cell_eq (2 * N) b hb).2,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [show 2 * N = N + N by omega, pow_add]; field_simp
  have hrect : ∀ (N₁ m₁ N₂ m₂ : ℕ), m₁ < 2 ^ N₁ → m₂ < 2 ^ N₂ →
      μ (dyCell N₁ m₁ ×ˢ dyCell N₂ m₂) =
        ENNReal.ofReal ((1 : ℝ) / (2 : ℝ) ^ N₁) * ENNReal.ofReal ((1 : ℝ) / (2 : ℝ) ^ N₂) := by
    intro N₁ m₁ N₂ m₂ hm₁ hm₂
    let M := max N₁ N₂
    let P : Finset (ℕ × ℕ) := (Finset.range (2 ^ (M - N₁))) ×ˢ (Finset.range (2 ^ (M - N₂)))
    have hsp : dyCell N₁ m₁ ×ˢ dyCell N₂ m₂ =
        ⋃ p ∈ P, dyCell M (m₁ * 2 ^ (M - N₁) + p.1) ×ˢ dyCell M (m₂ * 2 ^ (M - N₂) + p.2) := by
      ext z
      rw [mem_prod, dy_spl N₁ M m₁ (le_max_left _ _), dy_spl N₂ M m₂ (le_max_right _ _)]
      simp only [P, mem_iUnion, mem_prod, Finset.mem_product, Prod.exists]; constructor
      · rintro ⟨⟨t₁, ht₁, hz₁⟩, ⟨t₂, ht₂, hz₂⟩⟩; exact ⟨t₁, t₂, ⟨ht₁, ht₂⟩, hz₁, hz₂⟩
      · rintro ⟨t₁, t₂, ⟨ht₁, ht₂⟩, hz₁, hz₂⟩; exact ⟨⟨t₁, ht₁, hz₁⟩, ⟨t₂, ht₂, hz₂⟩⟩
    rw [hsp, mBU]
    · have hcongr : ∀ p ∈ P,
          μ (dyCell M (m₁ * 2 ^ (M - N₁) + p.1) ×ˢ dyCell M (m₂ * 2 ^ (M - N₂) + p.2)) =
            ENNReal.ofReal ((1 : ℝ) / (2 : ℝ) ^ M) * ENNReal.ofReal ((1 : ℝ) / (2 : ℝ) ^ M) := by
        rintro ⟨t₁, t₂⟩ hp; simp only [P, Finset.mem_product, Finset.mem_range] at hp
        have hlt : ∀ (N m t : ℕ), N ≤ M → m < 2 ^ N → t < 2 ^ (M - N) →
            m * 2 ^ (M - N) + t < 2 ^ M := fun N m t hle hm ht ↦ by
          have : 2 ^ M = 2 ^ N * 2 ^ (M - N) := by rw [← pow_add]; congr 1; omega
          rw [this]
          calc
            m * 2 ^ (M - N) + t < m * 2 ^ (M - N) + 2 ^ (M - N) := by omega
            _ = (m + 1) * 2 ^ (M - N) := by ring
            _ ≤ 2 ^ N * 2 ^ (M - N) := Nat.mul_le_mul_right _ hm
        exact hcell M _ _ (hlt N₁ m₁ t₁ (le_max_left _ _) hm₁ hp.1)
          (hlt N₂ m₂ t₂ (le_max_right _ _) hm₂ hp.2)
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_product,
        Finset.card_range, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      push_cast
      have hp1 : (2 : ℝ) ^ M = (2 : ℝ) ^ N₁ * (2 : ℝ) ^ (M - N₁) := by
        rw [← pow_add]; congr 1; omega
      have hp2 : (2 : ℝ) ^ M = (2 : ℝ) ^ N₂ * (2 : ℝ) ^ (M - N₂) := by
        rw [← pow_add]; congr 1; omega
      have : (0 : ℝ) < (2 : ℝ) ^ (M - N₁) := by positivity
      have : (0 : ℝ) < (2 : ℝ) ^ (M - N₂) := by positivity
      have : (0 : ℝ) < (2 : ℝ) ^ N₁ := by positivity
      have : (0 : ℝ) < (2 : ℝ) ^ N₂ := by positivity
      simp only [one_div]
      calc (2 : ℝ) ^ (M - N₁) * (2 : ℝ) ^ (M - N₂) * (((2 : ℝ) ^ M)⁻¹ * ((2 : ℝ) ^ M)⁻¹)
          = ((2 : ℝ) ^ (M - N₁) * ((2 : ℝ) ^ M)⁻¹) *
              ((2 : ℝ) ^ (M - N₂) * ((2 : ℝ) ^ M)⁻¹) := by ring
        _ = ((2 : ℝ) ^ (M - N₁) * ((2 : ℝ) ^ N₁ * (2 : ℝ) ^ (M - N₁))⁻¹) *
              ((2 : ℝ) ^ (M - N₂) * ((2 : ℝ) ^ N₂ * (2 : ℝ) ^ (M - N₂))⁻¹) := by
            congr 2; · rw [hp1]
            · rw [hp2]
        _ = ((2 : ℝ) ^ N₁)⁻¹ * ((2 : ℝ) ^ N₂)⁻¹ := by field_simp
    · rintro ⟨a₁, a₂⟩ _ ⟨b₁, b₂⟩ _ hne; rw [Function.onFun, disjoint_left]
      rintro z ⟨hza₁, hza₂⟩ ⟨hzb₁, hzb₂⟩; rcases ne_or_eq a₁ b₁ with h1 | rfl
      · exact disjoint_left.mp (dj_dyCell M (by omega)) hza₁ hzb₁
      · have h2 : a₂ ≠ b₂ := fun h2 ↦ hne (Prod.ext rfl h2)
        exact disjoint_left.mp (dj_dyCell M (by omega)) hza₂ hzb₂
    · intro p _; exact (ms_dyCell M _).prod (ms_dyCell M _)
  have h1_fst : μ ({(1 : UI)} ×ˢ univ) = 0 := by
    rw [Measure.map_apply m_bSpl ((measurableSet_singleton _).prod .univ)]
    refine measure_mono_null (fun x hx ↦ ?_) (mem_ae_iff.mp (ae_bit0 0 (by omega)))
    have hlt : ∀ h : ∀ K, ∃ k, K ≤ k ∧ bBit (2 * k) x = 0, ((bSpl x).1 : ℝ) < 1 :=
      fun h ↦ bD_lt1 (fun k ↦ bBit_le1 (2 * k) x) h
    intro h; have hx1 : (bSpl x).1 = 1 := hx.1; have := hlt (by simpa using h)
    rw [hx1, Set.Icc.coe_one] at this; exact lt_irrefl _ this
  have h1_snd : μ (univ ×ˢ {(1 : UI)}) = 0 := by
    rw [Measure.map_apply m_bSpl (MeasurableSet.univ.prod (measurableSet_singleton _))]
    refine measure_mono_null (fun x hx ↦ ?_) (mem_ae_iff.mp (ae_bit0 1 (by omega)))
    intro h; have hlt : ((bSpl x).2 : ℝ) < 1 := bD_lt1 (fun k ↦ bBit_le1 (2 * k + 1) x) h
    have hx2 : (bSpl x).2 = 1 := hx.2; rw [hx2, Set.Icc.coe_one] at hlt; exact lt_irrefl _ hlt
  symm; refine Measure.prod_eq fun s t hs ht ↦ ?_
  have hslice : ∀ (N₂ m₂ : ℕ), m₂ < 2 ^ N₂ →
      μ (s ×ˢ dyCell N₂ m₂) =
        M1 s * ENNReal.ofReal ((1 : ℝ) / (2 : ℝ) ^ N₂) := by
    intro N₂ m₂ hm₂
    let ν₁ : Measure UI := Measure.map Prod.fst (μ.restrict (univ ×ˢ dyCell N₂ m₂))
    have hν₁ : ∀ u : Set UI, MeasurableSet u → ν₁ u = μ (u ×ˢ dyCell N₂ m₂) := fun u hu ↦ by
      rw [Measure.map_apply measurable_fst hu, Measure.restrict_apply (measurable_fst hu),
        show Prod.fst ⁻¹' u ∩ univ ×ˢ dyCell N₂ m₂ = u ×ˢ dyCell N₂ m₂ by ext z; simp]
    have heq := meas_UI_sm ν₁ (ENNReal.ofReal ((1 : ℝ) / (2 : ℝ) ^ N₂))
      ENNReal.ofReal_ne_top
      (nonpos_iff_eq_zero.mp ((hν₁ _ (measurableSet_singleton _)).trans_le
        ((measure_mono (prod_mono_right (subset_univ _))).trans h1_fst.le)))
      (fun N₁ m₁ hm₁ ↦ by rw [hν₁ _ (ms_dyCell N₁ m₁), hrect N₁ m₁ N₂ m₂ hm₁ hm₂,
        mul_comm]) s hs
    rw [hν₁ s hs, mul_comm] at heq; exact heq
  let ν₂ : Measure UI := Measure.map Prod.snd (μ.restrict (s ×ˢ univ))
  have hν₂ : ∀ v : Set UI, MeasurableSet v → ν₂ v = μ (s ×ˢ v) := fun v hv ↦ by
    rw [Measure.map_apply measurable_snd hv, Measure.restrict_apply (measurable_snd hv),
      show Prod.snd ⁻¹' v ∩ s ×ˢ univ = s ×ˢ v by ext z; simp [and_comm]]
  have heq := meas_UI_sm ν₂ (M1 s)
    (mNT _ _)
    (nonpos_iff_eq_zero.mp ((hν₂ _ (measurableSet_singleton _)).trans_le
      ((measure_mono (prod_mono_left (subset_univ _))).trans h1_snd.le)))
    (fun N₂ m₂ hm₂ ↦ by rw [hν₂ _ (ms_dyCell N₂ m₂), hslice N₂ m₂ hm₂]) t ht
  rw [hν₂ t ht] at heq; exact heq

private lemma mp_bitM : MeasurePreserving bMrg volume volume := by
  refine ⟨m_bMrg, ?_⟩
  rw [← mp_bitS.map_eq, Measure.map_map m_bMrg m_bSpl]
  calc
    Measure.map (bMrg ∘ bSpl) volume = Measure.map id volume := Measure.map_congr bitMS_ae
    _ = volume := Measure.map_id

/-- Transfer of `HasRNP X` from `UI` to `L^1`-bounded operators on `H2`. -/
private lemma l2_int {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    (f : α →₂[μ] ℝ) : Integrable f μ :=
  (Lp.memLp f).integrable one_le_two

private lemma int_mp {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [NormedAddCommGroup E] {g : β → E} {φ : α → β}
    (hg : Integrable g ν) (hφ : MeasurePreserving φ μ ν) :
    Integrable (fun a ↦ g (φ a)) μ :=
  (hφ.integrable_comp hg.aestronglyMeasurable).mpr hg

private lemma mp_int {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : α → β} (hφ : MeasurePreserving φ μ ν) {g : β → E} (hg : AEStronglyMeasurable g ν) :
    ∫ a, g (φ a) ∂μ = ∫ b, g b ∂ν := by
  have h := integral_map hφ.aemeasurable (show AEStronglyMeasurable g (Measure.map φ μ) by
    rwa [hφ.map_eq])
  rw [hφ.map_eq] at h; exact h.symm

private lemma top_bd {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {g : α → E} (hg : MemLp g ⊤ μ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ a ∂μ, ‖g a‖ ≤ M := by
  have hlt : eLpNorm g ⊤ μ < ⊤ := hg.2; refine ⟨(eLpNorm g ⊤ μ).toReal, ENNReal.toReal_nonneg, ?_⟩
  filter_upwards [ae_le_eLpNormEssSup (f := g) (μ := μ)] with a ha
  rw [eLpNorm_exponent_top] at hlt ⊢; rw [← ENNReal.ofReal_le_iff_le_toReal hlt.ne, ofReal_norm]
  exact ha

private lemma top_smul {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {g : α → E} (hg : MemLp g ⊤ μ)
    {f : α → ℝ} (hf : Integrable f μ) :
    Integrable (fun a ↦ f a • g a) μ := by
  obtain ⟨M, _, hM⟩ := top_bd hg
  refine Integrable.mono' (hf.norm.mul_const M) (hf.aestronglyMeasurable.smul hg.1) ?_
  filter_upwards [hM] with a ha
  rw [norm_smul]; exact mlL ha (norm_nonneg _)

private lemma l1_le_l2 {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    (u : α →₂[μ] ℝ) : ∫ z, |u z| ∂μ ≤ ‖u‖ := by
  set m := ∫ z, |u z| ∂μ; have h1 : Integrable (fun z ↦ u z ^ 2) μ := (Lp.memLp u).integrable_sq
  have h2 : Integrable (fun z ↦ 2 * m * |u z|) μ := (l2_int u).abs.const_mul (2 * m)
  have h0 : 0 ≤ ((∫ z, u z ^ 2 ∂μ) - ∫ z, 2 * m * |u z| ∂μ) + ∫ _ : α, m ^ 2 ∂μ := by
    have h12 : Integrable (fun z ↦ u z ^ 2 - 2 * m * |u z|) μ := h1.sub h2
    rw [← integral_sub h1 h2, ← integral_add h12 (integrable_const _)]
    exact integral_nonneg fun z ↦ by dsimp; nlinarith [sq_nonneg (|u z| - m), sq_abs (u z)]
  rw [iCM, integral_const, probReal_univ, one_smul] at h0
  have hsq : ∫ z, u z ^ 2 ∂μ = ‖u‖ ^ 2 := by
    rw [← iNS, L2.inner_def]; exact iCA (evF fun z ↦ by simp [sq])
  exact (sq_le_sq₀ (integral_nonneg fun _ ↦ abs_nonneg _) (norm_nonneg u)).mp (by linarith)

private lemma rnp_UI2 {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (hrnp : HasRNP X) (R : ℝ) (hR : 0 ≤ R)
    (S : H2 →L[ℝ] X)
    (hbound : ∀ g : H2, ‖S g‖ ≤ R * ∫ z : UI2, |g z|) :
    ∃ W : UI2 → X, MemLp W ⊤ volume ∧
      ∀ g : H2, S g = ∫ z : UI2, g z • W z := by
  let cM := Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 2) ℝ bMrg mp_bitM
  let cS := Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 2) ℝ bSpl mp_bitS
  let e1 : C(UI, ℝ) →L[ℝ] B1 :=
    ContinuousMap.toLp (E := ℝ) 1 M1 ℝ
  let e2 : C(UI, ℝ) →L[ℝ] H1 :=
    ContinuousMap.toLp (E := ℝ) 2 M1 ℝ
  have hcM_ae : ∀ v : H1, (cM v : UI2 → ℝ) =ᵐ[volume] v ∘ bMrg := fun v ↦
    Lp.coeFn_compMeasurePreserving v mp_bitM
  have hcS_ae : ∀ u : H2, (cS u : UI → ℝ) =ᵐ[volume] u ∘ bSpl := fun u ↦
    Lp.coeFn_compMeasurePreserving u mp_bitS
  let s0 : C(UI, ℝ) →ₗ[ℝ] X := S.toLinearMap.comp (cM.toLinearMap.comp e2.toLinearMap)
  have hs0 : ∀ c : C(UI, ℝ), ‖s0 c‖ ≤ R * ‖e1 c‖ := fun c ↦ by
    refine (hbound _).trans (mlL (le_of_eq ?_) hR)
    have h1 : ∫ z : UI2, |(cM (e2 c)) z| = ∫ z : UI2, |c (bMrg z)| :=
      iCA ((hcM_ae (e2 c)).mp ((mp_bitM.quasiMeasurePreserving.ae_eq_comp
        (cTL (p := 2) (μ := M1) (𝕜 := ℝ) c)).mono
        fun z h2 h1 ↦ by change |(cM (e2 c)) z| = |c (bMrg z)|; rw [h1]; exact congr_arg abs h2))
    have h2 : ∫ x : UI, |c x| = ‖e1 c‖ := by
      rw [L1.norm_eq_integral_norm]
      exact (iCA ((cTL (p := 1) (μ := M1)
        (𝕜 := ℝ) c).mono fun x h ↦ by change ‖(e1 c) x‖ = |c x|; rw [h, rnA])).symm
    exact h1.trans ((mp_int mp_bitM c.continuous.norm.aestronglyMeasurable).trans h2)
  have hd1 := ContinuousMap.toLp_denseRange (α := UI) (E := ℝ) M1 ℝ
    (p := 1) ENNReal.one_ne_top
  have hconv : ∀ (f : B1) (u : ℕ → C(UI, ℝ)),
      Tendsto (fun n ↦ e1 (u n)) atTop (𝓝 f) → ∃ x : X, Tendsto (fun n ↦ s0 (u n)) atTop (𝓝 x) := by
    intro f u hu; refine csC (mCS.mpr fun ε hε ↦ ?_)
    obtain ⟨N, hN⟩ := mCS.mp hu.cauchySeq (ε / (R + 1)) (by positivity)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rw [dist_eq_norm, ← map_sub]
    calc ‖s0 (u m - u n)‖ ≤ R * ‖e1 (u m - u n)‖ := hs0 _
      _ ≤ (R + 1) * dist (e1 (u m)) (e1 (u n)) := by
          rw [map_sub, ← dist_eq_norm]; exact mlR (by linarith) dist_nonneg
      _ < ε := by
          have := (lt_div_iff₀ (show (0 : ℝ) < R + 1 by positivity)).mp (hN m hm n hn); linarith
  have happr : ∀ f : B1,
      ∃ u : ℕ → C(UI, ℝ), Tendsto (fun n ↦ e1 (u n)) atTop (𝓝 f) := fun f ↦ by
    have h : ∀ n : ℕ, ∃ c : C(UI, ℝ), dist (e1 c) f < (1 : ℝ) / ((n + 1 : ℕ) : ℝ) := fun n ↦ by
      obtain ⟨_, ⟨c, rfl⟩, hy⟩ := mCl.mp (hd1 f)
        ((1 : ℝ) / ((n + 1 : ℕ) : ℝ)) (by positivity)
      exact ⟨c, by rwa [dist_comm]⟩
    choose u hu using h
    exact ⟨u, tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ ↦ dist_nonneg)
      (fun n ↦ (hu n).le) (by simpa only [one_div, Nat.cast_add, Nat.cast_one] using
        (t1D : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0))))⟩
  choose uSeq huSeq using happr
  let tf (f : B1) : X := (hconv f (uSeq f) (huSeq f)).choose
  have htf : ∀ f (u : ℕ → C(UI, ℝ)), Tendsto (fun n ↦ e1 (u n)) atTop (𝓝 f) →
      Tendsto (fun n ↦ s0 (u n)) atTop (𝓝 (tf f)) := fun f u hu ↦ by
    have hd : Tendsto (fun n ↦ ‖s0 (u n) - s0 (uSeq f n)‖) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun n ↦ by simpa only [← map_sub] using hs0 (u n - uSeq f n))
        (by simpa [sub_self, mul_zero] using ((hu.sub (huSeq f)).norm).const_mul R)
    simpa using (tendsto_zero_iff_norm_tendsto_zero.mpr hd).add
      (hconv f (uSeq f) (huSeq f)).choose_spec
  let T₁ : B1 →L[ℝ] X := LinearMap.mkContinuous
    { toFun := tf
      map_add' := fun f₁ f₂ ↦ tNU
        (htf _ (fun n ↦ uSeq f₁ n + uSeq f₂ n) (by simpa [map_add] using (huSeq f₁).add (huSeq f₂)))
        (by simpa [map_add] using (htf f₁ _ (huSeq f₁)).add (htf f₂ _ (huSeq f₂)))
      map_smul' := fun a f ↦ tNU
        (htf _ (fun n ↦ a • uSeq f n) (by simpa [map_smul] using (huSeq f).const_smul a))
        (by simpa [map_smul] using (htf f _ (huSeq f)).const_smul a) }
    R (fun f ↦ le_of_tendsto_of_tendsto (htf f _ (huSeq f)).norm
      ((huSeq f).norm.const_mul R) (evF fun n ↦ hs0 (uSeq f n)))
  obtain ⟨g, hg_mem, hg_eq⟩ := hrnp T₁
  let W : UI2 → X := fun z ↦ g (bMrg z)
  obtain ⟨B, hB0, hBg⟩ := top_bd hg_mem
  have hB : ∀ᵐ z : UI2 ∂volume, ‖W z‖ ≤ B :=
    mp_bitM.quasiMeasurePreserving.tendsto_ae.eventually hBg
  have hW_mem : MemLp W ⊤ volume :=
    MemLp.of_bound (hg_mem.1.comp_measurePreserving mp_bitM) B hB
  let L : H1 →L[ℝ] X := S.comp cM.toContinuousLinearMap
  let M₂ : H1 →L[ℝ] X := LinearMap.mkContinuous
    { toFun := fun v ↦ ∫ z : UI2, (cM v) z • W z
      map_add' := fun v₁ v₂ ↦ by
        rw [← integral_add (top_smul hW_mem (l2_int (cM v₁))) (top_smul hW_mem (l2_int (cM v₂)))]
        have ha : (⇑(cM (v₁ + v₂)) : UI2 → ℝ) =ᵐ[volume] ⇑(cM v₁) + ⇑(cM v₂) := by
          rw [map_add]; exact Lp.coeFn_add (cM v₁) (cM v₂)
        exact iCA (ha.mono fun z h ↦ by
          change (cM (v₁ + v₂)) z • W z = (cM v₁) z • W z + (cM v₂) z • W z
          rw [h, Pi.add_apply, add_smul])
      map_smul' := fun a v ↦ by
        simp only [RingHom.id_apply, ← integral_smul]
        have hs : (⇑(cM (a • v)) : UI2 → ℝ) =ᵐ[volume] a • ⇑(cM v) := by
          rw [map_smul]; exact Lp.coeFn_smul a (cM v)
        exact iCA (hs.mono fun z h ↦ by
          change (cM (a • v)) z • W z = a • ((cM v) z • W z)
          rw [h, Pi.smul_apply, smul_eq_mul, mul_smul]) }
    B (fun v ↦ (nII _).trans <| (integral_mono_ae (top_smul hW_mem (l2_int (cM v))).norm
        ((l2_int (cM v)).abs.const_mul B) (hB.mono fun z hz ↦ by
          change ‖(cM v) z • W z‖ ≤ B * |(cM v) z|; rw [norm_smul, rnA, mul_comm]
          exact mlR hz (abs_nonneg _))).trans <| by
        rw [iCM]
        exact mlL ((l1_le_l2 (cM v)).trans_eq (cM.norm_map v)) hB0)
  refine ⟨W, hW_mem, fun u ↦ ?_⟩
  have hLM := congr_fun ((ContinuousMap.toLp_denseRange (α := UI) (E := ℝ) M1 ℝ
    (p := 2) (by norm_num)).equalizer L.continuous M₂.continuous (funext fun c ↦ by
      have htc : T₁ (e1 c) = s0 c :=
        tNU (htf _ (fun _ ↦ c) tendsto_const_nhds) tendsto_const_nhds
      change s0 c = ∫ z : UI2, (cM (e2 c)) z • W z
      have h1 : ∫ x : UI, (e1 c) x • g x = ∫ x : UI, c x • g x :=
        iCA ((cTL (p := 1) (μ := M1)
          (𝕜 := ℝ) c).mono fun x h ↦ by change (e1 c) x • g x = c x • g x; rw [h])
      have hmp := mp_int mp_bitM (g := fun x : UI ↦ c x • g x)
        (c.continuous.aestronglyMeasurable.smul hg_mem.1)
      rw [← htc, hg_eq (e1 c), h1, ← hmp]
      exact iCA (by
        filter_upwards [hcM_ae (e2 c), mp_bitM.quasiMeasurePreserving.ae_eq_comp
            (cTL (p := 2) (μ := M1) (𝕜 := ℝ) c)]
          with z hcm hc2
        change c (bMrg z) • g (bMrg z) = (cM (e2 c)) z • g (bMrg z)
        have hcz : (cM (e2 c)) z = c (bMrg z) := hcm.trans hc2
        rw [hcz]))) (cS u)
  have hinv : cM (cS u) = u := by
    rw [Lp.ext_iff]
    filter_upwards [hcM_ae (cS u), mp_bitM.quasiMeasurePreserving.ae_eq_comp (hcS_ae u),
      bitSM_ae] with z h1 h2 h3
    exact (h1.trans h2).trans (congr_arg u h3)
  simpa only [L, M₂, clC, LinearIsometry.coe_toContinuousLinearMap,
    LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk, hinv] using hLM

private lemma wsc_cl {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hwsc : WeaklySeqComplete X) (E : Submodule ℝ X) (hE : IsClosed (E : Set X)) :
    WeaklySeqComplete E := by
  intro x hx; obtain ⟨x₀, hx₀⟩ := hwsc (fun n ↦ (x n : X)) (fun f ↦ hx (f.comp E.subtypeL))
  have hmem : x₀ ∈ E := by
    by_contra hnot
    have hcl : IsClosed (E : Set X) := hE
    let q : X ⧸ E := Submodule.Quotient.mk x₀
    have hq_ne : ‖q‖ ≠ 0 := by
      intro h0; rw [norm_eq_zero, Submodule.Quotient.mk_eq_zero] at h0; exact hnot h0
    obtain ⟨ψ, _, hψq⟩ := exists_dual_vector ℝ q hq_ne
    let mkCLM : X →L[ℝ] (X ⧸ E) := E.mkQ.mkContinuous 1 (fun v ↦ by
      simpa using Submodule.Quotient.norm_mk_le E v)
    let f : X →L[ℝ] ℝ := ψ.comp mkCLM
    have hf0 : ∀ n, f (x n : X) = 0 := by
      intro n; simp [f, mkCLM, (Submodule.Quotient.mk_eq_zero E).mpr (x n).2]
    have hlim := hx₀ f; simp only [hf0] at hlim; have hfx₀ : f x₀ = 0 := tNU hlim tendsto_const_nhds
    have hfx₀' : f x₀ = ‖q‖ := hψq; exact hq_ne (hfx₀'.symm.trans hfx₀)
  refine ⟨⟨x₀, hmem⟩, fun f₀ ↦ ?_⟩
  obtain ⟨f, hfe, _⟩ := exists_extension_norm_eq E f₀
  have hfn : (fun n ↦ f (x n : X)) = fun n ↦ f₀ (x n) := funext fun n ↦ hfe (x n)
  have hfx : f x₀ = f₀ ⟨x₀, hmem⟩ := hfe ⟨x₀, hmem⟩; have ht := hx₀ f; rwa [hfn, hfx] at ht

private lemma ex_norming {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace.SeparableSpace E] :
    ∃ ySeq : ℕ → (E →L[ℝ] ℝ), (∀ r, ‖ySeq r‖ ≤ 1) ∧
      (∀ x : E, ‖x‖ = ⨆ r : ℕ, |ySeq r x|) := by
  rcases isEmpty_or_nonempty E with hEmp | _
  · exact ⟨fun _ ↦ 0, fun _ ↦ by simp, fun x ↦ (hEmp.false x).elim⟩
  obtain ⟨z, hz⟩ := TopologicalSpace.exists_dense_seq E
  choose ySeq hy_norm hy_val using fun r ↦ exists_dual_vector'' ℝ (z r)
  refine ⟨ySeq, hy_norm, fun x ↦ ?_⟩
  have hbdd : BddAbove (range fun r : ℕ ↦ |ySeq r x|) := by
    refine ⟨‖x‖, ?_⟩
    rintro _ ⟨r, rfl⟩
    calc |ySeq r x| = ‖ySeq r x‖ := (rnA _).symm
      _ ≤ ‖ySeq r‖ * ‖x‖ := (ySeq r).le_opNorm x
      _ ≤ 1 * ‖x‖ := mlR (hy_norm r) (norm_nonneg x)
      _ = ‖x‖ := one_mul _
  refine le_antisymm ?_ (ciSup_le fun r ↦ by
    calc |ySeq r x| ≤ ‖ySeq r‖ * ‖x‖ := (ySeq r).le_opNorm x
      _ ≤ 1 * ‖x‖ := mlR (hy_norm r) (norm_nonneg x)
      _ = ‖x‖ := one_mul _)
  refine lFA fun ε hε ↦ ?_
  obtain ⟨r, hr⟩ := Metric.denseRange_iff.mp hz x (ε / 2) (half_pos hε); rw [dist_eq_norm] at hr
  have h1 : ‖x‖ - ε ≤ |ySeq r x| := by
    have hzr : ‖x‖ - ε / 2 ≤ ‖z r‖ := by
      have := norm_sub_norm_le x (z r); have h' : ‖x - z r‖ < ε / 2 := hr; linarith
    have hdiff : |ySeq r (x - z r)| ≤ ε / 2 := by
      calc |ySeq r (x - z r)| ≤ ‖ySeq r‖ * ‖x - z r‖ := (ySeq r).le_opNorm _
        _ ≤ 1 * (ε / 2) := mul_le_mul (hy_norm r) hr.le (norm_nonneg _) zero_le_one
        _ = ε / 2 := one_mul _
    have hsub : ySeq r x = ySeq r (z r) + ySeq r (x - z r) := by rw [← map_add]; congr 1; abel
    rw [hsub, hy_val r]; have hna := neg_abs_le (ySeq r (x - z r))
    have hlo : ‖x‖ - ε ≤ ‖z r‖ + ySeq r (x - z r) := by linarith
    exact hlo.trans (le_abs_self _)
  linarith [le_ciSup hbdd r]

/-- The real linear span of a countable subset of a real normed space is separable. -/
private lemma sep_span {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {A : Set X} (hA : A.Countable) :
    TopologicalSpace.IsSeparable (Submodule.span ℝ A : Set X) := by
  have : Countable A := hA.to_subtype
  let evalList : List (ℚ × A) → X := fun L ↦ (L.map fun p ↦ (p.1 : ℝ) • (p.2 : X)).sum
  refine ⟨range evalList, countable_range evalList, fun v hv ↦ ?_⟩
  refine Submodule.span_induction (p := fun v _ ↦ v ∈ closure (range evalList))
    (fun a ha ↦ subset_closure ⟨[(1, ⟨a, ha⟩)], by simp [evalList]⟩)
    (subset_closure ⟨[], by simp [evalList]⟩)
    (fun x y _ _ hx hy ↦ by
      rw [mCl] at hx hy ⊢; intro ε hε; obtain ⟨_, ⟨Lx, rfl⟩, hdx⟩ := hx (ε / 2) (half_pos hε)
      obtain ⟨_, ⟨Ly, rfl⟩, hdy⟩ := hy (ε / 2) (half_pos hε)
      refine ⟨evalList (Lx ++ Ly), ⟨Lx ++ Ly, rfl⟩, ?_⟩
      have hsum : evalList (Lx ++ Ly) = evalList Lx + evalList Ly := by
        simp [evalList, List.map_append, List.sum_append]
      rw [hsum, dist_eq_norm]; rw [dist_eq_norm] at hdx hdy
      calc ‖(x + y) - (evalList Lx + evalList Ly)‖
          = ‖(x - evalList Lx) + (y - evalList Ly)‖ := by congr 1; abel
        _ ≤ ‖x - evalList Lx‖ + ‖y - evalList Ly‖ := norm_add_le _ _
        _ < ε / 2 + ε / 2 := add_lt_add hdx hdy
        _ = ε := add_halves ε)
    (fun c x _ hx ↦ by
      rw [mCl] at hx ⊢; intro ε hε
      obtain ⟨_, ⟨Lx, rfl⟩, hdx⟩ := hx (ε / (2 * (|c| + 1))) (by positivity)
      obtain ⟨q, hq⟩ := Metric.denseRange_iff.mp Rat.denseRange_cast c
        (ε / (2 * (‖evalList Lx‖ + 1))) (by positivity)
      let L' : List (ℚ × A) := Lx.map fun p ↦ (q * p.1, p.2)
      have hL_aux : ∀ L : List (ℚ × A),
          evalList (L.map fun p ↦ (q * p.1, p.2)) = (q : ℝ) • evalList L := by
        intro L; induction L with
        | nil => simp [evalList]
        | cons p L ih =>
          change ((q * p.1 : ℚ) : ℝ) • (p.2 : X) + evalList (L.map fun p ↦ (q * p.1, p.2)) =
            (q : ℝ) • ((p.1 : ℝ) • (p.2 : X) + evalList L)
          rw [ih, smul_add, Rat.cast_mul, mul_smul]
      have hL' : evalList L' = (q : ℝ) • evalList Lx := hL_aux Lx
      refine ⟨evalList L', ⟨L', rfl⟩, ?_⟩
      rw [hL', dist_eq_norm]; rw [dist_eq_norm] at hdx; rw [Real.dist_eq] at hq
      have h1 : ‖c • (x - evalList Lx)‖ < ε / 2 := by
        rw [norm_smul, rnA]
        have hlt := mul_lt_mul_of_pos_left hdx (show (0 : ℝ) < |c| + 1 by positivity)
        have hle : |c| * ‖x - evalList Lx‖ ≤ (|c| + 1) * ‖x - evalList Lx‖ :=
          mlR (by linarith) (norm_nonneg _)
        have hcancel : (|c| + 1) * (ε / (2 * (|c| + 1))) = ε / 2 := by field_simp
        linarith
      have h2 : ‖(c - (q : ℝ)) • evalList Lx‖ < ε / 2 := by
        rw [norm_smul, rnA]
        have hlt := mul_lt_mul_of_pos_right hq (show (0 : ℝ) < ‖evalList Lx‖ + 1 by positivity)
        have hle : |c - (q : ℝ)| * ‖evalList Lx‖ ≤ |c - (q : ℝ)| * (‖evalList Lx‖ + 1) :=
          mlL (by linarith) (abs_nonneg _)
        have hcancel : (ε / (2 * (‖evalList Lx‖ + 1))) * (‖evalList Lx‖ + 1) = ε / 2 := by
          field_simp
        linarith
      calc ‖c • x - (q : ℝ) • evalList Lx‖
          = ‖c • (x - evalList Lx) + (c - (q : ℝ)) • evalList Lx‖ := by
              congr 1; rw [smul_sub, sub_smul]; abel
        _ ≤ ‖c • (x - evalList Lx)‖ + ‖(c - (q : ℝ)) • evalList Lx‖ := norm_add_le _ _
        _ < ε / 2 + ε / 2 := add_lt_add h1 h2
        _ = ε := add_halves ε) hv

private lemma rnp_cl {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (hrnp : HasRNP X) (E : Submodule ℝ X) (hE : IsClosed (E : Set X)) :
    HasRNP E := by
  have := prob_1; intro T₀; obtain ⟨g, hg, hTg⟩ := hrnp (E.subtypeL.comp T₀)
  obtain ⟨S, hS_sep, hS_ae⟩ := hg.1.isSeparable_ae_range
  obtain ⟨C, _, hC_cnt, hC_cl⟩ := hS_sep.exists_countable_dense_subset
  let mkX : X →L[ℝ] (X ⧸ E) :=
    E.mkQ.mkContinuous 1 (fun v ↦ by simpa using Submodule.Quotient.norm_mk_le E v)
  let Qsep : Submodule ℝ (X ⧸ E) := (Submodule.span ℝ (mkX '' C)).topologicalClosure
  have : TopologicalSpace.SeparableSpace Qsep :=
    TopologicalSpace.IsSeparable.separableSpace (sep_span (hC_cnt.image (fun v ↦ mkX v))).closure
  obtain ⟨ψSeq, _, hψ_sup⟩ := ex_norming (E := Qsep)
  choose ηSeq hη_ext _ using fun k ↦ exists_extension_norm_eq Qsep (ψSeq k)
  let φSeq : ℕ → (X →L[ℝ] ℝ) := fun k ↦ (ηSeq k).comp mkX
  have hg_in_Q : ∀ᵐ x : UI ∂volume, mkX (g x) ∈ Qsep := by
    filter_upwards [hS_ae] with x hx
    have hmem : mkX (g x) ∈ closure (mkX '' C) :=
      image_closure_subset_closure_image mkX.continuous ⟨g x, hC_cl hx, rfl⟩
    exact closure_minimal (fun _ hq ↦ Submodule.le_topologicalClosure _ (Submodule.subset_span hq))
      (Submodule.isClosed_topologicalClosure _) hmem
  have hφg_zero : ∀ k : ℕ, ∀ᵐ x : UI ∂volume, φSeq k (g x) = 0 := by
    intro k
    have hmem1 : MemLp (fun x : UI ↦ φSeq k (g x)) 1 volume :=
      ((φSeq k).comp_memLp' hg).mono_exponent (by norm_num)
    let fk : B1 := hmem1.toLp _
    have hzero : φSeq k (∫ x : UI, fk x • g x) = 0 := by
      rw [← hTg fk]; simp [φSeq, mkX, (Submodule.Quotient.mk_eq_zero E).mpr (T₀ fk).2]
    have hint : Integrable (fun x : UI ↦ fk x • g x) volume := by
      obtain ⟨M, _, hM⟩ := top_bd hg
      refine Integrable.mono' ((L1.integrable_coeFn fk).norm.mul_const M) ((lpM fk).smul hg.1) ?_
      filter_upwards [hM] with x hx
      rw [norm_smul]; exact mlL hx (norm_nonneg _)
    have hsq : ∫ x : UI, (φSeq k (g x)) ^ 2 = 0 := by
      have hz' : ∫ x : UI, φSeq k (fk x • g x) = 0 :=
        ((φSeq k).integral_comp_comm hint).trans hzero
      rw [← hz']; refine iCA ?_
      filter_upwards [hmem1.coeFn_toLp] with x hx
      rw [map_smul, smul_eq_mul, show fk x = φSeq k (g x) from hx, sq]
    have hsq_int : Integrable (fun x : UI ↦ (φSeq k (g x)) ^ 2) volume := by
      obtain ⟨M, _, hM⟩ := top_bd hg
      exact (MemLp.of_bound (((φSeq k).continuous.comp_aestronglyMeasurable hg.1).pow 2)
        ((‖φSeq k‖ * M) ^ 2) (hM.mono fun x hx ↦ by
          change |φSeq k (g x) ^ 2| ≤ _; rw [abs_pow]
          exact pow_le_pow_left₀ (abs_nonneg _)
            (((φSeq k).le_opNorm _).trans (mlL hx (norm_nonneg _))) 2)
        ).integrable le_rfl
    have hae0 := (integral_eq_zero_iff_of_nonneg_ae
      (evF fun x ↦ sq_nonneg (φSeq k (g x))) hsq_int).mp hsq
    filter_upwards [hae0] with x hx using sq_eq_zero_iff.mp hx
  have hg_in_E : ∀ᵐ x : UI ∂volume, g x ∈ E := by
    have hall : ∀ᵐ x : UI ∂volume, ∀ k : ℕ, φSeq k (g x) = 0 := ae_all_iff.mpr hφg_zero
    filter_upwards [hg_in_Q, hall] with x hxQ hxk
    let q : Qsep := ⟨mkX (g x), hxQ⟩
    have hq0 : ‖q‖ = 0 := by
      rw [hψ_sup q]
      have : ∀ k, |ψSeq k q| = 0 := fun k ↦ by
        have he : ηSeq k q = ψSeq k q := hη_ext k q; rw [← he]; simpa [q, φSeq] using hxk k
      simp [this]
    have hmk0 : Submodule.Quotient.mk (p := E) (g x) = 0 :=
      Subtype.ext_iff.mp (norm_eq_zero.mp hq0)
    exact (Submodule.Quotient.mk_eq_zero E).mp hmk0
  classical
  let g₀ : UI → E := fun x ↦ if hx : g x ∈ E then ⟨g x, hx⟩ else 0
  have hcoe_ae : ∀ᵐ x : UI ∂volume, (g₀ x : X) = g x := by
    filter_upwards [hg_in_E] with x hx; simp [g₀, dif_pos hx]
  have haesm₀ : AEStronglyMeasurable g₀ volume := by
    have hcoeg : AEStronglyMeasurable ((Subtype.val : E → X) ∘ g₀) volume :=
      hg.1.congr (hcoe_ae.mono fun _ h ↦ h.symm)
    exact Topology.IsEmbedding.subtypeVal.aestronglyMeasurable_comp_iff.mp hcoeg
  have hmem₀ : MemLp g₀ ⊤ volume := by
    obtain ⟨M, _, hM⟩ := top_bd hg
    exact memLp_top_of_bound haesm₀ M (by
      filter_upwards [hM, hcoe_ae] with x hx hc
      change ‖(g₀ x : X)‖ ≤ M; rwa [hc])
  have : CompleteSpace E := hE.completeSpace_coe; refine ⟨g₀, hmem₀, fun f ↦ ?_⟩
  apply Subtype.ext
  have hint₀ : Integrable (fun x : UI ↦ f x • g₀ x) volume :=
    top_smul hmem₀ (L1.integrable_coeFn f)
  have hcomm : E.subtypeL (∫ x : UI, f x • g₀ x) = ∫ x : UI, f x • g x :=
    (E.subtypeL.integral_comp_comm hint₀).symm.trans
      (iCA (hcoe_ae.mono fun x hx ↦ by
        change f x • (g₀ x : X) = f x • g x; rw [hx]))
  exact (hTg f).trans hcomm.symm

/-! ## Section 3: Self-contained finite Frieze-Kannan and KKLS step-martingale limit -/

/-- Block average of a scalar matrix `w : Fin N → Fin N → ℝ` along `π : Fin N → Fin Q` at
vertices `(u, v)`. Since `u ∈ π⁻¹(π u)` and `v ∈ π⁻¹(π v)`, denominators are positive. -/
private noncomputable def blkAvg {N Q : ℕ} (π : Fin N → Fin Q)
    (w : Fin N → Fin N → ℝ) (u v : Fin N) : ℝ :=
  let Pu := Finset.univ.filter fun u' : Fin N ↦ π u' = π u
  let Pv := Finset.univ.filter fun v' : Fin N ↦ π v' = π v
  (∑ u' ∈ Pu, ∑ v' ∈ Pv, w u' v') / ((Pu.card : ℝ) * (Pv.card : ℝ))

/-- Mean-square energy of `blkAvg π w`. -/
private noncomputable def blkEng {N Q : ℕ} (π : Fin N → Fin Q)
    (w : Fin N → Fin N → ℝ) : ℝ :=
  (∑ u : Fin N, ∑ v : Fin N, (blkAvg π w u v) ^ 2) / (N : ℝ) ^ 2

private lemma sum_fib {N Q : ℕ} (π : Fin N → Fin Q) (f : Fin N → ℝ) :
    ∑ u : Fin N, f u = ∑ a : Fin Q, ∑ u ∈ Finset.univ.filter (fun x ↦ π x = a), f u :=
  (Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) f).symm

private lemma sum_bAvg {N Q Q' : ℕ} (π : Fin N → Fin Q) (π' : Fin N → Fin Q')
    (href : ∀ u u', π' u = π' u' → π u = π u')
    (w g : Fin N → Fin N → ℝ)
    (hg : ∀ u u' v v', π u = π u' → π v = π v' → g u v = g u' v') :
    ∑ u : Fin N, ∑ v : Fin N, g u v * (blkAvg π' w u v - w u v) = 0 := by
  have h1 : ∀ a b : Fin Q',
      ∑ u ∈ Finset.univ.filter (fun x ↦ π' x = a), ∑ v ∈ Finset.univ.filter (fun x ↦ π' x = b),
          g u v * (blkAvg π' w u v - w u v) = 0 := by
    intro a b; set Pa := Finset.univ.filter fun x : Fin N ↦ π' x = a
    set Pb := Finset.univ.filter fun x : Fin N ↦ π' x = b
    rcases Pa.eq_empty_or_nonempty with hPa | ⟨u₀, hu₀⟩
    · simp [hPa]
    rcases Pb.eq_empty_or_nonempty with hPb | ⟨v₀, hv₀⟩
    · simp [hPb]
    have hu₀' : π' u₀ = a := (Finset.mem_filter.mp hu₀).2
    have hv₀' : π' v₀ = b := (Finset.mem_filter.mp hv₀).2
    have hconst : ∀ u ∈ Pa, ∀ v ∈ Pb,
        g u v * (blkAvg π' w u v - w u v) =
          g u₀ v₀ * (blkAvg π' w u₀ v₀ - w u v) := by
      intro u hu v hv; have hu' : π' u = a := (Finset.mem_filter.mp hu).2
      have hv' : π' v = b := (Finset.mem_filter.mp hv).2
      rw [hg u u₀ v v₀ (href u u₀ (hu'.trans hu₀'.symm)) (href v v₀ (hv'.trans hv₀'.symm))]; congr 2
      simp only [blkAvg, hu', hv', hu₀', hv₀']
    trans ∑ u ∈ Pa, ∑ v ∈ Pb, g u₀ v₀ * (blkAvg π' w u₀ v₀ - w u v)
    · exact Finset.sum_congr rfl fun u hu ↦ Finset.sum_congr rfl fun v hv ↦ hconst u hu v hv
    simp_rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    suffices (Pa.card : ℝ) * ((Pb.card : ℝ) * blkAvg π' w u₀ v₀) -
        ∑ u ∈ Pa, ∑ v ∈ Pb, w u v = 0 by rw [this, mul_zero]
    have hca : (0 : ℝ) < (Pa.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨u₀, hu₀⟩)
    have hcb : (0 : ℝ) < (Pb.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨v₀, hv₀⟩)
    have hba : blkAvg π' w u₀ v₀ =
        (∑ u ∈ Pa, ∑ v ∈ Pb, w u v) / ((Pa.card : ℝ) * (Pb.card : ℝ)) := by
      simp only [blkAvg, hu₀', hv₀', Pa, Pb]
    rw [hba, ← mul_assoc, mul_div_cancel₀ _ (mul_pos hca hcb).ne', sub_self]
  rw [sum_fib π']; refine fSZ fun a _ ↦ ?_
  trans ∑ b : Fin Q', ∑ u ∈ Finset.univ.filter (fun x ↦ π' x = a),
      ∑ v ∈ Finset.univ.filter (fun x ↦ π' x = b), g u v * (blkAvg π' w u v - w u v)
  · simp_rw [Finset.sum_congr rfl (fun u _ ↦ sum_fib π' _)]
    exact Finset.sum_comm
  · exact fSZ fun b _ ↦ h1 a b

private lemma bEng_le {N Q : ℕ} (hN : 0 < N) (π : Fin N → Fin Q)
    (w : Fin N → Fin N → ℝ) :
    0 ≤ blkEng π w ∧
      blkEng π w ≤ (∑ u : Fin N, ∑ v : Fin N, (w u v) ^ 2) / (N : ℝ) ^ 2 := by
  refine ⟨by unfold blkEng; positivity, ?_⟩
  unfold blkEng; refine dLR ?_ (by positivity)
  have horth := sum_bAvg π π (fun _ _ h ↦ h) w (blkAvg π w)
    (fun u u' v v' hu hv ↦ by simp only [blkAvg, hu, hv])
  have hid : (∑ u : Fin N, ∑ v : Fin N, (w u v) ^ 2) -
      (∑ u : Fin N, ∑ v : Fin N, (blkAvg π w u v) ^ 2) =
      (∑ u : Fin N, ∑ v : Fin N, (w u v - blkAvg π w u v) ^ 2) -
      2 * (∑ u : Fin N, ∑ v : Fin N, blkAvg π w u v * (blkAvg π w u v - w u v)) := by
    simp only [← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by ring
  have hnn : 0 ≤ ∑ u : Fin N, ∑ v : Fin N, (w u v - blkAvg π w u v) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have _ := hN; linarith

private lemma bEng_sub {N Q Q' : ℕ} (π : Fin N → Fin Q) (π' : Fin N → Fin Q')
    (href : ∀ u u', π' u = π' u' → π u = π u') (w : Fin N → Fin N → ℝ) :
    blkEng π' w - blkEng π w = (∑ u : Fin N, ∑ v : Fin N, (blkAvg π' w u v - blkAvg π w u v) ^ 2) /
        (N : ℝ) ^ 2 := by
  unfold blkEng; rw [← sub_div]; congr 1
  have h1 := sum_bAvg π π (fun _ _ h ↦ h) w (blkAvg π w)
    (fun u u' v v' hu hv ↦ by simp only [blkAvg, hu, hv])
  have h2 := sum_bAvg π π' href w (blkAvg π w)
    (fun u u' v v' hu hv ↦ by simp only [blkAvg, hu, hv])
  have horth : ∑ u : Fin N, ∑ v : Fin N,
      blkAvg π w u v * (blkAvg π' w u v - blkAvg π w u v) = 0 := by
    have : ∑ u : Fin N, ∑ v : Fin N,
        blkAvg π w u v * (blkAvg π' w u v - blkAvg π w u v) =
        (∑ u : Fin N, ∑ v : Fin N, blkAvg π w u v * (blkAvg π' w u v - w u v)) -
        (∑ u : Fin N, ∑ v : Fin N, blkAvg π w u v * (blkAvg π w u v - w u v)) := by
      simp only [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by ring
    rw [this, h2, h1, sub_self]
  have hid : (∑ u : Fin N, ∑ v : Fin N, (blkAvg π' w u v) ^ 2) -
      (∑ u : Fin N, ∑ v : Fin N, (blkAvg π w u v) ^ 2) =
      (∑ u : Fin N, ∑ v : Fin N, (blkAvg π' w u v - blkAvg π w u v) ^ 2) +
      2 * (∑ u : Fin N, ∑ v : Fin N,
        blkAvg π w u v * (blkAvg π' w u v - blkAvg π w u v)) := by
    have h2m : 2 * (∑ u : Fin N, ∑ v : Fin N,
          blkAvg π w u v * (blkAvg π' w u v - blkAvg π w u v)) =
        ∑ u : Fin N, ∑ v : Fin N,
          2 * (blkAvg π w u v * (blkAvg π' w u v - blkAvg π w u v)) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
    rw [h2m, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun u _ ↦ by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun v _ ↦ by ring
  rw [hid, horth, mul_zero, add_zero]

/-- Simultaneous finite Frieze-Kannan refinement: given any `π : Fin N → Fin Q` (`N ≥ 1`),
`k` scalar matrices `w : Fin k → Fin N → Fin N → ℝ` with total `L^2` energy `≤ B`, and `ε > 0`,
for `t ≥ B / ε^2` (specifically any `t : ℕ` with `B < (t + 1) * ε^2`), there exists
`β : Fin N → Fin (4 ^ t)` such that the joint partition `u ↦ fProdE (π u, β u)` has
cut-norm defect `≤ ε` on every `w r`. -/
private lemma fk_refine {N Q k : ℕ} (hN : 0 < N) (π : Fin N → Fin Q)
    (w : Fin k → Fin N → Fin N → ℝ) {ε : ℝ} (hε : 0 < ε) (t : ℕ)
    (ht : (∑ r : Fin k, (∑ u : Fin N, ∑ v : Fin N, (w r u v) ^ 2) / (N : ℝ) ^ 2) -
        (∑ r : Fin k, blkEng π (w r)) < ((t + 1 : ℕ) : ℝ) * ε ^ 2) :
    ∃ β : Fin N → Fin (4 ^ t),
      let π' : Fin N → Fin (Q * 4 ^ t) := fun u ↦ fProdE (π u, β u)
      ∀ (r : Fin k) (S T : Finset (Fin N)),
        |(∑ u ∈ S, ∑ v ∈ T, (w r u v - blkAvg π' (w r) u v)) / (N : ℝ) ^ 2| ≤ ε := by
  have hstep : ∀ {Q₀ : ℕ} (π₀ : Fin N → Fin Q₀),
      (¬ ∀ (r : Fin k) (S T : Finset (Fin N)),
        |(∑ u ∈ S, ∑ v ∈ T, (w r u v - blkAvg π₀ (w r) u v)) / (N : ℝ) ^ 2| ≤ ε) →
      ∃ γ : Fin N → Fin 4, ∑ j : Fin k, blkEng π₀ (w j) + ε ^ 2 ≤
        ∑ j : Fin k, blkEng (fun u ↦ fProdE (π₀ u, γ u)) (w j) := by
    intro Q₀ π₀ hnok
    have hex : ∃ (r : Fin k) (S T : Finset (Fin N)),
        ε < |(∑ u ∈ S, ∑ v ∈ T, (w r u v - blkAvg π₀ (w r) u v)) / (N : ℝ) ^ 2| := by
      by_contra hno; exact hnok fun r S T ↦ le_of_not_gt fun h ↦ hno ⟨r, S, T, h⟩
    obtain ⟨r, S, T, hgt'⟩ := hex; classical
      let γ : Fin N → Fin 4 := fun u ↦
        ⟨(if u ∈ S then 2 else 0) + (if u ∈ T then 1 else 0), by split_ifs <;> omega⟩
      let π₁ : Fin N → Fin (Q₀ * 4) := fun u ↦ fProdE (π₀ u, γ u)
      have href : ∀ u u', π₁ u = π₁ u' → π₀ u = π₀ u' := fun u u' h ↦
        (Prod.mk.inj (fProdE.injective h)).1
      have hS_inv : ∀ u u', π₁ u = π₁ u' → (u ∈ S ↔ u' ∈ S) := by
        intro u u' h
        have hγ : (γ u).val = (γ u').val :=
          congr_arg Fin.val (Prod.mk.inj (fProdE.injective h)).2
        have hγS : ∀ x, x ∈ S ↔ (γ x).1 = 2 ∨ (γ x).1 = 3 := fun x ↦ by
          dsimp only [γ]; by_cases hxS : x ∈ S <;> by_cases hxT : x ∈ T <;> simp [hxS, hxT]
        rw [hγS u, hγS u', hγ]
      have hT_inv : ∀ u u', π₁ u = π₁ u' → (u ∈ T ↔ u' ∈ T) := by
        intro u u' h
        have hγ : (γ u).val = (γ u').val :=
          congr_arg Fin.val (Prod.mk.inj (fProdE.injective h)).2
        have hγT : ∀ x, x ∈ T ↔ (γ x).1 = 1 ∨ (γ x).1 = 3 := fun x ↦ by
          dsimp only [γ]; by_cases hxS : x ∈ S <;> by_cases hxT : x ∈ T <;> simp [hxS, hxT]
        rw [hγT u, hγT u', hγ]
      have hST_eq : ∑ u ∈ S, ∑ v ∈ T, w r u v = ∑ u ∈ S, ∑ v ∈ T, blkAvg π₁ (w r) u v := by
        have hind := sum_bAvg π₁ π₁ (fun _ _ h ↦ h) (w r)
          (fun u v ↦ if u ∈ S ∧ v ∈ T then 1 else 0)
          (fun u u' v v' hu hv ↦ by simp only [hS_inv u u' hu, hT_inv v v' hv])
        have hsum : ∑ u : Fin N, ∑ v : Fin N,
            (if u ∈ S ∧ v ∈ T then (1 : ℝ) else 0) * (blkAvg π₁ (w r) u v - w r u v) =
            (∑ u ∈ S, ∑ v ∈ T, blkAvg π₁ (w r) u v) - (∑ u ∈ S, ∑ v ∈ T, w r u v) := by
          rw [← Finset.sum_sub_distrib]
          refine (Finset.sum_subset (Finset.subset_univ S) (fun u _ hu ↦ by simp [hu])).symm.trans
            ?_
          refine Finset.sum_congr rfl fun u hu ↦ ?_
          rw [← Finset.sum_sub_distrib]
          refine (Finset.sum_subset (Finset.subset_univ T)
            (fun v _ hv ↦ by simp [hu, hv])).symm.trans ?_
          exact Finset.sum_congr rfl fun v hv ↦ by simp [hu, hv]
        linarith
      have hjump : ε ^ 2 < (∑ j : Fin k, blkEng π₁ (w j)) -
          (∑ j : Fin k, blkEng π₀ (w j)) := by
        have hsq : ε ^ 2 <
            ((∑ u ∈ S, ∑ v ∈ T, (blkAvg π₁ (w r) u v - blkAvg π₀ (w r) u v)) /
              (N : ℝ) ^ 2) ^ 2 := by
          have heq_s : ∑ u ∈ S, ∑ v ∈ T, (w r u v - blkAvg π₀ (w r) u v) =
              ∑ u ∈ S, ∑ v ∈ T, (blkAvg π₁ (w r) u v - blkAvg π₀ (w r) u v) := by
            simp only [Finset.sum_sub_distrib, hST_eq]
          rw [← heq_s]; exact sq_lt_sq.mpr (by rwa [abs_of_pos hε])
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq (S ×ˢ T) (fun _ ↦ (1 : ℝ))
          (fun p ↦ blkAvg π₁ (w r) p.1 p.2 - blkAvg π₀ (w r) p.1 p.2)
        simp only [one_pow, one_mul, Finset.sum_const, Finset.card_product, nsmul_eq_mul,
          mul_one, Finset.sum_product] at hcs
        have hcard_le : ((S.card * T.card : ℕ) : ℝ) ≤ (N : ℝ) ^ 2 := by
          rw [sq]
          exact_mod_cast Nat.mul_le_mul ((Finset.card_le_univ S).trans (by simp))
            ((Finset.card_le_univ T).trans (by simp))
        have hsub_all :
            ∑ u ∈ S, ∑ v ∈ T, (blkAvg π₁ (w r) u v - blkAvg π₀ (w r) u v) ^ 2 ≤
            ∑ u : Fin N, ∑ v : Fin N, (blkAvg π₁ (w r) u v - blkAvg π₀ (w r) u v) ^ 2 :=
          (fsL fun u _ ↦ Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _).trans
            (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        have hN2pos : (0 : ℝ) < (N : ℝ) ^ 2 := by positivity
        have hr_le : ((∑ u ∈ S, ∑ v ∈ T,
            (blkAvg π₁ (w r) u v - blkAvg π₀ (w r) u v)) / (N : ℝ) ^ 2) ^ 2 ≤
            blkEng π₁ (w r) - blkEng π₀ (w r) := by
          rw [bEng_sub π₀ π₁ href (w r), div_pow,
            div_le_div_iff₀ (by positivity) hN2pos]
          have hstep : (∑ u ∈ S, ∑ v ∈ T,
              (blkAvg π₁ (w r) u v - blkAvg π₀ (w r) u v)) ^ 2 ≤
              (N : ℝ) ^ 2 * ∑ u : Fin N, ∑ v : Fin N,
                (blkAvg π₁ (w r) u v - blkAvg π₀ (w r) u v) ^ 2 := by
            calc (∑ u ∈ S, ∑ v ∈ T, (blkAvg π₁ (w r) u v - blkAvg π₀ (w r) u v)) ^ 2
                ≤ ((S.card : ℝ) * (T.card : ℝ)) *
                    ∑ u ∈ S, ∑ v ∈ T, (blkAvg π₁ (w r) u v - blkAvg π₀ (w r) u v) ^ 2 := by
                  simpa only [Finset.sum_sub_distrib, Nat.cast_mul] using hcs
              _ ≤ (N : ℝ) ^ 2 * ∑ u : Fin N, ∑ v : Fin N,
                    (blkAvg π₁ (w r) u v - blkAvg π₀ (w r) u v) ^ 2 :=
                  mul_le_mul (by exact_mod_cast hcard_le) hsub_all
                    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
                    hN2pos.le
          nlinarith
        rw [← Finset.sum_sub_distrib]
        have hsingle : blkEng π₁ (w r) - blkEng π₀ (w r) ≤
            ∑ j : Fin k, (blkEng π₁ (w j) - blkEng π₀ (w j)) :=
          Finset.single_le_sum (f := fun j : Fin k ↦ blkEng π₁ (w j) - blkEng π₀ (w j)) (fun j _ ↦
            by
            rw [bEng_sub π₀ π₁ href (w j)]
            exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
              (sq_nonneg _)) (Finset.mem_univ r)
        linarith
      exact ⟨γ, by linarith⟩
  have htriv : ∀ {Q₀ m : ℕ} (hm : 0 < m) (π₀ : Fin N → Fin Q₀) (r : Fin k) (u v : Fin N),
      blkAvg (fun x ↦ fProdE (π₀ x, (⟨0, hm⟩ : Fin m))) (w r) u v =
        blkAvg π₀ (w r) u v := fun hm π₀ r u v ↦ by
    have hiff : ∀ x y : Fin N, fProdE (π₀ x, (⟨0, hm⟩ : Fin _)) =
        fProdE (π₀ y, ⟨0, hm⟩) ↔ π₀ x = π₀ y := fun _ _ ↦ by
      simp only [fProdE.injective.eq_iff, Prod.mk.injEq, and_true]
    simp only [blkAvg, hiff]
  induction t generalizing Q π with
  | zero =>
    by_cases hok : ∀ (r : Fin k) (S T : Finset (Fin N)),
        |(∑ u ∈ S, ∑ v ∈ T, (w r u v - blkAvg π (w r) u v)) / (N : ℝ) ^ 2| ≤ ε
    · exact ⟨fun _ ↦ ⟨0, by norm_num⟩, fun r S T ↦ by
        simp_rw [htriv (by norm_num : 0 < 4 ^ 0) π r]; exact hok r S T⟩
    · obtain ⟨γ, hγ⟩ := hstep π hok
      have hub : ∑ j : Fin k, blkEng (fun u ↦ fProdE (π u, γ u)) (w j) ≤
          ∑ j : Fin k, (∑ u : Fin N, ∑ v : Fin N, (w j u v) ^ 2) / (N : ℝ) ^ 2 :=
        fsL fun j _ ↦ (bEng_le hN _ (w j)).2
      simp only [Nat.zero_add, Nat.cast_one, one_mul] at ht; linarith
  | succ t' ih =>
    by_cases hok : ∀ (r : Fin k) (S T : Finset (Fin N)),
        |(∑ u ∈ S, ∑ v ∈ T, (w r u v - blkAvg π (w r) u v)) / (N : ℝ) ^ 2| ≤ ε
    · exact ⟨fun _ ↦ ⟨0, by positivity⟩, fun r S T ↦ by
        simp_rw [htriv (by positivity : 0 < 4 ^ (t' + 1)) π r]; exact hok r S T⟩
    · obtain ⟨γ, htot_inc⟩ := hstep π hok
      let π₁ : Fin N → Fin (Q * 4) := fun u ↦ fProdE (π u, γ u)
      have ht' : (∑ j : Fin k, (∑ u : Fin N, ∑ v : Fin N, (w j u v) ^ 2) / (N : ℝ) ^ 2) -
          (∑ j : Fin k, blkEng π₁ (w j)) < ((t' + 1 : ℕ) : ℝ) * ε ^ 2 := by
        have hcast : ((t' + 1 + 1 : ℕ) : ℝ) * ε ^ 2 = ((t' + 1 : ℕ) : ℝ) * ε ^ 2 + ε ^ 2 := by
          push_cast; ring
        linarith
      obtain ⟨β', hβ'⟩ := ih π₁ ht'
      let e4 : Fin 4 × Fin (4 ^ t') ≃ Fin (4 ^ (t' + 1)) :=
        fProdE.trans (finCongr (by rw [pow_succ']))
      refine ⟨fun u ↦ e4 (γ u, β' u), ?_⟩
      intro π' r₀ S₀ T₀
      have hiff : ∀ x y : Fin N, π' x = π' y ↔
          fProdE (π₁ x, β' x) = fProdE (π₁ y, β' y) := by
        intro x y
        simp only [π', π₁, fProdE.injective.eq_iff, e4.injective.eq_iff, Prod.mk.injEq, and_assoc]
      have hsame : ∀ u v, blkAvg π' (w r₀) u v =
          blkAvg (fun x ↦ fProdE (π₁ x, β' x)) (w r₀) u v := by
        intro u v; simp only [blkAvg, hiff]
      simpa [hsame] using hβ' r₀ S₀ T₀

/-- Bilinear cut-norm bound: if `|∑_{u ∈ S, v ∈ T} Δ u v| ≤ δ` for all `S, T`, then for all
`f, g : Fin N → ℝ` with `|f u| ≤ R` and `|g v| ≤ R` (`R ≥ 0`),
`|∑_{u, v} Δ u v * f u * g v| ≤ 4 * R^2 * δ`. -/
private lemma bilin_cut {N : ℕ} (Δ : Fin N → Fin N → ℝ) {δ R : ℝ}
    (hδ : 0 ≤ δ) (hR : 0 ≤ R)
    (hcut : ∀ S T : Finset (Fin N), |∑ u ∈ S, ∑ v ∈ T, Δ u v| ≤ δ)
    (f g : Fin N → ℝ) (hf : ∀ u, |f u| ≤ R) (hg : ∀ v, |g v| ≤ R) :
    |∑ u : Fin N, ∑ v : Fin N, Δ u v * f u * g v| ≤ 4 * R ^ 2 * δ := by
  have h01 : ∀ a b : Fin N → ℝ, (∀ u, 0 ≤ a u ∧ a u ≤ 1) → (∀ v, 0 ≤ b v ∧ b v ≤ 1) →
      |∑ u : Fin N, ∑ v : Fin N, Δ u v * a u * b v| ≤ δ := by
    intro a b ha hb
    have hround1 : ∀ (c : Fin N → ℝ) (w : Fin N → ℝ), (∀ u, 0 ≤ w u ∧ w u ≤ 1) →
        ∃ S : Finset (Fin N), |∑ u : Fin N, c u * w u| ≤ |∑ u ∈ S, c u| := by
      intro c w hw
      have haux : ∀ (A : Finset (Fin N)),
          ∃ S ⊆ A, |∑ u ∈ A, c u * w u + ∑ u ∈ Aᶜ, c u * w u| ≤
            |∑ u ∈ S, c u + ∑ u ∈ Aᶜ, c u * w u| := by
        intro A
        induction A using Finset.induction_on with
        | empty => exact ⟨∅, Finset.Subset.refl _, by simp⟩
        | @insert i A hi ih =>
          obtain ⟨S, hSA, hle⟩ := ih
          have hsplit : ∑ u ∈ S, c u + ∑ u ∈ Aᶜ, c u * w u =
              c i * w i + (∑ u ∈ S, c u + ∑ u ∈ (insert i A)ᶜ, c u * w u) := by
            have hAc : Aᶜ = insert i (insert i A)ᶜ := by
              ext x; simp only [Finset.mem_compl, Finset.mem_insert]; by_cases h : x = i <;>
                simp_all
            rw [hAc, Finset.sum_insert (by simp)]; ring
          set rest := ∑ u ∈ S, c u + ∑ u ∈ (insert i A)ᶜ, c u * w u
          have hconv : |c i * w i + rest| ≤ max |rest| |c i + rest| := by
            have hwi := hw i
            have hid : c i * w i + rest = (1 - w i) * rest + w i * (c i + rest) := by ring
            rw [hid]
            calc |(1 - w i) * rest + w i * (c i + rest)|
                ≤ |(1 - w i) * rest| + |w i * (c i + rest)| := abs_add_le _ _
              _ = (1 - w i) * |rest| + w i * |c i + rest| := by
                  rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg hwi.1]
              _ ≤ (1 - w i) * max |rest| |c i + rest| + w i * max |rest| |c i + rest| :=
                  add_le_add (mlL (le_max_left _ _) (by linarith))
                    (mlL (le_max_right _ _) hwi.1)
              _ = max |rest| |c i + rest| := by ring
          have hlhs : ∑ u ∈ insert i A, c u * w u + ∑ u ∈ (insert i A)ᶜ, c u * w u =
              ∑ u ∈ A, c u * w u + ∑ u ∈ Aᶜ, c u * w u := by
            rw [Finset.sum_add_sum_compl, Finset.sum_add_sum_compl]
          rcases le_total |rest| |c i + rest| with hm | hm
          · refine ⟨insert i S, Finset.insert_subset_insert i hSA, ?_⟩
            rw [hlhs, Finset.sum_insert (fun h ↦ hi (hSA h))]
            rw [add_assoc]; exact hle.trans (by
              rw [hsplit]; exact hconv.trans (by rw [max_eq_right hm]))
          · refine ⟨S, hSA.trans (Finset.subset_insert i A), ?_⟩
            rw [hlhs]
            exact hle.trans (by rw [hsplit]; exact hconv.trans (by rw [max_eq_left hm]))
      obtain ⟨S, _, hS⟩ := haux Finset.univ; exact ⟨S, by simpa using hS⟩
    have hlhs : ∑ u : Fin N, ∑ v : Fin N, Δ u v * a u * b v =
        ∑ u : Fin N, (∑ v : Fin N, Δ u v * b v) * a u := by
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun v _ ↦ by ring
    obtain ⟨S, hS⟩ := hround1 (fun u ↦ ∑ v : Fin N, Δ u v * b v) a ha
    have hswap : ∑ u ∈ S, ∑ v : Fin N, Δ u v * b v = ∑ v : Fin N, (∑ u ∈ S, Δ u v) * b v := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun v _ ↦ (Finset.sum_mul _ _ _).symm
    obtain ⟨T, hT⟩ := hround1 (fun v ↦ ∑ u ∈ S, Δ u v) b hb; rw [hlhs]; refine hS.trans ?_
    rw [hswap]; refine hT.trans ?_
    rw [Finset.sum_comm]; exact hcut S T
  by_cases hR0 : R = 0
  · subst hR0; have hf0 : ∀ u, f u = 0 := fun u ↦ abs_nonpos_iff.mp (hf u); simp [hf0]
  have hRpos : 0 < R := lt_of_le_of_ne hR (Ne.symm hR0)
  let fp : Fin N → ℝ := fun u ↦ max (f u) 0 / R
  let fm : Fin N → ℝ := fun u ↦ max (-f u) 0 / R
  let gp : Fin N → ℝ := fun v ↦ max (g v) 0 / R
  let gm : Fin N → ℝ := fun v ↦ max (-g v) 0 / R
  have hfp : ∀ u, 0 ≤ fp u ∧ fp u ≤ 1 := fun u ↦
    ⟨by positivity, (div_le_one hRpos).mpr (max_le ((le_abs_self _).trans (hf u)) hR)⟩
  have hfm : ∀ u, 0 ≤ fm u ∧ fm u ≤ 1 := fun u ↦
    ⟨by positivity, (div_le_one hRpos).mpr (max_le ((neg_le_abs _).trans (hf u)) hR)⟩
  have hgp : ∀ v, 0 ≤ gp v ∧ gp v ≤ 1 := fun v ↦
    ⟨by positivity, (div_le_one hRpos).mpr (max_le ((le_abs_self _).trans (hg v)) hR)⟩
  have hgm : ∀ v, 0 ≤ gm v ∧ gm v ≤ 1 := fun v ↦
    ⟨by positivity, (div_le_one hRpos).mpr (max_le ((neg_le_abs _).trans (hg v)) hR)⟩
  have hfd : ∀ u, f u = R * (fp u - fm u) := by
    intro u; dsimp only [fp, fm]; rw [← sub_div, mul_div_cancel₀ _ hRpos.ne']
    rcases le_total 0 (f u) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith), sub_zero]
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  have hgd : ∀ v, g v = R * (gp v - gm v) := by
    intro v; dsimp only [gp, gm]; rw [← sub_div, mul_div_cancel₀ _ hRpos.ne']
    rcases le_total 0 (g v) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith), sub_zero]
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  have hdecomp : ∑ u : Fin N, ∑ v : Fin N, Δ u v * f u * g v =
      R ^ 2 * ((∑ u, ∑ v, Δ u v * fp u * gp v) - (∑ u, ∑ v, Δ u v * fp u * gm v) -
        (∑ u, ∑ v, Δ u v * fm u * gp v) + (∑ u, ∑ v, Δ u v * fm u * gm v)) := by
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ ↦ by rw [hfd u, hgd v]; ring
  rw [hdecomp, abs_mul, abs_of_nonneg (sq_nonneg R)]; have h1 := h01 fp gp hfp hgp
  have h2 := h01 fp gm hfp hgm; have h3 := h01 fm gp hfm hgp; have h4 := h01 fm gm hfm hgm
  have hsum4 : |(∑ u, ∑ v, Δ u v * fp u * gp v) - (∑ u, ∑ v, Δ u v * fp u * gm v) -
      (∑ u, ∑ v, Δ u v * fm u * gp v) + (∑ u, ∑ v, Δ u v * fm u * gm v)| ≤ 4 * δ := by
    calc _ ≤ |∑ u, ∑ v, Δ u v * fp u * gp v| + |∑ u, ∑ v, Δ u v * fp u * gm v| +
            |∑ u, ∑ v, Δ u v * fm u * gp v| + |∑ u, ∑ v, Δ u v * fm u * gm v| := by
          have h1 := abs_add_le (∑ u, ∑ v, Δ u v * fp u * gp v - ∑ u, ∑ v, Δ u v * fp u * gm v -
            ∑ u, ∑ v, Δ u v * fm u * gp v) (∑ u, ∑ v, Δ u v * fm u * gm v)
          have h2 := abs_sub (∑ u, ∑ v, Δ u v * fp u * gp v - ∑ u, ∑ v, Δ u v * fp u * gm v)
            (∑ u, ∑ v, Δ u v * fm u * gp v)
          have h3 := abs_sub (∑ u, ∑ v, Δ u v * fp u * gp v) (∑ u, ∑ v, Δ u v * fp u * gm v)
          linarith
      _ ≤ 4 * δ := by linarith
  have _ := hδ; nlinarith [sq_nonneg R]

/-- Finite average moment bound for products of matrices evaluated on pairs `(φ (a i), φ (b i))`
with `a i ≠ b i`. -/
private lemma finite_prod_moment_bound {N V : ℕ} (hN : 0 < N) {ι : Type*} (s : Finset ι)
    (a b : ι → Fin V) (hab : ∀ i ∈ s, a i ≠ b i)
    (H : ι → Fin N → Fin N → ℝ) {M : ℝ} (hM : 1 ≤ M)
    (hH : ∀ i ∈ s, (∑ u : Fin N, ∑ v : Fin N, |H i u v| ^ s.card) / (N : ℝ) ^ 2 ≤ M) :
    (∑ φ : Fin V → Fin N, ∏ i ∈ s, |H i (φ (a i)) (φ (b i))|) / (N : ℝ) ^ V ≤ M := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp only [Finset.prod_empty, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow]
    rw [div_self (by positivity)]; exact hM
  have hpair_avg : ∀ (x y : Fin V), x ≠ y → ∀ (g : Fin N → Fin N → ℝ),
      (∑ φ : Fin V → Fin N, g (φ x) (φ y)) / (N : ℝ) ^ V =
        (∑ u : Fin N, ∑ v : Fin N, g u v) / (N : ℝ) ^ 2 := by
    intro x y hxy g
    classical
    let rest := Finset.univ.filter fun w : Fin V ↦ w ≠ x ∧ w ≠ y
    have hcard_rest : rest.card + 2 = V := by
      have hc : restᶜ = {x, y} := by ext w; simp [rest, or_iff_not_imp_left]
      have ht := Finset.card_add_card_compl rest
      rw [hc, Finset.card_pair hxy, Fintype.card_fin] at ht; exact ht
    let eqv : (Fin V → Fin N) ≃ (Fin N × Fin N × (rest → Fin N)) :=
      { toFun := fun φ ↦ (φ x, φ y, fun w ↦ φ w.1)
        invFun := fun p w ↦ if hwx : w = x then p.1 else if hwy : w = y then p.2.1
          else p.2.2 ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwx, hwy⟩⟩
        left_inv := fun φ ↦ by ext w; dsimp only; split_ifs with h1 h2 <;> simp_all
        right_inv := fun ⟨u, v, ψ⟩ ↦ by
          refine Prod.ext (by simp) (Prod.ext (by simp [hxy.symm]) ?_)
          ext ⟨w, hw⟩
          have hw' := (Finset.mem_filter.mp hw).2
          simp [hw'.1, hw'.2] }
    have hse : (∑ φ : Fin V → Fin N, g (φ x) (φ y)) =
        ∑ u : Fin N, ∑ v : Fin N, ∑ _ψ : rest → Fin N, g u v := by
      refine (Fintype.sum_equiv eqv _ (fun p ↦ g p.1 p.2.1) (fun φ ↦ by simp [eqv])).trans ?_
      rw [Fintype.sum_prod_type]; exact Finset.sum_congr rfl fun _ _ ↦ Fintype.sum_prod_type _
    rw [hse]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_coe, nsmul_eq_mul, Nat.cast_pow]
    have hpow : (N : ℝ) ^ V = (N : ℝ) ^ rest.card * (N : ℝ) ^ 2 := by
      conv_lhs => rw [← hcard_rest, pow_add]
    have hNr : (0 : ℝ) < (N : ℝ) ^ rest.card := by positivity
    simp_rw [← Finset.mul_sum]
    rw [hpow, mul_div_mul_left _ _ hNr.ne']
  have hle : (∑ φ : Fin V → Fin N, ∏ i ∈ s, |H i (φ (a i)) (φ (b i))|) / (N : ℝ) ^ V ≤
      (∑ i ∈ s, (∑ φ : Fin V → Fin N, |H i (φ (a i)) (φ (b i))| ^ s.card) / (N : ℝ) ^ V) /
        (s.card : ℝ) := by
    have h1 : ∑ φ : Fin V → Fin N, ∏ i ∈ s, |H i (φ (a i)) (φ (b i))| ≤
        ∑ φ : Fin V → Fin N, (∑ i ∈ s, |H i (φ (a i)) (φ (b i))| ^ s.card) / (s.card : ℝ) :=
      fsL fun φ _ ↦ prod_mp s hne _ (fun _ _ ↦ abs_nonneg _)
    calc _ ≤ (∑ φ : Fin V → Fin N,
            (∑ i ∈ s, |H i (φ (a i)) (φ (b i))| ^ s.card) / (s.card : ℝ)) / (N : ℝ) ^ V :=
          dLR h1 (by positivity)
      _ = _ := by rw [← Finset.sum_div, div_right_comm, Finset.sum_comm, Finset.sum_div]
  refine hle.trans ?_
  have hcpos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hne.card_pos; rw [div_le_iff₀ hcpos]
  calc ∑ i ∈ s, (∑ φ : Fin V → Fin N, |H i (φ (a i)) (φ (b i))| ^ s.card) / (N : ℝ) ^ V
      = ∑ i ∈ s, (∑ u : Fin N, ∑ v : Fin N, |H i u v| ^ s.card) / (N : ℝ) ^ 2 :=
        Finset.sum_congr rfl fun i hi ↦ hpair_avg (a i) (b i) (hab i hi) (fun u v ↦ |H i u v| ^
          s.card)
    _ ≤ ∑ _i ∈ s, M := fsL fun i hi ↦ hH i hi
    _ = M * (s.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- Truncated finite counting lemma for a simple graph: if `A i` and `B i` satisfy
cut-norm defect `≤ δ` (`δ ≥ 0`) and `(2 * |E|)`-th moment `≤ M` (`M ≥ 1`), then for every `R ≥ 1`,
the homomorphism-density difference is bounded by `|E| * (4 * M * R^2 * δ + 2^(2|E|+2) * M / R)`. -/
private lemma finite_truncated_tail {N V m : ℕ} (hN : 0 < N)
    (emb : Fin m → Fin V × Fin V) (hord : ∀ j, (emb j).1 ≠ (emb j).2)
    (A B : Fin N → Fin N → ℝ) (H : Fin m → Fin N → Fin N → ℝ) (s : Fin m)
    (M : ℝ) (hM : 1 ≤ M)
    (hmomA : ∀ d, 1 ≤ d → d ≤ 2 * m → (∑ u, ∑ v, |A u v| ^ d) / (N : ℝ) ^ 2 ≤ M)
    (hmomB : ∀ d, 1 ≤ d → d ≤ 2 * m → (∑ u, ∑ v, |B u v| ^ d) / (N : ℝ) ^ 2 ≤ M)
    (hH_mom : ∀ j d, 1 ≤ d → d ≤ 2 * m → (∑ u, ∑ v, |H j u v| ^ d) / (N : ℝ) ^ 2 ≤ M)
    (Jdouble : Finset (Fin m)) :
    (∑ φ : Fin V → Fin N, |A (φ (emb s).1) (φ (emb s).2) - B (φ (emb s).1) (φ (emb s).2)| *
      (∏ j ∈ Finset.univ.erase s, |H j (φ (emb j).1) (φ (emb j).2)|) *
      (∏ j ∈ Jdouble, |H j (φ (emb j).1) (φ (emb j).2)|)) / (N : ℝ) ^ V ≤
    (2 : ℝ) ^ (2 * m + 1) * M := by
  let others : Finset (Fin m) := Finset.univ.erase s
  let Δ : Fin N → Fin N → ℝ := fun u v ↦ A u v - B u v
  let idxSet : Finset (Fin m × Bool) :=
    insert (s, false) ((others.map ⟨fun j ↦ (j, false), fun _ _ h ↦ (Prod.mk.inj h).1⟩) ∪
      (Jdouble.map ⟨fun j ↦ (j, true), fun _ _ h ↦ (Prod.mk.inj h).1⟩))
  let K : Fin m × Bool → Fin N → Fin N → ℝ := fun p ↦
    if p.1 = s ∧ p.2 = false then Δ else H p.1
  have hcard_pos : 1 ≤ idxSet.card := Finset.card_pos.mpr ⟨(s, false), Finset.mem_insert_self _ _⟩
  have hcard_le : idxSet.card ≤ 2 * m :=
    (Finset.card_le_univ idxSet).trans (by simp [Fintype.card_prod, Fintype.card_fin, mul_comm])
  have hprod_idx : ∀ φ : Fin V → Fin N,
      |Δ (φ (emb s).1) (φ (emb s).2)| * (∏ j ∈ others, |H j (φ (emb j).1) (φ (emb j).2)|) *
        (∏ j ∈ Jdouble, |H j (φ (emb j).1) (φ (emb j).2)|) =
      ∏ p ∈ idxSet, |K p (φ (emb p.1).1) (φ (emb p.1).2)| := fun φ ↦ by
    let ef : Fin m ↪ Fin m × Bool := ⟨fun j ↦ (j, false), fun _ _ h ↦ (Prod.mk.inj h).1⟩
    let et : Fin m ↪ Fin m × Bool := ⟨fun j ↦ (j, true), fun _ _ h ↦ (Prod.mk.inj h).1⟩
    have hnot1 : (s, false) ∉ others.map ef ∪ Jdouble.map et := by
      simp only [Finset.mem_union, Finset.mem_map, not_or]; constructor
      · rintro ⟨j, hj, h⟩; exact (Finset.mem_erase.mp hj).1 (Prod.mk.inj h).1
      · rintro ⟨j, _, h⟩; exact Bool.noConfusion (Prod.mk.inj h).2
    have hdisj_b : Disjoint (others.map ef) (Jdouble.map et) := Finset.disjoint_left.mpr <| by
      intro p h1 h2; obtain ⟨j₁, _, hj₁⟩ := Finset.mem_map.mp h1
      obtain ⟨j₂, _, hj₂⟩ := Finset.mem_map.mp h2
      exact Bool.noConfusion (Prod.mk.inj (hj₁.trans hj₂.symm)).2
    symm; change ∏ p ∈ insert (s, false) (others.map ef ∪ Jdouble.map et), _ = _
    rw [Finset.prod_insert hnot1, Finset.prod_union hdisj_b, Finset.prod_map, Finset.prod_map]
    have hsK : K (s, false) = Δ := by simp [K]
    have hoK : ∏ j ∈ others, |K (ef j) (φ (emb (ef j).1).1) (φ (emb (ef j).1).2)| =
        ∏ j ∈ others, |H j (φ (emb j).1) (φ (emb j).2)| :=
      Finset.prod_congr rfl fun j hj ↦ by
        change |K (j, false) (φ (emb j).1) (φ (emb j).2)| = _; simp [K, (Finset.mem_erase.mp hj).1]
    have hdK : ∏ j ∈ Jdouble, |K (et j) (φ (emb (et j).1).1) (φ (emb (et j).1).2)| =
        ∏ j ∈ Jdouble, |H j (φ (emb j).1) (φ (emb j).2)| :=
      Finset.prod_congr rfl fun j _ ↦ by
        change |K (j, true) (φ (emb j).1) (φ (emb j).2)| = _; simp [K]
    rw [hsK, hoK, hdK, ← mul_assoc]
  have h1le : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * m + 1) := one_le_pow₀ (by norm_num)
  rw [show (∑ φ : Fin V → Fin N, |A (φ (emb s).1) (φ (emb s).2) - B (φ (emb s).1) (φ (emb s).2)| *
        (∏ j ∈ Finset.univ.erase s, |H j (φ (emb j).1) (φ (emb j).2)|) *
        (∏ j ∈ Jdouble, |H j (φ (emb j).1) (φ (emb j).2)|)) =
      ∑ φ : Fin V → Fin N, ∏ p ∈ idxSet, |K p (φ (emb p.1).1) (φ (emb p.1).2)| from
      Finset.sum_congr rfl fun φ _ ↦ hprod_idx φ]
  refine finite_prod_moment_bound hN idxSet (fun p ↦ (emb p.1).1) (fun p ↦ (emb p.1).2)
    (fun p _ ↦ hord p.1) K (one_le_mul_of_one_le_of_one_le h1le hM) fun p _ ↦ ?_
  dsimp only [K]; split_ifs
  · have hΔ_pow : ∀ u v, |Δ u v| ^ idxSet.card ≤
        (2 : ℝ) ^ idxSet.card * (|A u v| ^ idxSet.card + |B u v| ^ idxSet.card) := fun u v ↦ by
      have habs : |Δ u v| ≤ 2 * max |A u v| |B u v| := by
        have := abs_sub (A u v) (B u v)
        linarith [le_max_left |A u v| |B u v|, le_max_right |A u v| |B u v|]
      refine (pow_le_pow_left₀ (abs_nonneg _) habs _).trans ?_
      rw [mul_pow]; refine mlL ?_ (by positivity)
      rcases max_cases |A u v| |B u v| with ⟨h, _⟩ | ⟨h, _⟩ <;>
        (rw [h]; linarith [pow_nonneg (abs_nonneg (A u v)) idxSet.card,
          pow_nonneg (abs_nonneg (B u v)) idxSet.card])
    have hsum_le : (∑ u, ∑ v, |Δ u v| ^ idxSet.card) / (N : ℝ) ^ 2 ≤
        (2 : ℝ) ^ (idxSet.card + 1) * M := by
      have h1 : (∑ u, ∑ v, |Δ u v| ^ idxSet.card) / (N : ℝ) ^ 2 ≤
          (2 : ℝ) ^ idxSet.card * ((∑ u, ∑ v, |A u v| ^ idxSet.card) / (N : ℝ) ^ 2 +
             (∑ u, ∑ v, |B u v| ^ idxSet.card) / (N : ℝ) ^ 2) := by
        rw [← add_div, ← mul_div_assoc]; refine dLR ?_ (sq_nonneg _)
        simp_rw [← Finset.sum_add_distrib, Finset.mul_sum]
        exact fsL fun u _ ↦ fsL fun v _ ↦ hΔ_pow u v
      refine (h1.trans (mlL (add_le_add (hmomA _ hcard_pos hcard_le) (hmomB _ hcard_pos hcard_le))
        (by positivity))).trans_eq (by rw [pow_succ]; ring)
    exact hsum_le.trans (mlR
      (pow_le_pow_right₀ (by norm_num) (by omega)) (by linarith))
  · exact (hH_mom p.1 idxSet.card hcard_pos hcard_le).trans (by nlinarith)

private lemma finite_truncated_cut_step {N V : ℕ} (hN : 0 < N)
    {a₀ b₀ : Fin V} (hne₀ : a₀ ≠ b₀) (Δ : Fin N → Fin N → ℝ) (δ R M : ℝ)
    (hδ : 0 ≤ δ) (hR : 0 ≤ R) (hcut : ∀ S T : Finset (Fin N),
      |(∑ u ∈ S, ∑ v ∈ T, Δ u v) / (N : ℝ) ^ 2| ≤ δ)
    (γf αf βf : (Fin V → Fin N) → ℝ)
    (hα_R : ∀ φ, |αf φ| ≤ R) (hβ_R : ∀ φ, |βf φ| ≤ R)
    (hγ_ind : ∀ φ₁ φ₂ : Fin V → Fin N, (∀ w, w ≠ a₀ → w ≠ b₀ → φ₁ w = φ₂ w) → γf φ₁ = γf φ₂)
    (hα_ind : ∀ φ₁ φ₂ : Fin V → Fin N, (∀ w, w ≠ b₀ → φ₁ w = φ₂ w) → αf φ₁ = αf φ₂)
    (hβ_ind : ∀ φ₁ φ₂ : Fin V → Fin N, (∀ w, w ≠ a₀ → φ₁ w = φ₂ w) → βf φ₁ = βf φ₂)
    (hγ_avg : (∑ φ : Fin V → Fin N, |γf φ|) / (N : ℝ) ^ V ≤ M) :
    |(∑ φ : Fin V → Fin N, Δ (φ a₀) (φ b₀) * γf φ * αf φ * βf φ) / (N : ℝ) ^ V| ≤
      4 * M * R ^ 2 * δ := by
  let rest := Finset.univ.filter fun w : Fin V ↦ w ≠ a₀ ∧ w ≠ b₀
  let mkφ : Fin N → Fin N → (rest → Fin N) → Fin V → Fin N := fun u v ψ w ↦
    if hwa : w = a₀ then u else if hwb : w = b₀ then v
      else ψ ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwa, hwb⟩⟩
  let z₀ : Fin N := ⟨0, hN⟩
  let eqv : (Fin V → Fin N) ≃ (rest → Fin N) × Fin N × Fin N :=
    { toFun := fun φ ↦ (fun w ↦ φ w.1, φ a₀, φ b₀)
      invFun := fun p ↦ mkφ p.2.1 p.2.2 p.1
      left_inv := fun φ ↦ by ext w; dsimp only [mkφ]; split_ifs <;> simp_all
      right_inv := fun ⟨ψ, u, v⟩ ↦ by
        refine Prod.ext ?_ (Prod.ext (by simp [mkφ]) (by simp [mkφ, hne₀.symm]))
        ext ⟨w, hw⟩; have hw' := (Finset.mem_filter.mp hw).2; simp [mkφ, hw'.1, hw'.2] }
  have hcut' : ∀ S T : Finset (Fin N), |∑ u ∈ S, ∑ v ∈ T, Δ u v| ≤ δ * (N : ℝ) ^ 2 := fun S T ↦ by
    have hN2 : (0 : ℝ) < (N : ℝ) ^ 2 := by positivity
    have h := hcut S T; rwa [abs_div, abs_of_pos hN2, div_le_iff₀ hN2] at h
  have hrew : (∑ φ : Fin V → Fin N, Δ (φ a₀) (φ b₀) * γf φ * αf φ * βf φ) =
      ∑ ψ : rest → Fin N, γf (mkφ z₀ z₀ ψ) *
        ∑ u : Fin N, ∑ v : Fin N, Δ u v * αf (mkφ u z₀ ψ) * βf (mkφ z₀ v ψ) := by
    rw [Fintype.sum_equiv eqv _ (fun p ↦ Δ p.2.1 p.2.2 * γf (mkφ p.2.1 p.2.2 p.1) *
        αf (mkφ p.2.1 p.2.2 p.1) * βf (mkφ p.2.1 p.2.2 p.1))
      (fun φ ↦ by simp [eqv, show mkφ (φ a₀) (φ b₀) (fun w ↦ φ w.1) = φ from eqv.left_inv φ]),
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun ψ _ ↦ ?_
    rw [Fintype.sum_prod_type, Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [hγ_ind (mkφ u v ψ) (mkφ z₀ z₀ ψ) (fun w ha hb ↦ by simp [mkφ, ha, hb]),
      hα_ind (mkφ u v ψ) (mkφ u z₀ ψ) (fun w hb ↦ by dsimp only [mkφ]; split_ifs <;> rfl),
      hβ_ind (mkφ u v ψ) (mkφ z₀ v ψ) (fun w ha ↦ by dsimp only [mkφ]; split_ifs <;> simp_all)]
    ring
  have hNV : (0 : ℝ) < (N : ℝ) ^ V := by positivity
  have hsum_le : |∑ ψ : rest → Fin N, γf (mkφ z₀ z₀ ψ) *
        ∑ u, ∑ v, Δ u v * αf (mkφ u z₀ ψ) * βf (mkφ z₀ v ψ)| ≤
      (∑ ψ : rest → Fin N, |γf (mkφ z₀ z₀ ψ)|) * (4 * R ^ 2 * (δ * (N : ℝ) ^ 2)) := by
    rw [Finset.sum_mul]; refine (fsA _ _).trans (fsL fun ψ _ ↦ ?_)
    rw [abs_mul]
    exact mlL (bilin_cut Δ (mul_nonneg hδ (sq_nonneg _)) hR hcut' _ _
        (fun u ↦ hα_R _) (fun v ↦ hβ_R _)) (abs_nonneg _)
  have hγ_sum : (∑ ψ : rest → Fin N, |γf (mkφ z₀ z₀ ψ)|) * (N : ℝ) ^ 2 =
      ∑ φ : Fin V → Fin N, |γf φ| := by
    symm
    rw [Fintype.sum_equiv eqv _ (fun p ↦ |γf (mkφ z₀ z₀ p.1)|) (fun φ ↦ by
      dsimp only [eqv]; congr 1
      exact (hγ_ind φ (mkφ z₀ z₀ (fun w ↦ φ w.1)) fun w ha hb ↦ by simp [mkφ, ha, hb])),
      Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_mul, sq]
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hrew, abs_div, abs_of_pos hNV]
  calc _ ≤ ((∑ ψ, |γf (mkφ z₀ z₀ ψ)|) * (N : ℝ) ^ 2 / (N : ℝ) ^ V) * (4 * R ^ 2 * δ) :=
        (dLR hsum_le hNV.le).trans_eq (by ring)
    _ ≤ M * (4 * R ^ 2 * δ) := by rw [hγ_sum]; exact mlR hγ_avg (by positivity)
    _ = 4 * M * R ^ 2 * δ := by ring

private lemma fin_tcnt {N V : ℕ} (hN : 0 < N)
    (E : Finset (Fin V × Fin V)) (hord : ∀ e ∈ E, e.1 < e.2)
    (A B : Fin V × Fin V → Fin N → Fin N → ℝ)
    {δ M R : ℝ} (hδ : 0 ≤ δ) (hM : 1 ≤ M) (hR : 1 ≤ R)
    (hcut : ∀ e ∈ E, ∀ S T : Finset (Fin N),
      |(∑ u ∈ S, ∑ v ∈ T, (A e u v - B e u v)) / (N : ℝ) ^ 2| ≤ δ)
    (hmomA : ∀ e ∈ E, ∀ d : ℕ, 1 ≤ d → d ≤ 2 * E.card →
      (∑ u : Fin N, ∑ v : Fin N, |A e u v| ^ d) / (N : ℝ) ^ 2 ≤ M)
    (hmomB : ∀ e ∈ E, ∀ d : ℕ, 1 ≤ d → d ≤ 2 * E.card →
      (∑ u : Fin N, ∑ v : Fin N, |B e u v| ^ d) / (N : ℝ) ^ 2 ≤ M) :
    |((∑ φ : Fin V → Fin N, ∏ e ∈ E, A e (φ e.1) (φ e.2)) -
      (∑ φ : Fin V → Fin N, ∏ e ∈ E, B e (φ e.1) (φ e.2))) / (N : ℝ) ^ V| ≤
      (E.card : ℝ) * (4 * M * R ^ 2 * δ + (2 : ℝ) ^ (2 * E.card + 2) * M / R) := by
  classical
  set m := E.card
  let eFin : E ≃ Fin m := E.equivFin
  let emb : Fin m ↪ Fin V × Fin V :=
    ⟨fun s ↦ (eFin.symm s).1, fun s₁ s₂ h ↦ eFin.symm.injective (Subtype.ext h)⟩
  have hmem_emb : ∀ s : Fin m, emb s ∈ E := fun s ↦ (eFin.symm s).2
  have hprod_eq : ∀ (H : Fin V × Fin V → Fin N → Fin N → ℝ) (φ : Fin V → Fin N),
      ∏ e ∈ E, H e (φ e.1) (φ e.2) = ∏ s : Fin m, H (emb s) (φ (emb s).1) (φ (emb s).2) := by
    intro H φ; rw [← Finset.prod_attach E]
    exact (Fintype.prod_equiv eFin.symm (fun s ↦ H (emb s) (φ (emb s).1) (φ (emb s).2)) (fun e ↦ H
      e.1 (φ e.1.1) (φ e.1.2)) (fun _ ↦ rfl)).symm
  simp_rw [hprod_eq]
  have htele : ∀ (x y : Fin m → ℝ),
      (∏ s : Fin m, x s) - (∏ s : Fin m, y s) = ∑ s : Fin m, (x s - y s) *
          (∏ j ∈ Finset.univ.filter (· < s), y j) *
          (∏ j ∈ Finset.univ.filter (s < ·), x j) := by
    intro x y
    have hpre : ∀ k : ℕ, k ≤ m →
        (∏ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < k), y j) *
          (∏ j ∈ Finset.univ.filter (fun j : Fin m ↦ k ≤ j.1), x j) -
        (∏ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < k + 1), y j) *
          (∏ j ∈ Finset.univ.filter (fun j : Fin m ↦ k + 1 ≤ j.1), x j) =
        if hk : k < m then (x ⟨k, hk⟩ - y ⟨k, hk⟩) *
            (∏ j ∈ Finset.univ.filter (· < (⟨k, hk⟩ : Fin m)), y j) *
            (∏ j ∈ Finset.univ.filter ((⟨k, hk⟩ : Fin m) < ·), x j)
        else 0 := by
      intro k hk; rcases eq_or_lt_of_le hk with rfl | hlt
      · simp only [lt_self_iff_false, ↓reduceDIte]
        have hf1 : Finset.univ.filter (fun j : Fin m ↦ j.1 < m) = Finset.univ := by ext j; simp
        have hf2 : Finset.univ.filter (fun j : Fin m ↦ m ≤ j.1) = ∅ := by
          ext j; simp [not_le_of_gt j.2]
        have hf3 : Finset.univ.filter (fun j : Fin m ↦ j.1 < m + 1) = Finset.univ := by ext j; simp
        have hf4 : Finset.univ.filter (fun j : Fin m ↦ m + 1 ≤ j.1) = ∅ := by ext j; simp
        rw [hf1, hf2, hf3, hf4, Finset.prod_empty, mul_one, sub_self]
      · simp only [dif_pos hlt]; set sk : Fin m := ⟨k, hlt⟩
        have hf1 : Finset.univ.filter (fun j : Fin m ↦ j.1 < k + 1) =
            insert sk (Finset.univ.filter (· < sk)) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.lt_def, Fin.ext_iff, sk]; omega
        have hf2 : Finset.univ.filter (fun j : Fin m ↦ k ≤ j.1) =
            insert sk (Finset.univ.filter (sk < ·)) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.lt_def, Fin.ext_iff, sk]; omega
        have hf3 : Finset.univ.filter (fun j : Fin m ↦ j.1 < k) =
            Finset.univ.filter (· < sk) := by ext j; simp [Fin.lt_def, sk]
        have hf4 : Finset.univ.filter (fun j : Fin m ↦ k + 1 ≤ j.1) =
            Finset.univ.filter (sk < ·) := by ext j; simp [Fin.lt_def, sk]
        rw [hf1, hf2, hf3, hf4, Finset.prod_insert (by simp), Finset.prod_insert (by simp)]; ring
    let Fk : ℕ → ℝ := fun k ↦
      (∏ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < k), y j) *
        (∏ j ∈ Finset.univ.filter (fun j : Fin m ↦ k ≤ j.1), x j)
    have hsum_r : Fk 0 - Fk m = ∑ k ∈ Finset.range m, (Fk k - Fk (k + 1)) := by
      have := Finset.sum_range_sub' Fk m; linarith
    have hF0 : Fk 0 = ∏ s : Fin m, x s := by simp [Fk]
    have hFm : Fk m = ∏ s : Fin m, y s := by
      simp only [Fk, show Finset.univ.filter (fun j : Fin m ↦ j.1 < m) = Finset.univ by
          ext j; simp,
        show Finset.univ.filter (fun j : Fin m ↦ m ≤ j.1) = ∅ by
          ext j; simp [not_le.mpr j.2],
        Finset.prod_empty, mul_one]
    rw [← hF0, ← hFm, hsum_r]
    trans ∑ k ∈ Finset.range m, if hk : k < m then
        (x ⟨k, hk⟩ - y ⟨k, hk⟩) * (∏ j ∈ Finset.univ.filter (· < (⟨k, hk⟩ : Fin m)), y j) *
          (∏ j ∈ Finset.univ.filter ((⟨k, hk⟩ : Fin m) < ·), x j) else 0
    · exact Finset.sum_congr rfl fun k hk ↦ hpre k (Finset.mem_range.mp hk).le
    · refine Finset.sum_bij (fun k hk ↦ (⟨k, Finset.mem_range.mp hk⟩ : Fin m))
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congr_arg Fin.val h)
        (fun s _ ↦ ⟨s.1, Finset.mem_range.mpr s.2, rfl⟩)
        (fun k hk ↦ by simp [Finset.mem_range.mp hk])
  have hsingle : ∀ s : Fin m,
      |(∑ φ : Fin V → Fin N,
        (A (emb s) (φ (emb s).1) (φ (emb s).2) - B (emb s) (φ (emb s).1) (φ (emb s).2)) *
          (∏ j ∈ Finset.univ.filter (· < s), B (emb j) (φ (emb j).1) (φ (emb j).2)) *
          (∏ j ∈ Finset.univ.filter (s < ·), A (emb j) (φ (emb j).1) (φ (emb j).2))) /
          (N : ℝ) ^ V| ≤
      4 * M * R ^ 2 * δ + (2 : ℝ) ^ (2 * m + 2) * M / R := by
    intro s
    let H : Fin m → Fin N → Fin N → ℝ := fun j ↦ if j < s then B (emb j) else A (emb j)
    have hH_mom : ∀ (j : Fin m) (d : ℕ), 1 ≤ d → d ≤ 2 * m →
        (∑ u : Fin N, ∑ v : Fin N, |H j u v| ^ d) / (N : ℝ) ^ 2 ≤ M := by
      intro j d hd1 hd2; dsimp only [H]; split_ifs
      · exact hmomB (emb j) (hmem_emb j) d hd1 hd2
      · exact hmomA (emb j) (hmem_emb j) d hd1 hd2
    set a₀ := (emb s).1; set b₀ := (emb s).2; have hab₀ : a₀ < b₀ := hord (emb s) (hmem_emb s)
    have hne₀ : a₀ ≠ b₀ := hab₀.ne
    let others : Finset (Fin m) := Finset.univ.erase s
    let J₀ : Finset (Fin m) := others.filter fun j ↦
      (emb j).1 ≠ a₀ ∧ (emb j).1 ≠ b₀ ∧ (emb j).2 ≠ a₀ ∧ (emb j).2 ≠ b₀
    let J₁ : Finset (Fin m) := others.filter fun j ↦ (emb j).1 = a₀ ∨ (emb j).2 = a₀
    let J₂ : Finset (Fin m) := others.filter fun j ↦ (emb j).1 = b₀ ∨ (emb j).2 = b₀
    have hdisj12 : Disjoint J₁ J₂ := by
      rw [Finset.disjoint_left]; intro j hj1 hj2; obtain ⟨hjs, h1⟩ := Finset.mem_filter.mp hj1
      obtain ⟨_, h2⟩ := Finset.mem_filter.mp hj2; have hne_s : j ≠ s := (Finset.mem_erase.mp hjs).1
      have hjord : (emb j).1 < (emb j).2 := hord (emb j) (hmem_emb j)
      have heq_e : emb j = emb s := by
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · exact (hne₀ (h1.symm.trans h2)).elim
        · exact Prod.ext h1 h2
        · exact (lt_asymm hab₀ (h2 ▸ h1 ▸ hjord)).elim
        · exact (hne₀ (h1.symm.trans h2)).elim
      exact hne_s (emb.injective heq_e)
    have hdisj01 : Disjoint J₀ J₁ := by
      rw [Finset.disjoint_left]; intro j hj0 hj1; have h0 := (Finset.mem_filter.mp hj0).2
      rcases (Finset.mem_filter.mp hj1).2 with h | h <;> tauto
    have hdisj02 : Disjoint J₀ J₂ := by
      rw [Finset.disjoint_left]; intro j hj0 hj2; have h0 := (Finset.mem_filter.mp hj0).2
      rcases (Finset.mem_filter.mp hj2).2 with h | h <;> tauto
    have hunionJ : others = J₀ ∪ (J₁ ∪ J₂) := by
      ext j
      simp only [J₀, J₁, J₂, Finset.mem_union, Finset.mem_filter]
      by_cases hj : j ∈ others <;> simp only [hj, true_and, false_and, or_self]
      tauto
    have hprod_others : ∀ φ : Fin V → Fin N,
        (∏ j ∈ Finset.univ.filter (· < s), B (emb j) (φ (emb j).1) (φ (emb j).2)) *
          (∏ j ∈ Finset.univ.filter (s < ·), A (emb j) (φ (emb j).1) (φ (emb j).2)) =
        (∏ j ∈ J₀, H j (φ (emb j).1) (φ (emb j).2)) * (∏ j ∈ J₁, H j (φ (emb j).1) (φ (emb j).2)) *
          (∏ j ∈ J₂, H j (φ (emb j).1) (φ (emb j).2)) := by
      intro φ
      have h1 : ∏ j ∈ Finset.univ.filter (· < s), B (emb j) (φ (emb j).1) (φ (emb j).2) =
          ∏ j ∈ Finset.univ.filter (· < s), H j (φ (emb j).1) (φ (emb j).2) :=
        Finset.prod_congr rfl fun j hj ↦ by simp [H, (Finset.mem_filter.mp hj).2]
      have h2 : ∏ j ∈ Finset.univ.filter (s < ·), A (emb j) (φ (emb j).1) (φ (emb j).2) =
          ∏ j ∈ Finset.univ.filter (s < ·), H j (φ (emb j).1) (φ (emb j).2) :=
        Finset.prod_congr rfl fun j hj ↦ by simp [H, not_lt.mpr (Finset.mem_filter.mp hj).2.le]
      rw [h1, h2, ← Finset.prod_union (by
        rw [Finset.disjoint_left]; intro j hja hjb
        exact lt_asymm (Finset.mem_filter.mp hja).2 (Finset.mem_filter.mp hjb).2)]
      have heq_o : Finset.univ.filter (· < s) ∪ Finset.univ.filter (s < ·) = others := by
        ext j
        simp only [others, Finset.mem_erase, Finset.mem_union, Finset.mem_filter,
          Finset.mem_univ, true_and, and_true]
        exact ⟨fun h ↦ h.elim ne_of_lt ne_of_gt, fun h ↦ lt_or_gt_of_ne h⟩
      rw [heq_o, hunionJ, Finset.prod_union (Finset.disjoint_union_right.mpr ⟨hdisj01, hdisj02⟩),
        Finset.prod_union hdisj12, mul_assoc]
    let clamp : ℝ → ℝ := fun t ↦ max (-R) (min R t)
    let rem : ℝ → ℝ := fun t ↦ t - clamp t
    have hR0 : 0 < R := by linarith
    have hclamp_R : ∀ t, |clamp t| ≤ R := fun t ↦
      abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
    have hclamp_t : ∀ t, |clamp t| ≤ |t| := by
      intro t; dsimp only [clamp]
      by_cases h1 : t < -R
      · rw [min_eq_right (by linarith), max_eq_left h1.le, abs_of_neg (by linarith),
          abs_of_neg (by linarith)]; linarith
      · by_cases h2 : R < t
        · rw [min_eq_left h2.le, max_eq_right (by linarith), abs_of_pos hR0,
            abs_of_pos (by linarith)]; linarith
        · rw [min_eq_right (le_of_not_gt h2), max_eq_right (le_of_not_gt h1)]
    have hrem_sq : ∀ t, |rem t| ≤ t ^ 2 / R := by
      intro t; dsimp only [rem, clamp]
      by_cases h1 : t < -R
      · rw [min_eq_right (by linarith), max_eq_left h1.le, abs_of_neg (by linarith),
          le_div_iff₀ hR0]; nlinarith
      · by_cases h2 : R < t
        · rw [min_eq_left h2.le, max_eq_right (by linarith), abs_of_pos (by linarith),
            le_div_iff₀ hR0]; nlinarith
        · rw [min_eq_right (le_of_not_gt h2), max_eq_right (le_of_not_gt h1), sub_self, abs_zero]
          positivity
    let Δ : Fin N → Fin N → ℝ := fun u v ↦ A (emb s) u v - B (emb s) u v
    let γf : (Fin V → Fin N) → ℝ := fun φ ↦ ∏ j ∈ J₀, H j (φ (emb j).1) (φ (emb j).2)
    let αf : (Fin V → Fin N) → ℝ := fun φ ↦ ∏ j ∈ J₁, H j (φ (emb j).1) (φ (emb j).2)
    let βf : (Fin V → Fin N) → ℝ := fun φ ↦ ∏ j ∈ J₂, H j (φ (emb j).1) (φ (emb j).2)
    have hsplit3 : (∑ φ : Fin V → Fin N,
        (A (emb s) (φ a₀) (φ b₀) - B (emb s) (φ a₀) (φ b₀)) *
          (∏ j ∈ Finset.univ.filter (· < s), B (emb j) (φ (emb j).1) (φ (emb j).2)) *
          (∏ j ∈ Finset.univ.filter (s < ·), A (emb j) (φ (emb j).1) (φ (emb j).2))) /
          (N : ℝ) ^ V =
        (∑ φ, Δ (φ a₀) (φ b₀) * γf φ * clamp (αf φ) * clamp (βf φ)) / (N : ℝ) ^ V +
        (∑ φ, Δ (φ a₀) (φ b₀) * γf φ * rem (αf φ) * clamp (βf φ)) / (N : ℝ) ^ V +
        (∑ φ, Δ (φ a₀) (φ b₀) * γf φ * αf φ * rem (βf φ)) / (N : ℝ) ^ V := by
      rw [← add_div, ← add_div]; congr 1
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun φ _ ↦ ?_
      rw [mul_assoc, hprod_others φ]; dsimp only [Δ, γf, αf, βf, rem]; ring
    rw [hsplit3]
    have hb1 : |(∑ φ : Fin V → Fin N,
        Δ (φ a₀) (φ b₀) * γf φ * clamp (αf φ) * clamp (βf φ)) / (N : ℝ) ^ V| ≤
        4 * M * R ^ 2 * δ :=
      finite_truncated_cut_step hN hne₀ Δ δ R M hδ hR0.le (hcut (emb s) (hmem_emb s))
        γf (fun φ ↦ clamp (αf φ)) (fun φ ↦ clamp (βf φ))
        (fun _ ↦ hclamp_R _) (fun _ ↦ hclamp_R _)
        (fun φ₁ φ₂ h ↦ Finset.prod_congr rfl fun j hj ↦ by
          have h0 := (Finset.mem_filter.mp hj).2
          rw [h _ h0.1 h0.2.1, h _ h0.2.2.1 h0.2.2.2])
        (fun φ₁ φ₂ h ↦ congr_arg clamp <| Finset.prod_congr rfl fun j hj ↦ by
          have hnb : (emb j).1 ≠ b₀ ∧ (emb j).2 ≠ b₀ :=
            ⟨fun hb ↦ Finset.disjoint_left.mp hdisj12 hj
              (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).1, Or.inl hb⟩),
             fun hb ↦ Finset.disjoint_left.mp hdisj12 hj
              (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).1, Or.inr hb⟩)⟩
          rw [h _ hnb.1, h _ hnb.2])
        (fun φ₁ φ₂ h ↦ congr_arg clamp <| Finset.prod_congr rfl fun j hj ↦ by
          have hna : (emb j).1 ≠ a₀ ∧ (emb j).2 ≠ a₀ :=
            ⟨fun ha ↦ Finset.disjoint_left.mp hdisj12
              (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).1, Or.inl ha⟩) hj,
             fun ha ↦ Finset.disjoint_left.mp hdisj12
              (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).1, Or.inr ha⟩) hj⟩
          rw [h _ hna.1, h _ hna.2])
        (by
          simp_rw [γf, Finset.abs_prod]
          exact finite_prod_moment_bound hN J₀ (fun j ↦ (emb j).1) (fun j ↦ (emb j).2)
            (fun j _ ↦ (hord (emb j) (hmem_emb j)).ne) H hM
            (fun j hj ↦ hH_mom j J₀.card (Finset.card_pos.mpr ⟨j, hj⟩)
              ((Finset.card_le_univ J₀).trans (by rw [Fintype.card_fin]; omega))))
    have htail_bound : ∀ Jdouble : Finset (Fin m), Jdouble ⊆ others →
        (∑ φ : Fin V → Fin N, |Δ (φ a₀) (φ b₀)| *
          (∏ j ∈ others, |H j (φ (emb j).1) (φ (emb j).2)|) *
          (∏ j ∈ Jdouble, |H j (φ (emb j).1) (φ (emb j).2)|)) / (N : ℝ) ^ V ≤
        (2 : ℝ) ^ (2 * m + 1) * M := fun Jdouble _ ↦
      finite_truncated_tail hN emb (fun j ↦ (hord (emb j) (hmem_emb j)).ne)
        (A (emb s)) (B (emb s)) H s M hM
        (hmomA _ (hmem_emb s)) (hmomB _ (hmem_emb s)) hH_mom Jdouble
    have hoth_abs : ∀ φ, |γf φ| * |αf φ| * |βf φ| =
        ∏ j ∈ others, |H j (φ (emb j).1) (φ (emb j).2)| := by
      intro φ; simp only [γf, αf, βf, Finset.abs_prod]
      rw [hunionJ, Finset.prod_union (Finset.disjoint_union_right.mpr ⟨hdisj01, hdisj02⟩),
        Finset.prod_union hdisj12, mul_assoc]
    have hb2 : |(∑ φ, Δ (φ a₀) (φ b₀) * γf φ * rem (αf φ) * clamp (βf φ)) / (N : ℝ) ^ V| ≤
        (2 : ℝ) ^ (2 * m + 1) * M / R := by
      have hNV : (0 : ℝ) < (N : ℝ) ^ V := by positivity
      rw [abs_div, abs_of_pos hNV]
      have hpt : ∀ φ, |Δ (φ a₀) (φ b₀) * γf φ * rem (αf φ) * clamp (βf φ)| ≤
          (|Δ (φ a₀) (φ b₀)| * (∏ j ∈ others, |H j (φ (emb j).1) (φ (emb j).2)|) *
            (∏ j ∈ J₁, |H j (φ (emb j).1) (φ (emb j).2)|)) / R := by
        intro φ; rw [abs_mul, abs_mul, abs_mul]; have hr := hrem_sq (αf φ)
        have hc := hclamp_t (βf φ)
        have h1 : |Δ (φ a₀) (φ b₀)| * |γf φ| * |rem (αf φ)| * |clamp (βf φ)| ≤
            |Δ (φ a₀) (φ b₀)| * |γf φ| * ((αf φ) ^ 2 / R) * |βf φ| :=
          mul_le_mul (mlL hr (mul_nonneg (abs_nonneg _) (abs_nonneg _))) hc (abs_nonneg _)
            (mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (div_nonneg (sq_nonneg _)
              hR0.le))
        refine h1.trans (le_of_eq ?_)
        rw [← sq_abs (αf φ), ← hoth_abs φ]
        have hαa : |αf φ| = ∏ j ∈ J₁, |H j (φ (emb j).1) (φ (emb j).2)| := Finset.abs_prod _ _
        rw [sq, hαa]; ring
      calc _ ≤ (∑ φ : Fin V → Fin N, |Δ (φ a₀) (φ b₀)| * (∏ j ∈ others, |H j (φ (emb j).1) (φ (emb
        j).2)|) *
                (∏ j ∈ J₁, |H j (φ (emb j).1) (φ (emb j).2)|)) / R / (N : ℝ) ^ V := by
            refine dLR ?_ hNV.le
            rw [Finset.sum_div]; exact (fsA _ _).trans (fsL fun φ _ ↦ hpt φ)
        _ ≤ (2 : ℝ) ^ (2 * m + 1) * M / R := by
            rw [div_right_comm]; exact dLR (htail_bound J₁ (Finset.filter_subset _ _)) hR0.le
    have hb3 : |(∑ φ, Δ (φ a₀) (φ b₀) * γf φ * αf φ * rem (βf φ)) / (N : ℝ) ^ V| ≤
        (2 : ℝ) ^ (2 * m + 1) * M / R := by
      have hNV : (0 : ℝ) < (N : ℝ) ^ V := by positivity
      rw [abs_div, abs_of_pos hNV]
      have hpt : ∀ φ, |Δ (φ a₀) (φ b₀) * γf φ * αf φ * rem (βf φ)| ≤
          (|Δ (φ a₀) (φ b₀)| * (∏ j ∈ others, |H j (φ (emb j).1) (φ (emb j).2)|) *
            (∏ j ∈ J₂, |H j (φ (emb j).1) (φ (emb j).2)|)) / R := by
        intro φ; rw [abs_mul, abs_mul, abs_mul]
        have h1 : |Δ (φ a₀) (φ b₀)| * |γf φ| * |αf φ| * |rem (βf φ)| ≤
            |Δ (φ a₀) (φ b₀)| * |γf φ| * |αf φ| * ((βf φ) ^ 2 / R) :=
          mlL (hrem_sq (βf φ)) (mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg
            _))
        refine h1.trans (le_of_eq ?_)
        rw [← sq_abs (βf φ), ← hoth_abs φ]
        have hβa : |βf φ| = ∏ j ∈ J₂, |H j (φ (emb j).1) (φ (emb j).2)| := Finset.abs_prod _ _
        rw [sq, hβa]; ring
      calc _ ≤ (∑ φ : Fin V → Fin N, |Δ (φ a₀) (φ b₀)| * (∏ j ∈ others, |H j (φ (emb j).1) (φ (emb
        j).2)|) *
                (∏ j ∈ J₂, |H j (φ (emb j).1) (φ (emb j).2)|)) / R / (N : ℝ) ^ V := by
            refine dLR ?_ hNV.le
            rw [Finset.sum_div]; exact (fsA _ _).trans (fsL fun φ _ ↦ hpt φ)
        _ ≤ (2 : ℝ) ^ (2 * m + 1) * M / R := by
            rw [div_right_comm]; exact dLR (htail_bound J₂ (Finset.filter_subset _ _)) hR0.le
    calc _ ≤ _ := (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ 4 * M * R ^ 2 * δ + (2 : ℝ) ^ (2 * m + 1) * M / R +
            (2 : ℝ) ^ (2 * m + 1) * M / R := add_le_add (add_le_add hb1 hb2) hb3
      _ = 4 * M * R ^ 2 * δ + (2 : ℝ) ^ (2 * m + 2) * M / R := by
            rw [show 2 * m + 2 = (2 * m + 1) + 1 by omega, pow_succ]; ring
  rw [← Finset.sum_sub_distrib]; simp_rw [htele]
  rw [Finset.sum_comm, Finset.sum_div]; refine (fsA _ _).trans ?_
  calc ∑ s : Fin m, _ ≤ ∑ _s : Fin m,
        (4 * M * R ^ 2 * δ + (2 : ℝ) ^ (2 * m + 2) * M / R) :=
        fsL fun s _ ↦ hsingle s
    _ = (m : ℝ) * (4 * M * R ^ 2 * δ + (2 : ℝ) ^ (2 * m + 2) * M / R) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Diagonal subsequence extraction for countably many bounded real sequences. -/
private lemma exists_diag_subseq {ι : Type*} [Countable ι] (f : ι → ℕ → ℝ) (B : ι → ℝ)
    (hB : ∀ i, ∀ n, |f i n| ≤ B i) :
    ∃ (σ : ℕ → ℕ) (L : ι → ℝ), StrictMono σ ∧
      ∀ i, Tendsto (fun ℓ ↦ f i (σ ℓ)) atTop (𝓝 (L i)) := by
  have h1 : ∀ (i : ι) (τ : ℕ → ℕ), StrictMono τ →
      ∃ (ρ : ℕ → ℕ) (a : ℝ), StrictMono ρ ∧ Tendsto (fun ℓ ↦ f i (τ (ρ ℓ))) atTop (𝓝 a) := by
    intro i τ _; have hmem : ∀ n, f i (τ n) ∈ Icc (-B i) (B i) := fun n ↦ abs_le.mp (hB i (τ n))
    obtain ⟨a, _, ρ, hρ, hlim⟩ := isCompact_Icc.tendsto_subseq hmem; exact ⟨ρ, a, hρ, hlim⟩
  rcases isEmpty_or_nonempty ι with hEmp | _
  · exact ⟨id, fun i ↦ (hEmp.false i).elim, strictMono_id, fun i ↦ (hEmp.false i).elim⟩
  obtain ⟨e, he⟩ := exists_surjective_nat ι
  classical
  let step : (ℕ → ℕ) → ℕ → (ℕ → ℕ) := fun τ m ↦
    if hτ : StrictMono τ then τ ∘ (h1 (e m) τ hτ).choose else id
  let τ : ℕ → ℕ → ℕ := fun m ↦ Nat.rec id (fun k prev ↦ step prev k) m
  have hτ_mono : ∀ m, StrictMono (τ m) := by
    intro m; induction m with
    | zero => exact strictMono_id
    | succ k ih =>
      change StrictMono (step (τ k) k); simp only [step, dif_pos ih]
      exact ih.comp (h1 (e k) (τ k) ih).choose_spec.choose_spec.1
  have hτ_conv : ∀ m, ∃ a : ℝ, Tendsto (fun ℓ ↦ f (e m) (τ (m + 1) ℓ)) atTop (𝓝 a) := by
    intro m; refine ⟨(h1 (e m) (τ m) (hτ_mono m)).choose_spec.choose, ?_⟩
    have heq : τ (m + 1) = τ m ∘ (h1 (e m) (τ m) (hτ_mono m)).choose := by
      change step (τ m) m = _; simp [step, hτ_mono m]
    rw [heq]; exact (h1 (e m) (τ m) (hτ_mono m)).choose_spec.choose_spec.2
  have hτ_sub : ∀ m M, m ≤ M → ∃ η : ℕ → ℕ, StrictMono η ∧ τ M = τ m ∘ η := by
    intro m M hm
    induction M, hm using Nat.le_induction with
    | base => exact ⟨id, strictMono_id, rfl⟩
    | succ k hmk ih =>
      obtain ⟨η, hη, hEq⟩ := ih
      let ρ := (h1 (e k) (τ k) (hτ_mono k)).choose
      have hρ : StrictMono ρ := (h1 (e k) (τ k) (hτ_mono k)).choose_spec.choose_spec.1
      refine ⟨η ∘ ρ, hη.comp hρ, ?_⟩
      change step (τ k) k = _; have hsk : step (τ k) k = τ k ∘ ρ := dif_pos (hτ_mono k)
      change step (τ k) k = τ m ∘ (η ∘ ρ); rw [hsk, hEq]; rfl
  let σ : ℕ → ℕ := fun ℓ ↦ τ ℓ ℓ
  have hσ_mono : StrictMono σ := by
    refine strictMono_nat_of_lt_succ fun ℓ ↦ ?_
    obtain ⟨η, hη, hEq⟩ := hτ_sub ℓ (ℓ + 1) (Nat.le_succ ℓ); change τ ℓ ℓ < τ (ℓ + 1) (ℓ + 1)
    rw [hEq, Function.comp_apply]
    exact (hτ_mono ℓ) (lt_of_lt_of_le (Nat.lt_succ_self ℓ) (hη.id_le (ℓ + 1)))
  have hconv_e : ∀ m, ∃ a : ℝ, Tendsto (fun ℓ ↦ f (e m) (σ ℓ)) atTop (𝓝 a) := by
    intro m
    obtain ⟨a, ha⟩ := hτ_conv m
    refine ⟨a, mTA.mpr fun ε hε ↦ ?_⟩
    obtain ⟨N, hN⟩ := mTA.mp ha ε hε; refine ⟨max (m + 1) N, fun ℓ hℓ ↦ ?_⟩
    obtain ⟨η, hη, hEq⟩ := hτ_sub (m + 1) ℓ (le_of_max_le_left hℓ)
    have hge : N ≤ η ℓ := (le_of_max_le_right hℓ).trans (hη.id_le ℓ)
    have : σ ℓ = τ (m + 1) (η ℓ) := congr_fun hEq ℓ; rw [this]; exact hN (η ℓ) hge
  have hconv : ∀ i : ι, ∃ a : ℝ, Tendsto (fun ℓ ↦ f i (σ ℓ)) atTop (𝓝 a) := by
    intro i; obtain ⟨m, rfl⟩ := he i; exact hconv_e m
  exact ⟨σ, fun i ↦ (hconv i).choose, hσ_mono, fun i ↦ (hconv i).choose_spec⟩

/-- Self-contained KKLS weak-* `L^{∞-}` limit for a countable `1`-norming sequence `ySeq` on `E`:
produces symmetric measurable scalar kernels `K : ℕ → UI2 → ℝ` and a measurable majorant
`u : UI2 → ℝ` with `|K r z| ≤ u z`, `∫ (u z)^p ≤ C p` for all `p ≥ 1`, and homomorphism-density
convergence `density F (G n) → ∫ x, ∏ e, K (idx e) (x e.1, x e.2)` for every `ySeq`-decorated
test graph `F`. -/
private def finFib {N Q : ℕ} (π : Fin N → Fin Q) (a : Fin Q) : Finset (Fin N) :=
  Finset.univ.filter (fun u ↦ π u = a)

private lemma mem_finFib {N Q : ℕ} (π : Fin N → Fin Q) (a : Fin Q) (u : Fin N) :
    u ∈ finFib π a ↔ π u = a := by
  simp [finFib]

private lemma finFib_pwt_sum {N Q : ℕ} (hN : 0 < N) (π : Fin N → Fin Q) :
    ∑ a : Fin Q, ((finFib π a).card : ℝ) / (N : ℝ) = 1 := by
  rw [← Finset.sum_div]
  have h1 : (∑ a : Fin Q, ((finFib π a).card : ℝ)) = (N : ℝ) := by
    simpa [finFib] using (sum_fib π (fun _ ↦ (1 : ℝ))).symm
  rw [h1, div_self (Nat.cast_ne_zero.mpr hN.ne')]

private lemma fib_dsum {N Q : ℕ} (_hN : 0 < N) (π : Fin N → Fin Q)
    (Φ : Fin Q → Fin Q → ℝ) :
    (∑ u : Fin N, ∑ v : Fin N, Φ (π u) (π v)) / (N : ℝ) ^ 2 = ∑ a : Fin Q, ∑ b : Fin Q,
        (((finFib π a).card : ℝ) / (N : ℝ)) * (((finFib π b).card : ℝ) / (N : ℝ)) * Φ a b := by
  have h1 : ∀ u : Fin N, ∑ v : Fin N, Φ (π u) (π v) =
      ∑ b : Fin Q, ((finFib π b).card : ℝ) * Φ (π u) b := fun u ↦ by
    rw [sum_fib π]; refine Finset.sum_congr rfl fun b _ ↦ ?_
    calc ∑ v ∈ Finset.univ.filter (fun v ↦ π v = b), Φ (π u) (π v)
        = ∑ _v ∈ finFib π b, Φ (π u) b :=
          Finset.sum_congr rfl fun v hv ↦ by rw [(mem_finFib π b v).mp hv]
      _ = ((finFib π b).card : ℝ) * Φ (π u) b := by simp
  have h2 : ∑ u : Fin N, ∑ v : Fin N, Φ (π u) (π v) =
      ∑ a : Fin Q, ∑ b : Fin Q,
        ((finFib π a).card : ℝ) * ((finFib π b).card : ℝ) * Φ a b := by
    rw [sum_fib π]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    calc ∑ u ∈ Finset.univ.filter (fun u ↦ π u = a), ∑ v : Fin N, Φ (π u) (π v)
        = ∑ _u ∈ finFib π a, ∑ b : Fin Q, ((finFib π b).card : ℝ) * Φ a b :=
          Finset.sum_congr rfl fun u hu ↦ by rw [h1 u, (mem_finFib π a u).mp hu]
      _ = ∑ b : Fin Q, ((finFib π a).card : ℝ) * ((finFib π b).card : ℝ) * Φ a b := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun b _ ↦ by ring
  rw [h2, Finset.sum_div]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_div]; exact Finset.sum_congr rfl fun b _ ↦ by ring

private lemma int_isq {s : Set UI2} (hs : MeasurableSet s)
    {f : UI2 → ℝ} (hfm : Measurable f) (hf2 : Integrable (fun z ↦ f z ^ 2) volume) :
    (∫ z : UI2, s.indicator f z) ^ 2 ≤
      (∫ z : UI2, s.indicator (fun _ ↦ (1 : ℝ)) z) * ∫ z : UI2, f z ^ 2 := by
  have := prob_2
  have hf1 : Integrable (s.indicator f) volume :=
    Integrable.mono' (hf2.add (integrable_const 1)) (hfm.indicator hs).aestronglyMeasurable
      (evF fun z ↦ by
        change ‖s.indicator f z‖ ≤ f z ^ 2 + 1
        by_cases h : z ∈ s
        · simp only [iOM h, rnA]; nlinarith [sq_abs (f z), sq_nonneg (|f z| - 1)]
        · simp only [iNM h, norm_zero]; linarith [sq_nonneg (f z)])
  have hi1 : Integrable (s.indicator fun _ ↦ (1 : ℝ)) volume := (integrable_const 1).indicator hs
  set A : ℝ := ∫ z : UI2, s.indicator (fun _ ↦ (1 : ℝ)) z; set B : ℝ := ∫ z : UI2, s.indicator f z
  set D : ℝ := ∫ z : UI2, f z ^ 2
  have hA0 : 0 ≤ A := integral_nonneg fun z ↦ by by_cases h : z ∈ s <;> simp [h]
  by_cases hA : A = 0
  · have hae := (integral_eq_zero_iff_of_nonneg_ae
      (evF fun z ↦ by by_cases h : z ∈ s <;> simp [h]) hi1).mp hA
    have hB : B = 0 := (iCA (g := fun _ : UI2 ↦ (0 : ℝ)) (hae.mono fun z hz ↦ by
      by_cases h : z ∈ s
      · simp only [iOM h, Pi.zero_apply] at hz; exact absurd hz one_ne_zero
      · simp [iNM h])).trans (integral_zero UI2 ℝ)
    simp [hA, hB]
  · have hAp : 0 < A := lt_of_le_of_ne hA0 (Ne.symm hA); set t : ℝ := B / A
    have hq : 0 ≤ D - 2 * t * B + t ^ 2 * A := by
      have heq : D - 2 * t * B + t ^ 2 * A =
          ∫ z : UI2, ((f z ^ 2 - 2 * t * s.indicator f z) +
            t ^ 2 * s.indicator (fun _ ↦ (1 : ℝ)) z) := by
        rw [integral_add (f := fun z ↦ f z ^ 2 - 2 * t * s.indicator f z)
            (g := fun z ↦ t ^ 2 * s.indicator (fun _ ↦ (1 : ℝ)) z)
            (hf2.sub (hf1.const_mul _)) (hi1.const_mul _),
          integral_sub (f := fun z ↦ f z ^ 2) (g := fun z ↦ 2 * t * s.indicator f z)
            hf2 (hf1.const_mul _),
          iCM, iCM]
      rw [heq]; refine integral_nonneg fun z ↦ ?_
      change (0 : ℝ) ≤ (f z ^ 2 - 2 * t * s.indicator f z) + t ^ 2 * s.indicator (fun _ ↦ (1 : ℝ)) z
      by_cases h : z ∈ s
      · simp only [iOM h, mul_one]; nlinarith [sq_nonneg (f z - t)]
      · simp only [iNM h, mul_zero, sub_zero, add_zero]; exact sq_nonneg _
    have hmul : 0 ≤ A * (D - 2 * t * B + t ^ 2 * A) := mul_nonneg hA0 hq
    have hid : A * (D - 2 * t * B + t ^ 2 * A) = A * D - B ^ 2 := by
      dsimp only [t]; field_simp [hAp.ne']; ring
    linarith

private def kklsQ (B : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => kklsQ B k * B k

private lemma ex_kkls_step (B : ℕ → ℕ) (C : ℝ → ℝ) (pLim : ∀ k, Fin (kklsQ B k) → ℝ)
    (qLim : ∀ k, Fin (kklsQ B k) → Fin (kklsQ B k) → ℕ → ℝ)
    (uVal : ∀ k, Fin (kklsQ B k) → Fin (kklsQ B k) → ℕ → ℝ)
    (hpL_nn : ∀ k a, 0 ≤ pLim k a)
    (hpL_sum : ∀ k, ∑ a : Fin (kklsQ B k), pLim k a = 1)
    (hpL_ref : ∀ k a, pLim k a = ∑ c : Fin (B k), pLim (k + 1) (fProdE (a, c)))
    (hqL_ref : ∀ k a b r, qLim k a b r = ∑ c : Fin (B k), ∑ d : Fin (B k),
        qLim (k + 1) (fProdE (a, c)) (fProdE (b, d)) r)
    (huV_mul : ∀ k a b r, pLim k a * pLim k b * uVal k a b r = qLim k a b r)
    (huV_sym : ∀ k a b r, uVal k b a r = uVal k a b r)
    (huV_mom : ∀ (p : ℝ), 1 ≤ p → ∀ (k : ℕ) (S : Finset ℕ) (hne : S.Nonempty),
      ∑ a : Fin (kklsQ B k), ∑ b : Fin (kklsQ B k),
        pLim k a * pLim k b * (S.sup' hne fun r ↦ |uVal k a b r|) ^ p ≤ C p) :
    ∃ (cell : ∀ k, Fin (kklsQ B k) → Set UI) (uSt : ℕ → ℕ → UI2 → ℝ) (KL2 : ℕ → H2),
      (∀ k a, MeasurableSet (cell k a)) ∧
      (∀ k a, M1 (cell k a) = ENNReal.ofReal (pLim k a)) ∧
      (∀ k (a₁ a₂ : Fin (kklsQ B k)), a₁ ≠ a₂ → Disjoint (cell k a₁) (cell k a₂)) ∧
      (∀ k (x : UI), (x : ℝ) < 1 → ∃ a : Fin (kklsQ B k), x ∈ cell k a) ∧
      (∀ k r, Measurable (uSt k r)) ∧
      (∀ k r (z : UI2), uSt k r (z.2, z.1) = uSt k r z) ∧
      (∀ k r a b z, z ∈ cell k a ×ˢ cell k b → uSt k r z = uVal k a b r) ∧
      (∀ k r, ∃ M ≥ 0, ∀ z, |uSt k r z| ≤ M) ∧
      (∀ k r (p : ENNReal), MemLp (uSt k r) p volume) ∧
      (∀ (p : ℝ), 1 ≤ p → ∀ k (S : Finset ℕ) (hne : S.Nonempty),
        ∫ z : UI2, (S.sup' hne fun r ↦ |uSt k r z|) ^ p ≤ C p) ∧
      (∀ r, Tendsto (fun k ↦ ∫ z : UI2, (uSt k r z - (KL2 r) z) ^ 2) atTop (𝓝 0)) := by
  classical
  have := prob_1; have := prob_2
  let Q : ℕ → ℕ := kklsQ B
  let lPt (k : ℕ) (a : Fin (Q k)) : ℝ :=
    Nat.rec (fun _ ↦ (0 : ℝ)) (fun j prev idx ↦
        let p := fProdE.symm idx
        prev p.1 + ∑ c ∈ Finset.univ.filter (· < p.2), pLim (j + 1) (fProdE (p.1, c)))
      k a
  let cell (k : ℕ) (a : Fin (Q k)) : Set UI :=
    {x : UI | lPt k a ≤ (x : ℝ) ∧ (x : ℝ) < lPt k a + pLim k a}
  have hleft_bds : ∀ k (a : Fin (Q k)),
      0 ≤ lPt k a ∧ lPt k a + pLim k a ≤ 1 := by
    intro k; induction k with
    | zero =>
      intro a
      have hfin0 : ∀ x : Fin (Q 0), x = ⟨0, Nat.one_pos⟩ := fun x ↦
        Fin.ext (by have hx : (x : ℕ) < 1 := x.2; change (x : ℕ) = 0; omega)
      rw [hfin0 a]; have h1 := hpL_sum 0
      have huniq : (Finset.univ : Finset (Fin (Q 0))) = {⟨0, Nat.one_pos⟩} := by
        ext x; simp [hfin0 x]
      change ∑ x : Fin (Q 0), pLim 0 x = 1 at h1; rw [huniq, Finset.sum_singleton] at h1
      change 0 ≤ (0 : ℝ) ∧ (0 : ℝ) + pLim 0 ⟨0, Nat.one_pos⟩ ≤ 1; exact ⟨le_rfl, by linarith⟩
    | succ j ih =>
      intro idx; set p := fProdE.symm idx
      have hidx : idx = fProdE p := (fProdE.apply_symm_apply idx).symm; obtain ⟨h0, h1⟩ := ih p.1
      have hl : lPt (j + 1) idx = lPt j p.1 +
          ∑ c ∈ Finset.univ.filter (· < p.2), pLim (j + 1) (fProdE (p.1, c)) := rfl
      rw [hl]
      have hnn : 0 ≤ ∑ c ∈ Finset.univ.filter (· < p.2),
          pLim (j + 1) (fProdE (p.1, c)) :=
        Finset.sum_nonneg fun c _ ↦ hpL_nn _ _
      have hsub : (∑ c ∈ Finset.univ.filter (· < p.2),
            pLim (j + 1) (fProdE (p.1, c))) + pLim (j + 1) idx ≤ pLim j p.1 := by
        rw [hidx, hpL_ref j p.1]
        have hins : (∑ c ∈ Finset.univ.filter (· < p.2),
              pLim (j + 1) (fProdE (p.1, c))) +
            pLim (j + 1) (fProdE (p.1, p.2)) =
            ∑ c ∈ insert p.2 (Finset.univ.filter (· < p.2)),
              pLim (j + 1) (fProdE (p.1, c)) := by
          rw [Finset.sum_insert (by simp), add_comm]
        rw [hins]; exact Finset.sum_le_univ_sum_of_nonneg fun c ↦ hpL_nn _ _
      exact ⟨by linarith, by linarith⟩
  have hcms : ∀ k a, MeasurableSet (cell k a) := fun _ _ ↦
    (measurableSet_Ici.preimage measurable_subtype_coe).inter
      (measurableSet_Iio.preimage measurable_subtype_coe)
  have hcvl : ∀ k a, M1 (cell k a) = ENNReal.ofReal (pLim k a) := by
    intro k a; obtain ⟨h0, h1⟩ := hleft_bds k a; have hnn := hpL_nn k a
    simpa [cell] using vol_UI_sub h0 (by linarith) h1
  have hc_cdisj : ∀ k (a : Fin (Q k)) (c₁ c₂ : Fin (B k)), c₁ ≠ c₂ →
      Disjoint (cell (k + 1) (fProdE (a, c₁)))
        (cell (k + 1) (fProdE (a, c₂))) := by
    intro k a c₁ c₂ hne
    have hlt_disj : ∀ d₁ d₂ : Fin (B k), d₁ < d₂ →
        lPt (k + 1) (fProdE (a, d₁)) + pLim (k + 1) (fProdE (a, d₁)) ≤
          lPt (k + 1) (fProdE (a, d₂)) := by
      intro d₁ d₂ hlt
      have hl1 : lPt (k + 1) (fProdE (a, d₁)) = lPt k a +
          ∑ c ∈ Finset.univ.filter (· < d₁), pLim (k + 1) (fProdE (a, c)) := by
        change lPt k (fProdE.symm (fProdE (a, d₁))).1 + _ = _; simp
      have hl2 : lPt (k + 1) (fProdE (a, d₂)) = lPt k a +
          ∑ c ∈ Finset.univ.filter (· < d₂), pLim (k + 1) (fProdE (a, c)) := by
        change lPt k (fProdE.symm (fProdE (a, d₂))).1 + _ = _; simp
      rw [hl1, hl2, add_assoc]; refine add_le_add_right ?_ _
      have hins : insert d₁ (Finset.univ.filter (· < d₁)) ⊆ Finset.univ.filter (· < d₂) := by
        intro c hc
        simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
        rcases hc with rfl | hc'
        · exact hlt
        · exact hc'.trans hlt
      have hsum_ins : (∑ c ∈ Finset.univ.filter (· < d₁),
            pLim (k + 1) (fProdE (a, c))) +
          pLim (k + 1) (fProdE (a, d₁)) =
          ∑ c ∈ insert d₁ (Finset.univ.filter (· < d₁)),
            pLim (k + 1) (fProdE (a, c)) := by
        rw [Finset.sum_insert (by simp), add_comm]
      rw [hsum_ins]; exact Finset.sum_le_sum_of_subset_of_nonneg hins fun c _ _ ↦ hpL_nn _ _
    rw [disjoint_left]; intro x hx1 hx2; rcases lt_or_gt_of_ne hne with h | h
    · linarith [hlt_disj c₁ c₂ h, hx1.2, hx2.1]
    · linarith [hlt_disj c₂ c₁ h, hx2.2, hx1.1]
  have hc_split : ∀ k (a : Fin (Q k)),
      cell k a = ⋃ c : Fin (B k), cell (k + 1) (fProdE (a, c)) := by
    intro k a
    have hpref : ∀ m : ℕ, m ≤ B k →
        (⋃ c ∈ Finset.univ.filter (fun c : Fin (B k) ↦ c.1 < m), cell (k + 1) (fProdE (a, c))) =
        {x : UI | lPt k a ≤ (x : ℝ) ∧ (x : ℝ) < lPt k a +
          ∑ c ∈ Finset.univ.filter (fun c : Fin (B k) ↦ c.1 < m),
            pLim (k + 1) (fProdE (a, c))} := by
      intro m hm; induction m with
      | zero =>
        simp only [Nat.not_lt_zero, Finset.filter_false, Finset.notMem_empty, iUnion_of_empty,
          iUnion_empty, Finset.sum_empty, add_zero]
        ext x; simp only [mem_empty_iff_false, mem_ofPred, false_iff, not_and, not_lt]; exact id
      | succ m' ihm =>
        let cm : Fin (B k) := ⟨m', hm⟩
        have hflt : Finset.univ.filter (fun c : Fin (B k) ↦ c.1 < m' + 1) =
            insert cm (Finset.univ.filter (fun c : Fin (B k) ↦ c.1 < m')) := by
          ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff, cm]; omega
        have hlt_cm : Finset.univ.filter (· < cm) =
            Finset.univ.filter (fun c : Fin (B k) ↦ c.1 < m') := by
          ext c; simp [Fin.lt_def, cm]
        have hl_cm : lPt (k + 1) (fProdE (a, cm)) = lPt k a +
            ∑ c ∈ Finset.univ.filter (fun c : Fin (B k) ↦ c.1 < m'),
              pLim (k + 1) (fProdE (a, c)) := by
          rw [← hlt_cm]; change lPt k (fProdE.symm (fProdE (a, cm))).1 + _ = _; simp
        rw [hflt, Finset.set_biUnion_insert, ihm (by omega),
          Finset.sum_insert (by simp [cm])]
        set A := lPt k a
        set S := ∑ c ∈ Finset.univ.filter (fun c : Fin (B k) ↦ c.1 < m'),
          pLim (k + 1) (fProdE (a, c))
        set P := pLim (k + 1) (fProdE (a, cm))
        have hS0 : 0 ≤ S := Finset.sum_nonneg fun c _ ↦ hpL_nn _ _; have hP0 : 0 ≤ P := hpL_nn _ _
        ext x
        simp only [mem_union, cell, hl_cm, mem_ofPred]
        change ((A + S ≤ (x : ℝ) ∧ (x : ℝ) < A + S + P) ∨ (A ≤ (x : ℝ) ∧ (x : ℝ) < A + S)) ↔
          (A ≤ (x : ℝ) ∧ (x : ℝ) < A + (P + S))
        constructor
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact ⟨by linarith, by linarith⟩
        · rintro ⟨h1, h2⟩; rcases lt_or_ge (x : ℝ) (A + S) with h | h
          · exact Or.inr ⟨h1, h⟩
          · exact Or.inl ⟨h, by linarith⟩
    have hfull := hpref (B k) le_rfl
    have hall : Finset.univ.filter (fun c : Fin (B k) ↦ c.1 < B k) = Finset.univ := by ext c; simp
    rw [hall, ← hpL_ref k a] at hfull; simpa [cell] using hfull.symm
  have hcdj : ∀ k (a₁ a₂ : Fin (Q k)), a₁ ≠ a₂ → Disjoint (cell k a₁) (cell k a₂) := by
    intro k; induction k with
    | zero =>
      intro a₁ a₂ hne
      exact (hne (Fin.ext
        (by have : (a₁ : ℕ) < 1 := a₁.2; have : (a₂ : ℕ) < 1 := a₂.2; omega))).elim
    | succ j ih =>
      intro i₁ i₂ hne; set p₁ := fProdE.symm i₁; set p₂ := fProdE.symm i₂
      have hi₁ : i₁ = fProdE p₁ := (fProdE.apply_symm_apply i₁).symm
      have hi₂ : i₂ = fProdE p₂ := (fProdE.apply_symm_apply i₂).symm
      rcases eq_or_ne p₁.1 p₂.1 with h1 | h1
      · have h2 : p₁.2 ≠ p₂.2 := fun h2 ↦ hne (by rw [hi₁, hi₂, Prod.ext h1 h2])
        rw [hi₁, hi₂, show p₁ = (p₁.1, p₁.2) from rfl, show p₂ = (p₁.1, p₂.2) by ext <;> simp [h1]]
        exact hc_cdisj j p₁.1 p₁.2 p₂.2 h2
      · refine Disjoint.mono ?_ ?_ (ih p₁.1 p₂.1 h1)
        · rw [hc_split j p₁.1, hi₁]
          exact subset_iUnion (fun c : Fin (B j) ↦ cell (j + 1) (fProdE (p₁.1, c))) p₁.2
        · rw [hc_split j p₂.1, hi₂]
          exact subset_iUnion (fun c : Fin (B j) ↦ cell (j + 1) (fProdE (p₂.1, c))) p₂.2
  have hc_cov : ∀ k (x : UI), (x : ℝ) < 1 → ∃ a : Fin (Q k), x ∈ cell k a := by
    intro k; induction k with
    | zero =>
      intro x hx; refine ⟨⟨0, Nat.one_pos⟩, ?_⟩
      have h1 := hpL_sum 0
      have huniq : (Finset.univ : Finset (Fin (Q 0))) = {⟨0, Nat.one_pos⟩} := by
        ext y; simp [show y = ⟨0, Nat.one_pos⟩ from
          Fin.ext (by have : (y : ℕ) < 1 := y.2; change (y : ℕ) = 0; omega)]
      change ∑ y : Fin (Q 0), pLim 0 y = 1 at h1; rw [huniq, Finset.sum_singleton] at h1
      change (0 : ℝ) ≤ (x : ℝ) ∧ (x : ℝ) < (0 : ℝ) + pLim 0 ⟨0, Nat.one_pos⟩
      exact ⟨x.2.1, by linarith⟩
    | succ j ih =>
      intro x hx; obtain ⟨a, ha⟩ := ih x hx; rw [hc_split j a, mem_iUnion] at ha
      obtain ⟨c, hc⟩ := ha; exact ⟨fProdE (a, c), hc⟩
  classical
  let uSt (k r : ℕ) (z : UI2) : ℝ :=
    ∑ a : Fin (Q k), ∑ b : Fin (Q k), (cell k a ×ˢ cell k b).indicator (fun _ ↦ uVal k a b r) z
  have hU_ms : ∀ k r, Measurable (uSt k r) := fun k r ↦
    Finset.measurable_sum _ fun a _ ↦ Finset.measurable_sum _ fun b _ ↦
      measurable_const.indicator ((hcms k a).prod (hcms k b))
  have hU_sym : ∀ k r (z : UI2), uSt k r (z.2, z.1) = uSt k r z := by
    intro k r z; simp only [uSt]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rcases Classical.em (z ∈ cell k a ×ˢ cell k b) with h | h
    · have hs : (z.2, z.1) ∈ cell k b ×ˢ cell k a := ⟨h.2, h.1⟩; rw [iOM h, iOM hs, huV_sym]
    · have hs : (z.2, z.1) ∉ cell k b ×ˢ cell k a := fun ⟨h1, h2⟩ ↦ h ⟨h2, h1⟩; rw [iNM h, iNM hs]
  have hU_val : ∀ k r a b z, z ∈ cell k a ×ˢ cell k b → uSt k r z = uVal k a b r := by
    intro k r a b z hz; simp only [uSt]; rw [fSS a, fSS b, iOM hz]
    · intro b' _ hb'; exact iNM (fun h ↦ disjoint_left.mp (hcdj k b b' hb'.symm) hz.2 h.2) _
    · exact fun h ↦ (h (Finset.mem_univ b)).elim
    · intro a' _ ha'
      refine fSZ fun b' _ ↦ iNM (fun h ↦ disjoint_left.mp (hcdj k a a' ha'.symm) hz.1 h.1) _
    · exact fun h ↦ (h (Finset.mem_univ a)).elim
  have hU_bdd : ∀ k r, ∃ M ≥ 0, ∀ z, |uSt k r z| ≤ M := by
    intro k r; refine ⟨∑ a : Fin (Q k), ∑ b : Fin (Q k), |uVal k a b r|, by positivity, fun z ↦ ?_⟩
    refine (fsA _ _).trans (fsL fun a _ ↦ (fsA _ _).trans (fsL fun b _ ↦ ?_))
    rcases Classical.em (z ∈ cell k a ×ˢ cell k b) with h | h <;> simp [h]
  have hU_mlp : ∀ k r (p : ENNReal), MemLp (uSt k r) p volume := by
    intro k r p; obtain ⟨M, _, hM⟩ := hU_bdd k r
    exact MemLp.of_bound (hU_ms k r).aestronglyMeasurable M
      (evF fun z ↦ by simpa [rnA] using hM z)
  have hrInt : ∀ k (φ : ℝ → ℝ), φ 0 = 0 → ∀ r,
      ∫ z : UI2, φ (uSt k r z) =
        ∑ a : Fin (Q k), ∑ b : Fin (Q k), pLim k a * pLim k b * φ (uVal k a b r) := by
    intro k φ hφ0 r
    have hpt : ∀ z : UI2, φ (uSt k r z) =
        ∑ a : Fin (Q k), ∑ b : Fin (Q k),
          (cell k a ×ˢ cell k b).indicator (fun _ ↦ φ (uVal k a b r)) z := by
      intro z; rcases Classical.em (∃ a b : Fin (Q k), z ∈ cell k a ×ˢ cell k b) with hex | hex
      · obtain ⟨a, b, hz⟩ := hex; rw [hU_val k r a b z hz, fSS a, fSS b, iOM hz]
        · intro b' _ hb'; exact iNM (fun h ↦ disjoint_left.mp (hcdj k b b' hb'.symm) hz.2 h.2) _
        · exact fun h ↦ (h (Finset.mem_univ b)).elim
        · intro a' _ ha'
          exact fSZ fun b' _ ↦ iNM (fun h ↦ disjoint_left.mp (hcdj k a a' ha'.symm) hz.1 h.1) _
        · exact fun h ↦ (h (Finset.mem_univ a)).elim
      · have h0 : uSt k r z = 0 :=
          fSZ fun a _ ↦ fSZ fun b _ ↦ iNM (fun h ↦ hex ⟨a, b, h⟩) _
        rw [h0, hφ0]; symm; exact fSZ fun a _ ↦ fSZ fun b _ ↦ iNM (fun h ↦ hex ⟨a, b, h⟩) _
    simp_rw [hpt]
    rw [iFS _ fun a _ ↦ gFS _ fun b _ ↦ (integrable_const _).indicator ((hcms k a).prod (hcms k b))]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [iFS _ fun b _ ↦ (integrable_const _).indicator ((hcms k a).prod (hcms k b))]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [iIC _ ((hcms k a).prod (hcms k b)), smul_eq_mul]; congr 1
    change (M1.prod volume (cell k a ×ˢ cell k b)).toReal = _
    rw [Measure.prod_prod, hcvl k a, hcvl k b, ← ENNReal.ofReal_mul (hpL_nn k a),
      eTR (mul_nonneg (hpL_nn k a) (hpL_nn k b))]
  have hU_smom : ∀ (p : ℝ), 1 ≤ p → ∀ k (S : Finset ℕ) (hne : S.Nonempty),
      ∫ z : UI2, (S.sup' hne fun r ↦ |uSt k r z|) ^ p ≤ C p := by
    intro p hp k S hne
    have hpt : ∀ z : UI2, (S.sup' hne fun r ↦ |uSt k r z|) ^ p =
        ∑ a : Fin (Q k), ∑ b : Fin (Q k), (cell k a ×ˢ cell k b).indicator
            (fun _ ↦ (S.sup' hne fun r ↦ |uVal k a b r|) ^ p) z := by
      intro z; rcases Classical.em (∃ a b : Fin (Q k), z ∈ cell k a ×ˢ cell k b) with hex | hex
      · obtain ⟨a, b, hz⟩ := hex; simp_rw [hU_val k _ a b z hz]
        rw [fSS a, fSS b, iOM hz]
        · intro b' _ hb'; exact iNM (fun h ↦ disjoint_left.mp (hcdj k b b' hb'.symm) hz.2 h.2) _
        · exact fun h ↦ (h (Finset.mem_univ b)).elim
        · intro a' _ ha'
          exact fSZ fun b' _ ↦ iNM (fun h ↦ disjoint_left.mp (hcdj k a a' ha'.symm) hz.1 h.1) _
        · exact fun h ↦ (h (Finset.mem_univ a)).elim
      · have h0 : ∀ r, uSt k r z = 0 := fun r ↦
          fSZ fun a _ ↦ fSZ fun b _ ↦ iNM (fun h ↦ hex ⟨a, b, h⟩) _
        have hsup0 : (S.sup' hne fun r ↦ |uSt k r z|) = 0 := by simp [h0]
        rw [hsup0, Real.zero_rpow (by linarith)]; symm
        exact fSZ fun a _ ↦ fSZ fun b _ ↦ iNM (fun h ↦ hex ⟨a, b, h⟩) _
    simp_rw [hpt]
    rw [iFS _ fun a _ ↦ gFS _ fun b _ ↦ (integrable_const _).indicator ((hcms k a).prod (hcms k b))]
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun a _ ↦ ?_)) (huV_mom p hp k S hne)
    rw [iFS _ fun b _ ↦ (integrable_const _).indicator ((hcms k a).prod (hcms k b))]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [iIC _ ((hcms k a).prod (hcms k b)), smul_eq_mul]; congr 1
    change (M1.prod volume (cell k a ×ˢ cell k b)).toReal = _
    rw [Measure.prod_prod, hcvl k a, hcvl k b, ← ENNReal.ofReal_mul (hpL_nn k a),
      eTR (mul_nonneg (hpL_nn k a) (hpL_nn k b))]
  have hmCell : ∀ r k m, k ≤ m → ∀ a b : Fin (Q k),
      ∫ z in cell k a ×ˢ cell k b, uSt m r z = qLim k a b r := by
    intro r k m hkm
    induction m, hkm using Nat.le_induction with
    | base =>
      intro a b
      have heq : EqOn (uSt k r) (fun _ ↦ uVal k a b r) (cell k a ×ˢ cell k b) :=
        fun z hz ↦ hU_val k r a b z hz
      rw [setIntegral_congr_fun ((hcms k a).prod (hcms k b)) heq, setIntegral_const, smul_eq_mul]
      change (M1.prod volume (cell k a ×ˢ cell k b)).toReal * _ = _
      rw [Measure.prod_prod, hcvl k a, hcvl k b, ← ENNReal.ofReal_mul (hpL_nn k a),
        eTR (mul_nonneg (hpL_nn k a) (hpL_nn k b)), huV_mul]
    | succ j _ ih =>
      intro a b
      · clear ih
        have hback : ∀ d : ℕ, ∀ (a₀ b₀ : Fin (Q (j + 1 - d))),
            ∫ z in cell (j + 1 - d) a₀ ×ˢ cell (j + 1 - d) b₀, uSt (j + 1) r z =
              qLim (j + 1 - d) a₀ b₀ r := by
          intro d; induction d with
          | zero =>
            intro a₀ b₀; simp only [Nat.sub_zero]
            rw [setIntegral_congr_fun ((hcms (j + 1) a₀).prod (hcms (j + 1) b₀))
                (fun z hz ↦ hU_val (j + 1) r a₀ b₀ z hz),
              setIntegral_const, smul_eq_mul]
            change (M1.prod volume _).toReal * _ = _
            rw [Measure.prod_prod, hcvl (j + 1) a₀, hcvl (j + 1) b₀,
              ← ENNReal.ofReal_mul (hpL_nn (j + 1) a₀),
              eTR (mul_nonneg (hpL_nn (j + 1) a₀) (hpL_nn (j + 1) b₀)),
              huV_mul]
          | succ d' ihd =>
            by_cases hd : j + 1 ≤ d'
            · have heq : j + 1 - (d' + 1) = j + 1 - d' := by omega
              rw [heq]; exact ihd
            · set k' := j + 1 - (d' + 1)
              have hk' : j + 1 - d' = k' + 1 := by omega
              intro a₀ b₀
              have hrect : cell k' a₀ ×ˢ cell k' b₀ =
                  ⋃ p ∈ (Finset.univ : Finset (Fin (B k') × Fin (B k'))),
                    cell (k' + 1) (fProdE (a₀, p.1)) ×ˢ
                      cell (k' + 1) (fProdE (b₀, p.2)) := by
                conv_lhs => rw [hc_split k' a₀, hc_split k' b₀]
                ext z; simp [mem_prod]
              have hrec_int := integral_biUnion_finset
                (t := (Finset.univ : Finset (Fin (B k') × Fin (B k'))))
                (s := fun p ↦ cell (k' + 1) (fProdE (a₀, p.1)) ×ˢ cell (k' + 1) (fProdE (b₀, p.2)))
                (f := uSt (j + 1) r)
                (fun p _ ↦ (hcms (k' + 1) (fProdE (a₀, p.1))).prod
                  (hcms (k' + 1) (fProdE (b₀, p.2))))
                (fun p₁ _ p₂ _ hne ↦ by
                  rw [Function.onFun, disjoint_left]; rintro z ⟨h1a, h1b⟩ ⟨h2a, h2b⟩
                  rcases ne_or_eq p₁.1 p₂.1 with h1 | h1
                  · exact disjoint_left.mp (hc_cdisj k' a₀ p₁.1 p₂.1 h1) h1a h2a
                  · exact disjoint_left.mp (hc_cdisj k' b₀ p₁.2 p₂.2
                      (fun h2 ↦ hne (Prod.ext h1 h2))) h1b h2b)
                (fun p _ ↦ ((hU_mlp (j + 1) r 1).integrable le_rfl).integrableOn)
              rw [hrect, hrec_int, Fintype.sum_prod_type, hqL_ref k' a₀ b₀ r]
              refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun c' _ ↦ ?_
              have hsub : ∀ (s : ℕ) (hs : j + 1 - d' = s) (x y : Fin (Q s)),
                  ∫ z in cell s x ×ˢ cell s y, uSt (j + 1) r z = qLim s x y r := by
                rintro _ rfl x y; exact ihd x y
              exact hsub (k' + 1) hk' (fProdE (a₀, c)) (fProdE (b₀, c'))
        have hkj : j + 1 - (j + 1 - k) = k := by omega
        have hsub : ∀ (s : ℕ) (hs : j + 1 - (j + 1 - k) = s) (x y : Fin (Q s)),
            ∫ z in cell s x ×ˢ cell s y, uSt (j + 1) r z = qLim s x y r := by
          rintro _ rfl x y; exact hback (j + 1 - k) x y
        exact hsub k hkj a b
  have hmPyth : ∀ r k m, k ≤ m →
      ∫ z : UI2, (uSt m r z - uSt k r z) ^ 2 =
        (∫ z : UI2, (uSt m r z) ^ 2) - (∫ z : UI2, (uSt k r z) ^ 2) := by
    intro r k m hkm
    have hcross : ∫ z : UI2, uSt k r z * uSt m r z = ∫ z : UI2, (uSt k r z) ^ 2 := by
      simp only [uSt]
      conv_lhs =>
        arg 2; ext z; rw [Finset.sum_mul]
      rw [iFS _ fun a _ ↦ by
        simp_rw [Finset.sum_mul]
        exact gFS _ fun b _ ↦
          (((hU_mlp m r 1).integrable le_rfl).const_mul (uVal k a b r)).indicator
            ((hcms k a).prod (hcms k b)) |>.congr
            (evF fun z ↦ by
              change (cell k a ×ˢ cell k b).indicator (fun z ↦ uVal k a b r * uSt m r z) z =
                (cell k a ×ˢ cell k b).indicator (fun _ ↦ uVal k a b r) z * uSt m r z
              rcases Classical.em (z ∈ cell k a ×ˢ cell k b) with h | h
              · rw [iOM h, iOM h]
              · rw [iNM h, iNM h, zero_mul])]
      trans ∑ a : Fin (Q k), ∑ b : Fin (Q k), uVal k a b r * qLim k a b r
      · refine Finset.sum_congr rfl fun a _ ↦ ?_
        simp_rw [Finset.sum_mul]
        have hind_eq : ∀ b : Fin (Q k),
            (fun z : UI2 ↦ (cell k a ×ˢ cell k b).indicator (fun _ ↦ uVal k a b r) z * uSt m r z) =
            (cell k a ×ˢ cell k b).indicator (fun z ↦ uVal k a b r * uSt m r z) := by
          intro b; ext z
          rcases Classical.em (z ∈ cell k a ×ˢ cell k b) with h | h
          · rw [iOM h, iOM h]
          · rw [iNM h, iNM h, zero_mul]
        have hsCg : (fun z : UI2 ↦ ∑ b : Fin (Q k),
              (cell k a ×ˢ cell k b).indicator (fun _ ↦ uVal k a b r) z * uSt m r z) =
            fun z ↦ ∑ b : Fin (Q k),
              (cell k a ×ˢ cell k b).indicator (fun z ↦ uVal k a b r * uSt m r z) z := by
          ext z; exact Finset.sum_congr rfl fun b _ ↦ congr_fun (hind_eq b) z
        rw [hsCg]
        rw [iFS _ fun b _ ↦ (((hU_mlp m r 1).integrable le_rfl).const_mul _).indicator
            ((hcms k a).prod (hcms k b))]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [integral_indicator ((hcms k a).prod (hcms k b)), iCM, hmCell r k m hkm a b]
      · rw [hrInt k (fun t ↦ t ^ 2) (by norm_num) r]
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
        rw [← huV_mul k a b r]; ring
    have him2 : Integrable (fun z : UI2 ↦ (uSt m r z) ^ 2) volume :=
      (hU_mlp m r 2).integrable_sq
    have hik2 : Integrable (fun z : UI2 ↦ (uSt k r z) ^ 2) volume :=
      (hU_mlp k r 2).integrable_sq
    have hkm_int : Integrable (fun z : UI2 ↦ uSt k r z * uSt m r z) volume :=
      (hU_mlp k r 2).integrable_mul (hU_mlp m r 2)
    have hexp : ∫ z : UI2, (uSt m r z - uSt k r z) ^ 2 =
        ∫ z : UI2, ((uSt m r z) ^ 2 - 2 * (uSt k r z * uSt m r z) + (uSt k r z) ^ 2) :=
      iCA (evF fun z ↦ by ring)
    rw [hexp, integral_add (f := fun z ↦ (uSt m r z) ^ 2 - 2 * (uSt k r z * uSt m r z))
        (g := fun z ↦ (uSt k r z) ^ 2) (him2.sub (hkm_int.const_mul 2)) hik2,
      integral_sub (f := fun z ↦ (uSt m r z) ^ 2)
        (g := fun z ↦ 2 * (uSt k r z * uSt m r z)) him2 (hkm_int.const_mul 2),
      iCM, hcross]
    ring
  let UL2 (k r : ℕ) : H2 := (hU_mlp k r 2).toLp (uSt k r)
  have hUcau : ∀ r : ℕ, CauchySeq (fun k ↦ UL2 k r) := by
    intro r
    let Eseq : ℕ → ℝ := fun k ↦ ∫ z : UI2, (uSt k r z) ^ 2
    have hmono : Monotone Eseq := fun k m hkm ↦ by
      have h := hmPyth r k m hkm
      have hnn : 0 ≤ ∫ z : UI2, (uSt m r z - uSt k r z) ^ 2 :=
        integral_nonneg fun _ ↦ sq_nonneg _
      dsimp only [Eseq]; linarith
    have hbdd : BddAbove (range Eseq) := by
      refine ⟨C 2, ?_⟩
      rintro _ ⟨k, rfl⟩; have h := hU_smom 2 (by norm_num) k {r} (Finset.singleton_nonempty r)
      simpa [Eseq, Real.rpow_two] using h
    have hE_cau : CauchySeq Eseq := (tendsto_atTop_ciSup hmono hbdd).cauchySeq; rw [mCS] at hE_cau ⊢
    intro ε hε; obtain ⟨N, hN⟩ := hE_cau (ε ^ 2) (sq_pos_of_pos hε); refine ⟨N, fun k hk m hm ↦ ?_⟩
    rw [dist_eq_norm]
    have hnorm_sq : ‖UL2 k r - UL2 m r‖ ^ 2 = |Eseq k - Eseq m| := by
      rw [show ‖UL2 k r - UL2 m r‖ ^ 2 =
          ∫ z : UI2, ((UL2 k r - UL2 m r) z) ^ 2 by
        have hin := L2.inner_def (𝕜 := ℝ) (UL2 k r - UL2 m r) (UL2 k r - UL2 m r); rw [iNS] at hin
        simpa [sq] using hin]
      have hcongr : ∫ z : UI2, ((UL2 k r - UL2 m r) z) ^ 2 =
          ∫ z : UI2, (uSt k r z - uSt m r z) ^ 2 := by
        refine iCA ?_
        filter_upwards [Lp.coeFn_sub (UL2 k r) (UL2 m r), (hU_mlp k r 2).coeFn_toLp,
          (hU_mlp m r 2).coeFn_toLp] with z h1 h2 h3
        rw [h1, Pi.sub_apply, h2, h3]
      rw [hcongr]; rcases le_total k m with h | h
      · have hs : ∫ z : UI2, (uSt k r z - uSt m r z) ^ 2 =
            ∫ z : UI2, (uSt m r z - uSt k r z) ^ 2 :=
          iCA (evF fun z ↦ by ring)
        rw [hs, hmPyth r k m h, abs_of_nonpos (sub_nonpos.mpr (hmono h))]; dsimp [Eseq]; ring
      · rw [hmPyth r m k h, abs_of_nonneg (sub_nonneg.mpr (hmono h))]
    have hlt : ‖UL2 k r - UL2 m r‖ ^ 2 < ε ^ 2 := by
      rw [hnorm_sq]; simpa [Real.dist_eq] using hN k hk m hm
    nlinarith [norm_nonneg (UL2 k r - UL2 m r)]
  let KL2 (r : ℕ) : H2 :=
    (csC (hUcau r)).choose
  have hKlim : ∀ r, Tendsto (fun k ↦ UL2 k r) atTop (𝓝 (KL2 r)) :=
    fun r ↦ (csC (hUcau r)).choose_spec
  have hU_L2 : ∀ r,
      Tendsto (fun k ↦ ∫ z : UI2, (uSt k r z - (KL2 r) z) ^ 2) atTop (𝓝 0) := by
    intro r
    have hn : Tendsto (fun k ↦ ‖UL2 k r - KL2 r‖ ^ 2) atTop (𝓝 0) := by
      simpa using ((tendsto_iff_norm_sub_tendsto_zero.mp (hKlim r)).pow 2)
    refine hn.congr fun k ↦ ?_
    have hin := L2.inner_def (𝕜 := ℝ) (UL2 k r - KL2 r) (UL2 k r - KL2 r); rw [iNS] at hin; rw [hin]
    refine iCA ?_
    filter_upwards [Lp.coeFn_sub (UL2 k r) (KL2 r), (hU_mlp k r 2).coeFn_toLp] with z h1 h2
    simp only [RCLike.inner_apply, conj_trivial]
    change ((UL2 k r - KL2 r) z) * ((UL2 k r - KL2 r) z) = _; rw [h1, Pi.sub_apply, h2, sq]
  exact ⟨cell, uSt, KL2, hcms, hcvl, hcdj, hc_cov,
    hU_ms, hU_sym, hU_val, hU_bdd, hU_mlp, hU_smom, hU_L2⟩

private lemma ex_kkls_env (C : ℝ → ℝ) (hC1 : ∀ p, 1 ≤ p → 1 ≤ C p)
    (uSt : ℕ → ℕ → UI2 → ℝ) (KL2 : ℕ → H2)
    (hU_ms : ∀ k r, Measurable (uSt k r))
    (hU_sym : ∀ k r (z : UI2), uSt k r (z.2, z.1) = uSt k r z)
    (hU_bdd : ∀ k r, ∃ M ≥ 0, ∀ z, |uSt k r z| ≤ M)
    (hU_mlp : ∀ k r (p : ENNReal), MemLp (uSt k r) p volume)
    (hU_smom : ∀ (p : ℝ), 1 ≤ p → ∀ k (S : Finset ℕ) (hne : S.Nonempty),
      ∫ z : UI2, (S.sup' hne fun r ↦ |uSt k r z|) ^ p ≤ C p)
    (hU_L2 : ∀ r, Tendsto (fun k ↦ ∫ z : UI2, (uSt k r z - (KL2 r) z) ^ 2) atTop (𝓝 0)) :
    ∃ (K : ℕ → UI2 → ℝ) (u : UI2 → ℝ), (∀ r, Measurable (K r)) ∧
      (∀ r (z : UI2), K r (z.2, z.1) = K r z) ∧
      Measurable u ∧
      (∀ z, 0 ≤ u z) ∧
      (∀ r z, |K r z| ≤ u z) ∧
      (∀ p : ℝ, 1 ≤ p → Integrable (fun z ↦ (u z) ^ p) volume ∧ ∫ z : UI2, (u z) ^ p ≤ C p) ∧
      (∀ (r m : ℕ), 1 ≤ m →
        Tendsto (fun k ↦ ∫ z : UI2, |uSt k r z - K r z| ^ m) atTop (𝓝 0)) := by
  have := prob_1; have := prob_2
  let Kraw (r : ℕ) : UI2 → ℝ := (lpM (KL2 r)).mk (KL2 r)
  let Ksym (r : ℕ) (z : UI2) : ℝ := (Kraw r z + Kraw r (z.2, z.1)) / 2
  have hKs_ms : ∀ r, Measurable (Ksym r) := fun r ↦
    (((lpM (KL2 r)).measurable_mk.add
      ((lpM (KL2 r)).measurable_mk.comp measurable_swap)).div_const 2)
  have hKs_ae : ∀ r, Ksym r =ᵐ[volume] KL2 r := by
    intro r; have hmk : Kraw r =ᵐ[volume] KL2 r := (lpM (KL2 r)).ae_eq_mk.symm
    have hmk_sw : (fun z : UI2 ↦ Kraw r (z.2, z.1)) =ᵐ[volume]
        fun z : UI2 ↦ (KL2 r) (z.2, z.1) :=
      mp_swap2.quasiMeasurePreserving.ae_eq_comp hmk
    have hsw_L2 : ∫ z : UI2, ((KL2 r) (z.2, z.1) - (KL2 r) z) ^ 2 = 0 := by
      refine le_antisymm (lFA fun ε hε ↦ ?_) (integral_nonneg fun _ ↦ sq_nonneg _)
      simp only [zero_add]
      obtain ⟨k, hk⟩ := (hU_L2 r).eventually (gt_mem_nhds (show (0 : ℝ) < ε / 4 by positivity))
        |>.exists
      have hsw_k : ∫ z : UI2, (uSt k r (z.2, z.1) - (KL2 r) (z.2, z.1)) ^ 2 =
          ∫ z : UI2, (uSt k r z - (KL2 r) z) ^ 2 :=
        mp_swap2.integral_comp (MeasurableEquiv.prodComm : UI2 ≃ᵐ UI2).measurableEmbedding
          (fun z : UI2 ↦ (uSt k r z - (KL2 r) z) ^ 2)
      have hpt : ∀ z : UI2, ((KL2 r) (z.2, z.1) - (KL2 r) z) ^ 2 ≤
          2 * (uSt k r (z.2, z.1) - (KL2 r) (z.2, z.1)) ^ 2 +
            2 * (uSt k r z - (KL2 r) z) ^ 2 := by
        intro z; rw [hU_sym k r z]
        nlinarith [sq_nonneg ((uSt k r z - (KL2 r) (z.2, z.1)) + (uSt k r z - (KL2 r) z))]
      have hi1 : Integrable (fun z : UI2 ↦ (uSt k r z - (KL2 r) z) ^ 2) volume :=
        ((hU_mlp k r 2).sub (Lp.memLp (KL2 r))).integrable_sq
      have hi2 : Integrable (fun z : UI2 ↦ (uSt k r (z.2, z.1) - (KL2 r) (z.2, z.1)) ^ 2)
          volume := int_mp hi1 mp_swap2
      have hi0 : Integrable (fun z : UI2 ↦ ((KL2 r) (z.2, z.1) - (KL2 r) z) ^ 2) volume :=
        (((Lp.memLp (KL2 r)).comp_measurePreserving mp_swap2).sub (Lp.memLp (KL2 r))).integrable_sq
      calc ∫ z : UI2, ((KL2 r) (z.2, z.1) - (KL2 r) z) ^ 2
          ≤ ∫ z : UI2, (2 * (uSt k r (z.2, z.1) - (KL2 r) (z.2, z.1)) ^ 2 +
              2 * (uSt k r z - (KL2 r) z) ^ 2) :=
            integral_mono hi0 ((hi2.const_mul 2).add (hi1.const_mul 2)) hpt
        _ = 4 * ∫ z : UI2, (uSt k r z - (KL2 r) z) ^ 2 := by
            rw [integral_add (hi2.const_mul 2) (hi1.const_mul 2), iCM, iCM, hsw_k]; ring
        _ ≤ ε := by linarith
    have hi0 : Integrable (fun z : UI2 ↦ ((KL2 r) (z.2, z.1) - (KL2 r) z) ^ 2) volume :=
      (((Lp.memLp (KL2 r)).comp_measurePreserving mp_swap2).sub (Lp.memLp (KL2 r))).integrable_sq
    have hsw_ae := (integral_eq_zero_iff_of_nonneg_ae
      (evF fun _ ↦ sq_nonneg _) hi0).mp hsw_L2
    filter_upwards [hmk, hmk_sw, hsw_ae] with z h1 h2 h3
    have heq : (KL2 r) (z.2, z.1) = (KL2 r) z := sub_eq_zero.mp (sq_eq_zero_iff.mp h3)
    dsimp only [Ksym]; change (Kraw r z + Kraw r (z.2, z.1)) / 2 = _; rw [h1, h2, heq]; ring
  let uE (z : UI2) : ENNReal := ⨆ r : ℕ, ENNReal.ofReal |Ksym r z|
  have huE_meas : Measurable uE :=
    Measurable.iSup fun r ↦ ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp (hKs_ms
      r))
  have huE_symm : ∀ z : UI2, uE (z.2, z.1) = uE z := by
    intro z; refine iSup_congr fun r ↦ ?_
    congr 2; dsimp only [Ksym]; ring
  have huE_lint : ∀ (p : ℝ), 1 ≤ p →
      ∫⁻ z : UI2, (uE z) ^ p ∂volume ≤ ENNReal.ofReal (C p) := by
    intro p hp
    have hp0 : 0 < p := by linarith
    let fM (M : ℕ) (z : UI2) : ENNReal :=
      ((Finset.range (M + 1)).sup' Finset.nonempty_range_add_one
        (fun r ↦ ENNReal.ofReal |Ksym r z|)) ^ p
    have hfM_mono : Monotone fM := fun M₁ M₂ h z ↦
      ENNReal.rpow_le_rpow
        (Finset.sup'_mono _ (Finset.range_mono (by omega)) Finset.nonempty_range_add_one) hp0.le
    have hfM_sup : ∀ z, (⨆ M : ℕ, fM M z) = (uE z) ^ p := by
      intro z
      have hsup1 : (⨆ M : ℕ, (Finset.range (M + 1)).sup' Finset.nonempty_range_add_one
          (fun r ↦ ENNReal.ofReal |Ksym r z|)) = uE z := by
        refine le_antisymm (iSup_le fun M ↦ Finset.sup'_le _ _ fun r _ ↦
            le_iSup (fun r ↦ ENNReal.ofReal |Ksym r z|) r)
          (iSup_le fun r ↦ le_iSup_of_le r (Finset.le_sup' (f := fun j ↦ ENNReal.ofReal |Ksym j z|)
              (Finset.mem_range.mpr (Nat.lt_succ_self r))))
      rw [← hsup1]
      exact ((ENNReal.monotone_rpow_of_nonneg hp0.le).map_iSup_of_continuousAt
        (ENNReal.continuous_rpow_const.continuousAt) (by simp [hp0])).symm
    have hfM_meas : ∀ M, Measurable (fM M) := fun M ↦
      (Finset.measurable_range_sup'' fun r _ ↦
        ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp (hKs_ms r))).pow_const p
    have hfM_le : ∀ M : ℕ, ∫⁻ z : UI2, fM M z ∂volume ≤ ENNReal.ofReal (C p) := by
      intro M
      have hsum0 : Tendsto (fun k ↦ ∑ r ∈ Finset.range (M + 1),
          ∫ z : UI2, (uSt k r z - Ksym r z) ^ 2) atTop (𝓝 0) := by
        simpa using tFS (Finset.range (M + 1)) fun r _ ↦ (hU_L2 r).congr fun k ↦ iCA
            ((hKs_ae r).mono fun z hz ↦ by rw [hz])
      have hex_k : ∀ j : ℕ, ∃ k : ℕ,
          ∑ r ∈ Finset.range (M + 1), ∫ z : UI2, (uSt k r z - Ksym r z) ^ 2 <
            (1 / 4 : ℝ) ^ j := fun j ↦
        (hsum0.eventually (gt_mem_nhds (by positivity))).exists
      choose kseq hkseq using hex_k
      have hae_r : ∀ r ∈ Finset.range (M + 1),
          ∀ᵐ z : UI2 ∂volume, Tendsto (fun j ↦ uSt (kseq j) r z) atTop (𝓝 (Ksym r z)) := by
        intro r hr
        have hlt_j : ∀ j, ∫⁻ z : UI2,
            ENNReal.ofReal ((uSt (kseq j) r z - Ksym r z) ^ 2) ∂volume ≤
            ENNReal.ofReal ((1 / 4 : ℝ) ^ j) := by
          intro j
          have hint : Integrable (fun z : UI2 ↦ (uSt (kseq j) r z - Ksym r z) ^ 2) volume :=
            ((hU_mlp (kseq j) r 2).sub ((Lp.memLp (KL2 r)).ae_eq (hKs_ae r).symm)).integrable_sq
          rw [← ofReal_integral_eq_lintegral_ofReal hint (evF fun _ ↦ sq_nonneg _)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hsingle : ∫ z : UI2, (uSt (kseq j) r z - Ksym r z) ^ 2 ≤
              ∑ r' ∈ Finset.range (M + 1), ∫ z : UI2, (uSt (kseq j) r' z - Ksym r' z) ^ 2 :=
            Finset.single_le_sum (f := fun r' ↦ ∫ z : UI2, (uSt (kseq j) r' z - Ksym r' z) ^ 2)
              (fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) hr
          exact hsingle.trans (hkseq j).le
        have htsum_ne : (∫⁻ z : UI2, ∑' j : ℕ,
            ENNReal.ofReal ((uSt (kseq j) r z - Ksym r z) ^ 2) ∂volume) ≠ ⊤ := by
          rw [lintegral_tsum (f := fun j (z : UI2) ↦
            ENNReal.ofReal ((uSt (kseq j) r z - Ksym r z) ^ 2)) fun j ↦
            (ENNReal.measurable_ofReal.comp
              (((hU_ms _ r).sub (hKs_ms r)).pow_const 2)).aemeasurable]
          refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hlt_j)
          have hgeom : Summable (fun j : ℕ ↦ ((1 / 4 : ℝ)) ^ j) :=
            summable_geometric_of_lt_one (by norm_num) (by norm_num)
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hgeom]
          exact ENNReal.ofReal_ne_top
        have hfin_ae : ∀ᵐ z : UI2 ∂volume,
            (∑' j : ℕ, ENNReal.ofReal ((uSt (kseq j) r z - Ksym r z) ^ 2)) ≠ ⊤ :=
          ae_lt_top (by
            have heq : (fun z : UI2 ↦ ∑' j : ℕ,
                ENNReal.ofReal ((uSt (kseq j) r z - Ksym r z) ^ 2)) =
                fun z ↦ ⨆ N : ℕ, ∑ j ∈ Finset.range N,
                  ENNReal.ofReal ((uSt (kseq j) r z - Ksym r z) ^ 2) := by
              ext z; exact ENNReal.tsum_eq_iSup_nat
            rw [heq]; exact Measurable.iSup fun N ↦ Finset.measurable_sum _ fun j _ ↦
              ENNReal.measurable_ofReal.comp (((hU_ms _ r).sub (hKs_ms r)).pow_const 2))
            htsum_ne |>.mono fun _ h ↦ h.ne
        filter_upwards [hfin_ae] with z hz
        have h0 := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hz
        have hsq0 : Tendsto (fun j ↦ (uSt (kseq j) r z - Ksym r z) ^ 2) atTop (𝓝 0) := by
          simpa using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h0
            |>.congr fun j ↦ eTR (sq_nonneg _)
        have habs0 : Tendsto (fun j ↦ |uSt (kseq j) r z - Ksym r z|) atTop (𝓝 0) := by
          simpa [Real.sqrt_sq_eq_abs] using hsq0.sqrt
        exact tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa [rnA] using habs0)
      have hae_all : ∀ᵐ z : UI2 ∂volume, ∀ r ∈ Finset.range (M + 1),
          Tendsto (fun j ↦ uSt (kseq j) r z) atTop (𝓝 (Ksym r z)) := by
        exact (ae_ball_iff (Finset.range (M + 1)).countable_toSet).mpr hae_r
      let gJ (j : ℕ) (z : UI2) : ENNReal :=
        ENNReal.ofReal (((Finset.range (M + 1)).sup' Finset.nonempty_range_add_one
          fun r ↦ |uSt (kseq j) r z|) ^ p)
      have hlim_ae : ∀ᵐ z : UI2 ∂volume, fM M z ≤ liminf (fun j ↦ gJ j z) atTop := by
        filter_upwards [hae_all] with z hz
        have hsup_t : Tendsto (fun j ↦ gJ j z) atTop (𝓝 (fM M z)) := by
          have h1 : ∀ r ∈ Finset.range (M + 1),
              Tendsto (fun j ↦ |uSt (kseq j) r z|) atTop (𝓝 |Ksym r z|) :=
            fun r hr ↦ (hz r hr).abs
          have hsup_r : Tendsto (fun j ↦ (Finset.range (M + 1)).sup'
              Finset.nonempty_range_add_one (fun r ↦ |uSt (kseq j) r z|)) atTop
              (𝓝 ((Finset.range (M + 1)).sup' Finset.nonempty_range_add_one
                (fun r ↦ |Ksym r z|))) := by
            have : ∀ (S : Finset ℕ) (hs : S.Nonempty),
                (∀ r ∈ S, Tendsto (fun j ↦ |uSt (kseq j) r z|) atTop (𝓝 |Ksym r z|)) →
                Tendsto (fun j ↦ S.sup' hs (fun r ↦ |uSt (kseq j) r z|)) atTop
                  (𝓝 (S.sup' hs (fun r ↦ |Ksym r z|))) := by
              intro S; classical
              refine Finset.induction_on S (fun h ↦ (Finset.not_nonempty_empty h).elim) ?_
              intro a S' _ ih _ hall; rcases S'.eq_empty_or_nonempty with rfl | hne'
              · simpa using hall a (Finset.mem_singleton_self a)
              · simp only [Finset.sup'_insert hne']
                exact (hall a (Finset.mem_insert_self a S')).max
                  (ih hne' fun r hr ↦ hall r (Finset.mem_insert_of_mem hr))
            exact this _ _ h1
          have hfeq : fM M z = ENNReal.ofReal
              (((Finset.range (M + 1)).sup' Finset.nonempty_range_add_one
                (fun r ↦ |Ksym r z|)) ^ p) := by
            dsimp only [fM]
            rw [← ENNReal.ofReal_rpow_of_nonneg (by
              obtain ⟨r, hr⟩ := Finset.nonempty_range_add_one
              exact le_trans (abs_nonneg _) (Finset.le_sup' (f := fun j ↦ |Ksym j z|) hr)) hp0.le]
            congr 1
            refine le_antisymm (Finset.sup'_le _ _ fun r hr ↦ ENNReal.ofReal_le_ofReal
                (Finset.le_sup' (f := fun j ↦ |Ksym j z|) hr)) ?_
            obtain ⟨r₀, hr₀, heq₀⟩ := Finset.exists_mem_eq_sup'
              Finset.nonempty_range_add_one (fun j ↦ |Ksym j z|)
            rw [heq₀]; exact Finset.le_sup' (f := fun j ↦ ENNReal.ofReal |Ksym j z|) hr₀
          rw [hfeq]
          exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
            (hsup_r.rpow_const (Or.inr hp0.le))
        exact hsup_t.liminf_eq.ge
      calc ∫⁻ z : UI2, fM M z ∂volume
          ≤ ∫⁻ z : UI2, liminf (fun j ↦ gJ j z) atTop ∂volume := lintegral_mono_ae hlim_ae
        _ ≤ liminf (fun j ↦ ∫⁻ z : UI2, gJ j z ∂volume) atTop :=
            lintegral_liminf_le fun j ↦ ENNReal.measurable_ofReal.comp
              ((Finset.measurable_range_sup'' fun r _ ↦
                (continuous_abs.measurable.comp (hU_ms (kseq j) r))).pow_const p)
        _ ≤ ENNReal.ofReal (C p) := by
            refine liminf_le_of_frequently_le' (evF fun j ↦ ?_).frequently
            have hint_j : Integrable (fun z : UI2 ↦
                ((Finset.range (M + 1)).sup' Finset.nonempty_range_add_one
                  fun r ↦ |uSt (kseq j) r z|) ^ p) volume := by
              have hbd : ∃ B₀ ≥ 0, ∀ z, (Finset.range (M + 1)).sup'
                  Finset.nonempty_range_add_one (fun r ↦ |uSt (kseq j) r z|) ≤ B₀ := by
                choose Br hBr0 hBr using fun r ↦ hU_bdd (kseq j) r
                refine ⟨∑ r ∈ Finset.range (M + 1), Br r,
                  Finset.sum_nonneg fun r _ ↦ hBr0 r, fun z ↦
                  Finset.sup'_le _ _ fun r hr ↦ (hBr r z).trans
                    (Finset.single_le_sum (fun r' _ ↦ hBr0 r') hr)⟩
              obtain ⟨B₀, hB₀, hle⟩ := hbd
              refine (MemLp.of_bound (((Finset.measurable_range_sup'' fun r _ ↦
                  (continuous_abs.measurable.comp (hU_ms (kseq j) r))).pow_const
                    p).aestronglyMeasurable) (B₀ ^ p)
                (evF fun z ↦ ?_)).integrable le_rfl
              have hnn : 0 ≤ (Finset.range (M + 1)).sup' Finset.nonempty_range_add_one
                  (fun r ↦ |uSt (kseq j) r z|) :=
                le_trans (abs_nonneg _)
                  (Finset.le_sup' (f := fun r ↦ |uSt (kseq j) r z|) (Finset.mem_range.mpr
                    (Nat.zero_lt_succ M)))
              simp only [Function.comp_apply]; rw [rnA, abs_of_nonneg (Real.rpow_nonneg hnn p)]
              exact Real.rpow_le_rpow hnn (hle z) hp0.le
            rw [← ofReal_integral_eq_lintegral_ofReal hint_j (evF fun z ↦ Real.rpow_nonneg
                (le_trans (abs_nonneg _) (Finset.le_sup' (f := fun r ↦ |uSt (kseq j) r z|)
                  (Finset.mem_range.mpr (Nat.zero_lt_succ M)))) p)]
            exact ENNReal.ofReal_le_ofReal (hU_smom p hp (kseq j) _ Finset.nonempty_range_add_one)
    calc ∫⁻ z : UI2, (uE z) ^ p ∂volume
        = ∫⁻ z : UI2, ⨆ M : ℕ, fM M z ∂volume := lintegral_congr fun z ↦ (hfM_sup z).symm
      _ = ⨆ M : ℕ, ∫⁻ z : UI2, fM M z ∂volume := lintegral_iSup hfM_meas hfM_mono
      _ ≤ ENNReal.ofReal (C p) := iSup_le hfM_le
  have huE_fin : ∀ᵐ z : UI2 ∂volume, uE z ≠ ⊤ := by
    have h1 : ∫⁻ z : UI2, uE z ∂volume ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (by
        simpa only [ENNReal.rpow_one] using huE_lint 1 le_rfl)
    exact (ae_lt_top huE_meas h1).mono fun _ h ↦ h.ne
  let K (r : ℕ) (z : UI2) : ℝ := if uE z = ⊤ then 0 else Ksym r z
  let u (z : UI2) : ℝ := (uE z).toReal
  have hK_meas : ∀ r, Measurable (K r) := fun r ↦
    Measurable.ite (huE_meas (measurableSet_singleton ⊤)) measurable_const (hKs_ms r)
  have hK_symm : ∀ r z, K r (z.2, z.1) = K r z := by
    intro r z; dsimp only [K]; rw [huE_symm]; split_ifs
    · rfl
    · dsimp only [Ksym]; ring
  have hK_ae : ∀ r, K r =ᵐ[volume] KL2 r := fun r ↦ by
    filter_upwards [huE_fin, hKs_ae r] with z hfin hks
    simp [K, if_neg hfin, hks]
  have hu_meas : Measurable u := huE_meas.ennreal_toReal
  have hu_nn : ∀ z, 0 ≤ u z := fun _ ↦ ENNReal.toReal_nonneg
  have hK_le_u : ∀ r z, |K r z| ≤ u z := by
    intro r z; dsimp only [K, u]; split_ifs with htop
    · simp [htop]
    · have hle : ENNReal.ofReal |Ksym r z| ≤ uE z :=
        le_iSup (fun j : ℕ ↦ ENNReal.ofReal |Ksym j z|) r
      have := ENNReal.toReal_mono htop hle; rwa [eTR (abs_nonneg _)] at this
  have hu_int : ∀ (p : ℝ), 1 ≤ p → Integrable (fun z : UI2 ↦ (u z) ^ p) volume ∧
      ∫ z : UI2, (u z) ^ p ≤ C p := by
    intro p hp
    have hlint : ∫⁻ z : UI2, ENNReal.ofReal ((u z) ^ p) ∂volume ≤ ENNReal.ofReal (C p) := by
      refine le_trans (lintegral_mono_ae ?_) (huE_lint p hp)
      filter_upwards [huE_fin] with z hfin
      rw [← ENNReal.ofReal_rpow_of_nonneg (hu_nn z) (by linarith),
        ENNReal.ofReal_toReal hfin]
    have hint : Integrable (fun z : UI2 ↦ (u z) ^ p) volume := by
      refine ⟨(hu_meas.pow_const p).aestronglyMeasurable, ?_⟩
      unfold HasFiniteIntegral
      refine lt_of_le_of_lt (lintegral_mono fun z ↦ ?_) (lt_of_le_of_lt hlint ENNReal.ofReal_lt_top)
      rw [← ofReal_norm, rnA, abs_of_nonneg (Real.rpow_nonneg (hu_nn z) p)]
    refine ⟨hint, ?_⟩
    have h1 := ofReal_integral_eq_lintegral_ofReal hint
      (evF fun z ↦ Real.rpow_nonneg (hu_nn z) p)
    have h2 : ENNReal.ofReal (∫ z : UI2, (u z) ^ p) ≤ ENNReal.ofReal (C p) := h1 ▸ hlint
    exact (ENNReal.ofReal_le_ofReal_iff (by linarith [hC1 p hp])).mp h2
  have hU_Lm : ∀ (r m : ℕ), 1 ≤ m →
      Tendsto (fun k ↦ ∫ z : UI2, |uSt k r z - K r z| ^ m) atTop (𝓝 0) := by
    intro r m hm
    have hU2 : Tendsto (fun k ↦ ∫ z : UI2, (uSt k r z - K r z) ^ 2) atTop (𝓝 0) :=
      (hU_L2 r).congr fun k ↦ iCA ((hK_ae r).mono fun z hz ↦ by dsimp only; rw [hz])
    have h2m_bd : ∀ k, ∫ z : UI2, |uSt k r z - K r z| ^ (2 * m) ≤
        (2 : ℝ) ^ (2 * m + 1) * C ((2 * m : ℕ) : ℝ) := by
      intro k
      have h2m1 : (1 : ℝ) ≤ ((2 * m : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * m)
      have hpt : ∀ z, |uSt k r z - K r z| ^ (2 * m) ≤
          (2 : ℝ) ^ (2 * m) * (|uSt k r z| ^ (2 * m) + (u z) ^ ((2 * m : ℕ) : ℝ)) := by
        intro z
        have habs : |uSt k r z - K r z| ≤ 2 * max |uSt k r z| (u z) := by
          have := abs_sub (uSt k r z) (K r z); have hkr := hK_le_u r z
          have h1 := le_max_left |uSt k r z| (u z); have h2 := le_max_right |uSt k r z| (u z)
          linarith
        calc |uSt k r z - K r z| ^ (2 * m)
            ≤ (2 * max |uSt k r z| (u z)) ^ (2 * m) := pow_le_pow_left₀ (abs_nonneg _) habs _
          _ = (2 : ℝ) ^ (2 * m) * (max |uSt k r z| (u z)) ^ (2 * m) := mul_pow _ _ _
          _ ≤ (2 : ℝ) ^ (2 * m) * (|uSt k r z| ^ (2 * m) + (u z) ^ ((2 * m : ℕ) : ℝ)) := by
              rw [Real.rpow_natCast]; refine mlL ?_ (by positivity)
              rcases max_cases |uSt k r z| (u z) with ⟨h, _⟩ | ⟨h, _⟩ <;>
                (rw [h]; linarith [pow_nonneg (abs_nonneg (uSt k r z)) (2 * m),
                  pow_nonneg (hu_nn z) (2 * m)])
      have hiU : Integrable (fun z : UI2 ↦ |uSt k r z| ^ (2 * m)) volume := by
        obtain ⟨B₀, _, hB₀⟩ := hU_bdd k r
        exact (MemLp.of_bound (((continuous_abs.measurable.comp (hU_ms k r)).pow_const (2 *
          m)).aestronglyMeasurable)
          (B₀ ^ (2 * m)) (evF fun z ↦ by
            rw [rnA, abs_of_nonneg (pow_nonneg (abs_nonneg _) _)]
            exact pow_le_pow_left₀ (abs_nonneg _) (hB₀ z) _)).integrable le_rfl
      have hiu := (hu_int ((2 * m : ℕ) : ℝ) h2m1).1
      have hiD : Integrable (fun z : UI2 ↦ |uSt k r z - K r z| ^ (2 * m)) volume :=
        Integrable.mono' ((hiU.add hiu).const_mul ((2 : ℝ) ^ (2 * m)))
          (((continuous_abs.measurable.comp ((hU_ms k r).sub (hK_meas r))).pow_const (2 *
            m)).aestronglyMeasurable)
          (evF fun z ↦ by
            rw [rnA, abs_of_nonneg (by positivity)]; exact hpt z)
      have hUm : ∫ z : UI2, |uSt k r z| ^ (2 * m) ≤ C ((2 * m : ℕ) : ℝ) := by
        refine le_trans (le_of_eq (iCA (evF fun z ↦ ?_)))
          (hU_smom ((2 * m : ℕ) : ℝ) h2m1 k {r} (Finset.singleton_nonempty r))
        dsimp only; rw [Finset.sup'_singleton, Real.rpow_natCast]
      calc ∫ z : UI2, |uSt k r z - K r z| ^ (2 * m)
          ≤ (2 : ℝ) ^ (2 * m) * ((∫ z, |uSt k r z| ^ (2 * m)) +
              (∫ z, (u z) ^ ((2 * m : ℕ) : ℝ))) := by
            rw [← integral_add hiU hiu, ← iCM]
            exact integral_mono hiD ((hiU.add hiu).const_mul _) hpt
        _ ≤ (2 : ℝ) ^ (2 * m) * (C ((2 * m : ℕ) : ℝ) + C ((2 * m : ℕ) : ℝ)) :=
            mlL (add_le_add hUm (hu_int _ h2m1).2) (by positivity)
        _ = (2 : ℝ) ^ (2 * m + 1) * C ((2 * m : ℕ) : ℝ) := by rw [pow_succ]; ring
    rw [mTA]; intro ε hε; set δ : ℝ := (min 1 (ε / 2)) ^ (1 / (m : ℝ))
    have hδ_pos : 0 < δ := Real.rpow_pos_of_pos (lt_min zero_lt_one (half_pos hε)) _
    have hδm : δ ^ m ≤ ε / 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_min zero_le_one (half_pos hε).le),
        one_div_mul_cancel (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one]
      exact min_le_right _ _
    set B₂ : ℝ := (2 : ℝ) ^ (2 * m + 1) * C ((2 * m : ℕ) : ℝ)
    have hB₂_pos : 0 < B₂ := by
      have := hC1 ((2 * m : ℕ) : ℝ) (by exact_mod_cast (by omega : 1 ≤ 2 * m))
      dsimp only [B₂]; positivity
    obtain ⟨N, hN⟩ := mTA.mp hU2 ((ε / 2) ^ 2 * δ ^ 2 / B₂) (by positivity)
    refine ⟨N, fun k hk ↦ ?_⟩
    have hk' : ∫ z : UI2, (uSt k r z - K r z) ^ 2 < (ε / 2) ^ 2 * δ ^ 2 / B₂ := by
      have := hN k hk
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)] at this
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ by positivity)]
    let Δ (z : UI2) : ℝ := |uSt k r z - K r z|
    have hΔ_meas : Measurable Δ := (continuous_abs.measurable.comp ((hU_ms k r).sub (hK_meas r)))
    let tSet : Set UI2 := {z | δ < Δ z}
    have hts_ms : MeasurableSet tSet := measurableSet_lt measurable_const hΔ_meas
    have hΔ_int : ∀ d : ℕ, 1 ≤ d → Integrable (fun z ↦ Δ z ^ d) volume := by
      intro d hd
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      obtain ⟨B₀, _, hB₀⟩ := hU_bdd k r
      have hi1 : Integrable (fun z : UI2 ↦ (B₀ + u z) ^ d) volume := by
        have hpt : ∀ z, (B₀ + u z) ^ d ≤ (2 : ℝ) ^ d * (B₀ ^ d + (u z) ^ (d : ℝ)) := by
          intro z; rw [Real.rpow_natCast]
          calc (B₀ + u z) ^ d ≤ (2 * max B₀ (u z)) ^ d :=
                pow_le_pow_left₀ (by linarith [hu_nn z])
                  (by linarith [le_max_left B₀ (u z), le_max_right B₀ (u z)]) d
            _ = (2 : ℝ) ^ d * (max B₀ (u z)) ^ d := mul_pow _ _ _
            _ ≤ _ := mlL (by
                rcases max_cases B₀ (u z) with ⟨h, _⟩ | ⟨h, _⟩ <;>
                  (rw [h]; linarith [pow_nonneg (hu_nn z) d,
                    show 0 ≤ B₀ ^ d by positivity])) (by positivity)
        exact Integrable.mono' (((integrable_const _).add (hu_int d hd1).1).const_mul _)
          (((measurable_const.add hu_meas).pow_const d).aestronglyMeasurable)
          (evF fun z ↦ by
            rw [rnA, abs_of_nonneg (by positivity)]; exact hpt z)
      exact Integrable.mono' hi1 ((hΔ_meas.pow_const d).aestronglyMeasurable)
        (evF fun z ↦ by
          rw [rnA, abs_of_nonneg (by positivity)]
          exact pow_le_pow_left₀ (abs_nonneg _)
            ((abs_sub _ _).trans (add_le_add (hB₀ z) (hK_le_u r z))) d)
    have hsPt : ∀ z, Δ z ^ m ≤ δ ^ m + tSet.indicator (fun z ↦ Δ z ^ m) z := by
      intro z
      by_cases hz : z ∈ tSet
      · rw [iOM hz]; linarith [show 0 ≤ δ ^ m by positivity]
      · rw [iNM hz, add_zero]; exact pow_le_pow_left₀ (abs_nonneg _) (le_of_not_gt hz) m
    have hcsT : (∫ z : UI2, tSet.indicator (fun z ↦ Δ z ^ m) z) ^ 2 ≤
        (∫ z : UI2, tSet.indicator (fun _ ↦ (1 : ℝ)) z) * (∫ z : UI2, Δ z ^ (2 * m)) := by
      have h := int_isq hts_ms (hΔ_meas.pow_const m)
        (by simpa only [← pow_mul, mul_comm m 2] using hΔ_int (2 * m) (by omega))
      simpa only [← pow_mul, mul_comm m 2] using h
    have hmarkov : ∫ z : UI2, tSet.indicator (fun _ ↦ (1 : ℝ)) z ≤
        (∫ z : UI2, (uSt k r z - K r z) ^ 2) / δ ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hδ_pos), ← iMC]
      refine integral_mono (((integrable_const _).indicator hts_ms).mul_const _)
        (by simpa only [Δ, sq_abs] using hΔ_int 2 (by norm_num)) fun z ↦ ?_
      dsimp only
      by_cases h : z ∈ tSet
      · simp only [iOM h, one_mul]; have hlt : δ < |uSt k r z - K r z| := h
        exact (pow_le_pow_left₀ hδ_pos.le hlt.le 2).trans_eq (sq_abs _)
      · simp only [iNM h, zero_mul]; exact sq_nonneg _
    have htLt : ∫ z : UI2, tSet.indicator (fun z ↦ Δ z ^ m) z < ε / 2 := by
      have hsq_lt : (∫ z : UI2, tSet.indicator (fun z ↦ Δ z ^ m) z) ^ 2 < (ε / 2) ^ 2 := by
        calc _ ≤ ((∫ z, (uSt k r z - K r z) ^ 2) / δ ^ 2) * B₂ :=
              hcsT.trans (mul_le_mul hmarkov (h2m_bd k)
                (integral_nonneg fun _ ↦ by positivity) (by positivity))
          _ < (((ε / 2) ^ 2 * δ ^ 2 / B₂) / δ ^ 2) * B₂ :=
              mul_lt_mul_of_pos_right (div_lt_div_of_pos_right hk' (sq_pos_of_pos hδ_pos)) hB₂_pos
          _ = (ε / 2) ^ 2 := by field_simp [hδ_pos.ne', hB₂_pos.ne']
      nlinarith [show 0 ≤ ∫ z : UI2, tSet.indicator (fun z ↦ Δ z ^ m) z from
        integral_nonneg fun z ↦ indicator_nonneg (fun _ _ ↦ by positivity) z]
    calc ∫ z : UI2, Δ z ^ m
        ≤ (∫ _z : UI2, δ ^ m) + ∫ z : UI2, tSet.indicator (fun z ↦ Δ z ^ m) z := by
          rw [← integral_add (integrable_const _) ((hΔ_int m hm).indicator hts_ms)]
          exact integral_mono (hΔ_int m hm)
            ((integrable_const _).add ((hΔ_int m hm).indicator hts_ms)) hsPt
      _ = δ ^ m + ∫ z : UI2, tSet.indicator (fun z ↦ Δ z ^ m) z := by simp
      _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt hδm htLt
      _ = ε := add_halves ε
  exact ⟨K, u, hK_meas, hK_symm, hu_meas, hu_nn, hK_le_u, hu_int, hU_Lm⟩

private lemma ex_kkls_tree {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : ℕ → Target E) (C : ℝ → ℝ) (hC1 : ∀ p, 1 ≤ p → 1 ≤ C p)
    (hmom : ∀ p, 1 ≤ p → ∀ n, moment p (G n) ≤ C p)
    (ySeq : ℕ → E →L[ℝ] ℝ) (hy_norm : ∀ r, ‖ySeq r‖ ≤ 1) :
    ∃ (B : ℕ → ℕ) (π : ∀ n k, Fin ((G n).sizePred + 1) → Fin (kklsQ B k))
      (σ : ℕ → ℕ) (pLim : ∀ k, Fin (kklsQ B k) → ℝ)
      (qLim : ∀ k, Fin (kklsQ B k) → Fin (kklsQ B k) → ℕ → ℝ)
      (uVal : ∀ k, Fin (kklsQ B k) → Fin (kklsQ B k) → ℕ → ℝ),
      (∀ (n k r : ℕ), r < k + 1 → ∀ S T : Finset (Fin ((G n).sizePred + 1)), |(∑ u ∈ S, ∑ v ∈ T,
            (ySeq r ((G n).label u v) -
              blkAvg (π n (k + 1)) (fun u' v' ↦ ySeq r ((G n).label u' v')) u v)) /
            (((G n).sizePred + 1 : ℕ) : ℝ) ^ 2| ≤ 1 / ((k + 1 : ℕ) : ℝ)) ∧
      StrictMono σ ∧
      (∀ k a, 0 ≤ pLim k a) ∧
      (∀ k, ∑ a : Fin (kklsQ B k), pLim k a = 1) ∧
      (∀ k a, pLim k a = ∑ c : Fin (B k), pLim (k + 1) (fProdE (a, c))) ∧
      (∀ k a b r, qLim k a b r = ∑ c : Fin (B k), ∑ d : Fin (B k),
          qLim (k + 1) (fProdE (a, c)) (fProdE (b, d)) r) ∧
      (∀ k a b r, pLim k a * pLim k b * uVal k a b r = qLim k a b r) ∧
      (∀ k a b r, uVal k b a r = uVal k a b r) ∧
      (∀ (p : ℝ), 1 ≤ p → ∀ (k : ℕ) (S : Finset ℕ) (hne : S.Nonempty),
        ∑ a : Fin (kklsQ B k), ∑ b : Fin (kklsQ B k),
          pLim k a * pLim k b * (S.sup' hne fun r ↦ |uVal k a b r|) ^ p ≤ C p) ∧
      (∀ (p : ℝ), 1 ≤ p → ∀ n k, ∑ a : Fin (kklsQ B k), ∑ b : Fin (kklsQ B k),
          (((finFib (π n k) a).card : ℝ) / (((G n).sizePred + 1 : ℕ) : ℝ)) *
          (((finFib (π n k) b).card : ℝ) / (((G n).sizePred + 1 : ℕ) : ℝ)) *
          ‖(((finFib (π n k) a).card * (finFib (π n k) b).card : ℝ)⁻¹ •
            ∑ u ∈ finFib (π n k) a, ∑ v ∈ finFib (π n k) b, (G n).label u v)‖ ^ p ≤ C p) ∧
      (∀ k a, Tendsto (fun ℓ ↦
        ((finFib (π (σ ℓ) k) a).card : ℝ) / (((G (σ ℓ)).sizePred + 1 : ℕ) : ℝ))
        atTop (𝓝 (pLim k a))) ∧
      (∀ k a b r, 0 < pLim k a * pLim k b → Tendsto (fun ℓ ↦ ySeq r
          (((finFib (π (σ ℓ) k) a).card * (finFib (π (σ ℓ) k) b).card : ℝ)⁻¹ •
            ∑ u ∈ finFib (π (σ ℓ) k) a, ∑ v ∈ finFib (π (σ ℓ) k) b, (G (σ ℓ)).label u v))
          atTop (𝓝 (uVal k a b r))) := by
  let tStep : ℕ → ℕ := fun k ↦ ⌊((k + 1 : ℕ) : ℝ) ^ 3 * C 2⌋₊
  let B : ℕ → ℕ := fun k ↦ 4 ^ tStep k
  let Q : ℕ → ℕ := kklsQ B
  have hB_pos : ∀ k, 0 < B k := fun k ↦ by dsimp [B]; positivity
  have hQ_pos : ∀ k, 0 < Q k := by
    intro k; induction k with
    | zero => exact Nat.one_pos
    | succ j ih => exact Nat.mul_pos ih (hB_pos j)
  have hfkS : ∀ (n k : ℕ) (π₀ : Fin ((G n).sizePred + 1) → Fin (Q k)),
      ∃ β : Fin ((G n).sizePred + 1) → Fin (B k),
        let π' : Fin ((G n).sizePred + 1) → Fin (Q (k + 1)) :=
          fun u ↦ fProdE (π₀ u, β u)
        ∀ (r : Fin (k + 1)) (S T : Finset (Fin ((G n).sizePred + 1))), |(∑ u ∈ S, ∑ v ∈ T,
            (ySeq r.1 ((G n).label u v) -
              blkAvg π' (fun u' v' ↦ ySeq r.1 ((G n).label u' v')) u v)) /
            (((G n).sizePred + 1 : ℕ) : ℝ) ^ 2| ≤ 1 / ((k + 1 : ℕ) : ℝ) := by
    intro n k π₀
    let N := (G n).sizePred + 1
    let w : Fin (k + 1) → Fin N → Fin N → ℝ := fun r u v ↦ ySeq r.1 ((G n).label u v)
    have hε : (0 : ℝ) < 1 / ((k + 1 : ℕ) : ℝ) := by positivity
    refine fk_refine (Nat.succ_pos _) π₀ w hε (tStep k) ?_
    have hsum_le : ∑ r : Fin (k + 1), (∑ u : Fin N, ∑ v : Fin N, (w r u v) ^ 2) / (N : ℝ) ^ 2 ≤
        ((k + 1 : ℕ) : ℝ) * C 2 := by
      calc _ ≤ ∑ _r : Fin (k + 1), C 2 := by
            refine fsL fun r _ ↦ ?_
            refine le_trans ?_ (hmom 2 (by norm_num) n)
            unfold moment
            refine dLR (fsL fun u _ ↦
              fsL fun v _ ↦ ?_) (by positivity)
            rw [Real.rpow_two, ← sq_abs]
            have habs : |w r u v| ≤ ‖(G n).label u v‖ := by
              calc |ySeq r.1 ((G n).label u v)|
                  ≤ ‖ySeq r.1‖ * ‖(G n).label u v‖ := (ySeq r.1).le_opNorm _
                _ ≤ 1 * ‖(G n).label u v‖ := mlR (hy_norm r.1) (norm_nonneg _)
                _ = _ := one_mul _
            exact pow_le_pow_left₀ (abs_nonneg _) habs 2
        _ = ((k + 1 : ℕ) : ℝ) * C 2 := by simp [Finset.sum_const, nsmul_eq_mul]
    have hnn : 0 ≤ ∑ r : Fin (k + 1), blkEng π₀ (w r) :=
      Finset.sum_nonneg fun r _ ↦ (bEng_le (Nat.succ_pos _) π₀ (w r)).1
    have hfl : ((k + 1 : ℕ) : ℝ) ^ 3 * C 2 < ((tStep k + 1 : ℕ) : ℝ) := by
      simpa only [tStep, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (((k + 1 : ℕ) : ℝ) ^
        3 * C 2)
    have hmul : ((k + 1 : ℕ) : ℝ) * C 2 <
        ((tStep k + 1 : ℕ) : ℝ) * (1 / ((k + 1 : ℕ) : ℝ)) ^ 2 := by
      have hkpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      rw [one_div, inv_pow, ← div_eq_mul_inv, lt_div_iff₀ (by positivity)]
      calc ((k + 1 : ℕ) : ℝ) * C 2 * ((k + 1 : ℕ) : ℝ) ^ 2
          = ((k + 1 : ℕ) : ℝ) ^ 3 * C 2 := by ring
        _ < ((tStep k + 1 : ℕ) : ℝ) := hfl
    linarith
  let π : ∀ (n k : ℕ), Fin ((G n).sizePred + 1) → Fin (Q k) := fun n k ↦
    Nat.rec (fun _ ↦ (⟨0, Nat.one_pos⟩ : Fin (Q 0)))
      (fun j prev u ↦ fProdE (prev u, (hfkS n j prev).choose u)) k
  have hπ_succ : ∀ n k u, π n (k + 1) u =
      fProdE (π n k u, (hfkS n k (π n k)).choose u) := fun _ _ _ ↦ rfl
  have hπ_cut : ∀ (n k r : ℕ), r < k + 1 →
      ∀ S T : Finset (Fin ((G n).sizePred + 1)), |(∑ u ∈ S, ∑ v ∈ T, (ySeq r ((G n).label u v) -
            blkAvg (π n (k + 1)) (fun u' v' ↦ ySeq r ((G n).label u' v')) u v)) /
          (((G n).sizePred + 1 : ℕ) : ℝ) ^ 2| ≤ 1 / ((k + 1 : ℕ) : ℝ) :=
    fun n k r hr S T ↦ (hfkS n k (π n k)).choose_spec ⟨r, hr⟩ S T
  let fib (n k : ℕ) (a : Fin (Q k)) : Finset (Fin ((G n).sizePred + 1)) := finFib (π n k) a
  let pwt (n k : ℕ) (a : Fin (Q k)) : ℝ :=
    ((fib n k a).card : ℝ) / (((G n).sizePred + 1 : ℕ) : ℝ)
  let gbar (n k : ℕ) (a b : Fin (Q k)) : E :=
    ((fib n k a).card * (fib n k b).card : ℝ)⁻¹ • ∑ u ∈ fib n k a, ∑ v ∈ fib n k b, (G n).label u v
  let qwt (n k : ℕ) (a b : Fin (Q k)) (r : ℕ) : ℝ :=
    (∑ u ∈ fib n k a, ∑ v ∈ fib n k b, ySeq r ((G n).label u v)) /
      (((G n).sizePred + 1 : ℕ) : ℝ) ^ 2
  have hpw_bds : ∀ n k a, 0 ≤ pwt n k a ∧ pwt n k a ≤ 1 := fun n k a ↦ by
    have hNp : (0 : ℝ) < (((G n).sizePred + 1 : ℕ) : ℝ) := (by positivity)
    refine ⟨div_nonneg (Nat.cast_nonneg _) hNp.le, (div_le_one hNp).mpr ?_⟩
    exact Nat.cast_le.mpr ((Finset.card_le_univ (fib n k a)).trans_eq (Fintype.card_fin ((G
      n).sizePred + 1)))
  have hpw_sum : ∀ (n k : ℕ), ∑ a : Fin (kklsQ B k), pwt n k a = 1 :=
    fun n k ↦ finFib_pwt_sum (Nat.succ_pos _) (π n k)
  have hpw_ref : ∀ n k (a : Fin (Q k)),
      pwt n k a = ∑ c : Fin (B k), pwt n (k + 1) (fProdE (a, c)) := by
    intro n k a; simp only [pwt, ← Finset.sum_div]; congr 1
    have hpart : (fib n k a).card =
        ∑ c : Fin (B k), (fib n (k + 1) (fProdE (a, c))).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext u
        rw [Finset.mem_biUnion]
        refine ⟨fun hu ↦ ⟨(hfkS n k (π n k)).choose u, Finset.mem_univ _,
            (mem_finFib _ _ _).mpr ((hπ_succ n k u).trans
              (congr_arg fProdE (Prod.ext ((mem_finFib _ _ _).mp hu) rfl)))⟩,
          fun ⟨_, _, hc⟩ ↦ (mem_finFib _ _ _).mpr (Prod.mk.inj (fProdE.injective
              ((hπ_succ n k u).symm.trans ((mem_finFib _ _ _).mp hc)))).1⟩
      · intro c₁ _ c₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro u hu1 hu2
        have h1 := (mem_finFib _ _ _).mp hu1; have h2 := (mem_finFib _ _ _).mp hu2
        exact hne (Prod.mk.inj (fProdE.injective (h1.symm.trans h2))).2
    exact_mod_cast hpart
  have hqwt_eq : ∀ n k a b r, qwt n k a b r = pwt n k a * pwt n k b * ySeq r (gbar n k a b) := by
    intro n k a b r; simp only [qwt, pwt, gbar, map_smul, smul_eq_mul, map_sum]
    by_cases ha : (fib n k a).card = 0
    · have hem : fib n k a = ∅ := Finset.card_eq_zero.mp ha; simp [hem]
    by_cases hb : (fib n k b).card = 0
    · have hem : fib n k b = ∅ := Finset.card_eq_zero.mp hb; simp [hem]
    have hca : ((fib n k a).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ha
    have hcb : ((fib n k b).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb
    have hN : (((G n).sizePred + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp
  have hqw_sym : ∀ n k a b r, qwt n k b a r = qwt n k a b r := by
    intro n k a b r; simp only [qwt]; congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by rw [(G n).symm]
  have hqw_ref : ∀ n k (a b : Fin (Q k)) r,
      qwt n k a b r = ∑ c : Fin (B k), ∑ d : Fin (B k),
        qwt n (k + 1) (fProdE (a, c)) (fProdE (b, d)) r := by
    intro n k a b r; simp only [qwt, ← Finset.sum_div]; congr 1
    have hfib_u : ∀ x : Fin (Q k), fib n k x =
        Finset.univ.biUnion fun c : Fin (B k) ↦ fib n (k + 1) (fProdE (x, c)) := by
      intro x; ext u
      rw [Finset.mem_biUnion]
      refine ⟨fun hu ↦ ⟨(hfkS n k (π n k)).choose u, Finset.mem_univ _,
          (mem_finFib _ _ _).mpr ((hπ_succ n k u).trans
            (congr_arg fProdE (Prod.ext ((mem_finFib _ _ _).mp hu) rfl)))⟩,
        fun ⟨_, _, hc⟩ ↦ (mem_finFib _ _ _).mpr (Prod.mk.inj (fProdE.injective
            ((hπ_succ n k u).symm.trans ((mem_finFib _ _ _).mp hc)))).1⟩
    have hfib_d : ∀ (x : Fin (Q k)) (c₁ c₂ : Fin (B k)), c₁ ≠ c₂ →
        Disjoint (fib n (k + 1) (fProdE (x, c₁)))
          (fib n (k + 1) (fProdE (x, c₂))) := by
      intro x c₁ c₂ hne; rw [Finset.disjoint_left]; intro u h1 h2
      exact hne (Prod.mk.inj (fProdE.injective
        (((mem_finFib _ _ _).mp h1).symm.trans ((mem_finFib _ _ _).mp h2)))).2
    conv_lhs => rw [hfib_u a, Finset.sum_biUnion (fun c₁ _ c₂ _ h ↦ hfib_d a c₁ c₂ h)]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    have hsb : ∀ u, (∑ v ∈ fib n k b, ySeq r ((G n).label u v)) = ∑ d : Fin (B k), ∑ v ∈ fib n (k +
      1) (fProdE (b, d)), ySeq r ((G n).label u v) := fun u ↦ by rw [hfib_u b, Finset.sum_biUnion
        (fun d₁ _ d₂ _ h ↦ hfib_d b d₁ d₂ h)]
    simp_rw [hsb]
    exact Finset.sum_comm
  have hgb_mom : ∀ (p : ℝ), 1 ≤ p → ∀ n k,
      ∑ a : Fin (Q k), ∑ b : Fin (Q k), pwt n k a * pwt n k b * ‖gbar n k a b‖ ^ p ≤ C p := by
    intro p hp n k; refine le_trans ?_ (hmom p hp n)
    unfold moment
    have hcell : ∀ a b : Fin (Q k),
        pwt n k a * pwt n k b * ‖gbar n k a b‖ ^ p ≤
          (∑ u ∈ fib n k a, ∑ v ∈ fib n k b, ‖(G n).label u v‖ ^ p) /
            (((G n).sizePred + 1 : ℕ) : ℝ) ^ 2 := by
      intro a b
      by_cases ha : (fib n k a).card = 0
      · simp [pwt, Finset.card_eq_zero.mp ha]
      by_cases hb : (fib n k b).card = 0
      · simp [pwt, Finset.card_eq_zero.mp hb]
      set M : ℝ := ((fib n k a).card : ℝ) * ((fib n k b).card : ℝ)
      have hMpos : 0 < M := mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero ha))
        (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hb))
      have hnorm_le : ‖gbar n k a b‖ ≤
          ∑ p' ∈ fib n k a ×ˢ fib n k b, M⁻¹ * ‖(G n).label p'.1 p'.2‖ := by
        simp only [gbar, norm_smul, rnA, abs_inv, abs_of_pos hMpos,
          ← Finset.mul_sum, Finset.sum_product, M]
        exact mlL
          ((norm_sum_le _ _).trans (fsL fun _ _ ↦ norm_sum_le _ _)) (inv_nonneg.mpr (mul_nonneg
            (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
      have hjen : ‖gbar n k a b‖ ^ p ≤
          ∑ p' ∈ fib n k a ×ˢ fib n k b, M⁻¹ * ‖(G n).label p'.1 p'.2‖ ^ p := by
        refine (Real.rpow_le_rpow (norm_nonneg _) hnorm_le (by linarith)).trans ?_
        refine fin_jen (fib n k a ×ˢ fib n k b) (fun _ ↦ M⁻¹)
          (fun p' ↦ ‖(G n).label p'.1 p'.2‖) (fun _ _ ↦ inv_nonneg.mpr hMpos.le) ?_
          (fun _ _ ↦ norm_nonneg _) hp
        simp only [Finset.sum_const, Finset.card_product, nsmul_eq_mul, Nat.cast_mul]
        exact mul_inv_cancel₀ hMpos.ne'
      have hpw : pwt n k a * pwt n k b = M / (((G n).sizePred + 1 : ℕ) : ℝ) ^ 2 := by
        simp only [pwt, M, sq]; ring
      rw [hpw]
      calc M / (((G n).sizePred + 1 : ℕ) : ℝ) ^ 2 * ‖gbar n k a b‖ ^ p
          ≤ M / (((G n).sizePred + 1 : ℕ) : ℝ) ^ 2 *
              (M⁻¹ * ∑ u ∈ fib n k a, ∑ v ∈ fib n k b, ‖(G n).label u v‖ ^ p) := by
            refine mlL ?_ (div_nonneg hMpos.le (sq_nonneg _))
            rwa [← Finset.mul_sum, Finset.sum_product] at hjen
        _ = (∑ u ∈ fib n k a, ∑ v ∈ fib n k b, ‖(G n).label u v‖ ^ p) /
              (((G n).sizePred + 1 : ℕ) : ℝ) ^ 2 := by
            rw [div_mul_eq_mul_div, ← mul_assoc, mul_inv_cancel₀ hMpos.ne', one_mul]
    refine (fsL fun a _ ↦ fsL fun b _ ↦ hcell a b).trans (le_of_eq ?_)
    simp only [← Finset.sum_div]; congr 1
    rw [sum_fib (π n k)]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    trans ∑ b : Fin (Q k), ∑ u ∈ fib n k a, ∑ v ∈ fib n k b, ‖(G n).label u v‖ ^ p
    · rfl
    · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun u _ ↦ (sum_fib (π n k) _).symm
  have hqwt_cs : ∀ n k a b r,
      |qwt n k a b r| ≤ Real.sqrt (C 2) * Real.sqrt (pwt n k a * pwt n k b) := by
    intro n k a b r; rw [hqwt_eq]
    have h1 : |ySeq r (gbar n k a b)| ≤ ‖gbar n k a b‖ := by
      calc |ySeq r (gbar n k a b)| ≤ ‖ySeq r‖ * ‖gbar n k a b‖ := (ySeq r).le_opNorm _
        _ ≤ 1 * ‖gbar n k a b‖ := mlR (hy_norm r) (norm_nonneg _)
        _ = _ := one_mul _
    have hpw0 : 0 ≤ pwt n k a * pwt n k b :=
      mul_nonneg (hpw_bds n k a).1 (hpw_bds n k b).1
    have hsq : pwt n k a * pwt n k b * ‖gbar n k a b‖ ^ 2 ≤ C 2 := by
      have hsingle : pwt n k a * pwt n k b * ‖gbar n k a b‖ ^ (2 : ℝ) ≤
          ∑ a', ∑ b', pwt n k a' * pwt n k b' * ‖gbar n k a' b'‖ ^ (2 : ℝ) :=
        (Finset.single_le_sum (fun b' _ ↦ mul_nonneg
            (mul_nonneg (hpw_bds n k a).1 (hpw_bds n k b').1) (Real.rpow_nonneg (norm_nonneg _) 2))
          (Finset.mem_univ b)).trans
        (Finset.single_le_sum (fun a' _ ↦ Finset.sum_nonneg fun b' _ ↦ mul_nonneg
            (mul_nonneg (hpw_bds n k a').1 (hpw_bds n k b').1) (Real.rpow_nonneg (norm_nonneg _) 2))
          (Finset.mem_univ a))
      rw [← Real.rpow_two]; exact hsingle.trans (hgb_mom 2 (by norm_num) n k)
    rw [abs_mul, abs_of_nonneg hpw0, ← Real.sqrt_sq (mul_nonneg hpw0 (abs_nonneg _)),
      ← Real.sqrt_mul (by linarith [hC1 2 (by norm_num)])]
    refine Real.sqrt_le_sqrt ?_
    set pw : ℝ := pwt n k a * pwt n k b
    calc (pw * |ySeq r (gbar n k a b)|) ^ 2
        = pw ^ 2 * |ySeq r (gbar n k a b)| ^ 2 := mul_pow _ _ 2
      _ ≤ pw ^ 2 * ‖gbar n k a b‖ ^ 2 := mlL (pow_le_pow_left₀ (abs_nonneg _) h1 2) (sq_nonneg pw)
      _ = pw * (pw * ‖gbar n k a b‖ ^ 2) := by ring
      _ ≤ pw * C 2 := mlL hsq hpw0
      _ = C 2 * pw := mul_comm _ _
  let Idx : Type := (Σ k : ℕ, Fin (Q k)) ⊕ (Σ k : ℕ, Fin (Q k) × Fin (Q k) × ℕ)
  let sAll : Idx → ℕ → ℝ
    | Sum.inl ⟨k, a⟩, n => pwt n k a
    | Sum.inr ⟨k, a, b, r⟩, n => qwt n k a b r
  let bAll : Idx → ℝ
    | Sum.inl _ => 1
    | Sum.inr _ => Real.sqrt (C 2)
  have hbAll : ∀ i n, |sAll i n| ≤ bAll i := by
    intro i n; cases i with
    | inl p =>
      rcases p with ⟨k, a⟩
      exact abs_le.mpr ⟨by linarith [(hpw_bds n k a).1], (hpw_bds n k a).2⟩
    | inr p =>
      rcases p with ⟨k, a, b, r⟩
      refine (hqwt_cs n k a b r).trans ?_
      have hle1 : pwt n k a * pwt n k b ≤ 1 :=
        mul_le_one₀ (hpw_bds n k a).2 (hpw_bds n k b).1 (hpw_bds n k b).2
      calc Real.sqrt (C 2) * Real.sqrt (pwt n k a * pwt n k b)
          ≤ Real.sqrt (C 2) * 1 := mlL (Real.sqrt_le_one.mpr hle1) (Real.sqrt_nonneg _)
        _ = Real.sqrt (C 2) := mul_one _
  obtain ⟨σ, L, hσ, hL⟩ := exists_diag_subseq sAll bAll hbAll
  let pLim (k : ℕ) (a : Fin (Q k)) : ℝ := L (Sum.inl ⟨k, a⟩)
  let qLim (k : ℕ) (a b : Fin (Q k)) (r : ℕ) : ℝ := L (Sum.inr ⟨k, a, b, r⟩)
  have hp_tend : ∀ k a, Tendsto (fun ℓ ↦ pwt (σ ℓ) k a) atTop (𝓝 (pLim k a)) :=
    fun k a ↦ hL (Sum.inl ⟨k, a⟩)
  have hq_tend : ∀ k a b r, Tendsto (fun ℓ ↦ qwt (σ ℓ) k a b r) atTop (𝓝 (qLim k a b r)) :=
    fun k a b r ↦ hL (Sum.inr ⟨k, a, b, r⟩)
  have hpL_nn : ∀ k a, 0 ≤ pLim k a := fun k a ↦
    ge_of_tendsto' (hp_tend k a) fun ℓ ↦ (hpw_bds (σ ℓ) k a).1
  have hpL_sum : ∀ k, ∑ a : Fin (Q k), pLim k a = 1 := fun k ↦
    tNU (tFS _ fun a _ ↦ hp_tend k a) (tendsto_const_nhds.congr fun ℓ ↦ (hpw_sum (σ ℓ) k).symm)
  have hpL_ref : ∀ k a, pLim k a = ∑ c : Fin (B k), pLim (k + 1) (fProdE (a, c)) :=
    fun k a ↦ tNU (hp_tend k a) ((tFS _ fun c _ ↦ hp_tend (k + 1) _).congr
        fun ℓ ↦ (hpw_ref (σ ℓ) k a).symm)
  have hqL_sym : ∀ k a b r, qLim k b a r = qLim k a b r := fun k a b r ↦
    tNU (hq_tend k b a r) ((hq_tend k a b r).congr fun ℓ ↦ (hqw_sym (σ ℓ) k a b r).symm)
  have hqL_ref : ∀ k a b r, qLim k a b r =
      ∑ c : Fin (B k), ∑ d : Fin (B k), qLim (k + 1) (fProdE (a, c)) (fProdE (b, d)) r :=
    fun k a b r ↦ tNU (hq_tend k a b r) ((tFS _ fun c _ ↦ tFS _ fun d _ ↦
        hq_tend (k + 1) _ _ r).congr fun ℓ ↦ (hqw_ref (σ ℓ) k a b r).symm)
  have hqLim_cs : ∀ k a b r,
      |qLim k a b r| ≤ Real.sqrt (C 2) * Real.sqrt (pLim k a * pLim k b) := fun k a b r ↦
    le_of_tendsto_of_tendsto' (hq_tend k a b r).abs
      ((((hp_tend k a).mul (hp_tend k b)).sqrt).const_mul (Real.sqrt (C 2)))
      fun ℓ ↦ hqwt_cs (σ ℓ) k a b r
  let uVal (k : ℕ) (a b : Fin (Q k)) (r : ℕ) : ℝ :=
    if pLim k a * pLim k b = 0 then 0 else qLim k a b r / (pLim k a * pLim k b)
  have huV_mul : ∀ k a b r, pLim k a * pLim k b * uVal k a b r = qLim k a b r := by
    intro k a b r; dsimp only [uVal]; split_ifs with h0
    · rw [mul_zero]; have := hqLim_cs k a b r; rw [h0, Real.sqrt_zero, mul_zero] at this
      exact (abs_nonpos_iff.mp this).symm
    · exact mul_div_cancel₀ _ h0
  have huV_sym : ∀ k a b r, uVal k b a r = uVal k a b r := fun k a b r ↦ by
    dsimp only [uVal]; rw [mul_comm (pLim k b), hqL_sym]
  have huV_lim : ∀ k a b r, 0 < pLim k a * pLim k b →
      Tendsto (fun ℓ ↦ ySeq r (gbar (σ ℓ) k a b)) atTop (𝓝 (uVal k a b r)) := by
    intro k a b r hpos
    have hdiv := (hq_tend k a b r).div ((hp_tend k a).mul (hp_tend k b)) hpos.ne'
    simp only [uVal, if_neg hpos.ne']; refine hdiv.congr' ?_
    filter_upwards [((hp_tend k a).mul (hp_tend k b)).eventually (lt_mem_nhds hpos)] with ℓ hℓ
    change qwt (σ ℓ) k a b r / (pwt (σ ℓ) k a * pwt (σ ℓ) k b) = _
    rw [hqwt_eq, mul_div_cancel_left₀ _ hℓ.ne']
  have huV_mom : ∀ (p : ℝ), 1 ≤ p → ∀ (k : ℕ) (S : Finset ℕ) (hne : S.Nonempty),
      ∑ a : Fin (Q k), ∑ b : Fin (Q k),
        pLim k a * pLim k b * (S.sup' hne fun r ↦ |uVal k a b r|) ^ p ≤ C p := by
    intro p hp k S hne
    have hterm_lim : ∀ a b : Fin (Q k), ∃ r₀ ∈ S,
        S.sup' hne (fun r ↦ |uVal k a b r|) = |uVal k a b r₀| := by
      intro a b; exact Finset.exists_mem_eq_sup' hne (fun r ↦ |uVal k a b r|)
    choose rMax hrMax_mem hrMax_eq using hterm_lim
    have hlim_sum : Tendsto (fun ℓ ↦ ∑ a : Fin (Q k), ∑ b : Fin (Q k),
        if 0 < pLim k a * pLim k b then
          pwt (σ ℓ) k a * pwt (σ ℓ) k b * |ySeq (rMax a b) (gbar (σ ℓ) k a b)| ^ p
        else 0) atTop
        (𝓝 (∑ a : Fin (Q k), ∑ b : Fin (Q k),
          pLim k a * pLim k b * (S.sup' hne fun r ↦ |uVal k a b r|) ^ p)) := by
      refine tFS _ fun a _ ↦ tFS _ fun b _ ↦ ?_
      by_cases hpos : 0 < pLim k a * pLim k b
      · simp only [if_pos hpos, hrMax_eq a b]
        exact (((hp_tend k a).mul (hp_tend k b)).mul
          (((huV_lim k a b (rMax a b) hpos).abs).rpow_const (Or.inr (by linarith))))
      · have h0 : pLim k a * pLim k b = 0 :=
          le_antisymm (le_of_not_gt hpos) (mul_nonneg (hpL_nn k a) (hpL_nn k b))
        simp only [if_neg hpos]; rw [h0, zero_mul]; exact tendsto_const_nhds
    refine le_of_tendsto' hlim_sum fun ℓ ↦ le_trans (fsL fun a _ ↦
      fsL fun b _ ↦ ?_) (hgb_mom p hp (σ ℓ) k)
    split_ifs
    · refine mlL (Real.rpow_le_rpow (abs_nonneg _) ?_ (by linarith))
        (mul_nonneg (hpw_bds _ k a).1 (hpw_bds _ k b).1)
      calc |ySeq (rMax a b) (gbar (σ ℓ) k a b)|
          ≤ ‖ySeq (rMax a b)‖ * ‖gbar (σ ℓ) k a b‖ := (ySeq _).le_opNorm _
        _ ≤ 1 * ‖gbar (σ ℓ) k a b‖ := mlR (hy_norm _) (norm_nonneg _)
        _ = _ := one_mul _
    · exact mul_nonneg (mul_nonneg (hpw_bds _ k a).1 (hpw_bds _ k b).1) (by positivity)
  exact ⟨B, π, σ, pLim, qLim, uVal, hπ_cut, hσ, hpL_nn, hpL_sum, hpL_ref,
    hqL_ref, huV_mul, huV_sym, huV_mom, hgb_mom, hp_tend, huV_lim⟩

private lemma wp_sum {d Q : ℕ} (p : Fin Q → ℝ) (hp : ∑ a : Fin Q, p a = 1)
    (Φ : Fin Q → Fin Q → ℝ) {i₁ i₂ : Fin d} (hne : i₁ ≠ i₂) :
    ∑ ψ : Fin d → Fin Q, (∏ i : Fin d, p (ψ i)) * Φ (ψ i₁) (ψ i₂) =
      ∑ a : Fin Q, ∑ b : Fin Q, p a * p b * Φ a b := by
  let rest := Finset.univ.filter fun i : Fin d ↦ i ≠ i₁ ∧ i ≠ i₂
  let eqv : (Fin d → Fin Q) ≃ Fin Q × Fin Q × (rest → Fin Q) :=
    { toFun := fun ψ ↦ (ψ i₁, ψ i₂, fun w ↦ ψ w.1)
      invFun := fun q i ↦ if h1 : i = i₁ then q.1 else if h2 : i = i₂ then q.2.1
        else q.2.2 ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩⟩
      left_inv := fun ψ ↦ by
        funext i; dsimp only; split_ifs with h1 h2
        · exact congr_arg ψ h1.symm
        · exact congr_arg ψ h2.symm
        · rfl
      right_inv := fun ⟨a, b, η⟩ ↦ Prod.ext (by simp) (Prod.ext (by simp [hne.symm]) (by
        ext ⟨i, hi⟩; have h := (Finset.mem_filter.mp hi).2; simp [h.1, h.2])) }
  rw [Fintype.sum_equiv eqv _ (fun q ↦ p q.1 * p q.2.1 * (∏ w : rest, p (q.2.2 w)) * Φ q.1 q.2.1)
    (fun ψ ↦ by
      dsimp only [eqv, Equiv.coe_fn_mk]; congr 1
      have hpart : (Finset.univ : Finset (Fin d)) = insert i₁ (insert i₂ rest) := by
        ext i; simp only [Finset.mem_univ, Finset.mem_insert, rest, Finset.mem_filter, true_and]
        tauto
      conv_lhs => rw [hpart]
      rw [Finset.prod_insert (by simp [hne, rest]), Finset.prod_insert (by simp [rest]),
        ← mul_assoc]
      exact congr_arg _ (Finset.prod_coe_sort rest fun i ↦ p (ψ i)).symm),
    Fintype.sum_prod_type]
  have hr1 : ∑ η : rest → Fin Q, ∏ w : rest, p (η w) = 1 := by rw [← Fintype.prod_sum]; simp [hp]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun b _ ↦ ?_
  calc ∑ η : rest → Fin Q, p a * p b * (∏ w, p (η w)) * Φ a b
      = p a * p b * Φ a b * ∑ η : rest → Fin Q, ∏ w, p (η w) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = p a * p b * Φ a b := by rw [hr1, mul_one]

private lemma wg_sq {d Q : ℕ} (p : Fin Q → ℝ)
    (hp : ∀ a, 0 ≤ p a ∧ p a ≤ 1) (hpsum : ∑ a : Fin Q, p a = 1)
    (edges : Finset (Fin d × Fin d)) (hne : edges.Nonempty) (hord : ∀ e ∈ edges, e.1 < e.2)
    (v : Fin d × Fin d → Fin Q → Fin Q → ℝ) (g : Fin Q → Fin Q → ℝ)
    (hgnn : ∀ a b, 0 ≤ g a b) (hvg : ∀ e ∈ edges, ∀ a b, |v e a b| ≤ g a b)
    {M : ℝ} (hmom : ∑ a : Fin Q, ∑ b : Fin Q, p a * p b * g a b ^ (2 * edges.card) ≤ M)
    (ψ : Fin d → Fin Q) (i₀ : Fin d) :
    ((∏ i : Fin d, p (ψ i)) * ∏ e ∈ edges, |v e (ψ e.1) (ψ e.2)|) ^ 2 ≤ p (ψ i₀) * M := by
  set m := edges.card; have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hne.card_pos
  have hp_fac : ∏ i : Fin d, p (ψ i) ≤ p (ψ i₀) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
    exact m1R (hp (ψ i₀)).1 (Finset.prod_le_one (fun i _ ↦ (hp (ψ i)).1) fun i _ ↦ (hp (ψ i)).2)
  calc ((∏ i, p (ψ i)) * ∏ e ∈ edges, |v e (ψ e.1) (ψ e.2)|) ^ 2
      = (∏ i, p (ψ i)) * ((∏ i, p (ψ i)) * ∏ e ∈ edges, |v e (ψ e.1) (ψ e.2)| ^ 2) := by
        rw [mul_pow, sq (∏ i, p (ψ i)), ← Finset.prod_pow, mul_assoc]
    _ ≤ p (ψ i₀) * ((∏ i, p (ψ i)) * ∏ e ∈ edges, |v e (ψ e.1) (ψ e.2)| ^ 2) :=
        mlR hp_fac (mul_nonneg (Finset.prod_nonneg fun i _ ↦ (hp (ψ i)).1)
          (Finset.prod_nonneg fun _ _ ↦ sq_nonneg _))
    _ ≤ p (ψ i₀) * M := by
        refine mlL ?_ (hp (ψ i₀)).1
        have hstep : (∏ i, p (ψ i)) * ∏ e ∈ edges, |v e (ψ e.1) (ψ e.2)| ^ 2 ≤
            ∑ ψ' : Fin d → Fin Q, (∏ i, p (ψ' i)) *
              ((∑ e ∈ edges, g (ψ' e.1) (ψ' e.2) ^ (2 * m)) / (m : ℝ)) := by
          refine le_trans (mlL ((prod_mp edges hne _ fun _ _ ↦ sq_nonneg _).trans
              (dLR (fsL fun e he ↦ by
                rw [← pow_mul]
                exact pow_le_pow_left₀ (abs_nonneg _) (hvg e he _ _) (2 * m)) hmpos.le))
            (Finset.prod_nonneg fun i _ ↦ (hp (ψ i)).1))
            (Finset.single_le_sum (fun ψ' _ ↦ mul_nonneg
              (Finset.prod_nonneg fun i _ ↦ (hp (ψ' i)).1)
              (div_nonneg (Finset.sum_nonneg fun _ _ ↦ pow_nonneg (hgnn _ _) _) hmpos.le))
              (Finset.mem_univ ψ))
        refine hstep.trans ?_
        have hpull : (∑ ψ' : Fin d → Fin Q,
              (∏ i, p (ψ' i)) * ((∑ e ∈ edges, g (ψ' e.1) (ψ' e.2) ^ (2 * m)) / (m : ℝ))) =
            (∑ e ∈ edges, ∑ ψ' : Fin d → Fin Q,
              (∏ i, p (ψ' i)) * g (ψ' e.1) (ψ' e.2) ^ (2 * m)) / (m : ℝ) := by
          rw [Finset.sum_comm, Finset.sum_div]
          exact Finset.sum_congr rfl fun ψ' _ ↦ by rw [← mul_div_assoc, Finset.mul_sum]
        rw [hpull, div_le_iff₀ hmpos]
        have hsum1 : ∑ e ∈ edges, ∑ ψ' : Fin d → Fin Q, (∏ i, p (ψ' i)) * g (ψ' e.1) (ψ' e.2) ^ (2 *
          m) = ∑ e ∈ edges, ∑ a, ∑ b, p a * p b * g a b ^ (2 * m) :=
          Finset.sum_congr rfl fun e he ↦ wp_sum p hpsum (fun a b ↦ g a b ^ (2 * m)) (hord e he).ne
        have hsum2 : ∑ _e ∈ edges, M = M * (m : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        rw [hsum1, ← hsum2]; exact fsL fun _ _ ↦ hmom

private lemma ex_kkls_lim {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : ℕ → Target E) (C : ℝ → ℝ) (hC1 : ∀ p, 1 ≤ p → 1 ≤ C p)
    (hmom : ∀ p, 1 ≤ p → ∀ n, moment p (G n) ≤ C p)
    (ySeq : ℕ → (E →L[ℝ] ℝ)) (hy_norm : ∀ r, ‖ySeq r‖ ≤ 1)
    (hconv : ∀ F : Test E, ∃ a : ℝ, Tendsto (fun n ↦ density F (G n)) atTop (𝓝 a)) :
    ∃ (K : ℕ → UI2 → ℝ) (u : UI2 → ℝ), (∀ r, Measurable (K r)) ∧ (∀ r z, K r (z.2, z.1) = K r z) ∧
      Measurable u ∧
      (∀ z, 0 ≤ u z) ∧
      (∀ r z, |K r z| ≤ u z) ∧
      (∀ p : ℝ, 1 ≤ p → Integrable (fun z ↦ (u z) ^ p) volume ∧ ∫ z : UI2, (u z) ^ p ≤ C p) ∧
      (∀ (F : Test E) (idx : Fin F.size × Fin F.size → ℕ),
        (∀ e ∈ F.edges, F.label e = ySeq (idx e)) →
        Tendsto (fun n ↦ density F (G n)) atTop
          (𝓝 (∫ x : Fin F.size → UI, ∏ e ∈ F.edges, K (idx e) (x e.1, x e.2)))) := by
  have := prob_1; have := prob_2
  obtain ⟨B, π, σ, pLim, qLim, uVal, hπ_cut, hσ, hpL_nn, hpL_sum, hpL_ref,
    hqL_ref, huV_mul, huV_sym, huV_mom, hgb_mom, hp_tend, huV_lim⟩ :=
    ex_kkls_tree G C hC1 hmom ySeq hy_norm
  obtain ⟨cell, uSt, KL2, hcms, hcvl, hcdj, hc_cov,
    hU_ms, hU_sym, hU_val, hU_bdd, hU_mlp, hU_smom, hU_L2⟩ :=
    ex_kkls_step B C pLim qLim uVal hpL_nn hpL_sum hpL_ref hqL_ref huV_mul huV_sym huV_mom
  obtain ⟨K, u, hK_meas, hK_symm, hu_meas, hu_nn, hK_le_u, hu_int, hU_Lm⟩ :=
    ex_kkls_env C hC1 uSt KL2 hU_ms hU_sym hU_bdd hU_mlp hU_smom hU_L2
  let Q : ℕ → ℕ := kklsQ B
  let fib (n k : ℕ) (a : Fin (Q k)) : Finset (Fin ((G n).sizePred + 1)) := finFib (π n k) a
  let pwt (n k : ℕ) (a : Fin (Q k)) : ℝ :=
    ((fib n k a).card : ℝ) / (((G n).sizePred + 1 : ℕ) : ℝ)
  let gbar (n k : ℕ) (a b : Fin (Q k)) : E :=
    ((fib n k a).card * (fib n k b).card : ℝ)⁻¹ • ∑ u ∈ fib n k a, ∑ v ∈ fib n k b, (G n).label u v
  have hpw_bds : ∀ n k a, 0 ≤ pwt n k a ∧ pwt n k a ≤ 1 := fun n k a ↦
    ⟨div_nonneg (Nat.cast_nonneg _) (by positivity),
      (div_le_one (by positivity)).mpr
        (Nat.cast_le.mpr ((Finset.card_le_univ _).trans_eq (Fintype.card_fin _)))⟩
  have hpw_sum : ∀ n k, ∑ a : Fin (Q k), pwt n k a = 1 := fun n k ↦
    finFib_pwt_sum (Nat.succ_pos _) (π n k)
  refine ⟨K, u, hK_meas, hK_symm, hu_meas, hu_nn, hK_le_u, hu_int, ?_⟩
  intro F idx hFlabel; have := prob_pi F.size; rcases F.edges.eq_empty_or_nonempty with hem | hFne
  · simp only [density, hem, Finset.prod_empty, Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow, integral_const,
      Measure.real_def, measure_univ, ENNReal.toReal_one, smul_eq_mul]
    exact tendsto_const_nhds.congr fun n ↦ (div_self (by positivity)).symm
  obtain ⟨aLim, haLim⟩ := hconv F
  suffices hsub : Tendsto (fun ℓ ↦ density F (G (σ ℓ))) atTop
      (𝓝 (∫ x : Fin F.size → UI, ∏ e ∈ F.edges, K (idx e) (x e.1, x e.2))) by
    rwa [tNU (haLim.comp hσ.tendsto_atTop) hsub] at haLim
  set m := F.edges.card; have hm1 : 1 ≤ m := hFne.card_pos
  have htU_tend : Tendsto
      (fun k ↦ ∫ x : Fin F.size → UI, ∏ e ∈ F.edges, uSt k (idx e) (x e.1, x e.2)) atTop
      (𝓝 (∫ x : Fin F.size → UI, ∏ e ∈ F.edges, K (idx e) (x e.1, x e.2))) := by
    let eFin : Fin m ≃ F.edges := F.edges.equivFin.symm
    let emb : Fin m → Fin F.size × Fin F.size := fun s ↦ (eFin s).1
    have hmemb : ∀ s : Fin m, emb s ∈ F.edges := fun s ↦ (eFin s).2
    have hpe : ∀ (w : ℕ → UI2 → ℝ) (x : Fin F.size → UI),
        ∏ e ∈ F.edges, w (idx e) (x e.1, x e.2) =
          ∏ s : Fin m, w (idx (emb s)) (x (emb s).1, x (emb s).2) := fun w x ↦ by
      rw [← Finset.prod_attach F.edges]; exact (Fintype.prod_equiv eFin _ _ fun _ ↦ rfl).symm
    have hyoung_pi : ∀ (g : Fin m → UI2 → ℝ), (∀ s, Measurable (g s)) →
        (∀ s, Integrable (fun z : UI2 ↦ |g s z| ^ m) volume) →
        Integrable (fun x : Fin F.size → UI ↦ ∏ s : Fin m, g s (x (emb s).1, x (emb s).2)) volume ∧
        |∫ x : Fin F.size → UI, ∏ s : Fin m, g s (x (emb s).1, x (emb s).2)| ≤
          ∏ s : Fin m, (∫ z : UI2, |g s z| ^ m) ^ (1 / (m : ℝ)) := by
      intro g hgm hgi
      have hpair : ∀ s : Fin m,
          MeasurePreserving (fun x : Fin F.size → UI ↦ (x (emb s).1, x (emb s).2)) volume volume :=
        fun s ↦ mp_pair (F.ordered _ (hmemb s)).ne
      have hne_m : (Finset.univ : Finset (Fin m)).Nonempty :=
        Finset.card_pos.mp (by rw [Finset.card_univ, Fintype.card_fin]; omega)
      have hdom : Integrable (fun x : Fin F.size → UI ↦
          (∑ s : Fin m, |g s (x (emb s).1, x (emb s).2)| ^ m) / (m : ℝ)) volume :=
        (gFS _ fun s _ ↦ int_mp (hgi s) (hpair s)).div_const _
      have hint : Integrable (fun x : Fin F.size → UI ↦
          ∏ s : Fin m, g s (x (emb s).1, x (emb s).2)) volume :=
        Integrable.mono' hdom ((Finset.measurable_prod _ fun s _ ↦ (hgm s).comp (hpair
            s).measurable).aestronglyMeasurable)
          (evF fun x ↦ by
            rw [rnA, Finset.abs_prod]
            simpa using prod_mp Finset.univ hne_m
              (fun s ↦ |g s (x (emb s).1, x (emb s).2)|) fun _ _ ↦ abs_nonneg _)
      refine ⟨hint, ?_⟩
      let Ns (s : Fin m) : ℝ := (∫ z : UI2, |g s z| ^ m) ^ (1 / (m : ℝ))
      by_cases hex0 : ∃ s : Fin m, ∫ z : UI2, |g s z| ^ m = 0
      · obtain ⟨s₀, hs₀⟩ := hex0
        have hae0 := (integral_eq_zero_iff_of_nonneg_ae
          (evF fun _ ↦ by positivity) (hgi s₀)).mp hs₀
        have hpi0 : ∀ᵐ x : Fin F.size → UI ∂volume, g s₀ (x (emb s₀).1, x (emb s₀).2) = 0 :=
          ((hpair s₀).quasiMeasurePreserving.ae hae0).mono fun x hx ↦
            abs_eq_zero.mp ((pow_eq_zero_iff (by omega)).mp hx)
        have hint0 : ∫ x : Fin F.size → UI, ∏ s : Fin m, g s (x (emb s).1, x (emb s).2) = 0 := by
          calc _ = ∫ _x : Fin F.size → UI, (0 : ℝ) :=
                iCA (hpi0.mono fun x hx ↦ Finset.prod_eq_zero (Finset.mem_univ s₀) hx)
            _ = 0 := by simp
        rw [hint0, abs_zero]
        exact Finset.prod_nonneg fun s _ ↦ Real.rpow_nonneg
          (integral_nonneg fun _ ↦ by positivity) _
      · have hNs_pos : ∀ s, 0 < Ns s := fun s ↦ Real.rpow_pos_of_pos
          (lt_of_le_of_ne (integral_nonneg fun _ ↦ by positivity)
            (Ne.symm fun h ↦ hex0 ⟨s, h⟩)) _
        have hprod_pos : 0 < ∏ s : Fin m, Ns s := Finset.prod_pos fun s _ ↦ hNs_pos s
        have hle1 : (∫ x : Fin F.size → UI,
            ∏ s : Fin m, (|g s (x (emb s).1, x (emb s).2)| / Ns s)) ≤ 1 := by
          calc _ ≤ ∫ x : Fin F.size → UI,
                (∑ s : Fin m, (|g s (x (emb s).1, x (emb s).2)| / Ns s) ^ m) / (m : ℝ) := by
                have hsi : ∀ s : Fin m, Integrable (fun x : Fin F.size → UI ↦
                    (|g s (x (emb s).1, x (emb s).2)| / Ns s) ^ m) volume := fun s ↦ by
                  simpa only [div_pow] using (int_mp (hgi s) (hpair s)).div_const ((Ns s) ^ m)
                refine integral_mono ((hint.norm.div_const (∏ s : Fin m, Ns s)).congr
                    (evF fun x ↦ by
                      simp only [rnA, Finset.prod_div_distrib, Finset.abs_prod]))
                  ((gFS _ fun s _ ↦ hsi s).div_const _)
                  fun x ↦ by
                    simpa [Fintype.card_fin] using prod_mp Finset.univ hne_m
                      (fun s ↦ |g s (x (emb s).1, x (emb s).2)| / Ns s)
                      (fun _ _ ↦ by positivity)
            _ = (∑ s : Fin m, (∫ z : UI2, |g s z| ^ m) / (Ns s) ^ m) / (m : ℝ) := by
                rw [integral_div, iFS _ fun s _ ↦ by
                  simpa only [div_pow] using (int_mp (hgi s) (hpair s)).div_const ((Ns s) ^ m)]
                congr 1; refine Finset.sum_congr rfl fun s _ ↦ ?_
                simp_rw [div_pow]; rw [integral_div]; congr 1
                have hm := integral_map (hpair s).measurable.aemeasurable
                  (f := fun z : UI2 ↦ |g s z| ^ m)
                  (by rw [(hpair s).map_eq]; exact (hgi s).aestronglyMeasurable)
                rw [(hpair s).map_eq] at hm; exact hm.symm
            _ = 1 := by
                have hpow : ∀ s, (Ns s) ^ m = ∫ z : UI2, |g s z| ^ m := fun s ↦ by
                  dsimp only [Ns]
                  rw [← Real.rpow_natCast, ← Real.rpow_mul
                    (integral_nonneg fun _ ↦ by positivity),
                    one_div_mul_cancel (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one]
                have h1 : ∀ s, (∫ z : UI2, |g s z| ^ m) / (Ns s) ^ m = 1 := fun s ↦ by
                  rw [hpow s]; exact div_self (fun h ↦ hex0 ⟨s, h⟩)
                simp [h1, Finset.sum_const, nsmul_eq_mul,
                  div_self (Nat.cast_ne_zero.mpr (by omega) : (m : ℝ) ≠ 0)]
        calc |∫ x : Fin F.size → UI, ∏ s : Fin m, g s (x (emb s).1, x (emb s).2)|
            ≤ ∫ x : Fin F.size → UI, ∏ s : Fin m, |g s (x (emb s).1, x (emb s).2)| := by
              simpa only [Finset.abs_prod] using (aII :
                  |∫ x : Fin F.size → UI, ∏ s, g s (x (emb s).1, x (emb s).2)| ≤ _)
          _ = (∏ s : Fin m, Ns s) * ∫ x : Fin F.size → UI,
                ∏ s : Fin m, (|g s (x (emb s).1, x (emb s).2)| / Ns s) := by
              simp_rw [Finset.prod_div_distrib]; rw [integral_div]
              exact (mul_div_cancel₀ _ hprod_pos.ne').symm
          _ ≤ (∏ s : Fin m, Ns s) * 1 := mlL hle1 hprod_pos.le
          _ = ∏ s : Fin m, Ns s := mul_one _
    have hK_im : ∀ r, Integrable (fun z : UI2 ↦ |K r z| ^ m) volume ∧
        ∫ z : UI2, |K r z| ^ m ≤ C (m : ℝ) := by
      intro r
      have hm1r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
      have hi : Integrable (fun z : UI2 ↦ |K r z| ^ m) volume :=
        Integrable.mono' (hu_int m hm1r).1 (((continuous_abs.measurable.comp (hK_meas r)).pow_const
          m).aestronglyMeasurable)
          (evF fun z ↦ by
            rw [rnA, abs_of_nonneg (by positivity), Real.rpow_natCast]
            exact pow_le_pow_left₀ (abs_nonneg _) (hK_le_u r z) m)
      refine ⟨hi, (integral_mono hi (hu_int m hm1r).1 fun z ↦ ?_).trans (hu_int m hm1r).2⟩
      rw [Real.rpow_natCast]; exact pow_le_pow_left₀ (abs_nonneg _) (hK_le_u r z) m
    have hU_im : ∀ k r, Integrable (fun z : UI2 ↦ |uSt k r z| ^ m) volume ∧
        ∫ z : UI2, |uSt k r z| ^ m ≤ C (m : ℝ) := by
      intro k r
      have hm1r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
      obtain ⟨B₀, _, hB₀⟩ := hU_bdd k r
      have hi : Integrable (fun z : UI2 ↦ |uSt k r z| ^ m) volume :=
        (MemLp.of_bound
          (((continuous_abs.measurable.comp (hU_ms k r)).pow_const m).aestronglyMeasurable)
          (B₀ ^ m) (evF fun z ↦ by
            rw [rnA, abs_of_nonneg (pow_nonneg (abs_nonneg _) m)]
            exact pow_le_pow_left₀ (abs_nonneg _) (hB₀ z) m)).integrable le_rfl
      refine ⟨hi, le_trans (le_of_eq (iCA (evF fun z ↦ by
          dsimp only; rw [← Real.rpow_natCast,
            ← Finset.sup'_singleton (f := fun j ↦ |uSt k j z|)])))
        (hU_smom m hm1r k {r} (Finset.singleton_nonempty r))⟩
    have hdiff_le : ∀ k : ℕ,
        |(∫ x : Fin F.size → UI, ∏ e ∈ F.edges, uSt k (idx e) (x e.1, x e.2)) -
         (∫ x : Fin F.size → UI, ∏ e ∈ F.edges, K (idx e) (x e.1, x e.2))| ≤
        ∑ s : Fin m, (∫ z : UI2, |uSt k (idx (emb s)) z - K (idx (emb s)) z| ^ m) ^
          (1 / (m : ℝ)) * (C (m : ℝ) ^ (1 / (m : ℝ))) ^ (m - 1) := by
      intro k; simp_rw [hpe]
      rw [← integral_sub (hyoung_pi (fun s ↦ uSt k (idx (emb s))) (fun s ↦ hU_ms k _)
          (fun s ↦ (hU_im k _).1)).1
        (hyoung_pi (fun s ↦ K (idx (emb s))) (fun s ↦ hK_meas _) (fun s ↦ (hK_im _).1)).1]
      have htele_x : ∀ x : Fin F.size → UI,
          (∏ s : Fin m, uSt k (idx (emb s)) (x (emb s).1, x (emb s).2)) -
          (∏ s : Fin m, K (idx (emb s)) (x (emb s).1, x (emb s).2)) =
          ∑ s : Fin m, ∏ j : Fin m, (if j = s then uSt k (idx (emb j)) (x (emb j).1, x (emb j).2) -
                K (idx (emb j)) (x (emb j).1, x (emb j).2)
             else if j < s then K (idx (emb j)) (x (emb j).1, x (emb j).2)
             else uSt k (idx (emb j)) (x (emb j).1, x (emb j).2)) := by
        intro x
        let a : Fin m → ℝ := fun s ↦ uSt k (idx (emb s)) (x (emb s).1, x (emb s).2)
        let b : Fin m → ℝ := fun s ↦ K (idx (emb s)) (x (emb s).1, x (emb s).2)
        let Fk : ℕ → ℝ := fun t ↦
          ∏ j : Fin m, if j.1 < t then b j else a j
        have hF0 : Fk 0 = ∏ s : Fin m, a s := by simp [Fk]
        have hFm : Fk m = ∏ s : Fin m, b s := by
          refine Finset.prod_congr rfl fun j _ ↦ by simp [j.2]
        have hsub : Fk 0 - Fk m = ∑ t ∈ Finset.range m, (Fk t - Fk (t + 1)) := by
          have := Finset.sum_range_sub' Fk m; linarith
        rw [← hF0, ← hFm, hsub]
        refine Finset.sum_bij (fun t ht ↦ (⟨t, Finset.mem_range.mp ht⟩ : Fin m))
          (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congr_arg Fin.val h)
          (fun s _ ↦ ⟨s.1, Finset.mem_range.mpr s.2, rfl⟩) fun t ht ↦ ?_
        dsimp only [Fk]; set st : Fin m := ⟨t, Finset.mem_range.mp ht⟩
        rw [← Finset.mul_prod_erase Finset.univ (fun j : Fin m ↦ if j.1 < t then b j else a j)
            (Finset.mem_univ st),
          ← Finset.mul_prod_erase Finset.univ (fun j : Fin m ↦ if j.1 < t + 1 then b j else a j)
            (Finset.mem_univ st),
          ← Finset.mul_prod_erase Finset.univ
            (fun j : Fin m ↦ if j = st then a j - b j else if j < st then b j else a j)
            (Finset.mem_univ st)]
        have hsame : ∏ j ∈ Finset.univ.erase st, (if j.1 < t then b j else a j) =
            ∏ j ∈ Finset.univ.erase st, (if j.1 < t + 1 then b j else a j) :=
          Finset.prod_congr rfl fun j hj ↦ by
            have hne : j.1 ≠ t := fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h)
            have : (j.1 < t) ↔ (j.1 < t + 1) := by omega
            simp [this]
        have hsame2 : ∏ j ∈ Finset.univ.erase st, (if j.1 < t then b j else a j) =
            ∏ j ∈ Finset.univ.erase st,
              (if j = st then a j - b j else if j < st then b j else a j) :=
          Finset.prod_congr rfl fun j hj ↦ by simp [(Finset.mem_erase.mp hj).1, Fin.lt_def, st]
        rw [← hsame, ← sub_mul, hsame2]; simp [st]
      let gTerm (s j : Fin m) (z : UI2) : ℝ :=
        if j = s then uSt k (idx (emb j)) z - K (idx (emb j)) z
        else if j < s then K (idx (emb j)) z else uSt k (idx (emb j)) z
      have hg_m : ∀ s j, Measurable (gTerm s j) := fun s j ↦ by
        dsimp only [gTerm]; split_ifs
        · exact (hU_ms k _).sub (hK_meas _)
        · exact hK_meas _
        · exact hU_ms k _
      have hg_i : ∀ s j, Integrable (fun z : UI2 ↦ |gTerm s j z| ^ m) volume := fun s j ↦ by
        dsimp only [gTerm]; split_ifs
        · have hpt : ∀ z, |uSt k (idx (emb j)) z - K (idx (emb j)) z| ^ m ≤
              (2 : ℝ) ^ m * (|uSt k (idx (emb j)) z| ^ m + |K (idx (emb j)) z| ^ m) := fun z ↦ by
            calc _ ≤ (2 * max |uSt k (idx (emb j)) z| |K (idx (emb j)) z|) ^ m :=
                  pow_le_pow_left₀ (abs_nonneg _)
                    (by linarith [abs_sub (uSt k (idx (emb j)) z) (K (idx (emb j)) z),
                      le_max_left |uSt k (idx (emb j)) z| |K (idx (emb j)) z|,
                      le_max_right |uSt k (idx (emb j)) z| |K (idx (emb j)) z|]) m
              _ = (2 : ℝ) ^ m * (max |uSt k (idx (emb j)) z| |K (idx (emb j)) z|) ^ m :=
                  mul_pow _ _ _
              _ ≤ _ := mlL (by
                  have hu0 := pow_nonneg (abs_nonneg (uSt k (idx (emb j)) z)) m
                  have hk0 := pow_nonneg (abs_nonneg (K (idx (emb j)) z)) m
                  rcases max_cases |uSt k (idx (emb j)) z| |K (idx (emb j)) z| with
                    ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> linarith) (by positivity)
          exact Integrable.mono' (((hU_im k _).1.add (hK_im _).1).const_mul _)
            (((continuous_abs.measurable.comp ((hU_ms k _).sub (hK_meas _))).pow_const
              m).aestronglyMeasurable)
            (evF fun z ↦ by
              rw [rnA, abs_of_nonneg (by positivity)]; exact hpt z)
        · exact (hK_im _).1
        · exact (hU_im k _).1
      simp_rw [htele_x]
      rw [iFS _ fun s _ ↦ (hyoung_pi (gTerm s) (hg_m s) (hg_i s)).1]
      refine (fsA _ _).trans (fsL fun s _ ↦ ?_)
      refine (hyoung_pi (gTerm s) (hg_m s) (hg_i s)).2.trans ?_
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s)]
      have hhead : (∫ z : UI2, |gTerm s s z| ^ m) ^ (1 / (m : ℝ)) =
          (∫ z : UI2, |uSt k (idx (emb s)) z - K (idx (emb s)) z| ^ m) ^ (1 / (m : ℝ)) := by
        simp [gTerm]
      rw [hhead]
      refine mlL ?_
        (Real.rpow_nonneg (integral_nonneg fun _ ↦ by positivity) _)
      calc ∏ j ∈ Finset.univ.erase s, (∫ z : UI2, |gTerm s j z| ^ m) ^ (1 / (m : ℝ))
          ≤ ∏ _j ∈ Finset.univ.erase s, (C (m : ℝ)) ^ (1 / (m : ℝ)) := by
            refine fprod_le (fun _ _ ↦
              Real.rpow_nonneg (integral_nonneg fun _ ↦ by positivity) _) fun j hj ↦ ?_
            refine Real.rpow_le_rpow (integral_nonneg fun _ ↦ by positivity) ?_ (by positivity)
            simp only [gTerm, if_neg (Finset.mem_erase.mp hj).1]; split_ifs
            · exact (hK_im _).2
            · exact (hU_im k _).2
        _ = (C (m : ℝ) ^ (1 / (m : ℝ))) ^ (m - 1) := by
            simp [Finset.prod_const, Finset.card_erase_of_mem]
    refine tendsto_iff_norm_sub_tendsto_zero.mpr
      (squeeze_zero_norm (fun k ↦ by simpa [rnA] using hdiff_le k) ?_)
    have h0 : Tendsto (fun k ↦ ∑ s : Fin m,
        (∫ z : UI2, |uSt k (idx (emb s)) z - K (idx (emb s)) z| ^ m) ^ (1 / (m : ℝ)) *
          (C (m : ℝ) ^ (1 / (m : ℝ))) ^ (m - 1)) atTop
        (𝓝 (∑ _s : Fin m, (0 : ℝ))) := by
      refine tFS _ fun s _ ↦ ?_
      have hr := (hU_Lm (idx (emb s)) m hm1).rpow_const
        (Or.inr (by positivity : (0 : ℝ) ≤ 1 / (m : ℝ)))
      rw [Real.zero_rpow (one_div_ne_zero (Nat.cast_ne_zero.mpr (by omega)))] at hr
      simpa using hr.mul_const ((C (m : ℝ) ^ (1 / (m : ℝ))) ^ (m - 1))
    simpa using h0
  have hst_lim : ∀ k : ℕ, Tendsto
      (fun ℓ ↦ (∑ φ : Fin F.size → Fin ((G (σ ℓ)).sizePred + 1), ∏ e ∈ F.edges,
          blkAvg (π (σ ℓ) k) (fun u v ↦ ySeq (idx e) ((G (σ ℓ)).label u v))
            (φ e.1) (φ e.2)) / (((G (σ ℓ)).sizePred + 1 : ℕ) : ℝ) ^ F.size)
      atTop (𝓝 (∫ x : Fin F.size → UI, ∏ e ∈ F.edges, uSt k (idx e) (x e.1, x e.2))) := by
    intro k
    have htU_eq : ∫ x : Fin F.size → UI, ∏ e ∈ F.edges, uSt k (idx e) (x e.1, x e.2) =
        ∑ ψ : Fin F.size → Fin (Q k), (∏ i : Fin F.size, pLim k (ψ i)) *
          ∏ e ∈ F.edges, uVal k (ψ e.1) (ψ e.2) (idx e) := by
      have hae_lt : ∀ᵐ x : Fin F.size → UI ∂volume, ∀ i : Fin F.size, (x i : ℝ) < 1 :=
        ae_all_iff.mpr fun i ↦ (mp_eval i).quasiMeasurePreserving.ae (mem_ae_iff.mpr vol_UI_lt1)
      have hcongr : (fun x : Fin F.size → UI ↦ ∏ e ∈ F.edges, uSt k (idx e) (x e.1, x e.2))
          =ᵐ[volume] fun x ↦ ∑ ψ : Fin F.size → Fin (Q k), (univ.pi fun i ↦ cell k (ψ i)).indicator
              (fun _ ↦ ∏ e ∈ F.edges, uVal k (ψ e.1) (ψ e.2) (idx e)) x := by
        filter_upwards [hae_lt] with x hx
        choose ψ₀ hψ₀ using fun i ↦ hc_cov k (x i) (hx i)
        have hmem₀ : x ∈ univ.pi fun i ↦ cell k (ψ₀ i) := fun i _ ↦ hψ₀ i; rw [fSS ψ₀, iOM hmem₀]
        · exact Finset.prod_congr rfl fun e _ ↦ hU_val k (idx e) (ψ₀ e.1) (ψ₀ e.2) _
            ⟨hψ₀ e.1, hψ₀ e.2⟩
        · intro ψ _ hne; refine iNM (fun h ↦ hne (funext fun i ↦ ?_)) _
          by_contra hi
          exact disjoint_left.mp (hcdj k (ψ i) (ψ₀ i) hi) (h i (mem_univ i)) (hψ₀ i)
        · exact fun h ↦ (h (Finset.mem_univ ψ₀)).elim
      rw [iCA hcongr, iFS _ fun ψ _ ↦
        (integrable_const _).indicator (MeasurableSet.univ_pi fun i ↦ hcms k (ψ i))]
      refine Finset.sum_congr rfl fun ψ _ ↦ ?_
      rw [iIC _ (MeasurableSet.univ_pi fun i ↦ hcms k (ψ i)), smul_eq_mul]; congr 1
      rw [Measure.real_def]
      change ((Measure.pi fun _ : Fin F.size ↦ M1) (univ.pi fun i ↦ cell k (ψ i))).toReal = _
      rw [Measure.pi_pi]; simp_rw [hcvl]
      rw [← ENNReal.ofReal_prod_of_nonneg fun i _ ↦ hpL_nn k (ψ i),
        eTR (Finset.prod_nonneg fun i _ ↦ hpL_nn k (ψ i))]
    have hfin_eq : ∀ n : ℕ,
        (∑ φ : Fin F.size → Fin ((G n).sizePred + 1), ∏ e ∈ F.edges,
            blkAvg (π n k) (fun u v ↦ ySeq (idx e) ((G n).label u v)) (φ e.1) (φ e.2)) /
          (((G n).sizePred + 1 : ℕ) : ℝ) ^ F.size =
        ∑ ψ : Fin F.size → Fin (Q k), (∏ i : Fin F.size, pwt n k (ψ i)) *
          ∏ e ∈ F.edges, ySeq (idx e) (gbar n k (ψ e.1) (ψ e.2)) := by
      intro n
      have hba_eq : ∀ u v r,
          blkAvg (π n k) (fun u' v' ↦ ySeq r ((G n).label u' v')) u v =
            ySeq r (gbar n k (π n k u) (π n k v)) := by
        intro u v r
        simp only [blkAvg, gbar, fib, finFib, map_smul, smul_eq_mul, map_sum, div_eq_inv_mul]
      simp_rw [hba_eq]
      rw [← Finset.sum_fiberwise_of_maps_to
        (g := fun (φ : Fin F.size → Fin ((G n).sizePred + 1)) ↦ π n k ∘ φ)
        (fun _ _ ↦ Finset.mem_univ _), Finset.sum_div]
      refine Finset.sum_congr rfl fun ψ _ ↦ ?_
      have hconst : ∀ φ ∈ Finset.univ.filter (fun φ : Fin F.size → Fin ((G n).sizePred + 1) ↦
          π n k ∘ φ = ψ),
          ∏ e ∈ F.edges, ySeq (idx e) (gbar n k (π n k (φ e.1)) (π n k (φ e.2))) =
          ∏ e ∈ F.edges, ySeq (idx e) (gbar n k (ψ e.1) (ψ e.2)) := by
        intro φ hφ; have heq := (Finset.mem_filter.mp hφ).2
        exact Finset.prod_congr rfl fun e _ ↦ by
          rw [show π n k (φ e.1) = ψ e.1 from congr_fun heq e.1,
            show π n k (φ e.2) = ψ e.2 from congr_fun heq e.2]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, mul_div_right_comm]; congr 1
      have hcard_f : (Finset.univ.filter fun φ : Fin F.size → Fin ((G n).sizePred + 1) ↦
          π n k ∘ φ = ψ).card = ∏ i : Fin F.size, (fib n k (ψ i)).card := by
        have heq_f : (Finset.univ.filter fun φ : Fin F.size → Fin ((G n).sizePred + 1) ↦
            π n k ∘ φ = ψ) = Fintype.piFinset fun i ↦ fib n k (ψ i) := by
          ext φ; simp [Fintype.mem_piFinset, fib, mem_finFib, funext_iff]
        rw [heq_f, Fintype.card_piFinset]
      rw [hcard_f, Nat.cast_prod]
      simp only [pwt, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
    rw [htU_eq]; simp_rw [hfin_eq]
    refine tFS _ fun ψ _ ↦ ?_
    by_cases hall_pos : ∀ i : Fin F.size, 0 < pLim k (ψ i)
    · refine (tendsto_finsetProd _ fun i _ ↦ hp_tend k (ψ i)).mul (tendsto_finsetProd _ fun e _ ↦
          huV_lim k (ψ e.1) (ψ e.2) (idx e) (mul_pos (hall_pos e.1) (hall_pos e.2)))
    · have hex0 : ∃ i₀ : Fin F.size, pLim k (ψ i₀) = 0 := by
        by_contra hno
        exact hall_pos fun i ↦ lt_of_le_of_ne (hpL_nn k (ψ i)) (Ne.symm fun h ↦ hno ⟨i, h⟩)
      obtain ⟨i₀, hi₀⟩ := hex0
      have hrhs0 : (∏ i : Fin F.size, pLim k (ψ i)) *
          ∏ e ∈ F.edges, uVal k (ψ e.1) (ψ e.2) (idx e) = 0 := by
        rw [Finset.prod_eq_zero (Finset.mem_univ i₀) hi₀, zero_mul]
      rw [hrhs0]
      refine squeeze_zero_norm (a := fun ℓ ↦ Real.sqrt (pwt (σ ℓ) k (ψ i₀) * C ((2 * m : ℕ) : ℝ)))
        (fun ℓ ↦ ?_) ?_
      · rw [rnA, abs_mul, abs_of_nonneg
            (Finset.prod_nonneg fun i _ ↦ (hpw_bds _ k (ψ i)).1), Finset.abs_prod]
        set n := σ ℓ
        have h2m1 : (1 : ℝ) ≤ ((2 * m : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * m)
        have h2m1 : (1 : ℝ) ≤ ((2 * m : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * m)
        have hsq_le : ((∏ i, pwt n k (ψ i)) *
            ∏ e ∈ F.edges, |ySeq (idx e) (gbar n k (ψ e.1) (ψ e.2))|) ^ 2 ≤
            pwt n k (ψ i₀) * C ((2 * m : ℕ) : ℝ) :=
          wg_sq (pwt n k) (hpw_bds n k) (hpw_sum n k) F.edges hFne F.ordered
            (fun e a b ↦ ySeq (idx e) (gbar n k a b)) (fun a b ↦ ‖gbar n k a b‖)
            (fun _ _ ↦ norm_nonneg _)
            (fun e _ a b ↦ ((ySeq (idx e)).le_opNorm _).trans
              ((mlR (hy_norm _) (norm_nonneg _)).trans_eq (one_mul _)))
            ((le_of_eq (Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by
              rw [← Real.rpow_natCast])).trans (hgb_mom ((2 * m : ℕ) : ℝ) h2m1 n k)) ψ i₀
        rw [← Real.sqrt_sq (mul_nonneg (Finset.prod_nonneg fun i _ ↦ (hpw_bds n k (ψ i)).1)
          (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _))]
        exact Real.sqrt_le_sqrt hsq_le
      · have ht0 := ((hp_tend k (ψ i₀)).mul_const (C ((2 * m : ℕ) : ℝ))).sqrt
        rwa [hi₀, zero_mul, Real.sqrt_zero] at ht0
  rw [mTA]; intro ε hε
  let Mmom : ℝ := 1 + C ((2 * m : ℕ) : ℝ)
  have hMmom1 : 1 ≤ Mmom := by
    dsimp only [Mmom]; linarith [hC1 ((2 * m : ℕ) : ℝ) (by exact_mod_cast (by omega : 1 ≤ 2 * m))]
  set R : ℝ := max 1 ((m : ℝ) * (2 : ℝ) ^ (2 * m + 2) * Mmom / (ε / 4) + 1)
  have hR1 : 1 ≤ R := le_max_left _ _
  have htLt : (m : ℝ) * ((2 : ℝ) ^ (2 * m + 2) * Mmom / R) < ε / 4 := by
    have hRgt : (m : ℝ) * (2 : ℝ) ^ (2 * m + 2) * Mmom / (ε / 4) < R :=
      lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
    have hRpos : 0 < R := by linarith
    rw [mul_div_assoc', div_lt_iff₀ hRpos]
    have := (div_lt_iff₀ (show 0 < ε / 4 by positivity)).mp hRgt; linarith
  obtain ⟨K₁, hK₁⟩ := mTA.mp htU_tend (ε / 4) (by positivity)
  let rBound : ℕ := F.edges.sup idx
  obtain ⟨K₂, hK₂⟩ := exists_nat_gt ((m : ℝ) * (4 * Mmom * R ^ 2) / (ε / 4))
  let k₀ : ℕ := max (max K₁ (rBound + 1)) (K₂ + 1)
  have hk₀_pos : 1 ≤ k₀ := by omega
  have hcut_lt : (m : ℝ) * (4 * Mmom * R ^ 2 * (1 / (k₀ : ℝ))) < ε / 4 := by
    have hkgt : (m : ℝ) * (4 * Mmom * R ^ 2) / (ε / 4) < (k₀ : ℝ) :=
      lt_of_lt_of_le hK₂ (by exact_mod_cast (by omega : K₂ ≤ k₀))
    have hkpos : (0 : ℝ) < (k₀ : ℝ) := by exact_mod_cast hk₀_pos
    rw [mul_one_div, mul_div_assoc', div_lt_iff₀ hkpos]
    have := (div_lt_iff₀ (show 0 < ε / 4 by positivity)).mp hkgt; linarith
  obtain ⟨L₀, hL₀⟩ := mTA.mp (hst_lim k₀) (ε / 4) (by positivity); refine ⟨L₀, fun ℓ hℓ ↦ ?_⟩
  rw [Real.dist_eq]; set n := σ ℓ; set dG := density F (G n)
  set dS := (∑ φ : Fin F.size → Fin ((G n).sizePred + 1),
    ∏ e ∈ F.edges, blkAvg (π n k₀) (fun u v ↦ ySeq (idx e) ((G n).label u v))
      (φ e.1) (φ e.2)) / (((G n).sizePred + 1 : ℕ) : ℝ) ^ F.size
  set dU := ∫ x : Fin F.size → UI, ∏ e ∈ F.edges, uSt k₀ (idx e) (x e.1, x e.2)
  set dK := ∫ x : Fin F.size → UI, ∏ e ∈ F.edges, K (idx e) (x e.1, x e.2)
  have hdG_eq : dG = (∑ φ : Fin F.size → Fin ((G n).sizePred + 1),
      ∏ e ∈ F.edges, ySeq (idx e) ((G n).label (φ e.1) (φ e.2))) /
      (((G n).sizePred + 1 : ℕ) : ℝ) ^ F.size := by
    simp only [dG, density]
    congr 1; refine Finset.sum_congr rfl fun φ _ ↦
      Finset.prod_congr rfl fun e he ↦ by rw [hFlabel e he]
  have h1 : |dG - dS| ≤ (m : ℝ) *
      (4 * Mmom * R ^ 2 * (1 / (k₀ : ℝ)) + (2 : ℝ) ^ (2 * m + 2) * Mmom / R) := by
    rw [hdG_eq, ← sub_div]
    have hk₀_eq : k₀ = (k₀ - 1) + 1 := by omega
    refine fin_tcnt (Nat.succ_pos _) F.edges F.ordered (fun e u v ↦ ySeq (idx e) ((G n).label u v))
      (fun e u v ↦ blkAvg (π n k₀) (fun u' v' ↦ ySeq (idx e) ((G n).label u' v')) u v)
      (by positivity) hMmom1 hR1 ?_ ?_ ?_
    · intro e he S T
      have hr_lt : idx e < (k₀ - 1) + 1 := by
        have hle : idx e ≤ rBound := Finset.le_sup he; omega
      have hc := hπ_cut n (k₀ - 1) (idx e) hr_lt S T; rwa [← hk₀_eq] at hc
    · intro e _ d hd1 hd2
      have hle_mom : (∑ u, ∑ v, |ySeq (idx e) ((G n).label u v)| ^ d) /
          (((G n).sizePred + 1 : ℕ) : ℝ) ^ 2 ≤ 1 + moment ((2 * m : ℕ) : ℝ) (G n) := by
        have h1' : (∑ u, ∑ v, |ySeq (idx e) ((G n).label u v)| ^ d) /
            (((G n).sizePred + 1 : ℕ) : ℝ) ^ 2 ≤
            (∑ u, ∑ v, (1 + ‖(G n).label u v‖ ^ ((2 * m : ℕ) : ℝ))) /
            (((G n).sizePred + 1 : ℕ) : ℝ) ^ 2 := by
          refine dLR (fsL fun u _ ↦
            fsL fun v _ ↦ ?_) (by positivity)
          have habs : |ySeq (idx e) ((G n).label u v)| ≤ ‖(G n).label u v‖ := by
            calc _ ≤ ‖ySeq (idx e)‖ * ‖(G n).label u v‖ := (ySeq _).le_opNorm _
              _ ≤ 1 * ‖(G n).label u v‖ := mlR (hy_norm _) (norm_nonneg _)
              _ = _ := one_mul _
          refine (pow_le_pow_left₀ (abs_nonneg _) habs d).trans ?_
          rw [← Real.rpow_natCast]
          exact rpow_le1 (norm_nonneg _) (Nat.cast_nonneg d) (by exact_mod_cast hd2)
        refine h1'.trans (le_of_eq ?_)
        simp only [moment, Finset.sum_add_distrib, add_div, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, mul_one, sq]
        rw [div_self (by positivity)]
      exact hle_mom.trans (add_le_add_right
        (hmom ((2 * m : ℕ) : ℝ) (by exact_mod_cast (by omega : 1 ≤ 2 * m)) n) 1)
    · intro e _ d hd1 hd2
      have hba_g : ∀ u v,
          blkAvg (π n k₀) (fun u' v' ↦ ySeq (idx e) ((G n).label u' v')) u v =
            ySeq (idx e) (gbar n k₀ (π n k₀ u) (π n k₀ v)) := by
        intro u v
        simp only [blkAvg, gbar, fib, finFib, map_smul, smul_eq_mul, map_sum, div_eq_inv_mul]
      simp_rw [hba_g]
      have hrew : (∑ u, ∑ v, |ySeq (idx e) (gbar n k₀ (π n k₀ u) (π n k₀ v))| ^ d) /
          (((G n).sizePred + 1 : ℕ) : ℝ) ^ 2 =
          ∑ a : Fin (Q k₀), ∑ b : Fin (Q k₀),
            pwt n k₀ a * pwt n k₀ b * |ySeq (idx e) (gbar n k₀ a b)| ^ d :=
        fib_dsum (Nat.succ_pos _) (π n k₀) (fun a b ↦ |ySeq (idx e) (gbar n k₀ a b)| ^ d)
      rw [hrew]
      calc _ ≤ ∑ a, ∑ b, pwt n k₀ a * pwt n k₀ b *
              (1 + ‖gbar n k₀ a b‖ ^ ((2 * m : ℕ) : ℝ)) := by
            refine fsL fun a _ ↦ fsL fun b _ ↦ mlL ?_
                (mul_nonneg (hpw_bds n k₀ a).1 (hpw_bds n k₀ b).1)
            have habs : |ySeq (idx e) (gbar n k₀ a b)| ≤ ‖gbar n k₀ a b‖ := by
              calc _ ≤ ‖ySeq (idx e)‖ * ‖gbar n k₀ a b‖ := (ySeq _).le_opNorm _
                _ ≤ 1 * ‖gbar n k₀ a b‖ := mlR (hy_norm _) (norm_nonneg _)
                _ = _ := one_mul _
            refine (pow_le_pow_left₀ (abs_nonneg _) habs d).trans ?_
            rw [← Real.rpow_natCast]
            exact rpow_le1 (norm_nonneg _) (Nat.cast_nonneg d) (by exact_mod_cast hd2)
        _ = 1 + ∑ a, ∑ b, pwt n k₀ a * pwt n k₀ b * ‖gbar n k₀ a b‖ ^ ((2 * m : ℕ) : ℝ) := by
            simp_rw [mul_add, mul_one, Finset.sum_add_distrib]
            congr 1
            simp_rw [← Finset.mul_sum, hpw_sum n k₀, mul_one]; exact hpw_sum n k₀
        _ ≤ Mmom := add_le_add_right
            (hgb_mom ((2 * m : ℕ) : ℝ) (by exact_mod_cast (by omega : 1 ≤ 2 * m)) n k₀) 1
  have h1' : |dG - dS| < ε / 2 := by rw [mul_add] at h1; linarith
  have h2' : |dS - dU| < ε / 4 := by simpa [Real.dist_eq, dS, dU] using hL₀ ℓ hℓ
  have h3' : |dU - dK| < ε / 4 := by
    simpa [Real.dist_eq, dU, dK] using hK₁ k₀ (by dsimp [k₀]; omega)
  have htri : |dG - dK| ≤ |dG - dS| + |dS - dU| + |dU - dK| := by
    rw [show dG - dK = (dG - dS) + (dS - dU) + (dU - dK) by ring]
    linarith [abs_add_le ((dG - dS) + (dS - dU)) (dU - dK), abs_add_le (dG - dS) (dS - dU)]
  linarith

/-! ## Section 4: Self-contained real Hilbert-Schmidt odd-path polynomial approximation -/

/-- Iterated convolution kernel `iterK K d` (`d ≥ 1` factors of `K : UI2 → ℝ`):
`iterK K 1 z = K z`, and `iterK K (d + 1) (s, t) = ∫ r, iterK K d (s, r) * K (r, t)`. -/
private lemma mprod2 {f g : UI → ℝ}
    (hf : Integrable f volume) (hg : Integrable g volume) :
    Integrable (fun z : UI2 ↦ f z.1 * g z.2) volume :=
  hf.mul_prod hg

private lemma integral_mul_prod_UI2 (f g : UI → ℝ) :
    ∫ z : UI2, f z.1 * g z.2 = (∫ x : UI, f x) * (∫ y : UI, g y) :=
  integral_prod_mul f g

private noncomputable def iterK (K : UI2 → ℝ) : ℕ → UI2 → ℝ
  | 0, _ => 0
  | 1, z => K z
  | d + 2, z => ∫ r : UI, iterK K (d + 1) (z.1, r) * K (r, z.2)

private lemma memLp_two_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hfm : Measurable f) (hfi : Integrable (fun a ↦ (f a) ^ 2) μ) :
    MemLp f 2 μ := by
  rw [m2S hfm.aestronglyMeasurable]; exact hfi

private lemma iterKernel_msq {K : UI2 → ℝ} (hKm : Measurable K)
    (hKi : Integrable (fun z : UI2 ↦ (K z) ^ 2) volume) :
    ∀ d : ℕ, 1 ≤ d → Measurable (iterK K d) ∧
      Integrable (fun z : UI2 ↦ (iterK K d z) ^ 2) volume := by
  have := prob_1; have := prob_2
  have hcs_UI : ∀ (f g : UI → ℝ), Integrable (fun r ↦ (f r) ^ 2) volume →
      Integrable (fun r ↦ (g r) ^ 2) volume → Measurable f → Measurable g →
      (∫ r : UI, f r * g r) ^ 2 ≤ (∫ r : UI, (f r) ^ 2) * (∫ r : UI, (g r) ^ 2) := by
    intro f g hfi hgi hfm hgm
    have hfg : Integrable (fun r : UI ↦ f r * g r) volume :=
      (memLp_two_sq hfm hfi).integrable_mul (memLp_two_sq hgm hgi)
    let fL : H1 := (memLp_two_sq hfm hfi).toLp f
    let gL : H1 := (memLp_two_sq hgm hgi).toLp g
    have hin : ⟪fL, gL⟫ = ∫ r : UI, f r * g r := by
      rw [L2.inner_def]; refine iCA ?_
      filter_upwards [(memLp_two_sq hfm hfi).coeFn_toLp,
        (memLp_two_sq hgm hgi).coeFn_toLp] with r h1 h2
      change gL r * fL r = f r * g r; rw [h1, h2, mul_comm]
    have hnf : ‖fL‖ ^ 2 = ∫ r : UI, (f r) ^ 2 := by
      rw [← iNS, L2.inner_def]; refine iCA ?_
      filter_upwards [(memLp_two_sq hfm hfi).coeFn_toLp] with r h1
      change fL r * fL r = (f r) ^ 2; rw [h1, sq]
    have hng : ‖gL‖ ^ 2 = ∫ r : UI, (g r) ^ 2 := by
      rw [← iNS, L2.inner_def]; refine iCA ?_
      filter_upwards [(memLp_two_sq hgm hgi).coeFn_toLp] with r h1
      change gL r * gL r = (g r) ^ 2; rw [h1, sq]
    have hcs := aIN fL gL; have _ := hfg
    calc (∫ r : UI, f r * g r) ^ 2 = |⟪fL, gL⟫| ^ 2 := by rw [hin, sq_abs]
      _ ≤ (‖fL‖ * ‖gL‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hcs 2
      _ = ‖fL‖ ^ 2 * ‖gL‖ ^ 2 := mul_pow _ _ _
      _ = _ := by rw [hnf, hng]
  intro d hd
  induction d, hd using Nat.le_induction with
  | base => exact ⟨hKm, hKi⟩
  | succ k hk ih =>
    obtain ⟨hfm, hfi⟩ := ih
    have hk_eq : k + 1 = (k - 1) + 2 := by omega
    have hk_sub : (k - 1) + 1 = k := by omega
    have hdef : ∀ z : UI2, iterK K (k + 1) z =
        ∫ r : UI, iterK K k (z.1, r) * K (r, z.2) := by
      intro z; conv_lhs => rw [hk_eq]; simp [iterK, hk_sub]
    have hm : Measurable (iterK K (k + 1)) := by
      have hprod_m : Measurable (fun p : UI2 × UI ↦ iterK K k (p.1.1, p.2) * K (p.2, p.1.2)) :=
        (hfm.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
          (hKm.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))
      exact (funext hdef) ▸
        (StronglyMeasurable.integral_prod_right' hprod_m.stronglyMeasurable).measurable
    have hslice1 : ∀ᵐ s : UI ∂volume, Integrable (fun r : UI ↦ (iterK K k (s, r)) ^ 2) volume :=
      hfi.prod_right_ae
    have hslice2 : ∀ᵐ t : UI ∂volume, Integrable (fun r : UI ↦ (K (r, t)) ^ 2) volume :=
      hKi.prod_left_ae
    let A (s : UI) : ℝ := ∫ r : UI, (iterK K k (s, r)) ^ 2
    let B (t : UI) : ℝ := ∫ r : UI, (K (r, t)) ^ 2
    have hAi : Integrable A volume := hfi.integral_prod_left
    have hBi : Integrable B volume := hKi.integral_prod_right
    have hABi : Integrable (fun z : UI2 ↦ A z.1 * B z.2) volume := hAi.mul_prod hBi
    have hdom_ae : ∀ᵐ z : UI2 ∂volume, (iterK K (k + 1) z) ^ 2 ≤ A z.1 * B z.2 := by
      have hp1 := (measurePreserving_fst (μ := M1)
        (ν := M1)).quasiMeasurePreserving.ae hslice1
      have hp2 := (measurePreserving_snd (μ := M1)
        (ν := M1)).quasiMeasurePreserving.ae hslice2
      filter_upwards [hp1, hp2] with z hz1 hz2
      rw [hdef z]
      exact hcs_UI _ _ hz1 hz2 (hfm.comp (measurable_const.prodMk measurable_id))
        (hKm.comp (measurable_id.prodMk measurable_const))
    refine ⟨hm, Integrable.mono' hABi ((hm.pow_const 2).aestronglyMeasurable)
      (hdom_ae.mono fun z hz ↦ by rw [rnA, abs_of_nonneg (sq_nonneg _)]; exact hz)⟩

/-- Bounded Hilbert-Schmidt integral operator `L_K : L^2(UI) →L[ℝ] L^2(UI)` of a kernel
`K : UI2 → ℝ` in `L^2(UI2)`. -/
private lemma hs_mlp (K : H2) (f : H1) :
    MemLp (fun s : UI ↦ ∫ t : UI, K (s, t) * f t) 2 volume := by
  have haesm : AEStronglyMeasurable (fun s : UI ↦ ∫ t : UI, K (s, t) * f t) volume := by
    have hK1 : MemLp (fun z : UI2 ↦ f z.2) 2 volume :=
      (Lp.memLp f).comp_measurePreserving (measurePreserving_snd (μ := M1) (ν := M1))
    exact ((Lp.memLp K).integrable_mul hK1).aestronglyMeasurable.integral_prod_right'
  have hK_sl := (Lp.memLp K).integrable_sq.prod_right_ae
  have hK_aem := (l2_int K).prod_right_ae.mono fun _ h ↦ h.aestronglyMeasurable
  refine (m2S haesm).mpr <|
    Integrable.mono' ((Lp.memLp K).integrable_sq.integral_prod_left.mul_const (‖f‖ ^ 2))
      (haesm.pow 2) ?_
  filter_upwards [hK_sl, hK_aem] with s hki hkm
  have hmk : MemLp (fun t : UI ↦ K (s, t)) 2 volume := (m2S hkm).mpr hki
  have hin : ∫ t : UI, K (s, t) * f t = ⟪hmk.toLp _, f⟫ := by
    rw [L2.inner_def]; exact (iCA (hmk.coeFn_toLp.mono fun t ht ↦ by
      change f t * (hmk.toLp _) t = K (s, t) * f t; rw [ht, mul_comm])).symm
  have hnk : ‖hmk.toLp _‖ ^ 2 = ∫ t : UI, (K (s, t)) ^ 2 := by
    rw [← iNS, L2.inner_def]
    exact iCA (hmk.coeFn_toLp.mono fun t ht ↦ by
      change (hmk.toLp _) t * (hmk.toLp _) t = (K (s, t)) ^ 2; rw [ht, sq])
  rw [rnA, abs_of_nonneg (sq_nonneg _), hin, ← sq_abs, ← hnk, ← mul_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (aIN _ f) 2

private noncomputable def hsOp (K : H2) :
    H1 →L[ℝ] H1 := by
  have := prob_1; have := prob_2
  let raw (f : H1) (s : UI) : ℝ := ∫ t : UI, K (s, t) * f t
  have hmem : ∀ f : H1,
      MemLp (raw f) 2 volume ∧ ∫ s : UI, (raw f s) ^ 2 ≤ ‖K‖ ^ 2 * ‖f‖ ^ 2 := by
    intro f
    have haesm : AEStronglyMeasurable (raw f) volume := by
      have h1 : AEStronglyMeasurable (fun z : UI2 ↦ K z * f z.2) volume :=
        (lpM K).mul ((lpM f).comp_measurePreserving (measurePreserving_snd (μ := M1) (ν := M1)))
      exact h1.integral_prod_right'
    have hK2 : Integrable (fun z : UI2 ↦ (K z) ^ 2) volume := (Lp.memLp K).integrable_sq
    have hf2 : Integrable (fun t : UI ↦ (f t) ^ 2) volume := (Lp.memLp f).integrable_sq
    have hK_sl : ∀ᵐ s : UI ∂volume, Integrable (fun t : UI ↦ (K (s, t)) ^ 2) volume :=
      hK2.prod_right_ae
    have hK_aem : ∀ᵐ s : UI ∂volume, AEStronglyMeasurable (fun t : UI ↦ K (s, t)) volume :=
      ((l2_int K).prod_right_ae.mono fun _ h ↦ h.aestronglyMeasurable)
    have hpt : ∀ᵐ s : UI ∂volume,
        (raw f s) ^ 2 ≤ (∫ t : UI, (K (s, t)) ^ 2) * ‖f‖ ^ 2 := by
      filter_upwards [hK_sl, hK_aem] with s hs_i hs_m
      have hmemK : MemLp (fun t : UI ↦ K (s, t)) 2 volume :=
        (m2S hs_m).mpr hs_i
      let kL : H1 := hmemK.toLp _
      have hin : ⟪kL, f⟫ = raw f s := by
        rw [L2.inner_def]
        exact iCA (hmemK.coeFn_toLp.mono fun t ht ↦ by
          change f t * kL t = K (s, t) * f t; rw [ht, mul_comm])
      have hnk : ‖kL‖ ^ 2 = ∫ t : UI, (K (s, t)) ^ 2 := by
        rw [← iNS, L2.inner_def]; refine iCA ?_
        filter_upwards [hmemK.coeFn_toLp] with t ht
        change kL t * kL t = (K (s, t)) ^ 2; rw [ht, sq]
      calc (raw f s) ^ 2 = |⟪kL, f⟫| ^ 2 := by rw [hin, sq_abs]
        _ ≤ (‖kL‖ * ‖f‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (aIN kL f) 2
        _ = (∫ t : UI, (K (s, t)) ^ 2) * ‖f‖ ^ 2 := by rw [mul_pow, hnk]
    have hdom : Integrable (fun s : UI ↦ (∫ t : UI, (K (s, t)) ^ 2) * ‖f‖ ^ 2) volume :=
      hK2.integral_prod_left.mul_const _
    have hraw2 : Integrable (fun s : UI ↦ (raw f s) ^ 2) volume :=
      Integrable.mono' hdom (haesm.pow 2)
        (hpt.mono fun s hs ↦ by rw [rnA, abs_of_nonneg (sq_nonneg _)]; exact hs)
    have hKnorm : ∫ z : UI2, (K z) ^ 2 = ‖K‖ ^ 2 := by
      have h := (iNS (x := K)).symm.trans (L2.inner_def K K); simpa [sq] using h.symm
    have hbd : ∫ s : UI, (raw f s) ^ 2 ≤ ‖K‖ ^ 2 * ‖f‖ ^ 2 := by
      calc _ ≤ ∫ s : UI, (∫ t : UI, (K (s, t)) ^ 2) * ‖f‖ ^ 2 :=
            integral_mono_ae hraw2 hdom hpt
        _ = (∫ s : UI, ∫ t : UI, (K (s, t)) ^ 2) * ‖f‖ ^ 2 := iMC _ _
        _ = (∫ z : UI2, (K z) ^ 2) * ‖f‖ ^ 2 := by congr 1; exact (integral_prod (fun z : UI2 ↦ (K
          z) ^ 2) hK2).symm
        _ = ‖K‖ ^ 2 * ‖f‖ ^ 2 := by rw [hKnorm]
    have _ := hf2; exact ⟨(m2S haesm).mpr hraw2, hbd⟩
  let lin : H1 →ₗ[ℝ] H1 :=
    { toFun := fun f ↦ (hs_mlp K f).toLp (raw f)
      map_add' := fun f g ↦ by
        rw [Lp.ext_iff]; have hK_sl := ((Lp.memLp K).integrable_sq).prod_right_ae
        have hK_aem := ((l2_int K).prod_right_ae.mono fun _ h ↦ h.aestronglyMeasurable)
        filter_upwards [(hs_mlp K (f + g)).coeFn_toLp, Lp.coeFn_add ((hs_mlp K f).toLp _)
          ((hs_mlp K g).toLp _), (hs_mlp K f).coeFn_toLp, (hs_mlp K g).coeFn_toLp,
          hK_sl, hK_aem] with s hfg hadd hf hg hki hkm
        simp only [hfg, hadd, Pi.add_apply, hf, hg, raw]
        have hmk : MemLp (fun t : UI ↦ K (s, t)) 2 volume :=
          (m2S hkm).mpr hki
        have hif : Integrable (fun t : UI ↦ K (s, t) * f t) volume := hmk.integrable_mul (Lp.memLp
          f)
        have hig : Integrable (fun t : UI ↦ K (s, t) * g t) volume := hmk.integrable_mul (Lp.memLp
          g)
        rw [← integral_add hif hig]; refine iCA ?_
        filter_upwards [Lp.coeFn_add f g] with t ht
        change K (s, t) * (f + g) t = K (s, t) * f t + K (s, t) * g t
        rw [ht, Pi.add_apply, mul_add]
      map_smul' := fun c f ↦ by
        rw [Lp.ext_iff]
        filter_upwards [(hs_mlp K (c • f)).coeFn_toLp, Lp.coeFn_smul c ((hs_mlp K f).toLp _),
          (hs_mlp K f).coeFn_toLp] with s hcf hsm hf
        simp only [RingHom.id_apply, hcf, hsm, Pi.smul_apply, smul_eq_mul, hf, raw, ← iCM]
        refine iCA ?_
        filter_upwards [Lp.coeFn_smul c f] with t ht
        simp only [ht, Pi.smul_apply, smul_eq_mul]; ring }
  refine lin.mkContinuous ‖K‖ fun f ↦ ?_
  have hsq : ‖lin f‖ ^ 2 ≤ (‖K‖ * ‖f‖) ^ 2 := by
    have heq : ‖lin f‖ ^ 2 = ∫ s : UI, (raw f s) ^ 2 := by
      rw [← iNS, L2.inner_def]; refine iCA ?_
      filter_upwards [(hs_mlp K f).coeFn_toLp] with s hs
      change ((hs_mlp K f).toLp _) s * ((hs_mlp K f).toLp _) s = (raw f s) ^ 2; rw [hs, sq]
    rw [heq, mul_pow]; exact (hmem f).2
  nlinarith [norm_nonneg (lin f), mul_nonneg (norm_nonneg K) (norm_nonneg f)]

private lemma hs_ae (K : H2) (f : H1) :
    ∀ᵐ s : UI ∂volume, (hsOp K f) s = ∫ t : UI, K (s, t) * f t :=
  (hs_mlp K f).coeFn_toLp

private lemma hs_nle (K : H2) : ‖hsOp K‖ ≤ ‖K‖ := by
  delta hsOp; exact LinearMap.mkContinuous_norm_le _ (norm_nonneg K) _

private lemma hs_inn (K : H2) (f g : H1) :
    ⟪g, hsOp K f⟫ = ∫ z : UI2, K z * g z.1 * f z.2 := by
  have := prob_1; have := prob_2
  have hgK : MemLp (fun z : UI2 ↦ g z.1 * f z.2) 2 volume := by
    have hgi : Integrable (fun s : UI ↦ (g s) ^ 2) volume := (Lp.memLp g).integrable_sq
    have hfi : Integrable (fun t : UI ↦ (f t) ^ 2) volume := (Lp.memLp f).integrable_sq
    have haesm : AEStronglyMeasurable (fun z : UI2 ↦ g z.1 * f z.2) volume :=
      ((lpM g).comp_measurePreserving (measurePreserving_fst (μ := M1) (ν := M1))).mul
      ((lpM f).comp_measurePreserving (measurePreserving_snd (μ := M1) (ν := M1)))
    exact (m2S haesm).mpr ((mprod2 hgi hfi).congr (evF fun z ↦ (mul_pow _ _ 2).symm))
  have hint : Integrable (fun z : UI2 ↦ K z * g z.1 * f z.2) volume := by
    exact ((Lp.memLp K).integrable_mul hgK).congr (evF fun z ↦ (mul_assoc (K z) _ _).symm)
  have hpr : (∫ z : UI2, K z * g z.1 * f z.2) = ∫ s : UI, ∫ t : UI, K (s, t) * g s * f t :=
    integral_prod (fun z : UI × UI ↦ K z * g z.1 * f z.2) hint
  rw [hpr, L2.inner_def]; have hcoe := hs_ae K f; refine iCA ?_
  filter_upwards [hcoe] with s hs
  change (hsOp K f) s * g s = ∫ t : UI, K (s, t) * g s * f t; rw [hs, ← iMC]
  exact iCA (evF fun t ↦ by ring)

private lemma hsOp_sub (K₁ K₂ : H2) : hsOp (K₁ - K₂) = hsOp K₁ - hsOp K₂ := by
  ext1 f
  refine ext_inner_left ℝ fun g ↦ ?_
  rw [sub_apply, inner_sub_right, hs_inn, hs_inn, hs_inn]
  have hprod : ∀ K : H2,
      Integrable (fun z : UI2 ↦ K z * g z.1 * f z.2) volume := fun K ↦ by
    have := prob_1
    have hgK : MemLp (fun z : UI2 ↦ g z.1 * f z.2) 2 volume :=
      (m2S (((lpM g).comp_measurePreserving (measurePreserving_fst (μ := M1) (ν := M1))).mul
        ((lpM f).comp_measurePreserving (measurePreserving_snd (μ := M1) (ν := M1))))).mpr
        ((mprod2 (Lp.memLp g).integrable_sq (Lp.memLp f).integrable_sq).congr
          (evF fun _ ↦ (mul_pow _ _ 2).symm))
    exact ((Lp.memLp K).integrable_mul hgK).congr (evF fun z ↦ (mul_assoc (K z) _ _).symm)
  rw [← integral_sub (hprod K₁) (hprod K₂)]; refine iCA ?_
  filter_upwards [Lp.coeFn_sub K₁ K₂] with z hz
  rw [hz, Pi.sub_apply]; ring

private lemma hs_sym {K : H2}
    (hsym : ∀ᵐ z : UI2 ∂volume, K (z.2, z.1) = K z) (f g : H1) :
    ⟪hsOp K f, g⟫ = ⟪f, hsOp K g⟫ := by
  rw [real_inner_comm, hs_inn, hs_inn]
  have hfg : MemLp (fun z : UI2 ↦ f z.1 * g z.2) 2 volume :=
    (m2S (((lpM f).comp_measurePreserving (measurePreserving_fst (μ := M1) (ν := M1))).mul
      ((lpM g).comp_measurePreserving (measurePreserving_snd (μ := M1) (ν := M1))))).mpr
      (show Integrable (fun z : UI2 ↦ (f z.1 * g z.2) ^ 2) volume by
        simpa only [mul_pow] using mprod2 (Lp.memLp f).integrable_sq (Lp.memLp g).integrable_sq)
  have hsw := mp_int mp_swap2 (g := fun z : UI2 ↦ K z * f z.1 * g z.2)
    (((Lp.memLp K).integrable_mul hfg).aestronglyMeasurable.congr
      (evF fun z ↦ (mul_assoc (K z) _ _).symm))
  rw [← hsw]; refine iCA ?_
  filter_upwards [hsym] with z hz
  change K z * g z.1 * f z.2 = K (z.2, z.1) * f z.2 * g z.1; rw [hz]; ring

/-- Dyadic step approximation in `L^2(UI2)`: for every `K : H2` and `ε > 0`,
`K` is `ε`-close in `L^2` to a finite sum of tensor products `f_i(s) * g_i(t)` of dyadic indicators.
This simultaneously proves `IsCompact (closure (hsOp K '' Metric.closedBall 0 1))` and `hsOp K = 0 →
K = 0`. -/
private lemma tensor_UI2 (K : H2) (ε : ℝ) (hε : 0 < ε) : ∃ (m : ℕ) (u v : Fin m → H1) (K' : H2),
      (∀ᵐ z : UI2 ∂volume, K' z = ∑ i, (u i) z.1 * (v i) z.2) ∧
      (∀ f : H1, hsOp K' f = ∑ i, ⟪v i, f⟫ • u i) ∧
      ‖K - K'‖ < ε := by
  let A : Subalgebra ℝ C(UI2, ℝ) :=
    { carrier := {F | ∃ (m : ℕ) (a b : Fin m → C(UI, ℝ)), ∀ z, F z = ∑ i, a i z.1 * b i z.2}
      mul_mem' := fun {F₁ F₂} ⟨m₁, a₁, b₁, h₁⟩ ⟨m₂, a₂, b₂, h₂⟩ ↦ by
        let e := (Fintype.equivFinOfCardEq
          (by simp : Fintype.card (Fin m₁ × Fin m₂) = m₁ * m₂)).symm
        refine ⟨m₁ * m₂, fun k ↦ a₁ (e k).1 * a₂ (e k).2, fun k ↦ b₁ (e k).1 * b₂ (e k).2,
          fun z ↦ ?_⟩
        change F₁ z * F₂ z = _; rw [h₁ z, h₂ z, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
        rw [← Equiv.sum_comp e (fun p : Fin m₁ × Fin m₂ ↦
          a₁ p.1 z.1 * b₁ p.1 z.2 * (a₂ p.2 z.1 * b₂ p.2 z.2))]
        exact Finset.sum_congr rfl fun k _ ↦ by simp only [ContinuousMap.mul_apply]; ring
      one_mem' := ⟨1, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ by simp⟩
      add_mem' := fun {F₁ F₂} ⟨m₁, a₁, b₁, h₁⟩ ⟨m₂, a₂, b₂, h₂⟩ ↦
        ⟨m₁ + m₂, Fin.addCases a₁ a₂, Fin.addCases b₁ b₂, fun z ↦ by
          change F₁ z + F₂ z = _; simp [h₁ z, h₂ z, Fin.sum_univ_add, Fin.addCases]⟩
      zero_mem' := ⟨0, Fin.elim0, Fin.elim0, fun _ ↦ by simp⟩
      algebraMap_mem' := fun r ↦ ⟨1, fun _ ↦ .const _ r, fun _ ↦ 1, fun _ ↦ by simp⟩ }
  have hsep : A.SeparatesPoints := fun z w hzw ↦ by
    let idC : C(UI, ℝ) := ⟨Subtype.val, continuous_subtype_val⟩
    rcases not_and_or.mp (mt Prod.ext_iff.mpr hzw) with h1 | h2
    · exact ⟨idC.comp (.fst), ⟨idC.comp (.fst), ⟨1, fun _ ↦ idC, fun _ ↦ 1, fun _ ↦ by simp⟩, rfl⟩,
        Subtype.coe_ne_coe.mpr h1⟩
    · exact ⟨idC.comp (.snd), ⟨idC.comp (.snd), ⟨1, fun _ ↦ 1, fun _ ↦ idC, fun _ ↦ by simp⟩, rfl⟩,
        Subtype.coe_ne_coe.mpr h2⟩
  have htop := ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints A hsep
  let e2 : C(UI2, ℝ) →L[ℝ] H2 :=
    ContinuousMap.toLp (E := ℝ) 2 M2 ℝ
  have he2 : ‖e2‖ ≤ 1 := (ContinuousMap.toLp_norm_le (p := 2) (μ := M2)
    (𝕜 := ℝ) (E := ℝ)).trans_eq (by simp [measureUnivNNReal])
  obtain ⟨_, ⟨G, rfl⟩, hKG⟩ := mCl.mp
    (ContinuousMap.toLp_denseRange (α := UI2) (E := ℝ) M2 ℝ (p := 2) (by norm_num) K)
    (ε / 2) (half_pos hε)
  obtain ⟨F, ⟨m, a, b, hF⟩, hGF⟩ := mCl.mp
    (show G ∈ (A.topologicalClosure : Set C(UI2, ℝ)) from htop.symm ▸ mem_univ G) (ε / 2) (half_pos
      hε)
  let eu : C(UI, ℝ) →L[ℝ] H1 :=
    ContinuousMap.toLp (E := ℝ) 2 M1 ℝ
  let u (i : Fin m) : H1 := eu (a i)
  let v (i : Fin m) : H1 := eu (b i)
  have hu_ae : ∀ i, (u i : UI → ℝ) =ᵐ[volume] a i := fun i ↦
    cTL (p := 2) (μ := M1) (𝕜 := ℝ) (a i)
  have hv_ae : ∀ i, (v i : UI → ℝ) =ᵐ[volume] b i := fun i ↦
    cTL (p := 2) (μ := M1) (𝕜 := ℝ) (b i)
  have hK'_ae : ∀ᵐ z : UI2 ∂volume, (e2 F) z = ∑ i, (u i) z.1 * (v i) z.2 := by
    filter_upwards [cTL (p := 2) (μ := M2) (𝕜 := ℝ) F,
      ae_all_iff.mpr fun i ↦ (measurePreserving_fst (μ := M1)
        (ν := M1)).quasiMeasurePreserving.tendsto_ae.eventually (hu_ae i),
      ae_all_iff.mpr fun i ↦ (measurePreserving_snd (μ := M1)
        (ν := M1)).quasiMeasurePreserving.tendsto_ae.eventually (hv_ae i)]
      with z hFz huz hvz
    rw [hFz, hF z]; exact Finset.sum_congr rfl fun i _ ↦ by rw [huz i, hvz i]
  refine ⟨m, u, v, e2 F, hK'_ae, fun f ↦ ?_, ?_⟩
  · rw [Lp.ext_iff]
    have hsum_ae : ∀ S : Finset (Fin m), (⇑(∑ i ∈ S, ⟪v i, f⟫ • u i) : UI → ℝ) =ᵐ[volume]
        fun x ↦ ∑ i ∈ S, ⟪v i, f⟫ * a i x := fun S ↦ by
      refine Finset.induction_on S (by
        filter_upwards [Lp.coeFn_zero ℝ 2 M1] with x hx
        simp) fun j S hj ih ↦ ?_
      rw [Finset.sum_insert hj]
      filter_upwards [Lp.coeFn_add (⟪v j, f⟫ • u j) (∑ i ∈ S, ⟪v i, f⟫ • u i),
        Lp.coeFn_smul ⟪v j, f⟫ (u j), hu_ae j, ih] with x ha hsm hu hs
      change (⟪v j, f⟫ • u j + ∑ i ∈ S, ⟪v i, f⟫ • u i) x = _
      rw [ha, Pi.add_apply, hsm, Pi.smul_apply, smul_eq_mul, hu, hs, Finset.sum_insert hj]
    have hFcur := Measure.ae_ae_of_ae_prod (cTL (p := 2)
      (μ := M2) (𝕜 := ℝ) F)
    filter_upwards [hs_ae (e2 F) f, hFcur, hsum_ae Finset.univ] with x hop hFx hsx
    have hfi : ∀ i : Fin m, Integrable (fun y : UI ↦ a i x * b i y * f y) volume := fun i ↦ by
      simpa only [mul_assoc] using (((Lp.memLp (v i)).integrable_mul (Lp.memLp f)).congr
        ((hv_ae i).mono fun y hy ↦ by change v i y * f y = b i y * f y; rw [hy])).const_mul (a i x)
    rw [hop, hsx, iCA (hFx.mono fun y hy ↦ by
      rw [hy, hF (x, y), Finset.sum_mul]),
      iFS _ fun i _ ↦ hfi i]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : ∫ y : UI, a i x * b i y * f y = a i x * ⟪v i, f⟫ := by
      simp_rw [mul_assoc]; rw [iCM, L2.inner_def]
      exact congr_arg (a i x * ·) (iCA ((hv_ae i).mono fun y hy ↦ by
        simp only [RCLike.inner_apply, conj_trivial]; change b i y * f y = f y * v i y
        rw [hy, mul_comm]))
    rw [hi, mul_comm]
  · rw [← dist_eq_norm]
    refine (dist_triangle K (e2 G) (e2 F)).trans_lt ((add_lt_add hKG ?_).trans_eq (add_halves ε))
    rw [dist_eq_norm, ← map_sub]
    exact (e2.le_opNorm (G - F)).trans_lt ((m1L (norm_nonneg _) he2).trans_lt
      (by rwa [← dist_eq_norm]))

private lemma compact_hsOp (K : H2) :
    IsCompact (closure (hsOp K '' Metric.closedBall 0 1)) := by
  have hex : ∀ k : ℕ, ∃ T : H1 →L[ℝ] H1,
      IsCompact (closure (T '' Metric.closedBall 0 1)) ∧ ‖hsOp K - T‖ < 1 / ((k + 1 : ℕ) : ℝ) := fun
        k ↦ by
    obtain ⟨m, u, v, K', _, hK'_op, hdist⟩ :=
      tensor_UI2 K (1 / ((k + 1 : ℕ) : ℝ)) (by positivity)
    refine ⟨hsOp K', ?_, by rw [← hsOp_sub]; exact (hs_nle _).trans_lt hdist⟩
    let Φ : (Fin m → ℝ) → H1 := fun a ↦ ∑ i, a i • u i
    have hKbox : IsCompact (Φ '' (univ.pi fun i ↦ Icc (-‖v i‖) ‖v i‖)) :=
      (isCompact_univ_pi fun _ ↦ isCompact_Icc).image
        (continuous_finsetSum _ fun i _ ↦ (continuous_apply i).smul continuous_const)
    refine hKbox.of_isClosed_subset isClosed_closure (closure_minimal ?_ hKbox.isClosed)
    rintro _ ⟨f, hf, rfl⟩
    have hf1 : ‖f‖ ≤ 1 := by simpa using hf
    exact ⟨fun i ↦ ⟪v i, f⟫, fun i _ ↦ abs_le.mp ((aIN _ _).trans
      (m1R (norm_nonneg _) hf1)), (hK'_op f).symm⟩
  choose T hTc hTd using hex
  refine isCompact_iff_totallyBounded_isComplete.mpr
    ⟨TotallyBounded.closure (Metric.totallyBounded_iff.mpr fun δ hδ ↦ ?_),
      isClosed_closure.isComplete⟩
  obtain ⟨k, hk⟩ := exists_nat_gt (2 / δ)
  have h1k : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) < δ / 2 :=
    (div_lt_iff₀ (by positivity)).mpr (by have := (div_lt_iff₀ hδ).mp hk; push_cast; linarith)
  obtain ⟨t, htf, htcov⟩ := Metric.totallyBounded_iff.mp
    ((hTc k).totallyBounded.subset subset_closure) (δ / 2) (half_pos hδ)
  refine ⟨t, htf, fun y ⟨f, hf, hfy⟩ ↦ ?_⟩
  obtain ⟨w, hwt, hdw⟩ := mem_iUnion₂.mp (htcov ⟨f, hf, rfl⟩); refine mem_iUnion₂.mpr ⟨w, hwt, ?_⟩
  rw [← hfy, Metric.mem_ball]
  have hd : dist (hsOp K f) (T k f) < δ / 2 := by
    rw [dist_eq_norm, ← sub_apply]
    exact ((hsOp K - T k).le_opNorm f).trans_lt
      ((m1R (norm_nonneg _) (by simpa using hf)).trans_lt ((hTd k).trans h1k))
  exact (dist_triangle _ (T k f) _).trans_lt (by linarith [Metric.mem_ball.mp hdw])

private lemma eq0_of_hsOp0 {K : H2} (h0 : hsOp K = 0) : K = 0 := by
  refine norm_eq_zero.mp (le_antisymm (lFA fun ε hε ↦ ?_) (norm_nonneg K))
  obtain ⟨m, u, v, K', hK'_ae, _, hdist⟩ := tensor_UI2 K ε hε
  have hint : ∀ i : Fin m, Integrable (fun z : UI2 ↦ K z * (u i z.1 * v i z.2)) volume := fun i ↦
    (Lp.memLp K).integrable_mul ((m2S
      (((lpM (u i)).comp_measurePreserving (measurePreserving_fst (μ := M1) (ν := M1))).mul
        ((lpM (v i)).comp_measurePreserving (measurePreserving_snd (μ := M1) (ν := M1))))).mpr
      ((mprod2 (Lp.memLp (u i)).integrable_sq (Lp.memLp (v i)).integrable_sq).congr
        (evF fun _ ↦ (mul_pow _ _ 2).symm)))
  have horth : ⟪K, K'⟫ = 0 := by
    have h1 : ⟪K, K'⟫ = ∑ i : Fin m, ⟪u i, hsOp K (v i)⟫ := by
      simp_rw [hs_inn, mul_assoc (K _)]
      rw [← iFS _ fun i _ ↦ hint i, L2.inner_def]
      exact iCA (hK'_ae.mono fun z hz ↦ by
        change K' z * K z = _; rw [hz, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ ↦ by ring)
    simp [h1, h0]
  have hle : ‖K‖ ^ 2 ≤ ‖K‖ * ε := by
    calc ‖K‖ ^ 2 = ⟪K, K - K'⟫ := by rw [← iNS, inner_sub_right, horth, sub_zero]
      _ ≤ ‖K‖ * ε := (real_inner_le_norm _ _).trans (mlL hdist.le (norm_nonneg K))
  by_cases hK0 : ‖K‖ = 0
  · linarith
  · have : 0 < ‖K‖ := lt_of_le_of_ne (norm_nonneg K) (Ne.symm hK0); nlinarith

private lemma ex_unit_eig {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (T : H →L[ℝ] H)
    (hsym : ∀ x y : H, ⟪T x, y⟫ = ⟪x, T y⟫) (hcomp : IsCompact (closure (T '' Metric.closedBall 0
      1))) (hne : T ≠ 0) :
    ∃ (φ : H) (lam : ℝ), ‖φ‖ = 1 ∧ |lam| = ‖T‖ ∧ T φ = lam • φ := by
  have hTpos : 0 < ‖T‖ := norm_pos_iff.mpr hne
  have hray : ⨆ x : {x : H // ‖x‖ ≤ 1}, |⟪T x.1, x.1⟫| = ‖T‖ := by
    have hne_b : Nonempty {x : H // ‖x‖ ≤ 1} := ⟨⟨0, by simp⟩⟩
    have hbdd : BddAbove (range fun x : {x : H // ‖x‖ ≤ 1} ↦ |⟪T x.1, x.1⟫|) :=
      ⟨‖T‖, by
        rintro _ ⟨x, rfl⟩
        calc |⟪T x.1, x.1⟫|
            ≤ ‖T x.1‖ * ‖x.1‖ := aIN _ _
        _ ≤ (‖T‖ * ‖x.1‖) * ‖x.1‖ := mlR (T.le_opNorm _) (norm_nonneg _)
        _ ≤ ‖T‖ * 1 * 1 := by
            have hx := x.2
            exact mul_le_mul (mlL hx (norm_nonneg T)) hx (norm_nonneg _) (mul_nonneg hTpos.le
              zero_le_one)
        _ = ‖T‖ := by ring⟩
    set M := ⨆ x : {x : H // ‖x‖ ≤ 1}, |⟪T x.1, x.1⟫|
    have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (le_ciSup hbdd ⟨0, by simp⟩)
    have hquad : ∀ z : H, |⟪T z, z⟫| ≤ M * ‖z‖ ^ 2 := by
      intro z
      by_cases hz : z = 0
      · simp [hz]
      · have hzp : 0 < ‖z‖ := norm_pos_iff.mpr hz
        let u : H := ‖z‖⁻¹ • z
        have hu1 : ‖u‖ ≤ 1 := by simp [u, norm_smul, inv_mul_cancel₀ hzp.ne']
        have h := le_ciSup hbdd ⟨u, hu1⟩
        simp only [u, map_smul, inner_smul_left, inner_smul_right, conj_trivial, abs_mul,
          abs_inv, abs_norm] at h
        have := mlR h (sq_nonneg ‖z‖)
        calc |⟪T z, z⟫| = ‖z‖⁻¹ * (‖z‖⁻¹ * |⟪T z, z⟫|) * ‖z‖ ^ 2 := by
              field_simp [hzp.ne']
          _ ≤ M * ‖z‖ ^ 2 := this
    refine le_antisymm (ciSup_le fun x ↦ by
      calc |⟪T x.1, x.1⟫| ≤ ‖T‖ * ‖x.1‖ * ‖x.1‖ :=
            (aIN _ _).trans (mlR (T.le_opNorm _) (norm_nonneg _))
        _ ≤ ‖T‖ := by
          exact (m1R (mul_nonneg hTpos.le (norm_nonneg _)) x.2).trans (m1R hTpos.le x.2)) ?_
    refine T.opNorm_le_bound hM0 fun x ↦ ?_
    by_cases hTx : T x = 0
    · rw [hTx, norm_zero]; positivity
    by_cases hx : x = 0
    · simp [hx]
    have hxp : 0 < ‖x‖ := norm_pos_iff.mpr hx; have hTxp : 0 < ‖T x‖ := norm_pos_iff.mpr hTx
    let u : H := ‖x‖⁻¹ • x
    let v : H := ‖T x‖⁻¹ • T x
    have hu1 : ‖u‖ = 1 := by simp [u, norm_smul, inv_mul_cancel₀ hxp.ne']
    have hv1 : ‖v‖ = 1 := by simp [v, norm_smul, inv_mul_cancel₀ hTxp.ne']
    have hpol : 4 * ⟪T u, v⟫ = ⟪T (u + v), u + v⟫ - ⟪T (u - v), u - v⟫ := by
      simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right]
      have h1 : ⟪T v, u⟫ = ⟪T u, v⟫ := by rw [hsym v u, real_inner_comm]
      linarith
    have hpar : ‖u + v‖ ^ 2 + ‖u - v‖ ^ 2 = 4 := by
      rw [norm_add_sq_real, norm_sub_sq_real, hu1, hv1]; ring
    have h4 : 4 * |⟪T u, v⟫| ≤ 4 * M := by
      calc 4 * |⟪T u, v⟫| = |4 * ⟪T u, v⟫| := by rw [abs_mul]; norm_num
        _ ≤ |⟪T (u + v), u + v⟫| + |⟪T (u - v), u - v⟫| := by rw [hpol]; exact abs_sub _ _
        _ ≤ M * ‖u + v‖ ^ 2 + M * ‖u - v‖ ^ 2 := add_le_add (hquad _) (hquad _)
        _ = 4 * M := by rw [← mul_add, hpar, mul_comm]
    have huv : ⟪T u, v⟫ = ‖T x‖ / ‖x‖ := by
      simp only [u, v, map_smul, inner_smul_left, inner_smul_right, conj_trivial, iNS]
      field_simp [hxp.ne', hTxp.ne']
    have hle : ‖T x‖ / ‖x‖ ≤ M := by
      have : |⟪T u, v⟫| ≤ M := by linarith
      rwa [huv, abs_of_pos (div_pos hTxp hxp)] at this
    exact (div_le_iff₀ hxp).mp hle
  have hex_seq : ∀ n : ℕ, ∃ x : H, ‖x‖ ≤ 1 ∧ ‖T‖ - 1 / ((n + 1 : ℕ) : ℝ) < |⟪T x, x⟫| := by
    intro n
    have hlt : ‖T‖ - 1 / ((n + 1 : ℕ) : ℝ) < ⨆ x : {x : H // ‖x‖ ≤ 1}, |⟪T x.1, x.1⟫| := by
      rw [hray]; linarith [show (0 : ℝ) < 1 / ((n + 1 : ℕ) : ℝ) by positivity]
    have : Nonempty {x : H // ‖x‖ ≤ 1} := ⟨⟨0, by simp⟩⟩
    obtain ⟨⟨x, hx⟩, hgt⟩ := exists_lt_of_lt_ciSup hlt; exact ⟨x, hx, hgt⟩
  choose x hx1 hx_gt using hex_seq
  have hlim_abs : Tendsto (fun n ↦ |⟪T (x n), x n⟫|) atTop (𝓝 ‖T‖) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa [one_div] using (tendsto_const_nhds (x := ‖T‖)).sub t1D)
      tendsto_const_nhds (evF fun n ↦ (hx_gt n).le)
      (evF fun n ↦ by
        calc |⟪T (x n), x n⟫| ≤ ‖T‖ * ‖x n‖ * ‖x n‖ :=
              (aIN _ _).trans (mlR (T.le_opNorm _) (norm_nonneg _))
          _ ≤ ‖T‖ := (m1R (mul_nonneg hTpos.le (norm_nonneg _)) (hx1 n)).trans (m1R hTpos.le (hx1
            n)))
  obtain ⟨lam, _, ρ₁, hρ₁, hlam_t⟩ := isCompact_Icc.tendsto_subseq
    (x := fun n ↦ ⟪T (x n), x n⟫) fun n ↦ abs_le.mp (by
      calc |⟪T (x n), x n⟫| ≤ ‖T‖ * ‖x n‖ * ‖x n‖ :=
            (aIN _ _).trans (mlR (T.le_opNorm _) (norm_nonneg _))
        _ ≤ ‖T‖ := (m1R (mul_nonneg hTpos.le (norm_nonneg _)) (hx1 n)).trans (m1R hTpos.le (hx1 n)))
  have hlam_abs : |lam| = ‖T‖ :=
    tNU hlam_t.abs (hlim_abs.comp hρ₁.tendsto_atTop)
  have hlam_ne : lam ≠ 0 := fun h0 ↦ hTpos.ne' (by
    rw [h0, abs_zero] at hlam_abs; exact hlam_abs.symm)
  have hKball : IsCompact (closure (T '' Metric.closedBall (0 : H) 1)) :=
    hcomp
  obtain ⟨w, _, ρ₂, hρ₂, hw_t⟩ := hKball.tendsto_subseq (x := fun n ↦ T (x (ρ₁ n)))
    fun n ↦ subset_closure ⟨x (ρ₁ n), by simpa using hx1 (ρ₁ n), rfl⟩
  let y (n : ℕ) : H := x (ρ₁ (ρ₂ n))
  have hres0 : Tendsto (fun n ↦ ‖T (y n) - lam • y n‖ ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ sq_nonneg _) (fun n ↦ ?_)
      (show Tendsto (fun n ↦ 2 * lam ^ 2 - 2 * lam * ⟪T (y n), y n⟫) atTop (𝓝 0) by
        have ht := (hlam_t.comp hρ₂.tendsto_atTop).const_mul (2 * lam)
        have heq_lim : 2 * lam ^ 2 - 2 * lam * lam = 0 := by ring
        rw [← heq_lim]
        exact (tendsto_const_nhds (x := 2 * lam ^ 2)).sub
          (show Tendsto (fun n ↦ 2 * lam * ⟪T (y n), y n⟫) atTop (𝓝 (2 * lam * lam)) from ht))
    rw [norm_sub_sq_real, norm_smul, rnA, inner_smul_right]
    have h1 : ‖T (y n)‖ ^ 2 ≤ lam ^ 2 := by
      rw [← sq_abs lam, hlam_abs]
      calc ‖T (y n)‖ ^ 2 ≤ (‖T‖ * ‖y n‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm _) 2
        _ ≤ ‖T‖ ^ 2 := by
          have hy1 : ‖y n‖ ≤ 1 := hx1 (ρ₁ (ρ₂ n))
          have hsq1 : ‖y n‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (y n)]
          rw [mul_pow]; exact m1R (sq_nonneg ‖T‖) hsq1
    have h2 : |lam| ^ 2 * ‖y n‖ ^ 2 ≤ lam ^ 2 := by
      have hsq1 : ‖y n‖ ^ 2 ≤ 1 := by nlinarith [hx1 (ρ₁ (ρ₂ n)), norm_nonneg (y n)]
      rw [sq_abs]; exact m1R (sq_nonneg lam) hsq1
    nlinarith
  have hres : Tendsto (fun n ↦ T (y n) - lam • y n) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr (by
      simpa [Real.sqrt_sq_eq_abs] using hres0.sqrt)
  have hy_t : Tendsto y atTop (𝓝 (lam⁻¹ • w)) := by
    have h := ((hw_t.sub hres).const_smul lam⁻¹); simp only [sub_zero] at h
    exact h.congr fun n ↦ by change lam⁻¹ • (T (y n) - (T (y n) - lam • y n)) = y n; rw
      [sub_sub_cancel, inv_smul_smul₀ hlam_ne]
  have hTw : T (lam⁻¹ • w) = lam • (lam⁻¹ • w) := by
    have h1 : Tendsto (fun n ↦ T (y n)) atTop (𝓝 (T (lam⁻¹ • w))) :=
      T.continuous.continuousAt.tendsto.comp hy_t
    have h2 : Tendsto (fun n ↦ T (y n)) atTop (𝓝 w) := hw_t; rw [tNU h1 h2, smul_inv_smul₀ hlam_ne]
  have hnorm1 : ‖lam⁻¹ • w‖ = 1 := by
    have hle1 : ‖lam⁻¹ • w‖ ≤ 1 :=
      le_of_tendsto' hy_t.norm fun n ↦ hx1 (ρ₁ (ρ₂ n))
    have hge1 : 1 ≤ ‖lam⁻¹ • w‖ := by
      have h := congr_arg (fun z : H ↦ ‖z‖) hTw; rw [norm_smul, rnA, hlam_abs] at h
      have h' : ‖T‖ * ‖lam⁻¹ • w‖ = ‖w‖ := by
        have h1 : ‖T (lam⁻¹ • w)‖ = ‖T‖ * ‖lam⁻¹ • w‖ := by rw [hTw, norm_smul, rnA, hlam_abs]
        have h2 : ‖T (lam⁻¹ • w)‖ = ‖w‖ := by rw [hTw, smul_inv_smul₀ hlam_ne]
        exact h1.symm.trans h2
      have hin_lim : Tendsto (fun n ↦ ⟪T (y n), y n⟫) atTop
          (𝓝 ⟪T (lam⁻¹ • w), lam⁻¹ • w⟫) :=
        Filter.Tendsto.inner (T.continuous.continuousAt.tendsto.comp hy_t) hy_t
      have heq_in : ⟪T (lam⁻¹ • w), lam⁻¹ • w⟫ = lam :=
        tNU hin_lim (hlam_t.comp hρ₂.tendsto_atTop)
      rw [hTw, inner_smul_left, conj_trivial, iNS] at heq_in
      have hsq1 : ‖lam⁻¹ • w‖ ^ 2 = 1 := mul_left_cancel₀ hlam_ne (by linarith)
      nlinarith [norm_nonneg (lam⁻¹ • w)]
    exact le_antisymm hle1 hge1
  exact ⟨lam⁻¹ • w, lam, hnorm1, hlam_abs, hTw⟩

/-- Rank-one symmetric tensor `tensL2 φ ∈ L^2(UI2)` given by `(s, t) ↦ φ s * φ t`. -/
private noncomputable def tensL2 (φ : H1) : H2 :=
  have := prob_1
  have hmem : MemLp (fun z : UI2 ↦ φ z.1 * φ z.2) 2 volume :=
    (m2S (((lpM φ).comp_measurePreserving (measurePreserving_fst (μ := M1) (ν := M1))).mul
      ((lpM φ).comp_measurePreserving (measurePreserving_snd (μ := M1) (ν := M1))))).mpr
      ((mprod2 (Lp.memLp φ).integrable_sq (Lp.memLp φ).integrable_sq).congr
        (evF fun _ ↦ (mul_pow _ _ 2).symm))
  hmem.toLp _

private lemma t2_coe (φ : H1) :
    ∀ᵐ z : UI2 ∂volume, (tensL2 φ) z = φ z.1 * φ z.2 := by
  unfold tensL2; exact MemLp.coeFn_toLp _

private lemma t2_inn (φ ψ : H1) :
    ⟪tensL2 φ, tensL2 ψ⟫ = ⟪φ, ψ⟫ ^ 2 := by
  have := prob_1; rw [L2.inner_def]
  have hcongr : ∫ z : UI2, ⟪(tensL2 φ) z, (tensL2 ψ) z⟫ =
      ∫ z : UI2, (φ z.1 * ψ z.1) * (φ z.2 * ψ z.2) := by
    refine iCA ?_
    filter_upwards [t2_coe φ, t2_coe ψ] with z h1 h2
    simp only [RCLike.inner_apply, conj_trivial]
    change (tensL2 ψ) z * (tensL2 φ) z = _; rw [h1, h2]; ring
  rw [hcongr, integral_mul_prod_UI2 (fun s ↦ φ s * ψ s) (fun t ↦ φ t * ψ t), L2.inner_def]
  simp only [RCLike.inner_apply, conj_trivial, sq, mul_comm (φ _)]

private lemma hs_t2 (φ f : H1) :
    hsOp (tensL2 φ) f = ⟪φ, f⟫ • φ := by
  refine ext_inner_left ℝ fun g ↦ ?_
  rw [hs_inn, inner_smul_right]; have := prob_1
  have hcongr : ∫ z : UI2, (tensL2 φ) z * g z.1 * f z.2 =
      ∫ z : UI2, (g z.1 * φ z.1) * (φ z.2 * f z.2) := by
    refine iCA ?_
    filter_upwards [t2_coe φ] with z h1
    rw [h1]; ring
  rw [hcongr, integral_mul_prod_UI2 (fun s ↦ g s * φ s) (fun t ↦ φ t * f t),
    L2.inner_def, L2.inner_def]
  have h1 : (∫ s : UI, g s * φ s) = ∫ s : UI, ⟪g s, φ s⟫ := iCA (evF fun s ↦ by simp [mul_comm])
  have h2 : (∫ t : UI, φ t * f t) = ∫ t : UI, ⟪φ t, f t⟫ := iCA (evF fun t ↦ by simp [mul_comm])
  rw [h1, h2]; ring

private lemma inn_t2 (K : H2) (φ : H1) :
    ⟪K, tensL2 φ⟫ = ⟪φ, hsOp K φ⟫ := by
  rw [hs_inn, L2.inner_def]; refine iCA ?_
  filter_upwards [t2_coe φ] with z h1
  simp only [RCLike.inner_apply, conj_trivial]; change (tensL2 φ) z * K z = _; rw [h1]; ring

/-- **Odd-path Hilbert-Schmidt approximation theorem**: for every symmetric measurable kernel
`K : UI2 → ℝ` with `∫ (K z)^2 < ∞`, `K` lies in the `L^2(UI2)`-closure of the real linear span of
its odd iterated convolution kernels `{iterK K (2 * k + 1) : k ≥ 1}` (degrees `3, 5, 7, ...`). -/
private lemma hs_itK {K : UI2 → ℝ} (hKm : Measurable K)
    (hKi : Integrable (fun z : UI2 ↦ (K z) ^ 2) volume) (d : ℕ) (hd : 1 ≤ d)
    (f : H1) :
    hsOp ((memLp_two_sq (iterKernel_msq hKm hKi d hd).1
      (iterKernel_msq hKm hKi d hd).2).toLp (iterK K d)) f =
      ((hsOp ((memLp_two_sq hKm hKi).toLp K)) ^ d) f := by
  let KL : H2 := (memLp_two_sq hKm hKi).toLp K
  let iterL (m : ℕ) (hm : 1 ≤ m) : H2 :=
    (memLp_two_sq (iterKernel_msq hKm hKi m hm).1 (iterKernel_msq hKm hKi m hm).2).toLp (iterK K m)
  change hsOp (iterL d hd) f = ((hsOp KL) ^ d) f; revert f
  induction d, hd using Nat.le_induction with
  | base => intro f; simp [iterL, KL, iterK]
  | succ d hd ih =>
    intro f; refine ext_inner_left ℝ fun g ↦ ?_
    rw [pow_succ, show (hsOp KL ^ d * hsOp KL) f = (hsOp KL ^ d) (hsOp KL f) from rfl, ← ih (hsOp KL
      f), hs_inn,
      hs_inn (iterL d hd)]
    have hd_m := (iterKernel_msq hKm hKi d hd).1; have hd_i := (iterKernel_msq hKm hKi d hd).2
    have hdef : ∀ z : UI2, iterK K (d + 1) z =
        ∫ r : UI, iterK K d (z.1, r) * K (r, z.2) := by
      intro z
      have heq : d + 1 = (d - 1) + 2 := by omega
      have hsub : (d - 1) + 1 = d := by omega
      conv_lhs => rw [heq]; simp [iterK, hsub]
    have hlhs : ∫ z : UI2, (iterL (d + 1) (by omega)) z * g z.1 * f z.2 =
        ∫ z : UI2, (∫ r : UI, iterK K d (z.1, r) * K (r, z.2) * g z.1 * f z.2) := by
      refine iCA ?_
      have hm_d1 := memLp_two_sq
        (iterKernel_msq hKm hKi (d + 1) (by omega)).1
        (iterKernel_msq hKm hKi (d + 1) (by omega)).2
      filter_upwards [hm_d1.coeFn_toLp] with z hz
      change (iterL (d + 1) (by omega)) z * g z.1 * f z.2 = _; rw [hz, hdef z, ← iMC, ← iMC]
    have htriple : Integrable
        (fun p : UI2 × UI ↦ iterK K d (p.1.1, p.2) * K (p.2, p.1.2) * g p.1.1 * f p.1.2)
        volume := by
      have h1 : MemLp (fun p : UI2 × UI ↦ iterK K d (p.1.1, p.2) * f p.1.2) 2 volume := by
        have hmp : MeasurePreserving (fun p : UI2 × UI ↦ ((p.1.1, p.2), p.1.2))
            volume volume :=
          ⟨(((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk
            (measurable_snd.comp measurable_fst)), by
            have hpa := MeasureTheory.measurePreserving_prodAssoc (μa := M1)
              (μb := M1) (μc := M1)
            have hmid : MeasurePreserving (Prod.map (id : UI → UI) (Prod.swap : UI × UI → UI × UI))
                volume volume := (MeasurePreserving.id M1).prod
                mp_swap2
            exact (((hpa.symm).comp hmid).comp hpa).map_eq⟩
        have haesm : AEStronglyMeasurable
            (fun p : UI2 × UI ↦ iterK K d (p.1.1, p.2) * f p.1.2) volume :=
          (hd_m.comp (measurable_fst.comp hmp.measurable)).aestronglyMeasurable.mul
            ((lpM f).comp_measurePreserving ((measurePreserving_snd (μ := M2) (ν := M1)).comp hmp))
        refine (m2S haesm).mpr ?_
        have hsqp : Integrable (fun q : UI2 × UI ↦ (iterK K d q.1 * f q.2) ^ 2) volume :=
          (hd_i.mul_prod (Lp.memLp f).integrable_sq).congr (evF fun _ ↦ (mul_pow _ _ 2).symm)
        exact int_mp hsqp hmp
      have h2 : MemLp (fun p : UI2 × UI ↦ K (p.2, p.1.2) * g p.1.1) 2 volume := by
        have hmp : MeasurePreserving (fun p : UI2 × UI ↦ ((p.2, p.1.2), p.1.1))
            volume volume :=
          ⟨((measurable_snd.prodMk (measurable_snd.comp measurable_fst)).prodMk
            (measurable_fst.comp measurable_fst)), by
            have hpa := MeasureTheory.measurePreserving_prodAssoc (μa := M1)
              (μb := M1) (μc := M1)
            have hsw1 : MeasurePreserving (Prod.swap : UI × UI2 → UI2 × UI) volume volume :=
              Measure.measurePreserving_swap
            have hsw2 : MeasurePreserving (Prod.map (Prod.swap : UI × UI → UI × UI) (id : UI → UI))
                volume volume := mp_swap2.prod
                (MeasurePreserving.id M1)
            exact ((hsw2.comp hsw1).comp hpa).map_eq⟩
        have haesm : AEStronglyMeasurable
            (fun p : UI2 × UI ↦ K (p.2, p.1.2) * g p.1.1) volume :=
          (hKm.comp (measurable_fst.comp hmp.measurable)).aestronglyMeasurable.mul
            ((lpM g).comp_measurePreserving ((measurePreserving_snd (μ := M2) (ν := M1)).comp hmp))
        refine (m2S haesm).mpr ?_
        have hsqp : Integrable (fun q : UI2 × UI ↦ (K q.1 * g q.2) ^ 2) volume :=
          (hKi.mul_prod (Lp.memLp g).integrable_sq).congr (evF fun _ ↦ (mul_pow _ _ 2).symm)
        exact int_mp hsqp hmp
      exact (h1.integrable_mul h2).congr
        (evF fun p ↦ by dsimp only [Pi.mul_apply]; ring)
    have hrhs : ∫ z : UI2, (iterL d hd) z * g z.1 * (hsOp KL f) z.2 =
        ∫ r : UI, (∫ s : UI, iterK K d (s, r) * g s) * (∫ t : UI, K (r, t) * f t) := by
      have h1 : Integrable (fun z : UI2 ↦ (iterL d hd) z * g z.1 * (hsOp KL f) z.2) volume := by
        have hgm : MemLp (fun z : UI2 ↦ g z.1 * (hsOp KL f) z.2) 2 volume :=
          (m2S (((lpM g).comp_measurePreserving (measurePreserving_fst (μ := M1) (ν := M1))).mul
            ((lpM (hsOp KL f)).comp_measurePreserving (measurePreserving_snd (μ := M1)
                (ν := M1))))).mpr
            ((mprod2 (Lp.memLp g).integrable_sq (Lp.memLp (hsOp KL f)).integrable_sq).congr
              (evF fun z ↦ (mul_pow _ _ 2).symm))
        exact ((Lp.memLp (iterL d hd)).integrable_mul hgm).congr
          (evF fun z ↦ (mul_assoc _ _ _).symm)
      have hps : (∫ z : UI2, (iterL d hd) z * g z.1 * (hsOp KL f) z.2) =
          ∫ r : UI, ∫ s : UI, (iterL d hd) (s, r) * g s * (hsOp KL f) r :=
        integral_prod_symm (fun z : UI × UI ↦ (iterL d hd) z * g z.1 * (hsOp KL f) z.2) h1
      rw [hps]
      have hcoeK : ∀ᵐ r : UI ∂volume, ∀ᵐ t : UI ∂volume, KL (r, t) = K (r, t) :=
        Measure.ae_ae_of_ae_prod (memLp_two_sq hKm hKi).coeFn_toLp
      have hcoeI : ∀ᵐ r : UI ∂volume, ∀ᵐ s : UI ∂volume,
          (iterL d hd) (s, r) = iterK K d (s, r) :=
        Measure.ae_ae_of_ae_prod (mp_swap2.quasiMeasurePreserving.ae (MemLp.coeFn_toLp _))
      refine iCA ?_
      filter_upwards [hs_ae KL f, hcoeK, hcoeI] with r hhs hkr hir
      calc ∫ s : UI, (iterL d hd) (s, r) * g s * (hsOp KL f) r
          = (∫ s : UI, (iterL d hd) (s, r) * g s) * (hsOp KL f) r := iMC _ _
        _ = (∫ s : UI, iterK K d (s, r) * g s) * (∫ t : UI, K (r, t) * f t) := by
            congr 1
            · exact iCA (hir.mono fun s hs ↦ by dsimp only; rw [hs])
            · rw [show (hsOp KL f) r = _ from hhs]
              exact iCA (hkr.mono fun t ht ↦ by change KL (r, t) * f t = _; rw [ht])
    rw [hlhs, show (∫ z : UI2, ∫ r : UI, iterK K d (z.1, r) * K (r, z.2) * g z.1 * f z.2) =
        ∫ r : UI, ∫ z : UI2, iterK K d (z.1, r) * K (r, z.2) * g z.1 * f z.2 from
        integral_integral_swap htriple, hrhs]
    refine iCA ?_
    filter_upwards [hd_i.prod_left_ae, hKi.prod_right_ae] with r hri hki
    have hi1 : Integrable (fun s : UI ↦ iterK K d (s, r) * g s) volume :=
      (memLp_two_sq (hd_m.comp (measurable_id.prodMk measurable_const))
        hri).integrable_mul (Lp.memLp g)
    have hi2 : Integrable (fun t : UI ↦ K (r, t) * f t) volume :=
      (memLp_two_sq (hKm.comp (measurable_const.prodMk measurable_id))
        hki).integrable_mul (Lp.memLp f)
    calc ∫ z : UI2, iterK K d (z.1, r) * K (r, z.2) * g z.1 * f z.2
        = ∫ z : UI2, (iterK K d (z.1, r) * g z.1) * (K (r, z.2) * f z.2) :=
          iCA (evF fun _ ↦ by ring)
      _ = _ := integral_mul_prod_UI2 (fun s ↦ iterK K d (s, r) * g s) (fun t ↦ K (r, t) * f t)

private lemma sym_mem_odd {K : UI2 → ℝ} (hKm : Measurable K)
    (hsym : ∀ z : UI2, K (z.2, z.1) = K z)
    (hKi : Integrable (fun z : UI2 ↦ (K z) ^ 2) volume) :
    let KL : H2 := (memLp_two_sq hKm hKi).toLp K
    let iterL (d : ℕ) (hd : 1 ≤ d) : H2 :=
      (memLp_two_sq (iterKernel_msq hKm hKi d hd).1
        (iterKernel_msq hKm hKi d hd).2).toLp (iterK K d)
    ∀ ε : ℝ, 0 < ε → ∃ (M : ℕ) (coeff : ℕ → ℝ),
      ‖(∑ k ∈ Finset.Icc 1 M, coeff k • iterL (2 * k + 1) (by omega)) - KL‖ < ε := by
  have := prob_1; have := prob_2; intro KL iterL
  have hKL_sym : ∀ᵐ z : UI2 ∂volume, KL (z.2, z.1) = KL z := by
    have h1 := (memLp_two_sq hKm hKi).coeFn_toLp; have h2 := mp_swap2.quasiMeasurePreserving.ae h1
    filter_upwards [h1, h2] with z hz1 hz2
    change KL (Prod.swap z) = KL z; rw [hz1, hz2]; exact hsym z
  have hhs_iter : ∀ (d : ℕ) (hd : 1 ≤ d) (f : H1),
      hsOp (iterL d hd) f = ((hsOp KL) ^ d) f := hs_itK hKm hKi
  let T : H1 →L[ℝ] H1 := hsOp KL
  have hT_sym : ∀ x y, ⟪T x, y⟫ = ⟪x, T y⟫ := hs_sym hKL_sym
  classical
  let peel (Kn : H2) : H1 × ℝ :=
    if h : (∀ x y, ⟪hsOp Kn x, y⟫ = ⟪x, hsOp Kn y⟫) ∧ hsOp Kn ≠ 0 then
      let ex := ex_unit_eig (hsOp Kn) h.1 (compact_hsOp Kn) h.2
      (ex.choose, ex.choose_spec.choose)
    else (0, 0)
  let Krem : ℕ → H2 := fun n ↦
    Nat.rec KL (fun _ prev ↦ prev - (peel prev).2 • tensL2 (peel prev).1) n
  let φ (n : ℕ) : H1 := (peel (Krem n)).1
  let lam (n : ℕ) : ℝ := (peel (Krem n)).2
  have hsm_hs : ∀ (c : ℝ) (M : H2), hsOp (c • M) = c • hsOp M := fun c M ↦ by
    ext1 f; refine ext_inner_left ℝ fun g ↦ ?_
    rw [smul_apply, inner_smul_right, hs_inn, hs_inn, ← iCM]; refine iCA ?_
    filter_upwards [Lp.coeFn_smul c M] with z hz
    rw [hz, Pi.smul_apply, smul_eq_mul]; ring
  have hKrem_sym : ∀ n x y, ⟪hsOp (Krem n) x, y⟫ = ⟪x, hsOp (Krem n) y⟫ := by
    intro n; induction n with
    | zero => exact hT_sym
    | succ j ih =>
      intro x y; change ⟪hsOp (Krem j - lam j • tensL2 (φ j)) x, y⟫ = _
      rw [hsOp_sub, hsm_hs, sub_apply, smul_apply,
        hs_t2, inner_sub_left, inner_smul_left, conj_trivial, ih,
        sub_apply, smul_apply, hs_t2,
        inner_sub_right, inner_smul_right]
      rw [inner_smul_left, inner_smul_right, conj_trivial, real_inner_comm (φ j) x]; ring
  have hpeelP : ∀ n : ℕ,
      |lam n| = ‖hsOp (Krem n)‖ ∧
      (lam n ≠ 0 → ‖φ n‖ = 1) ∧
      (lam n = 0 → φ n = 0) ∧
      hsOp (Krem n) (φ n) = lam n • φ n := by
    intro n
    by_cases hne : hsOp (Krem n) ≠ 0
    · have hcond : (∀ x y, ⟪hsOp (Krem n) x, y⟫ = ⟪x, hsOp (Krem n) y⟫) ∧ hsOp (Krem n) ≠ 0 :=
        ⟨hKrem_sym n, hne⟩
      have hspec := (ex_unit_eig (hsOp (Krem n)) hcond.1
        (compact_hsOp (Krem n)) hcond.2).choose_spec.choose_spec
      have hφ : φ n = (ex_unit_eig (hsOp (Krem n)) hcond.1
          (compact_hsOp (Krem n)) hcond.2).choose := by
        dsimp only [φ, peel]; rw [dif_pos hcond]
      have hl : lam n = (ex_unit_eig (hsOp (Krem n)) hcond.1
          (compact_hsOp (Krem n)) hcond.2).choose_spec.choose := by
        dsimp only [lam, peel]; rw [dif_pos hcond]
      rw [hφ, hl]; refine ⟨hspec.2.1, fun _ ↦ hspec.1, fun h0 ↦ ?_, hspec.2.2⟩
      exfalso; apply hne; rw [← norm_eq_zero, ← hspec.2.1, h0, abs_zero]
    · have h0 : hsOp (Krem n) = 0 := not_not.mp hne
      have hcond : ¬ ((∀ x y, ⟪hsOp (Krem n) x, y⟫ = ⟪x, hsOp (Krem n) y⟫) ∧
          hsOp (Krem n) ≠ 0) := fun h ↦ h.2 h0
      have hφ : φ n = 0 := by dsimp only [φ, peel]; rw [dif_neg hcond]
      have hl : lam n = 0 := by dsimp only [lam, peel]; rw [dif_neg hcond]
      simp [hφ, hl, h0]
  have hKrem_eq : ∀ n, Krem n = KL - ∑ j ∈ Finset.range n, lam j • tensL2 (φ j) := by
    intro n; induction n with
    | zero => simp [Krem]
    | succ m ih =>
      change Krem m - lam m • tensL2 (φ m) = _; rw [ih, Finset.sum_range_succ, sub_sub]
  have horthC : ∀ n : ℕ,
      (∀ i < n, hsOp (Krem n) (φ i) = 0) ∧
      (∀ i < n, ∀ j < n, i ≠ j → ⟪φ i, φ j⟫ = 0) := by
    intro n; induction n with
    | zero => simp
    | succ m ih =>
      obtain ⟨hkill, horth⟩ := ih
      have horth_m : ∀ i < m, ⟪φ i, φ m⟫ = 0 := by
        intro i hi
        by_cases hlm : lam m = 0
        · rw [(hpeelP m).2.2.1 hlm, inner_zero_right]
        · have h1 : lam m * ⟪φ i, φ m⟫ = 0 := by
            calc lam m * ⟪φ i, φ m⟫ = ⟪φ i, lam m • φ m⟫ := (inner_smul_right _ _ _).symm
              _ = ⟪φ i, hsOp (Krem m) (φ m)⟫ := by rw [(hpeelP m).2.2.2]
              _ = ⟪hsOp (Krem m) (φ i), φ m⟫ := (hKrem_sym m _ _).symm
              _ = 0 := by rw [hkill i hi, inner_zero_left]
          exact (mul_eq_zero.mp h1).resolve_left hlm
      refine ⟨?_, ?_⟩
      · intro i hi; change hsOp (Krem m - lam m • tensL2 (φ m)) (φ i) = 0
        rw [hsOp_sub, hsm_hs, sub_apply, smul_apply, hs_t2]
        rcases eq_or_lt_of_le (by omega : i ≤ m) with rfl | hlt
        · rw [(hpeelP i).2.2.2]
          by_cases hli : lam i = 0
          · simp [hli]
          · rw [iNS, (hpeelP i).2.1 hli, one_pow, one_smul, sub_self]
        · rw [hkill i hlt, real_inner_comm, horth_m i hlt, zero_smul, smul_zero, sub_self]
      · intro i hi j hj hne; rcases eq_or_lt_of_le (by omega : j ≤ m) with rfl | hjl
        · exact horth_m i (by omega)
        · rcases eq_or_lt_of_le (by omega : i ≤ m) with rfl | hil
          · rw [real_inner_comm]; exact horth_m j hjl
          · exact horth i hil j hjl hne
  have hT_eig : ∀ i : ℕ, T (φ i) = lam i • φ i := by
    intro i; have h := (hpeelP i).2.2.2; rw [hKrem_eq i, hsOp_sub] at h
    have hsum0 : hsOp (∑ j ∈ Finset.range i, lam j • tensL2 (φ j)) (φ i) = 0 := by
      have : ∀ S : Finset ℕ, (∀ j ∈ S, j < i) →
          hsOp (∑ j ∈ S, lam j • tensL2 (φ j)) (φ i) = 0 := by
        intro S; classical
        refine Finset.induction_on S (by
          intro _
          have : hsOp 0 = 0 := by have := hsOp_sub 0 0; simpa using this
          simp [this]) fun j S hj ihS hlt ↦ ?_
        have hadd : ∀ A B, hsOp (A + B) = hsOp A + hsOp B := fun A B ↦ by
          have := hsOp_sub (A + B) B; rw [add_sub_cancel_right] at this
          exact (eq_sub_iff_add_eq.mp this).symm
        rw [Finset.sum_insert hj, hadd, hsm_hs, add_apply, smul_apply, hs_t2,
          (horthC (i + 1)).2 j (by have := hlt j (Finset.mem_insert_self j S); omega)
            i (by omega) (hlt j (Finset.mem_insert_self j S)).ne,
          zero_smul, smul_zero, zero_add,
          ihS fun r hr ↦ hlt r (Finset.mem_insert_of_mem hr)]
      exact this (Finset.range i) fun j hj ↦ Finset.mem_range.mp hj
    rw [sub_apply, hsum0, sub_zero] at h; exact h
  have hpyth_rem : ∀ n : ℕ, ‖Krem n‖ ^ 2 + ∑ j ∈ Finset.range n, (lam j) ^ 2 = ‖KL‖ ^ 2 := by
    intro n; induction n with
    | zero => simp [Krem]
    | succ m ih =>
      have hstep : ‖Krem (m + 1)‖ ^ 2 + (lam m) ^ 2 = ‖Krem m‖ ^ 2 := by
        change ‖Krem m - lam m • tensL2 (φ m)‖ ^ 2 + (lam m) ^ 2 = ‖Krem m‖ ^ 2
        by_cases hlm : lam m = 0
        · simp [hlm]
        · have hn1 : ‖φ m‖ = 1 := (hpeelP m).2.1 hlm
          have hnt : ‖tensL2 (φ m)‖ ^ 2 = 1 := by rw [← iNS, t2_inn, iNS, hn1]; norm_num
          have hin : ⟪Krem m, tensL2 (φ m)⟫ = lam m := by
            rw [inn_t2, (hpeelP m).2.2.2, inner_smul_right, iNS, hn1]; ring
          rw [norm_sub_sq_real, inner_smul_right, hin, norm_smul, rnA, mul_pow, sq_abs, hnt]; ring
      rw [Finset.sum_range_succ]; linarith
  have hlam_sum : Summable (fun j : ℕ ↦ (lam j) ^ 2) :=
    summable_of_sum_range_le (fun _ ↦ sq_nonneg _) fun n ↦ by
      exact (le_add_of_nonneg_left (sq_nonneg ‖Krem n‖)).trans_eq (hpyth_rem n)
  have hlam_zero : Tendsto lam atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (by
      simpa only [Real.sqrt_zero, Real.sqrt_sq_eq_abs, rnA] using hlam_sum.tendsto_atTop_zero.sqrt)
  have hseries_eq : ∀ (L : H2) (c : ℕ → ℝ),
      (∀ j, lam j = 0 → c j = 0) →
      Summable (fun j ↦ (c j) ^ 2) →
      (∀ j, lam j ≠ 0 → hsOp L (φ j) = c j • φ j) →
      (∀ f : H1, (∀ j, ⟪φ j, f⟫ = 0) → hsOp L f = 0) →
      Tendsto (fun N ↦ ∑ j ∈ Finset.range N, c j • tensL2 (φ j)) atTop (𝓝 L) ∧
        ‖L‖ ^ 2 = ∑' j : ℕ, (c j) ^ 2 := by
    intro L c hc0 hcs hLeig hLperp
    have hterm_norm : ∀ S : Finset ℕ,
        ‖∑ j ∈ S, c j • tensL2 (φ j)‖ ^ 2 = ∑ j ∈ S, (c j) ^ 2 := by
      intro S; classical
      refine Finset.induction_on S (by simp) fun i S hi ih ↦ ?_
      rw [Finset.sum_insert hi, Finset.sum_insert hi, norm_add_sq_real, ih]
      have horthS : ⟪c i • tensL2 (φ i), ∑ j ∈ S, c j • tensL2 (φ j)⟫ = 0 := by
        rw [inner_sum]; refine fSZ fun j hj ↦ ?_
        rw [inner_smul_left, inner_smul_right, conj_trivial, t2_inn]
        have hne : i ≠ j := fun h ↦ hi (h ▸ hj)
        rw [(horthC (max i j + 1)).2 i (by omega) j (by omega) hne]; simp
      have hni : ‖c i • tensL2 (φ i)‖ ^ 2 = (c i) ^ 2 := by
        by_cases hli : lam i = 0
        · simp [hc0 i hli]
        · rw [norm_smul, rnA, mul_pow, sq_abs, ← iNS, t2_inn, iNS, (hpeelP i).2.1 hli]; norm_num
      rw [horthS, hni]; ring
    have hcau : CauchySeq (fun N ↦ ∑ j ∈ Finset.range N, c j • tensL2 (φ j)) := by
      have hsc := hcs.hasSum.tendsto_sum_nat.cauchySeq; rw [mCS] at hsc ⊢; intro ε hε
      obtain ⟨N₀, hN₀⟩ := hsc (ε ^ 2) (sq_pos_of_pos hε); refine ⟨N₀, fun m hm n hn ↦ ?_⟩
      rw [dist_eq_norm]
      have hsq : ‖(∑ j ∈ Finset.range m, c j • tensL2 (φ j)) -
          (∑ j ∈ Finset.range n, c j • tensL2 (φ j))‖ ^ 2 =
          |(∑ j ∈ Finset.range m, (c j) ^ 2) - (∑ j ∈ Finset.range n, (c j) ^ 2)| := by
        rcases le_total m n with h | h
        · rw [← norm_neg, neg_sub, ← eq_sub_of_add_eq (Finset.sum_sdiff (Finset.range_mono h)),
            hterm_norm,
            abs_of_nonpos (sub_nonpos.mpr (Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.range_mono h) fun _ _ _ ↦ sq_nonneg _)),
            neg_sub, ← eq_sub_of_add_eq (Finset.sum_sdiff (f := fun j ↦ (c j) ^ 2)
              (Finset.range_mono h))]
        · rw [← eq_sub_of_add_eq (Finset.sum_sdiff (Finset.range_mono h)), hterm_norm,
            abs_of_nonneg (sub_nonneg.mpr (Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.range_mono h) fun _ _ _ ↦ sq_nonneg _)),
            ← eq_sub_of_add_eq (Finset.sum_sdiff (f := fun j ↦ (c j) ^ 2) (Finset.range_mono h))]
      have hlt : ‖(∑ j ∈ Finset.range m, c j • tensL2 (φ j)) -
          (∑ j ∈ Finset.range n, c j • tensL2 (φ j))‖ ^ 2 < ε ^ 2 := by
        rw [hsq]; simpa [Real.dist_eq] using hN₀ m hm n hn
      nlinarith [norm_nonneg ((∑ j ∈ Finset.range m, c j • tensL2 (φ j)) -
        (∑ j ∈ Finset.range n, c j • tensL2 (φ j)))]
    obtain ⟨S, hS⟩ := csC hcau
    have hadd_hs : ∀ A B, hsOp (A + B) = hsOp A + hsOp B := fun A B ↦
      (eq_sub_iff_add_eq.mp (by simpa using hsOp_sub (A + B) B)).symm
    have hsum_op : ∀ N f,
        hsOp (∑ j ∈ Finset.range N, c j • tensL2 (φ j)) f =
          ∑ j ∈ Finset.range N, (c j * ⟪φ j, f⟫) • φ j := by
      intro N f; induction N with
      | zero =>
        have : hsOp 0 = 0 := by simpa using hsOp_sub 0 0
        simp [this]
      | succ N' ihN =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ, hadd_hs, hsm_hs,
          add_apply, smul_apply, hs_t2, ihN,
          smul_smul]
    have hSop : ∀ f, Tendsto (fun N ↦ ∑ j ∈ Finset.range N, (c j * ⟪φ j, f⟫) • φ j) atTop
        (𝓝 (hsOp S f)) := by
      intro f
      refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero_norm (fun N ↦ ?_)
        (by simpa only [zero_mul] using (tendsto_iff_norm_sub_tendsto_zero.mp hS).mul_const ‖f‖))
      rw [norm_norm]
      change ‖(∑ j ∈ Finset.range N, (c j * ⟪φ j, f⟫) • φ j) - hsOp S f‖ ≤
        ‖(∑ j ∈ Finset.range N, c j • tensL2 (φ j)) - S‖ * ‖f‖
      rw [← hsum_op N f, ← sub_apply, ← hsOp_sub]
      exact (ContinuousLinearMap.le_opNorm _ f).trans (mlR (hs_nle _) (norm_nonneg f))
    have hLS0 : hsOp (L - S) = 0 := by
      ext1 f; change hsOp (L - S) f = 0
      let E : Submodule ℝ H1 := (Submodule.span ℝ (range φ)).topologicalClosure
      have hf_eq : f = E.starProjection f + Eᗮ.starProjection f :=
        (Submodule.starProjection_add_starProjection_orthogonal f).symm
      have hperp_kill : hsOp (L - S) (Eᗮ.starProjection f) = 0 := by
        have horth_f : ∀ j, ⟪φ j, Eᗮ.starProjection f⟫ = 0 := fun j ↦
          Submodule.inner_right_of_mem_orthogonal
            (Submodule.le_topologicalClosure _ (Submodule.subset_span (mem_range_self j)))
            (Submodule.starProjection_apply_mem Eᗮ f)
        have hS0 : hsOp S (Eᗮ.starProjection f) = 0 :=
          tNU (hSop _) (by
            simpa only [horth_f, mul_zero, zero_smul, Finset.sum_const_zero] using
              (tendsto_const_nhds (x := (0 : H1))))
        rw [hsOp_sub, sub_apply, hLperp _ horth_f, hS0, sub_self]
      have hspan_kill : ∀ j, hsOp (L - S) (φ j) = 0 := by
        intro j; rw [hsOp_sub, sub_apply]
        by_cases hlj : lam j = 0
        · simp [(hpeelP j).2.2.1 hlj]
        · have hSφ : hsOp S (φ j) = c j • φ j := by
            refine tNU (hSop (φ j)) (tendsto_const_nhds.congr' ?_)
            filter_upwards [eventually_ge_atTop (j + 1)] with N hN
            rw [fSS j]
            · rw [iNS, (hpeelP j).2.1 hlj, one_pow, mul_one]
            · intro i hi hne
              rw [(horthC N).2 i (Finset.mem_range.mp hi) j hN hne, mul_zero, zero_smul]
            · exact fun h ↦ (h (Finset.mem_range.mpr hN)).elim
          rw [hLeig j hlj, hSφ, sub_self]
      have hE_kill : ∀ v ∈ E, hsOp (L - S) v = 0 := by
        have hsub : E ≤ LinearMap.ker (hsOp (L - S)).toLinearMap := by
          refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
            (isClosed_singleton.preimage (hsOp (L - S)).continuous)
          rintro _ ⟨j, rfl⟩; exact hspan_kill j
        exact fun v hv ↦ hsub hv
      have h := congr_arg (hsOp (L - S)) hf_eq
      rw [map_add, hE_kill _ (Submodule.starProjection_apply_mem E f), hperp_kill, add_zero] at h
      exact h
    have hLS : L = S := sub_eq_zero.mp (eq0_of_hsOp0 hLS0); subst hLS; refine ⟨hS, ?_⟩
    have hn1 : Tendsto (fun N ↦ ‖∑ j ∈ Finset.range N, c j • tensL2 (φ j)‖ ^ 2) atTop
        (𝓝 (‖L‖ ^ 2)) := hS.norm.pow 2
    simp_rw [hterm_norm] at hn1
    exact tNU hn1 hcs.hasSum.tendsto_sum_nat
  have hT_perp : ∀ f : H1, (∀ j, ⟪φ j, f⟫ = 0) → T f = 0 := by
    intro f horth
    have heq : ∀ n, hsOp (Krem n) f = T f := by
      intro n; induction n with
      | zero => rfl
      | succ m ih =>
        change hsOp (Krem m - lam m • tensL2 (φ m)) f = T f
        rw [hsOp_sub, hsm_hs, sub_apply, smul_apply,
          hs_t2, horth m, zero_smul, smul_zero, sub_zero, ih]
    refine norm_eq_zero.mp (le_antisymm ?_ (norm_nonneg _))
    have hle : ∀ n, ‖T f‖ ≤ |lam n| * ‖f‖ := fun n ↦ by
      rw [← heq n, (hpeelP n).1]; exact (hsOp (Krem n)).le_opNorm f
    exact ge_of_tendsto' (by simpa only [abs_zero, zero_mul] using hlam_zero.abs.mul_const ‖f‖) hle
  set R : ℝ := ‖KL‖ + 1
  have hR_pos : 0 < R := by positivity
  have hlam_lt : ∀ j, |lam j| < R := fun j ↦ by
    have hsq : (lam j) ^ 2 ≤ ‖KL‖ ^ 2 := by
      have := hpyth_rem (j + 1)
      have hsingle : (lam j) ^ 2 ≤ ∑ i ∈ Finset.range (j + 1), (lam i) ^ 2 :=
        Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_self j))
      nlinarith [sq_nonneg ‖Krem (j + 1)‖]
    have hle : |lam j| ≤ ‖KL‖ := by
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (norm_nonneg KL)]; exact Real.sqrt_le_sqrt hsq
    dsimp only [R]; linarith
  let coeff (M k : ℕ) : ℝ :=
    ((Nat.choose M k : ℕ) : ℝ) * (-1 : ℝ) ^ (k - 1) / R ^ (2 * k)
  have hqpoly : ∀ (M : ℕ) (t : ℝ),
      (∑ k ∈ Finset.Icc 1 M, coeff M k * t ^ (2 * k + 1)) - t =
        -t * (1 - t ^ 2 / R ^ 2) ^ M := by
    intro M t; have hbin := add_pow (-(t ^ 2 / R ^ 2)) (1 : ℝ) M
    simp only [one_pow, mul_one] at hbin
    have h0 : Finset.range (M + 1) = insert 0 (Finset.Icc 1 M) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [h0, Finset.sum_insert (by simp)] at hbin
    simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one] at hbin
    have hsum_eq : ∑ k ∈ Finset.Icc 1 M, coeff M k * t ^ (2 * k + 1) =
        -t * ∑ k ∈ Finset.Icc 1 M, (-(t ^ 2 / R ^ 2)) ^ k * ((M.choose k : ℕ) : ℝ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hneg : (-1 : ℝ) ^ k = -((-1 : ℝ) ^ (k - 1)) := by
        conv_lhs => rw [← Nat.sub_add_cancel hk1]
        rw [pow_succ, mul_neg_one]
      dsimp only [coeff]
      rw [neg_eq_neg_one_mul (t ^ 2 / R ^ 2), mul_pow, div_pow, ← pow_mul, ← pow_mul, hneg,
        show t ^ (2 * k + 1) = t * t ^ (2 * k) by rw [pow_succ']]
      field_simp [hR_pos.ne']
    rw [hsum_eq, show 1 - t ^ 2 / R ^ 2 = -(t ^ 2 / R ^ 2) + 1 by ring, hbin]; ring
  let gM (M : ℕ) : H2 :=
    ∑ k ∈ Finset.Icc 1 M, coeff M k • iterL (2 * k + 1) (by omega)
  have hgM_norm : ∀ M : ℕ,
      ‖gM M - KL‖ ^ 2 = ∑' j : ℕ, (lam j) ^ 2 * (1 - (lam j) ^ 2 / R ^ 2) ^ (2 * M) := by
    intro M
    let cM (j : ℕ) : ℝ := -lam j * (1 - (lam j) ^ 2 / R ^ 2) ^ M
    have hr_bds : ∀ j, 0 ≤ 1 - (lam j) ^ 2 / R ^ 2 ∧ 1 - (lam j) ^ 2 / R ^ 2 ≤ 1 := fun j ↦ by
      refine ⟨?_, by linarith [show 0 ≤ (lam j) ^ 2 / R ^ 2 by positivity]⟩
      rw [sub_nonneg, div_le_one (sq_pos_of_pos hR_pos), ← sq_abs]
      exact (pow_lt_pow_left₀ (hlam_lt j) (abs_nonneg _) (by norm_num)).le
    have hcM_sq : ∀ j, (cM j) ^ 2 = (lam j) ^ 2 * (1 - (lam j) ^ 2 / R ^ 2) ^ (2 * M) :=
      fun j ↦ by dsimp only [cM]; rw [mul_pow, neg_sq, ← pow_mul, mul_comm M 2]
    have hcM_sum : Summable (fun j ↦ (cM j) ^ 2) :=
      Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
        (fun j ↦ by
          rw [hcM_sq j]
          exact m1R (sq_nonneg _) (pow_le_one₀ (hr_bds j).1 (hr_bds j).2)) hlam_sum
    have hpow_eig : ∀ (d : ℕ) j, (T ^ d) (φ j) = (lam j) ^ d • φ j := by
      intro d j; induction d with
      | zero => simp
      | succ d' ihd =>
        rw [pow_succ', show (T * T ^ d') (φ j) = T ((T ^ d') (φ j)) from rfl, ihd, map_smul, hT_eig
          j, smul_smul, ← pow_succ]
    have hadd_hs : ∀ A B, hsOp (A + B) = hsOp A + hsOp B := fun A B ↦
      (eq_sub_iff_add_eq.mp (by simpa using hsOp_sub (A + B) B)).symm
    have hgM_op : ∀ f, hsOp (gM M) f =
        ∑ k ∈ Finset.Icc 1 M, coeff M k • (T ^ (2 * k + 1)) f := by
      intro f; dsimp only [gM]
      have : ∀ S : Finset ℕ,
          hsOp (∑ k ∈ S, coeff M k • iterL (2 * k + 1) (by omega)) f =
            ∑ k ∈ S, coeff M k • (T ^ (2 * k + 1)) f := fun S ↦
        Finset.induction_on S (by
          have h0 : hsOp 0 = 0 := by simpa using hsOp_sub 0 0
          simp [h0]) fun k S hk ihS ↦ by
          rw [Finset.sum_insert hk, Finset.sum_insert hk, hadd_hs, hsm_hs,
            add_apply, smul_apply, hhs_iter (2 * k + 1) (by omega), ihS]
      exact this _
    refine (hseries_eq (gM M - KL) cM (fun j h0 ↦ by simp [cM, h0]) hcM_sum ?_ ?_).2.trans
      (tsum_congr hcM_sq)
    · intro j _; rw [hsOp_sub, sub_apply, hgM_op, hT_eig j]; simp_rw [hpow_eig _ j, smul_smul]
      rw [← Finset.sum_smul, ← sub_smul, hqpoly M (lam j)]
    · intro f hf
      have hpow0 : ∀ d, 1 ≤ d → (T ^ d) f = 0 := by
        intro d hd; induction d, hd using Nat.le_induction with
        | base => simpa using hT_perp f hf
        | succ d' _ ihd => rw [pow_succ', show (T * T ^ d') f = T ((T ^ d') f) from rfl, ihd,
          map_zero]
      rw [hsOp_sub, sub_apply, hgM_op, hT_perp f hf, sub_zero]
      exact fSZ fun k _ ↦ by rw [hpow0 _ (by omega), smul_zero]
  intro ε hε
  obtain ⟨J, hJ⟩ := (tendsto_iff_norm_sub_tendsto_zero.mp
    hlam_sum.hasSum.tendsto_sum_nat).eventually
    (gt_mem_nhds (show (0 : ℝ) < ε ^ 2 / 2 by positivity)) |>.exists
  have htail_J : (∑' j : ℕ, (lam (j + J)) ^ 2) < ε ^ 2 / 2 := by
    have hsp := (hlam_sum.sum_add_tsum_nat_add J).symm
    have hnn : 0 ≤ ∑' j : ℕ, (lam (j + J)) ^ 2 := tsum_nonneg fun _ ↦ sq_nonneg _; rw [rnA] at hJ
    have : |(∑ j ∈ Finset.range J, (lam j) ^ 2) - ∑' j, (lam j) ^ 2| =
        ∑' j, (lam (j + J)) ^ 2 := by rw [hsp]; simp [abs_of_nonneg hnn]
    linarith
  have hhead_tend : Tendsto
      (fun M : ℕ ↦ ∑ j ∈ Finset.range J, (lam j) ^ 2 * (1 - (lam j) ^ 2 / R ^ 2) ^ (2 * M))
      atTop (𝓝 0) := by
    simpa using tFS (Finset.range J) (a := fun _ ↦ (0 : ℝ)) fun j _ ↦ by
      by_cases hlj : lam j = 0
      · simp [hlj]
      · have h0 : 0 ≤ 1 - (lam j) ^ 2 / R ^ 2 := by
          rw [sub_nonneg, div_le_one (sq_pos_of_pos hR_pos), ← sq_abs]
          exact (pow_lt_pow_left₀ (hlam_lt j) (abs_nonneg _) (by norm_num)).le
        have h1 : 1 - (lam j) ^ 2 / R ^ 2 < 1 := by
          have : 0 < (lam j) ^ 2 / R ^ 2 := div_pos (sq_pos_of_ne_zero hlj) (sq_pos_of_pos hR_pos)
          linarith
        have hp : Tendsto (fun M : ℕ ↦ ((1 - (lam j) ^ 2 / R ^ 2) ^ 2) ^ M) atTop (𝓝 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg _) (by nlinarith)
        simpa [pow_mul] using hp.const_mul ((lam j) ^ 2)
  obtain ⟨M, hM⟩ := (hhead_tend.eventually
    (gt_mem_nhds (show (0 : ℝ) < ε ^ 2 / 2 by positivity))).exists
  refine ⟨M, coeff M, ?_⟩
  have hsq_lt : ‖gM M - KL‖ ^ 2 < ε ^ 2 := by
    rw [hgM_norm M]
    have hr_bds : ∀ j, 0 ≤ 1 - (lam j) ^ 2 / R ^ 2 ∧ 1 - (lam j) ^ 2 / R ^ 2 ≤ 1 := fun j ↦
      ⟨by rw [sub_nonneg, div_le_one (sq_pos_of_pos hR_pos), ← sq_abs]
          exact (pow_lt_pow_left₀ (hlam_lt j) (abs_nonneg _) (by norm_num)).le,
       by linarith [show 0 ≤ (lam j) ^ 2 / R ^ 2 by positivity]⟩
    have hsM : Summable (fun j : ℕ ↦ (lam j) ^ 2 * (1 - (lam j) ^ 2 / R ^ 2) ^ (2 * M)) :=
      Summable.of_nonneg_of_le (fun j ↦ mul_nonneg (sq_nonneg _) (pow_nonneg (hr_bds j).1 _))
        (fun j ↦ m1R (sq_nonneg _) (pow_le_one₀ (hr_bds j).1 (hr_bds j).2)) hlam_sum
    rw [← hsM.sum_add_tsum_nat_add J]
    have htail_le : (∑' j : ℕ, (lam (j + J)) ^ 2 * (1 - (lam (j + J)) ^ 2 / R ^ 2) ^ (2 * M)) ≤
        ∑' j : ℕ, (lam (j + J)) ^ 2 :=
      (hsM.comp_injective (add_left_injective J)).tsum_le_tsum (fun j ↦ m1R (sq_nonneg _)
          (pow_le_one₀ (hr_bds _).1 (hr_bds _).2))
        (hlam_sum.comp_injective (add_left_injective J))
    linarith
  nlinarith [norm_nonneg (gM M - KL)]

/-! ## Section 5: Odd-path projection, level-set RNP patching, and `represents_of_wsc_of_hasRNP` -/

/-- Oriented edges of a simple `(2k + 1)`-edge path (`k ≥ 1`) on `Fin (2k + 2)` joining endpoints
`0` and `1` through internal vertices `2, 3, ..., 2k + 1`, with edge `(0, 1)` absent. -/
private def oddPathE (k : ℕ) (hk : 1 ≤ k) : Finset (Fin (2 * k + 2) × Fin (2 * k + 2)) :=
  insert (⟨0, by omega⟩, ⟨2, by omega⟩)
    (insert (⟨1, by omega⟩, ⟨2 * k + 1, by omega⟩)
      ((Finset.range (2 * k - 1)).image fun j ↦
        if hj : j < 2 * k - 1 then (⟨j + 2, by omega⟩, ⟨j + 3, by omega⟩)
        else (⟨0, by omega⟩, ⟨2, by omega⟩)))

private lemma oddPath_ord (k : ℕ) (hk : 1 ≤ k) :
    ∀ e ∈ oddPathE k hk, e.1 < e.2 := by
  intro e he; simp only [oddPathE, Finset.mem_insert, Finset.mem_image, Finset.mem_range] at he
  rcases he with rfl | rfl | ⟨j, hj, rfl⟩
  · change (0 : ℕ) < 2; omega
  · change (1 : ℕ) < 2 * k + 1; omega
  · simp only [dif_pos hj]; change j + 2 < j + 3; omega

private lemma zero_one_notMem_oddPath (k : ℕ) (hk : 1 ≤ k) :
    ((⟨0, by omega⟩ : Fin (2 * k + 2)), (⟨1, by omega⟩ : Fin (2 * k + 2))) ∉
      oddPathE k hk := by
  simp only [oddPathE, Finset.mem_insert, Finset.mem_image, Finset.mem_range, Prod.mk.injEq,
    Fin.ext_iff, not_or, not_exists, not_and]
  refine ⟨by omega, by omega, fun j hj ↦ ?_⟩
  simp [dif_pos hj]

private lemma oddPath_prod_eq {α : Type*} (k : ℕ) (hk : 1 ≤ k)
    (w : α → α → ℝ) (v₀ v₁ : α) (z : Fin (2 * k) → α)
    (φ : Fin (2 * k + 2) → α) (h0 : φ ⟨0, by omega⟩ = v₀) (h1 : φ ⟨1, by omega⟩ = v₁)
    (hz : ∀ j : Fin (2 * k), φ ⟨j.1 + 2, by omega⟩ = z j) :
    ∏ e ∈ oddPathE k hk, w (φ e.1) (φ e.2) =
      w v₀ (z ⟨0, by omega⟩) * w v₁ (z ⟨2 * k - 1, by omega⟩) *
        ∏ j : Fin (2 * k - 1), w (z ⟨j.1, by omega⟩) (z ⟨j.1 + 1, by omega⟩) := by
  let mid : Finset (Fin (2 * k + 2) × Fin (2 * k + 2)) :=
    (Finset.range (2 * k - 1)).image fun j ↦
      if hj : j < 2 * k - 1 then (⟨j + 2, by omega⟩, ⟨j + 3, by omega⟩)
      else (⟨0, by omega⟩, ⟨2, by omega⟩)
  have hn1 : ((⟨0, by omega⟩ : Fin (2 * k + 2)), (⟨2, by omega⟩ : Fin (2 * k + 2))) ∉
      insert ((⟨1, by omega⟩ : Fin (2 * k + 2)), (⟨2 * k + 1, by omega⟩ : Fin (2 * k + 2))) mid :=
        by
    simp only [mid, Finset.mem_insert, Finset.mem_image, Finset.mem_range, Prod.mk.injEq,
      Fin.ext_iff, not_or, not_exists, not_and]
    refine ⟨by omega, fun j hj ↦ ?_⟩; simp [dif_pos hj]
  have hn2 : ((⟨1, by omega⟩ : Fin (2 * k + 2)), (⟨2 * k + 1, by omega⟩ : Fin (2 * k + 2))) ∉
      mid := by
    simp only [mid, Finset.mem_image, Finset.mem_range, not_exists, not_and]
    intro j hj; simp [dif_pos hj]
  change ∏ e ∈ insert _ (insert _ mid), w (φ e.1) (φ e.2) = _
  rw [Finset.prod_insert hn1, Finset.prod_insert hn2, ← mul_assoc]; congr 1
  · congr 1
    · rw [h0, hz ⟨0, by omega⟩]
    · have hidx : (⟨2 * k + 1, by omega⟩ : Fin (2 * k + 2)) = ⟨(2 * k - 1) + 2, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [h1, hidx, hz ⟨2 * k - 1, by omega⟩]
  · refine Finset.prod_bij (fun e he ↦ (⟨e.1.1 - 2, by
        simp only [mid, Finset.mem_image, Finset.mem_range] at he
        obtain ⟨j, hj, rfl⟩ := he; simp [dif_pos hj]; omega⟩ : Fin (2 * k - 1)))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun e₁ he₁ e₂ he₂ heq ↦ by
        simp only [mid, Finset.mem_image, Finset.mem_range] at he₁ he₂
        obtain ⟨j₁, hj₁, rfl⟩ := he₁; obtain ⟨j₂, hj₂, rfl⟩ := he₂
        simp only [dif_pos hj₁, dif_pos hj₂] at heq ⊢
        have hv : j₁ + 2 - 2 = j₂ + 2 - 2 := congr_arg Fin.val heq
        have hj : j₁ = j₂ := by omega
        subst hj; rfl)
      (fun s _ ↦ ⟨(⟨s.1 + 2, by omega⟩, ⟨s.1 + 3, by omega⟩),
        Finset.mem_image.mpr ⟨s.1, Finset.mem_range.mpr s.2, by simp [s.2]⟩,
        by ext; dsimp; omega⟩)
      (fun e he ↦ by
        simp only [mid, Finset.mem_image, Finset.mem_range] at he; obtain ⟨j, hj, rfl⟩ := he
        simp only [dif_pos hj, show j + 2 - 2 = j by omega,
          show j + 3 = (j + 1) + 2 by omega, hz ⟨j, by omega⟩, hz ⟨j + 1, by omega⟩])

/-- Closed-cycle and glued-cycle Fubini identities linking `iterK` to `UI`-product integrals
for symmetric kernels `K : ℕ → UI2 → ℝ` in `⋂_{1 ≤ p < ∞} L^p(UI2)`. -/
private lemma int_eprod {V : ℕ} (S : Finset (Fin V × Fin V))
    (hord : ∀ e ∈ S, e.1 ≠ e.2) (w : Fin V × Fin V → UI2 → ℝ)
    (hwm : ∀ e ∈ S, Measurable (w e))
    (hwi : ∀ e ∈ S, Integrable (fun z : UI2 ↦ |w e z| ^ S.card) volume) :
    Integrable (fun x : Fin V → UI ↦ ∏ e ∈ S, w e (x e.1, x e.2)) volume := by
  have := prob_pi V; rcases S.eq_empty_or_nonempty with rfl | hne
  · simp
  refine Integrable.mono' ((gFS S fun e he ↦ int_mp (hwi e he)
      (mp_pair (hord e he))).div_const (S.card : ℝ))
    (Finset.measurable_prod S fun e he ↦ (hwm e he).comp
      ((measurable_pi_apply e.1).prodMk (measurable_pi_apply e.2))).aestronglyMeasurable
    (evF fun x ↦ by
      rw [rnA, Finset.abs_prod]
      exact prod_mp S hne _ fun _ _ ↦ abs_nonneg _)

private def piSA (a b : ℕ) : (Fin (a + b) → UI) ≃ᵐ (Fin a → UI) × (Fin b → UI) :=
  (MeasurableEquiv.piCongrLeft (fun _ ↦ UI) finSumFinEquiv).symm.trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin a ⊕ Fin b ↦ UI))

private lemma mp_piA (a b : ℕ) : MeasurePreserving (piSA a b) volume volume :=
  (measurePreserving_sumPiEquivProdPi (fun _ : Fin a ⊕ Fin b ↦ M1)).comp
    (measurePreserving_piCongrLeft (fun _ : Fin (a + b) ↦ M1) finSumFinEquiv).symm

private def pi2S (q : ℕ) : (Fin (q + 2) → UI) ≃ᵐ UI2 × (Fin q → UI) :=
  (MeasurableEquiv.piCongrLeft (fun _ ↦ UI) (finCongr (Nat.add_comm q 2))).trans
    ((piSA 2 q).trans ((MeasurableEquiv.finTwoArrow (α := UI)).prodCongr (.refl _)))

private lemma mp_pi2 (q : ℕ) : MeasurePreserving (pi2S q) volume volume :=
  (((MeasureTheory.volume_preserving_finTwoArrow UI).prod (MeasurePreserving.id _)).comp (mp_piA 2
    q)).comp
    (measurePreserving_piCongrLeft (fun _ : Fin (2 + q) ↦ M1) (finCongr (Nat.add_comm q 2)))

private lemma pi2_ap (q : ℕ) (x : Fin (q + 2) → UI) :
    pi2S q x = ((x ⟨0, by omega⟩, x ⟨1, by omega⟩), fun j ↦ x ⟨j.1 + 2, by omega⟩) := by
  refine Prod.ext (Prod.ext (congr_arg x (Fin.ext rfl)) (congr_arg x (Fin.ext rfl)))
    (funext fun j ↦ congr_arg x (Fin.ext (Nat.add_comm 2 j.1)))

private lemma pi2_sym (q : ℕ) (p : UI2 × (Fin q → UI)) (i : Fin (q + 2)) :
    (pi2S q).symm p i = if h0 : i.1 = 0 then p.1.1 else if h1 : i.1 = 1 then p.1.2
      else p.2 ⟨i.1 - 2, by omega⟩ := by
  have hp := (pi2S q).apply_symm_apply p; rw [pi2_ap] at hp
  have h0 : (pi2S q).symm p ⟨0, by omega⟩ = p.1.1 := congr_arg (fun z ↦ z.1.1) hp
  have h1 : (pi2S q).symm p ⟨1, by omega⟩ = p.1.2 := congr_arg (fun z ↦ z.1.2) hp
  have hj : ∀ j : Fin q, (pi2S q).symm p ⟨j.1 + 2, by omega⟩ = p.2 j :=
    fun j ↦ congr_fun (congr_arg Prod.snd hp) j
  split_ifs with c0 c1
  · exact (congr_arg ((pi2S q).symm p) (Fin.ext c0)).trans h0
  · exact (congr_arg ((pi2S q).symm p) (Fin.ext c1)).trans h1
  · exact (congr_arg ((pi2S q).symm p) (Fin.ext (by dsimp; omega))).trans
      (hj ⟨i.1 - 2, by omega⟩)

private lemma oddP_ae_iter {K : UI2 → ℝ} (hKm : Measurable K)
    (hsym : ∀ z : UI2, K (z.2, z.1) = K z)
    (hKp : ∀ d : ℕ, 1 ≤ d → Integrable (fun z : UI2 ↦ |K z| ^ d) volume)
    (k : ℕ) (hk : 1 ≤ k) :
    ∀ᵐ v : UI2 ∂volume, (∫ z : Fin (2 * k) → UI,
        K (v.1, z ⟨0, by omega⟩) * K (v.2, z ⟨2 * k - 1, by omega⟩) *
          ∏ j : Fin (2 * k - 1), K (z ⟨j.1, by omega⟩, z ⟨j.1 + 1, by omega⟩)) =
      iterK K (2 * k + 1) v := by
  have := prob_1; have := prob_2
  have hKi : Integrable (fun z : UI2 ↦ (K z) ^ 2) volume := by simpa [sq_abs] using hKp 2 (by omega)
  have hchain : ∀ (m : ℕ) (hm : 1 ≤ m),
      Integrable (fun p : UI2 × (Fin m → UI) ↦
        K (p.1.1, p.2 ⟨0, by omega⟩) *
          (∏ j : Fin (m - 1), K (p.2 ⟨j.1, by omega⟩, p.2 ⟨j.1 + 1, by omega⟩)) *
          K (p.2 ⟨m - 1, by omega⟩, p.1.2)) volume ∧
      ∀ᵐ v : UI2 ∂volume, (∫ z : Fin m → UI,
          K (v.1, z ⟨0, by omega⟩) *
            (∏ j : Fin (m - 1), K (z ⟨j.1, by omega⟩, z ⟨j.1 + 1, by omega⟩)) *
            K (z ⟨m - 1, by omega⟩, v.2)) =
        iterK K (m + 1) v := by
    intro m hm
    have hint_m : ∀ (q : ℕ) (hq : 1 ≤ q),
        Integrable (fun p : UI2 × (Fin q → UI) ↦
          K (p.1.1, p.2 ⟨0, by omega⟩) *
            (∏ j : Fin (q - 1), K (p.2 ⟨j.1, by omega⟩, p.2 ⟨j.1 + 1, by omega⟩)) *
            K (p.2 ⟨q - 1, by omega⟩, p.1.2)) volume := by
      intro q hq; have := prob_pi q
      let pairFn (t : Fin (q + 1)) (p : UI2 × (Fin q → UI)) : UI2 :=
        if ht0 : t.1 = 0 then (p.1.1, p.2 ⟨0, by omega⟩)
        else if htq : t.1 = q then (p.2 ⟨q - 1, by omega⟩, p.1.2)
        else (p.2 ⟨t.1 - 1, by omega⟩, p.2 ⟨t.1, by omega⟩)
      have hmp_t : ∀ t : Fin (q + 1), MeasurePreserving (pairFn t) volume volume := by
        intro t
        let toPi (p : UI2 × (Fin q → UI)) (i : Fin (q + 2)) : UI :=
          if hi0 : i.1 = 0 then p.1.1
          else if hi1 : i.1 = 1 then p.1.2
          else p.2 ⟨i.1 - 2, by omega⟩
        have hmp_pi : MeasurePreserving toPi volume volume := by
          have heq : toPi = (pi2S q).symm := funext fun p ↦ funext fun i ↦ by
            exact (pi2_sym q p i).symm
          rw [heq]; exact (mp_pi2 q).symm
        by_cases ht0 : t.1 = 0
        · have heq : pairFn t = (fun x : Fin (q + 2) → UI ↦
              (x ⟨0, by omega⟩, x ⟨2, by omega⟩)) ∘ toPi := by
            ext p <;> (dsimp only [pairFn, toPi, Function.comp_apply]; simp [ht0])
          rw [heq]; exact (mp_pair (by intro h; cases h)).comp hmp_pi
        · by_cases htq : t.1 = q
          · have heq : pairFn t = (fun x : Fin (q + 2) → UI ↦
                (x ⟨q + 1, by omega⟩, x ⟨1, by omega⟩)) ∘ toPi := by
              ext p <;> (dsimp only [pairFn, toPi, Function.comp_apply]
                         simp [htq, show q ≠ 0 by omega, show q + 1 - 2 = q - 1 by omega])
            rw [heq]
            exact (mp_pair (fun h ↦ by
              have hv : q + 1 = 1 := congr_arg Fin.val h; omega)).comp hmp_pi
          · have heq : pairFn t = (fun x : Fin (q + 2) → UI ↦
                (x ⟨t.1 + 1, by omega⟩, x ⟨t.1 + 2, by omega⟩)) ∘ toPi := by
              ext p
              · dsimp only [pairFn, toPi, Function.comp_apply]
                rw [dif_neg ht0, dif_neg htq, dif_neg (by omega), dif_neg (by omega)]
                exact congr_arg (fun j ↦ (p.2 j : ℝ)) (Fin.ext (by dsimp; omega))
              · dsimp only [pairFn, toPi, Function.comp_apply]
                rw [dif_neg ht0, dif_neg htq, dif_neg (by omega), dif_neg (by omega)]
                exact congr_arg (fun j ↦ (p.2 j : ℝ)) (Fin.ext (by dsimp; omega))
            rw [heq]
            exact (mp_pair (by
              intro h; have := congr_arg Fin.val h; dsimp at this; omega)).comp hmp_pi
      have hprod_eq : ∀ p : UI2 × (Fin q → UI),
          K (p.1.1, p.2 ⟨0, by omega⟩) *
            (∏ j : Fin (q - 1), K (p.2 ⟨j.1, by omega⟩, p.2 ⟨j.1 + 1, by omega⟩)) *
            K (p.2 ⟨q - 1, by omega⟩, p.1.2) =
          ∏ t : Fin (q + 1), K (pairFn t p) := by
        intro p
        let t0 : Fin (q + 1) := ⟨0, by omega⟩
        let tq : Fin (q + 1) := ⟨q, by omega⟩
        have h0q : t0 ≠ tq := by intro h; have := congr_arg Fin.val h; dsimp [t0, tq] at this; omega
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ t0),
          ← Finset.prod_erase_mul (Finset.univ.erase t0) _
            (Finset.mem_erase.mpr ⟨h0q.symm, Finset.mem_univ tq⟩), ← mul_assoc]
        rw [show K (pairFn tq p) = K (p.2 ⟨q - 1, by omega⟩, p.1.2) by
          simp [pairFn, tq, show q ≠ 0 by omega]]
        congr 1
        rw [show K (pairFn t0 p) = K (p.1.1, p.2 ⟨0, by omega⟩) by simp [pairFn, t0]]
        congr 1
        refine (Finset.prod_bij (fun t ht ↦ (⟨t.1 - 1, by
                have h1 := Fin.val_ne_of_ne (Finset.mem_erase.mp ht).1
                have h2 := Fin.val_ne_of_ne (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1
                dsimp [t0, tq] at *; omega⟩ : Fin (q - 1)))
              (fun _ _ ↦ Finset.mem_univ _)
              (fun a ha b hb heq ↦ by
                have ha0 := Fin.val_ne_of_ne (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1
                have hb0 := Fin.val_ne_of_ne (Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).1
                have hv : a.1 - 1 = b.1 - 1 := congr_arg Fin.val heq
                change a.1 ≠ 0 at ha0; change b.1 ≠ 0 at hb0
                exact Fin.ext (by omega))
              (fun j _ ↦ ⟨⟨j.1 + 1, by omega⟩, Finset.mem_erase.mpr
                ⟨fun h ↦ by have hv : j.1 + 1 = q := congr_arg Fin.val h; omega,
                 Finset.mem_erase.mpr
                  ⟨fun h ↦ by have hv : j.1 + 1 = 0 := congr_arg Fin.val h; omega,
                   Finset.mem_univ _⟩⟩, by apply Fin.ext; change j.1 + 1 - 1 = j.1; omega⟩)
              (fun t ht ↦ by
                have h1 := Fin.val_ne_of_ne (Finset.mem_erase.mp ht).1
                have h2 := Fin.val_ne_of_ne (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1
                change t.1 ≠ q at h1; change t.1 ≠ 0 at h2
                dsimp only [pairFn]; rw [dif_neg h2, dif_neg h1]
                exact congr_arg (fun b ↦ K (p.2 ⟨t.1 - 1, by omega⟩, p.2 b))
                  (Fin.ext (by dsimp; omega)))).symm
      simp_rw [hprod_eq]
      have hdom : Integrable (fun p : UI2 × (Fin q → UI) ↦
          (∑ t : Fin (q + 1), |K (pairFn t p)| ^ (q + 1)) / ((q + 1 : ℕ) : ℝ)) volume :=
        (gFS _ fun t _ ↦
          int_mp (hKp (q + 1) (by omega)) (hmp_t t)).div_const _
      exact Integrable.mono' hdom
        ((Finset.measurable_prod _ fun t _ ↦ hKm.comp (hmp_t t).measurable).aestronglyMeasurable)
        (evF fun p ↦ by
          rw [rnA, Finset.abs_prod]
          simpa using prod_mp (Finset.univ : Finset (Fin (q + 1)))
            Finset.univ_nonempty (fun t ↦ |K (pairFn t p)|) fun _ _ ↦ abs_nonneg _)
    refine ⟨hint_m m hm, ?_⟩
    induction m, hm using Nat.le_induction with
    | base =>
      refine evF fun v ↦ ?_
      have hmp1 : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) UI) volume volume :=
        ⟨(MeasurableEquiv.funUnique (Fin 1) UI).measurable, Measure.ext fun A hA ↦ by
          rw [Measure.map_apply (MeasurableEquiv.funUnique (Fin 1) UI).measurable hA]
          have hpre : (MeasurableEquiv.funUnique (Fin 1) UI) ⁻¹' A = univ.pi (fun _ ↦ A) := by
            ext z; simp [Unique.forall_iff]
          change (Measure.pi fun _ : Fin 1 ↦ M1) _ = _
          rw [hpre, Measure.pi_pi]; simp⟩
      simpa [Nat.sub_self, iterK] using
        hmp1.integral_comp' (g := fun r : UI ↦ K (v.1, r) * K (r, v.2))
    | succ q hq ih =>
      have := prob_pi (q + 1); have := prob_pi q
      have hslice := (hint_m (q + 1) (by omega)).prod_right_ae
      have hih_ae : ∀ᵐ v : UI2 ∂volume, ∀ᵐ r : UI ∂volume,
          (∫ w : Fin q → UI,
            K (v.1, w ⟨0, by omega⟩) *
              (∏ j : Fin (q - 1), K (w ⟨j.1, by omega⟩, w ⟨j.1 + 1, by omega⟩)) *
              K (w ⟨q - 1, by omega⟩, r)) =
          iterK K (q + 1) (v.1, r) :=
        (measurePreserving_fst (μ := M1)
          (ν := M1)).quasiMeasurePreserving.ae (Measure.ae_ae_of_ae_prod (ih hint_m))
      filter_upwards [hslice, hih_ae] with v hv_int hv_ih
      have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (q + 1) ↦ M1)
        (Fin.last q)
      let gfun (p : UI × (Fin q → UI)) : ℝ :=
        (K (v.1, p.2 ⟨0, by omega⟩) *
          (∏ j : Fin (q - 1), K (p.2 ⟨j.1, by omega⟩, p.2 ⟨j.1 + 1, by omega⟩)) *
          K (p.2 ⟨q - 1, by omega⟩, p.1)) * K (p.1, v.2)
      have hfeq : ∀ z : Fin (q + 1) → UI,
          K (v.1, z ⟨0, by omega⟩) *
            (∏ j : Fin q, K (z ⟨j.1, by omega⟩, z ⟨j.1 + 1, by omega⟩)) *
            K (z ⟨q, by omega⟩, v.2) =
          gfun (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (q + 1) ↦ UI) (Fin.last q) z) := by
        intro z
        have hlast : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (q + 1) ↦ UI) (Fin.last q) z).1 =
            z ⟨q, by omega⟩ := rfl
        have hinit : ∀ i : Fin q,
            (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (q + 1) ↦ UI) (Fin.last q) z).2 i =
              z ⟨i.1, by omega⟩ := fun i ↦ by
          change z ((Fin.last q).succAbove i) = _
          rw [Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def, i.2])]; rfl
        dsimp only [gfun]; simp_rw [hlast, hinit]
        let jlast : Fin q := ⟨q - 1, by omega⟩
        rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ jlast)]
        have herase : ∏ j ∈ Finset.univ.erase jlast,
            K (z ⟨j.1, by omega⟩, z ⟨j.1 + 1, by omega⟩) =
            ∏ j : Fin (q - 1), K (z ⟨j.1, by omega⟩, z ⟨j.1 + 1, by omega⟩) :=
          Finset.prod_bij (fun j hj ↦ ⟨j.1, by
              have hne : j.1 ≠ q - 1 := fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h)
              omega⟩)
            (fun _ _ ↦ Finset.mem_univ _)
            (fun a _ b _ h ↦ Fin.ext (by have hv := congr_arg Fin.val h; exact hv))
            (fun s _ ↦ ⟨⟨s.1, by omega⟩, Finset.mem_erase.mpr
              ⟨fun h ↦ by have := congr_arg Fin.val h; dsimp [jlast] at this; omega,
               Finset.mem_univ _⟩, rfl⟩)
            (fun _ _ ↦ rfl)
        rw [herase]; simp only [jlast, show q - 1 + 1 = q by omega]; ring
      have hg_int : Integrable gfun volume := by
        have h1 : Integrable (gfun ∘ MeasurableEquiv.piFinSuccAbove
            (fun _ : Fin (q + 1) ↦ UI) (Fin.last q)) volume :=
          hv_int.congr (evF hfeq)
        exact (hmp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mp h1
      have hc1 : (∫ z : Fin (q + 1) → UI,
          K (v.1, z ⟨0, by omega⟩) *
            (∏ j : Fin (q + 1 - 1), K (z ⟨j.1, by omega⟩, z ⟨j.1 + 1, by omega⟩)) *
            K (z ⟨q + 1 - 1, by omega⟩, v.2)) =
          ∫ p : UI × (Fin q → UI), gfun p :=
        (iCA (evF hfeq)).trans (hmp.integral_comp (MeasurableEquiv.measurableEmbedding _) gfun)
      rw [hc1, show (∫ p : UI × (Fin q → UI), gfun p) = ∫ r : UI, ∫ w : Fin q → UI, gfun (r, w)
        from integral_prod gfun hg_int]
      change _ = ∫ r : UI, iterK K (q + 1) (v.1, r) * K (r, v.2); refine iCA ?_
      filter_upwards [hv_ih] with r hr
      dsimp only [gfun]; rw [iMC, hr]
  filter_upwards [(hchain (2 * k) (by omega)).2] with v hv
  rw [← hv]
  exact iCA (evF fun z ↦ by
    dsimp only; rw [show K (v.2, z ⟨2 * k - 1, by omega⟩) = K (z ⟨2 * k - 1, by omega⟩, v.2) from
      hsym (z ⟨2 * k - 1, by omega⟩, v.2)]; ring)

/-- Closed odd cycle test graph on `Fin (2k + 2)`: edge `(0, 1)` carries `φ` and all `2k + 1` edges
of `oddPathE k hk` carry `y`. -/
private def oddCT {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (k : ℕ) (hk : 1 ≤ k) (y φ : X →L[ℝ] ℝ) : Test X where
  size := 2 * k + 2
  edges := insert (⟨0, by omega⟩, ⟨1, by omega⟩) (oddPathE k hk)
  ordered := fun e he ↦ by
    rcases Finset.mem_insert.mp he with rfl | he'
    · simp
    · exact oddPath_ord k hk e he'
  label := fun e ↦ if e = (⟨0, by omega⟩, ⟨1, by omega⟩) then φ else y

/-- Glued simple cycle `glueCT k₁ k₂ y₁ y₂` on `Fin (2 + 2k₁ + 2k₂)`: two internally
disjoint paths of lengths `2k₁ + 1` (decorated by `y₁`) and `2k₂ + 1` (decorated by `y₂`) sharing
only the nonadjacent endpoints `0` and `1`. -/
private def glueCT {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (k₁ k₂ : ℕ) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (y₁ y₂ : X →L[ℝ] ℝ) : Test X :=
  let emb₁ : Fin (2 * k₁ + 2) → Fin (2 + 2 * k₁ + 2 * k₂) := fun i ↦ ⟨i.1, by omega⟩
  let emb₂ : Fin (2 * k₂ + 2) → Fin (2 + 2 * k₁ + 2 * k₂) := fun i ↦
    if i.1 < 2 then ⟨i.1, by omega⟩ else ⟨i.1 + 2 * k₁, by omega⟩
  let E₁ := (oddPathE k₁ hk₁).image fun e ↦ (emb₁ e.1, emb₁ e.2)
  let E₂ := (oddPathE k₂ hk₂).image fun e ↦ (emb₂ e.1, emb₂ e.2)
  { size := 2 + 2 * k₁ + 2 * k₂
    edges := E₁ ∪ E₂
    ordered := fun e he ↦ by
      rcases Finset.mem_union.mp he with h | h
      · obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp h; exact oddPath_ord k₁ hk₁ e' he'
      · obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp h; have hlt := oddPath_ord k₂ hk₂ e' he'
        change (emb₂ e'.1).1 < (emb₂ e'.2).1; have hlt' : e'.1.1 < e'.2.1 := hlt
        dsimp only [emb₂]; split_ifs <;> dsimp <;> omega
    label := fun e ↦ if e.2.1 < 2 + 2 * k₁ then y₁ else y₂ }

/-- Finite path average `finOddP G k y a b` over internal vertices `Fin (2k) → Fin N`. -/
private noncomputable def finOddP {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (G : Target X) (k : ℕ) (hk : 1 ≤ k) (y : X →L[ℝ] ℝ)
    (a b : Fin (G.sizePred + 1)) : ℝ :=
  (∑ z : Fin (2 * k) → Fin (G.sizePred + 1),
    y (G.label a (z ⟨0, by omega⟩)) * y (G.label b (z ⟨2 * k - 1, by omega⟩)) *
      ∏ j : Fin (2 * k - 1), y (G.label (z ⟨j.1, by omega⟩) (z ⟨j.1 + 1, by omega⟩))) /
    (((G.sizePred + 1 : ℕ) : ℝ) ^ (2 * k))

private lemma density_oddCycleTest {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (G : Target X) (k : ℕ) (hk : 1 ≤ k) (y φ : X →L[ℝ] ℝ) :
    density (oddCT k hk y φ) G = φ (((((G.sizePred + 1 : ℕ) : ℝ) ^ 2)⁻¹) •
        ∑ a : Fin (G.sizePred + 1), ∑ b : Fin (G.sizePred + 1),
          finOddP G k hk y a b • G.label a b) := by
  set N := G.sizePred + 1
  let eqv : (Fin (2 * k + 2) → Fin N) ≃ Fin N × Fin N × (Fin (2 * k) → Fin N) :=
    { toFun := fun f ↦ (f ⟨0, by omega⟩, f ⟨1, by omega⟩, fun j ↦ f ⟨j.1 + 2, by omega⟩)
      invFun := fun p i ↦ if hi0 : i.1 = 0 then p.1 else if hi1 : i.1 = 1 then p.2.1
        else p.2.2 ⟨i.1 - 2, by omega⟩
      left_inv := fun f ↦ by
        funext i; dsimp only; split_ifs with h0 h1
        · exact congr_arg f (Fin.ext h0.symm)
        · exact congr_arg f (Fin.ext h1.symm)
        · exact congr_arg f (Fin.ext (by dsimp; omega))
      right_inv := fun ⟨a, b, z⟩ ↦ by
        refine Prod.ext (by simp) (Prod.ext (by simp) ?_)
        ext j; simp [show j.1 + 2 ≠ 1 by omega] }
  simp only [density, oddCT, map_smul, map_sum, smul_eq_mul]
  suffices hsum_eq :
      (∑ f : Fin (2 * k + 2) → Fin N,
        ∏ e ∈ insert ((⟨0, by omega⟩ : Fin (2 * k + 2)), (⟨1, by omega⟩ : Fin (2 * k + 2)))
          (oddPathE k hk),
          (if e = (⟨0, by omega⟩, ⟨1, by omega⟩) then φ else y) (G.label (f e.1) (f e.2))) =
      ∑ a : Fin N, ∑ b : Fin N, φ (G.label a b) *
        (finOddP G k hk y a b * (N : ℝ) ^ (2 * k)) by
    have hpow : (N : ℝ) ^ (2 * k + 2) = (N : ℝ) ^ (2 * k) * (N : ℝ) ^ 2 := by rw [pow_add]
    have hsum' : (∑ a : Fin N, ∑ b : Fin N,
        φ (G.label a b) * (finOddP G k hk y a b * (N : ℝ) ^ (2 * k))) =
        (N : ℝ) ^ (2 * k) * ∑ a : Fin N, ∑ b : Fin N, finOddP G k hk y a b * φ (G.label a b) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ by ring
    refine (congr_arg (· / (N : ℝ) ^ (2 * k + 2)) (hsum_eq.trans hsum')).trans ?_
    rw [hpow, mul_div_mul_left _ _ (by positivity), inv_mul_eq_div]
  rw [Fintype.sum_equiv eqv _ (fun p ↦ φ (G.label p.1 p.2.1) *
        (y (G.label p.1 (p.2.2 ⟨0, by omega⟩)) *
          y (G.label p.2.1 (p.2.2 ⟨2 * k - 1, by omega⟩)) *
          ∏ j : Fin (2 * k - 1),
            y (G.label (p.2.2 ⟨j.1, by omega⟩) (p.2.2 ⟨j.1 + 1, by omega⟩)))) (fun f ↦ by
      rw [Finset.prod_insert (zero_one_notMem_oddPath k hk)]; simp only [↓reduceIte, eqv]; congr 1
      trans ∏ e ∈ oddPathE k hk, y (G.label (f e.1) (f e.2))
      · refine Finset.prod_congr rfl fun e he ↦ ?_
        have hne : e ≠ ((⟨0, by omega⟩ : Fin (2 * k + 2)), (⟨1, by omega⟩ : Fin (2 * k + 2))) :=
          fun h ↦ zero_one_notMem_oddPath k hk (h ▸ he)
        rw [if_neg hne]
      · exact oddPath_prod_eq k hk (fun u v ↦ y (G.label u v)) _ _ _ f rfl rfl (fun _ ↦ rfl)),
      Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun b _ ↦ ?_
  dsimp only; rw [← Finset.mul_sum]; congr 1
  dsimp only [finOddP]; rw [div_mul_cancel₀ _ (by positivity)]

private lemma oddC_int {K : ℕ → UI2 → ℝ}
    (hKm : ∀ r, Measurable (K r)) (hsym : ∀ r z, K r (z.2, z.1) = K r z)
    (hKp : ∀ r d, 1 ≤ d → Integrable (fun z : UI2 ↦ |K r z| ^ d) volume)
    (k : ℕ) (hk : 1 ≤ k) (r s : ℕ) :
    let F := oddCT (X := ℝ) k hk 0 0
    let idx : Fin (2 * k + 2) × Fin (2 * k + 2) → ℕ :=
      fun e ↦ if e = (⟨0, by omega⟩, ⟨1, by omega⟩) then s else r
    (∫ x : Fin F.size → UI, ∏ e ∈ F.edges, K (idx e) (x e.1, x e.2)) =
      ∫ v : UI2, iterK (K r) (2 * k + 1) v * K s v := by
  have := prob_1; have := prob_2; have := prob_pi (2 * k); intro F idx
  let toSp (x : Fin (2 * k + 2) → UI) : UI2 × (Fin (2 * k) → UI) :=
    ((x ⟨0, by omega⟩, x ⟨1, by omega⟩), fun j ↦ x ⟨j.1 + 2, by omega⟩)
  have hmp : MeasurePreserving toSp volume volume := by
    have heq : toSp = pi2S (2 * k) := funext fun x ↦ (pi2_ap (2 * k) x).symm
    rw [heq]; exact mp_pi2 (2 * k)
  let gfun (p : UI2 × (Fin (2 * k) → UI)) : ℝ :=
    K s p.1 * (K r (p.1.1, p.2 ⟨0, by omega⟩) * K r (p.1.2, p.2 ⟨2 * k - 1, by omega⟩) *
      ∏ j : Fin (2 * k - 1), K r (p.2 ⟨j.1, by omega⟩, p.2 ⟨j.1 + 1, by omega⟩))
  have hfeq : ∀ x : Fin (2 * k + 2) → UI,
      ∏ e ∈ F.edges, K (idx e) (x e.1, x e.2) = gfun (toSp x) := by
    intro x; change ∏ e ∈ insert _ (oddPathE k hk), _ = _
    rw [Finset.prod_insert (zero_one_notMem_oddPath k hk)]; simp only [idx, ↓reduceIte, gfun, toSp]
    congr 1
    trans ∏ e ∈ oddPathE k hk, K r (x e.1, x e.2)
    · refine Finset.prod_congr rfl fun e he ↦ ?_
      have hne : e ≠ ((⟨0, by omega⟩ : Fin (2 * k + 2)), (⟨1, by omega⟩ : Fin (2 * k + 2))) :=
        fun h ↦ zero_one_notMem_oddPath k hk (h ▸ he)
      exact congr_arg (fun t ↦ K t (x e.1, x e.2)) (if_neg hne)
    · exact oddPath_prod_eq k hk (fun a b ↦ K r (a, b)) _ _ _ x rfl rfl fun _ ↦ rfl
  have hf_int : Integrable (fun x : Fin (2 * k + 2) → UI ↦
      ∏ e ∈ F.edges, K (idx e) (x e.1, x e.2)) volume :=
    int_eprod F.edges (fun e he ↦ (F.ordered e he).ne) (fun e ↦ K (idx e))
      (fun e _ ↦ hKm (idx e)) (fun e _ ↦ hKp (idx e) F.edges.card
        (Finset.Nonempty.card_pos ⟨_, Finset.mem_insert_self _ _⟩))
  let eqSp : (Fin (2 * k + 2) → UI) ≃ᵐ UI2 × (Fin (2 * k) → UI) :=
    { toFun := toSp
      invFun := fun p i ↦ if hi0 : i.1 = 0 then p.1.1 else if hi1 : i.1 = 1 then p.1.2
        else p.2 ⟨i.1 - 2, by omega⟩
      left_inv := fun x ↦ by
        funext i; dsimp only; split_ifs with h0 h1
        · exact congr_arg x (Fin.ext h0.symm)
        · exact congr_arg x (Fin.ext h1.symm)
        · exact congr_arg x (Fin.ext (by dsimp; omega))
      right_inv := fun ⟨⟨a, b⟩, z⟩ ↦ by
        refine Prod.ext (Prod.ext (by simp [toSp]) (by simp [toSp])) ?_; ext j
        simp [toSp, show j.1 + 2 ≠ 1 by omega]
      measurable_toFun := hmp.measurable
      measurable_invFun := measurable_pi_lambda _ fun i ↦ by
        change Measurable fun p : UI2 × (Fin (2 * k) → UI) ↦
          if hi0 : i.1 = 0 then p.1.1 else if hi1 : i.1 = 1 then p.1.2
          else p.2 ⟨i.1 - 2, by omega⟩
        split_ifs
        · exact measurable_fst.comp measurable_fst
        · exact measurable_snd.comp measurable_fst
        · exact (measurable_pi_apply _).comp measurable_snd }
  have hg_int : Integrable gfun volume :=
    (hmp.integrable_comp_emb eqSp.measurableEmbedding).mp (hf_int.congr (evF hfeq))
  change (∫ x : Fin (2 * k + 2) → UI, ∏ e ∈ F.edges, K (idx e) (x e.1, x e.2)) = _; simp_rw [hfeq]
  rw [mp_int hmp hg_int.aestronglyMeasurable]; refine (integral_prod gfun hg_int).trans ?_
  refine iCA ?_
  filter_upwards [oddP_ae_iter (hKm r) (hsym r) (hKp r) k hk] with v hv
  dsimp only [gfun]; rw [iCM, hv, mul_comm]

private lemma glueC_int {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (k₁ k₂ : ℕ) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (r₁ r₂ : ℕ)
    (ySeq : ℕ → (X →L[ℝ] ℝ)) :
    let F := glueCT k₁ k₂ hk₁ hk₂ (ySeq r₁) (ySeq r₂)
    let idx : Fin F.size × Fin F.size → ℕ := fun e ↦ if e.2.1 < 2 + 2 * k₁ then r₁ else r₂
    (∀ e ∈ F.edges, F.label e = ySeq (idx e)) ∧
    (∀ G : Target X, density F G = (∑ a : Fin (G.sizePred + 1), ∑ b : Fin (G.sizePred + 1),
        finOddP G k₁ hk₁ (ySeq r₁) a b * finOddP G k₂ hk₂ (ySeq r₂) a b) /
        (((G.sizePred + 1 : ℕ) : ℝ) ^ 2)) ∧
    (∀ (K : ℕ → UI2 → ℝ), (∀ r, Measurable (K r)) → (∀ r z, K r (z.2, z.1) = K r z) →
      (∀ r d, 1 ≤ d → Integrable (fun z : UI2 ↦ |K r z| ^ d) volume) →
      (∫ x : Fin F.size → UI, ∏ e ∈ F.edges, K (idx e) (x e.1, x e.2)) =
        ∫ v : UI2, iterK (K r₁) (2 * k₁ + 1) v * iterK (K r₂) (2 * k₂ + 1) v) := by
  intro F idx
  let emb₁ : Fin (2 * k₁ + 2) → Fin (2 + 2 * k₁ + 2 * k₂) := fun i ↦ ⟨i.1, by omega⟩
  let emb₂ : Fin (2 * k₂ + 2) → Fin (2 + 2 * k₁ + 2 * k₂) := fun i ↦
    if i.1 < 2 then ⟨i.1, by omega⟩ else ⟨i.1 + 2 * k₁, by omega⟩
  have hemb₁_inj : Function.Injective emb₁ := fun a b h ↦ Fin.ext (by
    have hv := congr_arg Fin.val h; exact hv)
  have hemb₂_inj : Function.Injective emb₂ := fun a b h ↦ by
    have hv : (emb₂ a).1 = (emb₂ b).1 := congr_arg Fin.val h
    dsimp only [emb₂] at hv; split_ifs at hv <;> dsimp at hv <;> exact Fin.ext (by omega)
  let E₁ := (oddPathE k₁ hk₁).image fun e ↦ (emb₁ e.1, emb₁ e.2)
  let E₂ := (oddPathE k₂ hk₂).image fun e ↦ (emb₂ e.1, emb₂ e.2)
  have hE₁_lt : ∀ e ∈ E₁, e.2.1 < 2 + 2 * k₁ := by
    intro e he; obtain ⟨e', _, rfl⟩ := Finset.mem_image.mp he; dsimp [emb₁]; omega
  have hE₂_ge : ∀ e ∈ E₂, 2 + 2 * k₁ ≤ e.2.1 := by
    intro e he; obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
    have h2 : 2 ≤ e'.2.1 := by
      simp only [oddPathE, Finset.mem_insert, Finset.mem_image, Finset.mem_range] at he'
      rcases he' with rfl | rfl | ⟨j, hj, rfl⟩
      · dsimp; omega
      · dsimp; omega
      · simp only [dif_pos hj]; omega
    dsimp only [emb₂]; rw [if_neg (show ¬ e'.2.1 < 2 by omega)]; dsimp; omega
  have hdisj : Disjoint E₁ E₂ := by
    rw [Finset.disjoint_left]; intro e h1 h2; exact not_lt_of_ge (hE₂_ge e h2) (hE₁_lt e h1)
  have hp_spl : ∀ {α : Type} (w₁ w₂ : α → α → ℝ) (f : Fin (2 + 2 * k₁ + 2 * k₂) → α),
      ∏ e ∈ F.edges, (if e.2.1 < 2 + 2 * k₁ then w₁ (f e.1) (f e.2) else w₂ (f e.1) (f e.2)) =
      (w₁ (f ⟨0, by omega⟩) (f ⟨2, by omega⟩) *
        w₁ (f ⟨1, by omega⟩) (f ⟨2 * k₁ + 1, by omega⟩) *
        ∏ j : Fin (2 * k₁ - 1), w₁ (f ⟨j.1 + 2, by omega⟩) (f ⟨j.1 + 3, by omega⟩)) *
      (w₂ (f ⟨0, by omega⟩) (f ⟨2 + 2 * k₁, by omega⟩) *
        w₂ (f ⟨1, by omega⟩) (f ⟨2 * k₂ + 1 + 2 * k₁, by omega⟩) *
        ∏ j : Fin (2 * k₂ - 1),
          w₂ (f ⟨j.1 + 2 + 2 * k₁, by omega⟩) (f ⟨j.1 + 3 + 2 * k₁, by omega⟩)) := by
    intro α w₁ w₂ f; change ∏ e ∈ E₁ ∪ E₂, _ = _; rw [Finset.prod_union hdisj]; congr 1
    · trans ∏ e ∈ E₁, w₁ (f e.1) (f e.2)
      · exact Finset.prod_congr rfl fun e he ↦ if_pos (hE₁_lt e he)
      · rw [Finset.prod_image fun a _ b _ h ↦
          Prod.ext (hemb₁_inj (Prod.mk.inj h).1) (hemb₁_inj (Prod.mk.inj h).2)]
        have hp1 := oddPath_prod_eq k₁ hk₁ w₁ (f ⟨0, by omega⟩) (f ⟨1, by omega⟩)
          (fun j ↦ f ⟨j.1 + 2, by omega⟩) (f ∘ emb₁) rfl rfl (fun _ ↦ rfl)
        simpa [emb₁, show 2 * k₁ - 1 + 2 = 2 * k₁ + 1 by omega] using hp1
    · trans ∏ e ∈ E₂, w₂ (f e.1) (f e.2)
      · exact Finset.prod_congr rfl fun e he ↦ if_neg (not_lt.mpr (hE₂_ge e he))
      · rw [Finset.prod_image fun a _ b _ h ↦
          Prod.ext (hemb₂_inj (Prod.mk.inj h).1) (hemb₂_inj (Prod.mk.inj h).2)]
        have hp := oddPath_prod_eq k₂ hk₂ w₂ (f ⟨0, by omega⟩) (f ⟨1, by omega⟩)
          (fun j ↦ f ⟨j.1 + 2 + 2 * k₁, by omega⟩) (f ∘ emb₂) (by simp [emb₂]) (by simp [emb₂])
          (fun j ↦ by simp [emb₂])
        simpa [show 2 * k₂ - 1 + 2 = 2 * k₂ + 1 by omega, add_comm 2 (2 * k₁)] using hp
  let sFun {α : Type} (f : Fin (2 + 2 * k₁ + 2 * k₂) → α) :
      (α × α) × (Fin (2 * k₁) → α) × (Fin (2 * k₂) → α) :=
    ((f ⟨0, by omega⟩, f ⟨1, by omega⟩),
      (fun j ↦ f ⟨j.1 + 2, by omega⟩, fun j ↦ f ⟨j.1 + 2 + 2 * k₁, by omega⟩))
  let mFun {α : Type} (p : (α × α) × (Fin (2 * k₁) → α) × (Fin (2 * k₂) → α))
      (i : Fin (2 + 2 * k₁ + 2 * k₂)) : α :=
    if h0 : i.1 = 0 then p.1.1
    else if h1 : i.1 = 1 then p.1.2
    else if h2 : i.1 < 2 + 2 * k₁ then p.2.1 ⟨i.1 - 2, by omega⟩
    else p.2.2 ⟨i.1 - 2 - 2 * k₁, by omega⟩
  have hleft : ∀ {α : Type} (f : Fin (2 + 2 * k₁ + 2 * k₂) → α), mFun (α := α) (sFun (α := α) f) = f
    := by
    intro α f; ext i; dsimp only [mFun, sFun]; split_ifs
    · exact congr_arg f (Fin.ext (by dsimp; omega))
    · exact congr_arg f (Fin.ext (by dsimp; omega))
    · exact congr_arg f (Fin.ext (by dsimp; omega))
    · exact congr_arg f (Fin.ext (by dsimp; omega))
  have hright : ∀ {α : Type} (p : (α × α) × (Fin (2 * k₁) → α) × (Fin (2 * k₂) → α)),
      sFun (mFun p) = p := by
    intro α ⟨⟨a, b⟩, z₁, z₂⟩; refine Prod.ext rfl (Prod.ext ?_ ?_)
    · ext j; simp [sFun, mFun, show j.1 + 2 ≠ 1 by omega,
        show j.1 + 2 < 2 + 2 * k₁ by omega]
    · ext j; simp [sFun, mFun,
        show j.1 + 2 + 2 * k₁ ≠ 1 by omega, show ¬ j.1 + 2 + 2 * k₁ < 2 + 2 * k₁ by omega,
        show j.1 + 2 + 2 * k₁ - 2 - 2 * k₁ = j.1 by omega]
  refine ⟨fun e _ ↦ by dsimp only [F, glueCT, idx]; split_ifs <;> rfl, ?_, ?_⟩
  · intro G; set N := G.sizePred + 1
    let eqv : (Fin (2 + 2 * k₁ + 2 * k₂) → Fin N) ≃
        (Fin N × Fin N) × (Fin (2 * k₁) → Fin N) × (Fin (2 * k₂) → Fin N) :=
      ⟨sFun, mFun, hleft, hright⟩
    simp only [density]
    have hlab : ∀ (f : Fin F.size → Fin N),
        ∏ e ∈ F.edges, F.label e (G.label (f e.1) (f e.2)) =
        ∏ e ∈ F.edges, (if e.2.1 < 2 + 2 * k₁ then ySeq r₁ (G.label (f e.1) (f e.2))
          else ySeq r₂ (G.label (f e.1) (f e.2))) := fun f ↦
      Finset.prod_congr rfl fun e _ ↦ by dsimp [F, glueCT]; split_ifs <;> rfl
    have hsCg : (∑ f : Fin F.size → Fin N, ∏ e ∈ F.edges, F.label e (G.label (f e.1) (f e.2))) = ∑ f
      : Fin (2 + 2 * k₁ + 2 * k₂) → Fin N, (ySeq r₁ (G.label (f ⟨0, by omega⟩) (f ⟨2, by omega⟩)) *
        ySeq r₁ (G.label (f ⟨1, by omega⟩) (f ⟨2 * k₁ + 1, by omega⟩)) * ∏ j : Fin (2 * k₁ - 1),
          ySeq r₁ (G.label (f ⟨j.1 + 2, by omega⟩) (f ⟨j.1 + 3, by omega⟩))) * (ySeq r₂ (G.label (f
            ⟨0, by omega⟩) (f ⟨2 + 2 * k₁, by omega⟩)) * ySeq r₂ (G.label (f ⟨1, by omega⟩) (f ⟨2 *
              k₂ + 1 + 2 * k₁, by omega⟩)) * ∏ j : Fin (2 * k₂ - 1), ySeq r₂ (G.label (f ⟨j.1 + 2 +
                2 * k₁, by omega⟩) (f ⟨j.1 + 3 + 2 * k₁, by omega⟩))) := Finset.sum_congr rfl fun f
                  _ ↦ (hlab f).trans (hp_spl (α := Fin N) (fun a b ↦ ySeq r₁ (G.label a b)) (fun a b
                    ↦ ySeq r₂ (G.label a b)) f)
    rw [hsCg]
    change (∑ f : Fin (2 + 2 * k₁ + 2 * k₂) → Fin N, _) / (N : ℝ) ^ (2 + 2 * k₁ + 2 * k₂) = _
    rw [Fintype.sum_equiv eqv _ (fun p ↦
      (ySeq r₁ (G.label p.1.1 (p.2.1 ⟨0, by omega⟩)) *
        ySeq r₁ (G.label p.1.2 (p.2.1 ⟨2 * k₁ - 1, by omega⟩)) *
        ∏ j : Fin (2 * k₁ - 1),
          ySeq r₁ (G.label (p.2.1 ⟨j.1, by omega⟩) (p.2.1 ⟨j.1 + 1, by omega⟩))) *
      (ySeq r₂ (G.label p.1.1 (p.2.2 ⟨0, by omega⟩)) *
        ySeq r₂ (G.label p.1.2 (p.2.2 ⟨2 * k₂ - 1, by omega⟩)) *
        ∏ j : Fin (2 * k₂ - 1),
          ySeq r₂ (G.label (p.2.2 ⟨j.1, by omega⟩) (p.2.2 ⟨j.1 + 1, by omega⟩))))
      (fun f ↦ by
        dsimp only [eqv, Equiv.coe_fn_mk, sFun]
        have he1 : f ⟨2 * k₁ - 1 + 2, by omega⟩ = f ⟨2 * k₁ + 1, by omega⟩ :=
          congr_arg f (Fin.ext (by dsimp; omega))
        have he2 : f ⟨2 * k₂ - 1 + 2 + 2 * k₁, by omega⟩ = f ⟨2 * k₂ + 1 + 2 * k₁, by omega⟩ :=
          congr_arg f (Fin.ext (by dsimp; omega))
        have he4 : f ⟨0 + 2 + 2 * k₁, by omega⟩ = f ⟨2 + 2 * k₁, by omega⟩ :=
          congr_arg f (Fin.ext (by change 0 + 2 + 2 * k₁ = 2 + 2 * k₁; omega))
        have hp1 : (∏ j : Fin (2 * k₁ - 1),
              ySeq r₁ (G.label (f ⟨j.1 + 2, by omega⟩) (f ⟨j.1 + 1 + 2, by omega⟩))) =
            ∏ j : Fin (2 * k₁ - 1),
              ySeq r₁ (G.label (f ⟨j.1 + 2, by omega⟩) (f ⟨j.1 + 3, by omega⟩)) :=
          Finset.prod_congr rfl fun j _ ↦ congr_arg (fun t ↦ ySeq r₁ (G.label _ t))
            (congr_arg f (Fin.ext (show j.1 + 1 + 2 = j.1 + 3 by omega)))
        have hp2 : (∏ j : Fin (2 * k₂ - 1),
              ySeq r₂ (G.label (f ⟨j.1 + 2 + 2 * k₁, by omega⟩)
                (f ⟨j.1 + 1 + 2 + 2 * k₁, by omega⟩))) =
            ∏ j : Fin (2 * k₂ - 1),
              ySeq r₂ (G.label (f ⟨j.1 + 2 + 2 * k₁, by omega⟩)
                (f ⟨j.1 + 3 + 2 * k₁, by omega⟩)) :=
          Finset.prod_congr rfl fun j _ ↦ congr_arg (fun t ↦ ySeq r₂ (G.label _ t))
            (congr_arg f (Fin.ext (show j.1 + 1 + 2 + 2 * k₁ = j.1 + 3 + 2 * k₁ by omega)))
        rw [← he1, ← he2, ← he4, ← hp1, ← hp2]),
      Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_div]
    conv_rhs => rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_div]; conv_rhs => rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Fintype.sum_prod_type]; simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    simp only [finOddP]
    have hp : (N : ℝ) ^ (2 + 2 * k₁ + 2 * k₂) =
        (N : ℝ) ^ (2 * k₁) * (N : ℝ) ^ (2 * k₂) * (N : ℝ) ^ 2 := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    rw [hp]; ring
  · intro K hKm hsym hKp; have := prob_1; have := prob_2; have := prob_pi (2 * k₁)
    have := prob_pi (2 * k₂)
    let eqvM : (Fin (2 + 2 * k₁ + 2 * k₂) → UI) ≃ᵐ
        UI2 × ((Fin (2 * k₁) → UI) × (Fin (2 * k₂) → UI)) :=
      { toFun := sFun
        invFun := mFun
        left_inv := hleft
        right_inv := hright
        measurable_toFun := ((measurable_pi_apply _).prodMk (measurable_pi_apply _)).prodMk
            ((measurable_pi_lambda _ fun _ ↦ measurable_pi_apply _).prodMk
              (measurable_pi_lambda _ fun _ ↦ measurable_pi_apply _))
        measurable_invFun := measurable_pi_lambda _ fun i ↦ by
          change Measurable fun p : UI2 × (Fin (2 * k₁) → UI) × (Fin (2 * k₂) → UI) ↦ if h0 : i.1 =
            0 then p.1.1 else if h1 : i.1 = 1 then p.1.2 else if h2 : i.1 < 2 + 2 * k₁ then p.2.1
              ⟨i.1 - 2, by omega⟩ else p.2.2 ⟨i.1 - 2 - 2 * k₁, by omega⟩
          split_ifs
          · exact measurable_fst.comp measurable_fst
          · exact measurable_snd.comp measurable_fst
          · exact (measurable_pi_apply _).comp (measurable_fst.comp measurable_snd)
          · exact (measurable_pi_apply _).comp (measurable_snd.comp measurable_snd) }
    have hmp : MeasurePreserving eqvM volume volume := by
      let compE : (Fin (2 + 2 * k₁ + 2 * k₂) → UI) ≃ᵐ
          UI2 × ((Fin (2 * k₁) → UI) × (Fin (2 * k₂) → UI)) :=
        (MeasurableEquiv.piCongrLeft (fun _ ↦ UI) (finCongr (by omega :
          2 + (2 * k₁ + 2 * k₂) = 2 + 2 * k₁ + 2 * k₂))).symm.trans
          ((piSA 2 (2 * k₁ + 2 * k₂)).trans
            ((MeasurableEquiv.finTwoArrow (α := UI)).prodCongr (piSA (2 * k₁) (2 * k₂))))
      have hmpC : MeasurePreserving compE volume volume :=
        (((volume_preserving_finTwoArrow UI).prod (mp_piA (2 * k₁) (2 * k₂))).comp
          (mp_piA 2 (2 * k₁ + 2 * k₂))).comp
          (measurePreserving_piCongrLeft (fun _ : Fin (2 + 2 * k₁ + 2 * k₂) ↦ M1)
            (finCongr (by omega))).symm
      have heq : (eqvM : _ → _) = compE := funext fun x ↦ Prod.ext (Prod.ext rfl rfl) (Prod.ext
        (funext fun j ↦ congr_arg x (Fin.ext (by change j.1 + 2 = 2 + j.1; omega)))
        (funext fun j ↦ congr_arg x (Fin.ext (by
          change j.1 + 2 + 2 * k₁ = 2 + (2 * k₁ + j.1); omega))))
      exact heq ▸ hmpC
    let P₁ (v : UI2) (z₁ : Fin (2 * k₁) → UI) : ℝ :=
      K r₁ (v.1, z₁ ⟨0, by omega⟩) * K r₁ (v.2, z₁ ⟨2 * k₁ - 1, by omega⟩) *
        ∏ j : Fin (2 * k₁ - 1), K r₁ (z₁ ⟨j.1, by omega⟩, z₁ ⟨j.1 + 1, by omega⟩)
    let P₂ (v : UI2) (z₂ : Fin (2 * k₂) → UI) : ℝ :=
      K r₂ (v.1, z₂ ⟨0, by omega⟩) * K r₂ (v.2, z₂ ⟨2 * k₂ - 1, by omega⟩) *
        ∏ j : Fin (2 * k₂ - 1), K r₂ (z₂ ⟨j.1, by omega⟩, z₂ ⟨j.1 + 1, by omega⟩)
    let gfun (p : UI2 × ((Fin (2 * k₁) → UI) × (Fin (2 * k₂) → UI))) : ℝ :=
      P₁ p.1 p.2.1 * P₂ p.1 p.2.2
    have hfeq : ∀ x : Fin F.size → UI,
        ∏ e ∈ F.edges, K (idx e) (x e.1, x e.2) = gfun (eqvM x) := by
      intro x
      let x' : Fin (2 + 2 * k₁ + 2 * k₂) → UI := x
      have h1 : ∏ e ∈ F.edges, K (idx e) (x e.1, x e.2) =
          ∏ e ∈ F.edges, (if e.2.1 < 2 + 2 * k₁ then K r₁ (x e.1, x e.2)
            else K r₂ (x e.1, x e.2)) :=
        Finset.prod_congr rfl fun e _ ↦ by dsimp only [idx]; split_ifs <;> rfl
      rw [h1, hp_spl (α := UI) (fun a b ↦ K r₁ (a, b)) (fun a b ↦ K r₂ (a, b)) x']
      change _ = gfun (sFun x'); dsimp only [gfun, P₁, P₂, sFun]
      have he1 : x' ⟨2 * k₁ - 1 + 2, by omega⟩ = x' ⟨2 * k₁ + 1, by omega⟩ :=
        congr_arg x' (Fin.ext (by dsimp; omega))
      have he2 : x' ⟨2 * k₂ - 1 + 2 + 2 * k₁, by omega⟩ = x' ⟨2 * k₂ + 1 + 2 * k₁, by omega⟩ :=
        congr_arg x' (Fin.ext (by dsimp; omega))
      have he4 : x' ⟨0 + 2 + 2 * k₁, by omega⟩ = x' ⟨2 + 2 * k₁, by omega⟩ :=
        congr_arg x' (Fin.ext (by change 0 + 2 + 2 * k₁ = 2 + 2 * k₁; omega))
      have hp1 : (∏ j : Fin (2 * k₁ - 1),
            K r₁ (x' ⟨j.1 + 2, by omega⟩, x' ⟨j.1 + 1 + 2, by omega⟩)) =
          ∏ j : Fin (2 * k₁ - 1),
            K r₁ (x' ⟨j.1 + 2, by omega⟩, x' ⟨j.1 + 3, by omega⟩) :=
        Finset.prod_congr rfl fun j _ ↦ congr_arg (fun t ↦ K r₁ (_, t))
          (congr_arg x' (Fin.ext (by change j.1 + 1 + 2 = j.1 + 3; omega)))
      have hp2 : (∏ j : Fin (2 * k₂ - 1),
            K r₂ (x' ⟨j.1 + 2 + 2 * k₁, by omega⟩, x' ⟨j.1 + 1 + 2 + 2 * k₁, by omega⟩)) =
          ∏ j : Fin (2 * k₂ - 1),
            K r₂ (x' ⟨j.1 + 2 + 2 * k₁, by omega⟩, x' ⟨j.1 + 3 + 2 * k₁, by omega⟩) :=
        Finset.prod_congr rfl fun j _ ↦ congr_arg (fun t ↦ K r₂ (_, t))
          (congr_arg x' (Fin.ext (by change j.1 + 1 + 2 + 2 * k₁ = j.1 + 3 + 2 * k₁; omega)))
      rw [← he1, ← he2, ← he4, ← hp1, ← hp2]
    have hf_int : Integrable (fun x : Fin F.size → UI ↦
        ∏ e ∈ F.edges, K (idx e) (x e.1, x e.2)) volume :=
      int_eprod F.edges (fun e he ↦ (F.ordered e he).ne) (fun e ↦ K (idx e))
        (fun e _ ↦ hKm (idx e)) (fun e _ ↦ hKp (idx e) F.edges.card (Finset.Nonempty.card_pos
          ⟨(emb₁ ⟨0, by omega⟩, emb₁ ⟨2, by omega⟩),
            Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_insert_self _ _))⟩))
    have hg_int : Integrable gfun volume :=
      (hmp.integrable_comp_emb eqvM.measurableEmbedding).mp (hf_int.congr (evF hfeq))
    simp_rw [hfeq]
    change (∫ x : Fin (2 + 2 * k₁ + 2 * k₂) → UI, gfun (eqvM x)) = _
    rw [mp_int hmp hg_int.aestronglyMeasurable,
      show (∫ p : UI2 × ((Fin (2 * k₁) → UI) × (Fin (2 * k₂) → UI)), gfun p) =
        ∫ v : UI2, ∫ z : (Fin (2 * k₁) → UI) × (Fin (2 * k₂) → UI), gfun (v, z) from
        integral_prod gfun hg_int]
    have hP_int : ∀ (r k : ℕ) (hk : 1 ≤ k),
        ∀ᵐ v : UI2 ∂volume, Integrable (fun z : Fin (2 * k) → UI ↦
          K r (v.1, z ⟨0, by omega⟩) * K r (v.2, z ⟨2 * k - 1, by omega⟩) *
            ∏ j : Fin (2 * k - 1), K r (z ⟨j.1, by omega⟩, z ⟨j.1 + 1, by omega⟩)) volume := by
      intro r k hk; have := prob_pi (2 * k); have := prob_pi (2 * k + 2)
      let F₀ := oddPathE k hk
      have hne₀ : F₀.Nonempty := ⟨(⟨0, by omega⟩, ⟨2, by omega⟩), Finset.mem_insert_self _ _⟩
      set d₀ := F₀.card
      have hint₀ : Integrable (fun x : Fin (2 * k + 2) → UI ↦
          ∏ e ∈ oddPathE k hk, K r (x e.1, x e.2)) volume :=
        int_eprod (oddPathE k hk) (fun e he ↦ (oddPath_ord k hk e he).ne)
          (fun _ ↦ K r) (fun _ _ ↦ hKm r) (fun _ _ ↦ hKp r _
            (Finset.Nonempty.card_pos ⟨_, Finset.mem_insert_self _ _⟩))
      let invS (p : UI2 × (Fin (2 * k) → UI)) (i : Fin (2 * k + 2)) : UI :=
        if i.1 = 0 then p.1.1 else if i.1 = 1 then p.1.2 else p.2 ⟨i.1 - 2, by omega⟩
      have hmpS : MeasurePreserving invS volume volume := by
        have heq : invS = (pi2S (2 * k)).symm :=
          funext fun p ↦ funext fun i ↦ (pi2_sym (2 * k) p i).symm
        rw [heq]; exact (mp_pi2 (2 * k)).symm
      have hintP := (int_mp hint₀ hmpS).congr
        (evF fun p ↦ oddPath_prod_eq k hk (fun a b ↦ K r (a, b))
          p.1.1 p.1.2 p.2 (invS p) (by simp [invS]) (by simp [invS])
          (fun j ↦ by simp [invS, show j.1 + 2 ≠ 1 by omega]))
      exact hintP.prod_right_ae
    refine iCA ?_
    filter_upwards [hP_int r₁ k₁ hk₁, hP_int r₂ k₂ hk₂,
      oddP_ae_iter (hKm r₁) (hsym r₁) (hKp r₁) k₁ hk₁,
      oddP_ae_iter (hKm r₂) (hsym r₂) (hKp r₂) k₂ hk₂] with v hi₁ hi₂ he₁ he₂
    dsimp only [gfun]
    have hpm : (∫ z : (Fin (2 * k₁) → UI) × (Fin (2 * k₂) → UI), P₁ v z.1 * P₂ v z.2) =
        (∫ z₁, P₁ v z₁) * (∫ z₂, P₂ v z₂) := integral_prod_mul (P₁ v) (P₂ v)
    rw [hpm, he₁, he₂]

/-- **Main Sufficiency Theorem (Negative Resolution of Otsuka's Problem, Remark 4.6)**:
Every weakly sequentially complete real Banach space with the Radon-Nikodym property has the
unbounded (`⋂_{1 ≤ p < ∞} L^p`) graphon representation property. -/
theorem represents_of_wsc_of_hasRNP (X : Type u) [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] (hwsc : WeaklySeqComplete X) (hrnp : HasRNP X) :
    Represents X := by
  have := prob_1; have := prob_2
  intro G hmom_raw hconv
  let C (p : ℝ) : ℝ := if hp : 1 ≤ p then max 1 (hmom_raw p hp).choose else 1
  have hC1 : ∀ p, 1 ≤ p → 1 ≤ C p := fun p hp ↦ by simp [C, dif_pos hp]
  have hmom : ∀ p, 1 ≤ p → ∀ n, moment p (G n) ≤ C p := fun p hp n ↦ by
    simp only [C, dif_pos hp]; exact ((hmom_raw p hp).choose_spec n).trans (le_max_right _ _)
  let vals : Set X := ⋃ n : ℕ, range (fun p : Fin ((G n).sizePred + 1) ×
      Fin ((G n).sizePred + 1) ↦ (G n).label p.1 p.2)
  have hvals_cnt : vals.Countable := countable_iUnion fun _ ↦ countable_range _
  let E : Submodule ℝ X := (Submodule.span ℝ vals).topologicalClosure
  have hE_closed : IsClosed (E : Set X) := Submodule.isClosed_topologicalClosure _
  have hE_complete : CompleteSpace E := hE_closed.completeSpace_coe
  have hE_sep : TopologicalSpace.SeparableSpace E :=
    (sep_span hvals_cnt).closure.separableSpace
  have hE_wsc : WeaklySeqComplete E := wsc_cl hwsc E hE_closed
  have hE_rnp : HasRNP E := rnp_cl hrnp E hE_closed
  let G₀ (n : ℕ) : Target E :=
    { sizePred := (G n).sizePred
      label := fun i j ↦ ⟨(G n).label i j, Submodule.le_topologicalClosure _
        (Submodule.subset_span (mem_iUnion.mpr ⟨n, (i, j), rfl⟩))⟩
      symm := fun i j ↦ Subtype.ext ((G n).symm i j) }
  have hmom₀ : ∀ p, 1 ≤ p → ∀ n, moment p (G₀ n) ≤ C p := fun p hp n ↦ hmom p hp n
  have hconv₀ : ∀ F₀ : Test E, ∃ a : ℝ, Tendsto (fun n ↦ density F₀ (G₀ n)) atTop (𝓝 a) := by
    intro F₀
    choose extL hextL _ using fun e ↦ exists_extension_norm_eq E (F₀.label e)
    let FX : Test X := ⟨F₀.size, F₀.edges, F₀.ordered, extL⟩
    obtain ⟨a, ha⟩ := hconv FX
    refine ⟨a, ha.congr fun n ↦ ?_⟩
    simp only [density, FX, G₀]
    congr 1; refine Finset.sum_congr rfl fun φ _ ↦ Finset.prod_congr rfl fun e _ ↦ ?_
    exact hextL e ⟨(G n).label (φ e.1) (φ e.2), Submodule.le_topologicalClosure _
      (Submodule.subset_span (mem_iUnion.mpr ⟨n, (φ e.1, φ e.2), rfl⟩))⟩
  obtain ⟨ySeq, hy_norm, hy_sup⟩ := ex_norming (E := E)
  obtain ⟨K, u, hKm, hKs, hum, hunn, hKle, huint, hKc⟩ :=
    ex_kkls_lim G₀ C hC1 hmom₀ ySeq hy_norm hconv₀
  have hKp : ∀ r (d : ℕ), 1 ≤ d → Integrable (fun z : UI2 ↦ |K r z| ^ d) volume := by
    intro r d hd
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    exact Integrable.mono' (huint d hd1).1 (((hKm r).norm.pow_const d).aestronglyMeasurable)
      (evF fun z ↦ by
        rw [rnA, abs_of_nonneg (by positivity), Real.rpow_natCast]
        exact pow_le_pow_left₀ (abs_nonneg _) (hKle r z) d)
  have hK2 : ∀ r, Integrable (fun z : UI2 ↦ (K r z) ^ 2) volume := fun r ↦ by
    simpa [sq_abs] using hKp r 2 (by omega)
  let KL2 (r : ℕ) : H2 := (memLp_two_sq (hKm r) (hK2 r)).toLp (K r)
  let Gen : Type := ℕ × {k : ℕ // 1 ≤ k}
  let genL2 (g : Gen) : H2 :=
    let hi := iterKernel_msq (hKm g.1) (hK2 g.1) (2 * g.2.1 + 1) (by omega)
    (memLp_two_sq hi.1 hi.2).toLp (iterK (K g.1) (2 * g.2.1 + 1))
  let HU : Submodule ℝ H2 := (Submodule.span ℝ (range genL2)).topologicalClosure
  have hKmem : ∀ r : ℕ, KL2 r ∈ HU := by
    intro r; change KL2 r ∈ closure (Submodule.span ℝ (range genL2) : Set H2); rw [mCl]; intro ε hε
    obtain ⟨M, coeff, hlt⟩ := sym_mem_odd (hKm r) (hKs r) (hK2 r) ε hε
    refine ⟨∑ k ∈ Finset.Icc 1 M, if hk : 1 ≤ k then coeff k • genL2 (r, ⟨k, hk⟩) else 0, ?_, ?_⟩
    · refine Submodule.sum_mem _ fun k _ ↦ ?_
      split_ifs with hk
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(r, ⟨k, hk⟩), rfl⟩)
      · exact Submodule.zero_mem _
    · rw [dist_eq_norm, norm_sub_rev]
      have hsum_c : (∑ k ∈ Finset.Icc 1 M,
          if hk : 1 ≤ k then coeff k • genL2 (r, ⟨k, hk⟩) else 0) =
          ∑ k ∈ Finset.Icc 1 M, coeff k • (memLp_two_sq
            (iterKernel_msq (hKm r) (hK2 r) (2 * k + 1) (by omega)).1
            (iterKernel_msq (hKm r) (hK2 r) (2 * k + 1) (by omega)).2).toLp
              (iterK (K r) (2 * k + 1)) :=
        Finset.sum_congr rfl fun k hk ↦ dif_pos (Finset.mem_Icc.mp hk).1
      rw [hsum_c]; exact hlt
  let vSeq (g : Gen) (n : ℕ) : E :=
    (((((G₀ n).sizePred + 1 : ℕ) : ℝ) ^ 2)⁻¹) •
      ∑ a : Fin ((G₀ n).sizePred + 1), ∑ b : Fin ((G₀ n).sizePred + 1),
        finOddP (G₀ n) g.2.1 g.2.2 (ySeq g.1) a b • (G₀ n).label a b
  have hv_exists : ∀ g : Gen, ∃ v : E, ∀ φ : E →L[ℝ] ℝ,
      Tendsto (fun n ↦ φ (vSeq g n)) atTop (𝓝 (φ v)) := fun g ↦
    hE_wsc (vSeq g) fun φ ↦ by
      obtain ⟨a, ha⟩ := hconv₀ (oddCT g.2.1 g.2.2 (ySeq g.1) φ)
      exact (ha.congr fun n ↦ density_oddCycleTest (G₀ n) g.2.1 g.2.2 (ySeq g.1) φ).cauchySeq
  choose vGen hvGen using hv_exists
  have hvGen_ySeq : ∀ (g : Gen) (s : ℕ), ySeq s (vGen g) = ⟪genL2 g, KL2 s⟫ := by
    intro g s
    let F := oddCT g.2.1 g.2.2 (ySeq g.1) (ySeq s)
    have hgp : 1 ≤ g.2.1 := g.2.2
    let idx : Fin (2 * g.2.1 + 2) × Fin (2 * g.2.1 + 2) → ℕ :=
      fun e ↦ if e = (⟨0, by omega⟩, ⟨1, by omega⟩) then s else g.1
    have hlab : ∀ e ∈ F.edges, F.label e = ySeq (idx e) := fun e _ ↦ by
      dsimp only [F, oddCT, idx]; split_ifs <;> rfl
    have ht1 : Tendsto (fun n ↦ density F (G₀ n)) atTop (𝓝 (ySeq s (vGen g))) :=
      (hvGen g (ySeq s)).congr fun n ↦ (density_oddCycleTest (G₀ n) g.2.1 g.2.2 _ _).symm
    have ht2 := hKc F idx hlab
    rw [tNU ht1 ht2,
      show (∫ x : Fin F.size → UI, ∏ e ∈ F.edges, K (idx e) (x e.1, x e.2)) = ∫ z : UI2, iterK (K
        g.1) (2 * g.2.1 + 1) z * K s z from oddC_int hKm hKs hKp g.2.1 g.2.2 g.1 s, L2.inner_def]
    refine iCA ?_
    have hmg := memLp_two_sq
      (iterKernel_msq (hKm g.1) (hK2 g.1) (2 * g.2.1 + 1) (by have := g.2.2; omega)).1
      (iterKernel_msq (hKm g.1) (hK2 g.1) (2 * g.2.1 + 1) (by have := g.2.2; omega)).2
    filter_upwards [hmg.coeFn_toLp, (memLp_two_sq (hKm s) (hK2 s)).coeFn_toLp]
      with z h1 h2
    simp only [RCLike.inner_apply, conj_trivial]
    change iterK (K g.1) (2 * g.2.1 + 1) z * K s z = (KL2 s) z * (genL2 g) z
    rw [show (genL2 g) z = _ from h1, show (KL2 s) z = _ from h2, mul_comm]
  have hcBd : ∀ {ι : Type} (I : Finset ι) (c : ι → ℝ) (gs : ι → Gen),
      ‖∑ i ∈ I, c i • vGen (gs i)‖ ≤ Real.sqrt (C 2) * ‖∑ i ∈ I, c i • genL2 (gs i)‖ := by
    intro ι I c gs; rw [hy_sup]; refine ciSup_le fun s ↦ ?_
    have hlim : Tendsto (fun n ↦ ySeq s (∑ i ∈ I, c i • vSeq (gs i) n)) atTop
        (𝓝 (ySeq s (∑ i ∈ I, c i • vGen (gs i)))) := by
      simp_rw [map_sum, map_smul, smul_eq_mul]
      exact tFS I fun i _ ↦ (hvGen (gs i) (ySeq s)).const_mul (c i)
    have hcs_n : ∀ n : ℕ, (ySeq s (∑ i ∈ I, c i • vSeq (gs i) n)) ^ 2 ≤
        C 2 * ∑ i ∈ I, ∑ j ∈ I, c i * c j *
          density (glueCT (gs i).2.1 (gs j).2.1 (gs i).2.2 (gs j).2.2
            (ySeq (gs i).1) (ySeq (gs j).1)) (G₀ n) := by
      intro n; set N := (G₀ n).sizePred + 1
      let rMat (a b : Fin N) : ℝ :=
        ∑ i ∈ I, c i * finOddP (G₀ n) (gs i).2.1 (gs i).2.2 (ySeq (gs i).1) a b
      have hlhs : ySeq s (∑ i ∈ I, c i • vSeq (gs i) n) =
          (∑ a : Fin N, ∑ b : Fin N, rMat a b * ySeq s ((G₀ n).label a b)) / (N : ℝ) ^ 2 := by
        simp only [vSeq, map_sum, map_smul, smul_eq_mul, inv_mul_eq_div, mul_div_assoc',
          ← Finset.sum_div]
        congr 1; simp_rw [Finset.mul_sum, rMat, Finset.sum_mul]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N × Fin N))
        (fun p ↦ rMat p.1 p.2) (fun p ↦ ySeq s ((G₀ n).label p.1 p.2))
      simp only [Fintype.sum_prod_type] at hcs
      have hm2 : (∑ a : Fin N, ∑ b : Fin N, (ySeq s ((G₀ n).label a b)) ^ 2) / (N : ℝ) ^ 2 ≤
          C 2 := by
        refine le_trans ?_ (hmom₀ 2 (by norm_num) n)
        unfold moment
        refine dLR (fsL fun a _ ↦
          fsL fun b _ ↦ ?_) (by positivity)
        rw [Real.rpow_two, ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (((ySeq s).le_opNorm _).trans
            (m1L (norm_nonneg _) (hy_norm s))) 2
      have hr2 : (∑ a : Fin N, ∑ b : Fin N, (rMat a b) ^ 2) / (N : ℝ) ^ 2 =
          ∑ i ∈ I, ∑ j ∈ I, c i * c j * density (glueCT (gs i).2.1 (gs j).2.1 (gs i).2.2 (gs j).2.2
              (ySeq (gs i).1) (ySeq (gs j).1)) (G₀ n) := by
        have hgl : ∀ i j, density (glueCT (gs i).2.1 (gs j).2.1 (gs i).2.2 (gs j).2.2
            (ySeq (gs i).1) (ySeq (gs j).1)) (G₀ n) =
            (∑ a : Fin N, ∑ b : Fin N, finOddP (G₀ n) (gs i).2.1 (gs i).2.2 (ySeq (gs i).1) a b *
              finOddP (G₀ n) (gs j).2.1 (gs j).2.2 (ySeq (gs j).1) a b) / (N : ℝ) ^ 2 :=
          fun i j ↦ (glueC_int (gs i).2.1 (gs j).2.1 (gs i).2.2 (gs j).2.2
            (gs i).1 (gs j).1 ySeq).2.1 (G₀ n)
        have hlhs : (∑ i ∈ I, ∑ j ∈ I, c i * c j * density
            (glueCT (gs i).2.1 (gs j).2.1 (gs i).2.2 (gs j).2.2
              (ySeq (gs i).1) (ySeq (gs j).1)) (G₀ n)) =
            (∑ i ∈ I, ∑ j ∈ I, c i * c j * ∑ a : Fin N, ∑ b : Fin N,
                finOddP (G₀ n) (gs i).2.1 (gs i).2.2 (ySeq (gs i).1) a b *
                finOddP (G₀ n) (gs j).2.1 (gs j).2.2 (ySeq (gs j).1) a b) / (N : ℝ) ^ 2 := by
          rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_div]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [hgl i j, mul_div_assoc]
        rw [hlhs]; congr 1
        trans ∑ a : Fin N, ∑ b : Fin N, ∑ i ∈ I, ∑ j ∈ I,
            c i * c j * (finOddP (G₀ n) (gs i).2.1 (gs i).2.2 (ySeq (gs i).1) a b *
              finOddP (G₀ n) (gs j).2.1 (gs j).2.2 (ySeq (gs j).1) a b)
        · refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
          simp only [rMat, sq, Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
        · have hrow : ∀ i ∈ I,
              (∑ j ∈ I, ∑ a : Fin N, c i * c j * ∑ b : Fin N,
                finOddP (G₀ n) (gs i).2.1 (gs i).2.2 (ySeq (gs i).1) a b *
                finOddP (G₀ n) (gs j).2.1 (gs j).2.2 (ySeq (gs j).1) a b) =
              ∑ a : Fin N, ∑ b : Fin N, ∑ j ∈ I,
                c i * c j * (finOddP (G₀ n) (gs i).2.1 (gs i).2.2 (ySeq (gs i).1) a b *
                  finOddP (G₀ n) (gs j).2.1 (gs j).2.2 (ySeq (gs j).1) a b) := fun i _ ↦ by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          symm
          have h1s : (∑ i ∈ I, ∑ j ∈ I, c i * c j * ∑ a : Fin N, ∑ b : Fin N,
              finOddP (G₀ n) (gs i).2.1 (gs i).2.2 (ySeq (gs i).1) a b *
              finOddP (G₀ n) (gs j).2.1 (gs j).2.2 (ySeq (gs j).1) a b) =
              ∑ i ∈ I, ∑ a : Fin N, ∑ b : Fin N, ∑ j ∈ I,
                c i * c j * (finOddP (G₀ n) (gs i).2.1 (gs i).2.2 (ySeq (gs i).1) a b *
                  finOddP (G₀ n) (gs j).2.1 (gs j).2.2 (ySeq (gs j).1) a b) :=
            Finset.sum_congr rfl fun i hi ↦
              (Finset.sum_congr rfl fun j _ ↦ Finset.mul_sum _ _ _).trans (hrow i hi)
          refine h1s.trans ?_
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      rw [hlhs, div_pow, ← hr2, mul_comm (C 2)]
      calc (∑ a, ∑ b, rMat a b * ySeq s ((G₀ n).label a b)) ^ 2 / ((N : ℝ) ^ 2) ^ 2
          ≤ ((∑ a, ∑ b, (rMat a b) ^ 2) / (N : ℝ) ^ 2) *
              ((∑ a, ∑ b, (ySeq s ((G₀ n).label a b)) ^ 2) / (N : ℝ) ^ 2) := by
            rw [div_mul_div_comm, ← sq]; exact dLR hcs (by positivity)
        _ ≤ ((∑ a, ∑ b, (rMat a b) ^ 2) / (N : ℝ) ^ 2) * C 2 :=
            mlL hm2 (by positivity)
    have hrhs_lim : Tendsto (fun n ↦ C 2 * ∑ i ∈ I, ∑ j ∈ I, c i * c j *
        density (glueCT (gs i).2.1 (gs j).2.1 (gs i).2.2 (gs j).2.2
          (ySeq (gs i).1) (ySeq (gs j).1)) (G₀ n)) atTop
        (𝓝 (C 2 * ‖∑ i ∈ I, c i • genL2 (gs i)‖ ^ 2)) := by
      have hnorm_exp : ‖∑ i ∈ I, c i • genL2 (gs i)‖ ^ 2 =
          ∑ i ∈ I, ∑ j ∈ I, c i * c j * ⟪genL2 (gs i), genL2 (gs j)⟫ := by
        rw [← iNS, sum_inner]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [inner_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [inner_smul_left, inner_smul_right, conj_trivial]; ring
      rw [hnorm_exp]; refine (tFS I fun i _ ↦ tFS I fun j _ ↦ ?_).const_mul (C 2)
      obtain ⟨hlab, _, hint_eq⟩ := glueC_int
        (gs i).2.1 (gs j).2.1 (gs i).2.2 (gs j).2.2 (gs i).1 (gs j).1 ySeq
      have ht := (hKc _ _ hlab).const_mul (c i * c j)
      let Fij := glueCT (gs i).2.1 (gs j).2.1 (gs i).2.2 (gs j).2.2
        (ySeq (gs i).1) (ySeq (gs j).1)
      have heq : (∫ x : Fin Fij.size → UI, ∏ e ∈ Fij.edges,
          K ((fun e : Fin Fij.size × Fin Fij.size ↦
            if e.2.1 < 2 + 2 * (gs i).2.1 then (gs i).1 else (gs j).1) e) (x e.1, x e.2)) =
          ⟪genL2 (gs i), genL2 (gs j)⟫ := by
        rw [hint_eq K hKm hKs hKp, L2.inner_def]; refine iCA ?_
        have hcoe : ∀ g : Gen, ∀ᵐ z : UI2 ∂volume,
            (genL2 g) z = iterK (K g.1) (2 * g.2.1 + 1) z := fun g ↦
          (memLp_two_sq
            (iterKernel_msq (hKm g.1) (hK2 g.1) (2 * g.2.1 + 1) (by omega)).1
            (iterKernel_msq (hKm g.1) (hK2 g.1) (2 * g.2.1 + 1) (by omega)).2).coeFn_toLp
        filter_upwards [hcoe (gs i), hcoe (gs j)] with z h1 h2
        simp only [RCLike.inner_apply, conj_trivial]
        change _ = (genL2 (gs j)) z * (genL2 (gs i)) z; rw [h1, h2, mul_comm]
      rwa [heq] at ht
    have hsq_le : (ySeq s (∑ i ∈ I, c i • vGen (gs i))) ^ 2 ≤
        (Real.sqrt (C 2) * ‖∑ i ∈ I, c i • genL2 (gs i)‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by linarith [hC1 2 (by norm_num)])]
      exact le_of_tendsto_of_tendsto' (hlim.pow 2) hrhs_lim hcs_n
    have hrhs_nn : 0 ≤ Real.sqrt (C 2) * ‖∑ i ∈ I, c i • genL2 (gs i)‖ := by positivity
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hrhs_nn]; exact Real.sqrt_le_sqrt hsq_le
  let VU : Submodule ℝ H2 := Submodule.span ℝ (range genL2)
  have hrep : ∀ w : VU, ∃ (c : Gen →₀ ℝ), (c.sum fun g a ↦ a • genL2 g) = w.1 :=
    fun ⟨_, hw⟩ ↦ Finsupp.mem_span_range_iff_exists_finsupp.mp hw
  let Sfun (w : VU) : E := (hrep w).choose.sum fun g a ↦ a • vGen g
  have hSe : ∀ (w : VU) (c : Gen →₀ ℝ), (c.sum fun g a ↦ a • genL2 g) = w.1 →
      Sfun w = c.sum fun g a ↦ a • vGen g := by
    intro w c hc
    let d : Gen →₀ ℝ := (hrep w).choose - c
    have hd_gen : (d.sum fun g a ↦ a • genL2 g) = 0 := by
      rw [Finsupp.sum_sub_index (fun _ _ _ ↦ sub_smul _ _ _), (hrep w).choose_spec, hc, sub_self]
    have hd_v : (d.sum fun g a ↦ a • vGen g) = Sfun w - c.sum fun g a ↦ a • vGen g :=
      Finsupp.sum_sub_index (fun _ _ _ ↦ sub_smul _ _ _)
    have hbd := hcBd (ι := Gen) d.support (fun g ↦ d g) (fun g ↦ g)
    change ‖d.sum fun g a ↦ a • vGen g‖ ≤ Real.sqrt (C 2) * ‖d.sum fun g a ↦ a • genL2 g‖ at hbd
    rw [hd_gen, norm_zero, mul_zero, hd_v] at hbd
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hbd (norm_nonneg _)))
  have hSn : ∀ w : VU, ‖Sfun w‖ ≤ Real.sqrt (C 2) * ‖w.1‖ := fun w ↦ by
    have hbd := hcBd (ι := Gen) (hrep w).choose.support (fun g ↦ (hrep w).choose g) (fun g ↦ g)
    change ‖Sfun w‖ ≤ Real.sqrt (C 2) * ‖(hrep w).choose.sum fun g a ↦ a • genL2 g‖ at hbd
    rwa [(hrep w).choose_spec] at hbd
  have hSfun_ySeq : ∀ (w : VU) (s : ℕ), ySeq s (Sfun w) = ⟪w.1, KL2 s⟫ := fun w s ↦ by
    change ySeq s (∑ g ∈ (hrep w).choose.support, (hrep w).choose g • vGen g) = _
    simp only [map_sum, map_smul, smul_eq_mul, hvGen_ySeq]
    conv_rhs => rw [← (hrep w).choose_spec]
    rw [Finsupp.sum, sum_inner]
    exact Finset.sum_congr rfl fun g _ ↦ by rw [inner_smul_left, conj_trivial]
  have hSa : ∀ w₁ w₂ : VU, Sfun (w₁ + w₂) = Sfun w₁ + Sfun w₂ := fun w₁ w₂ ↦ by
    let c₁ := (hrep w₁).choose; let c₂ := (hrep w₂).choose
    have hadd_g : ((c₁ + c₂).sum fun g b ↦ b • genL2 g) = w₁.1 + w₂.1 := by
      classical
      have h12 : ((c₁ + c₂).sum fun g b ↦ b • genL2 g) =
          ∑ g ∈ c₁.support ∪ c₂.support, (c₁ g + c₂ g) • genL2 g :=
        Finset.sum_subset Finsupp.support_add fun g _ hn ↦ by
          have h0 : (c₁ + c₂) g = 0 := Finsupp.notMem_support_iff.mp hn
          change (c₁ g + c₂ g) • genL2 g = 0; rw [← Finsupp.add_apply, h0, zero_smul]
      have h1 : (c₁.sum fun g b ↦ b • genL2 g) = ∑ g ∈ c₁.support ∪ c₂.support, c₁ g • genL2 g :=
        Finset.sum_subset Finset.subset_union_left fun g _ hn ↦ by
          dsimp only; rw [Finsupp.notMem_support_iff.mp hn, zero_smul]
      have h2 : (c₂.sum fun g b ↦ b • genL2 g) = ∑ g ∈ c₁.support ∪ c₂.support, c₂ g • genL2 g :=
        Finset.sum_subset Finset.subset_union_right fun g _ hn ↦ by
          dsimp only; rw [Finsupp.notMem_support_iff.mp hn, zero_smul]
      rw [h12, ← (hrep w₁).choose_spec, ← (hrep w₂).choose_spec, h1, h2, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ add_smul _ _ _
    have hadd_v : ((c₁ + c₂).sum fun g b ↦ b • vGen g) = Sfun w₁ + Sfun w₂ := by
      classical
      have h12 : ((c₁ + c₂).sum fun g b ↦ b • vGen g) =
          ∑ g ∈ c₁.support ∪ c₂.support, (c₁ g + c₂ g) • vGen g :=
        Finset.sum_subset Finsupp.support_add fun g _ hn ↦ by
          have h0 : (c₁ + c₂) g = 0 := Finsupp.notMem_support_iff.mp hn
          change (c₁ g + c₂ g) • vGen g = 0; rw [← Finsupp.add_apply, h0, zero_smul]
      have h1 : Sfun w₁ = ∑ g ∈ c₁.support ∪ c₂.support, c₁ g • vGen g :=
        Finset.sum_subset Finset.subset_union_left fun g _ hn ↦ by
          dsimp only; rw [Finsupp.notMem_support_iff.mp hn, zero_smul]
      have h2 : Sfun w₂ = ∑ g ∈ c₁.support ∪ c₂.support, c₂ g • vGen g :=
        Finset.sum_subset Finset.subset_union_right fun g _ hn ↦ by
          dsimp only; rw [Finsupp.notMem_support_iff.mp hn, zero_smul]
      rw [h12, h1, h2, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ add_smul _ _ _
    exact (hSe (w₁ + w₂) (c₁ + c₂) hadd_g).trans hadd_v
  have hSs : ∀ (a : ℝ) (w : VU), Sfun (a • w) = a • Sfun w := fun a w ↦ by
    let cw := (hrep w).choose
    have hsm_g : ((a • cw).sum fun g b ↦ b • genL2 g) = a • w.1 := by
      have hw : a • w.1 = ∑ g ∈ cw.support, a • (cw g • genL2 g) := by
        rw [← (hrep w).choose_spec, Finsupp.sum, Finset.smul_sum]
      rw [hw]
      refine (Finset.sum_subset Finsupp.support_smul fun g _ hn ↦ ?_).trans
        (Finset.sum_congr rfl fun _ _ ↦ mul_smul _ _ _)
      have h0 : (a • cw) g = 0 := Finsupp.notMem_support_iff.mp hn; dsimp only; rw [h0, zero_smul]
    have hsm_v : ((a • cw).sum fun g b ↦ b • vGen g) = a • Sfun w := by
      change _ = a • ∑ g ∈ cw.support, cw g • vGen g; rw [Finset.smul_sum]
      refine (Finset.sum_subset Finsupp.support_smul fun g _ hn ↦ ?_).trans
        (Finset.sum_congr rfl fun _ _ ↦ mul_smul _ _ _)
      have h0 : (a • cw) g = 0 := Finsupp.notMem_support_iff.mp hn; dsimp only; rw [h0, zero_smul]
    exact (hSe (a • w) (a • cw) hsm_g).trans hsm_v
  have hdV : ∀ h : HU, ∃ seq : ℕ → VU, Tendsto (fun n ↦ (seq n).1) atTop (𝓝 h.1) := by
    rintro ⟨h, hh⟩; have hcl : h ∈ closure (VU : Set H2) := hh
    obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.mp hcl; exact ⟨fun n ↦ ⟨u n, hu n⟩, hlim⟩
  have hScau : ∀ (h : HU) (seq : ℕ → VU), Tendsto (fun n ↦ (seq n).1) atTop (𝓝 h.1) →
      CauchySeq (fun n ↦ Sfun (seq n)) := fun h seq hlim ↦ by
    have hc := mCS.mp hlim.cauchySeq; refine mCS.mpr fun ε hε ↦ ?_
    have hsc_pos : 0 < Real.sqrt (C 2) := Real.sqrt_pos.mpr (by linarith [hC1 2 (by norm_num)])
    obtain ⟨N, hN⟩ := hc (ε / Real.sqrt (C 2)) (div_pos hε hsc_pos); refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hsub : Sfun (seq m) - Sfun (seq n) = Sfun (seq m + (-1 : ℝ) • seq n) := by
      rw [hSa, hSs, neg_one_smul, sub_eq_add_neg]
    rw [dist_eq_norm, hsub]
    calc ‖Sfun (seq m + (-1 : ℝ) • seq n)‖
        ≤ Real.sqrt (C 2) * ‖(seq m).1 - (seq n).1‖ := by
            simpa [sub_eq_add_neg] using hSn (seq m + (-1 : ℝ) • seq n)
      _ < Real.sqrt (C 2) * (ε / Real.sqrt (C 2)) :=
            mul_lt_mul_of_pos_left (by simpa [dist_eq_norm] using hN m hm n hn) hsc_pos
      _ = ε := mul_div_cancel₀ ε hsc_pos.ne'
  let SbarFun (h : HU) : E :=
    (csC (hScau h (hdV h).choose (hdV h).choose_spec)).choose
  have hSbar_lim : ∀ (h : HU) (seq : ℕ → VU), Tendsto (fun n ↦ (seq n).1) atTop (𝓝 h.1) →
      Tendsto (fun n ↦ Sfun (seq n)) atTop (𝓝 (SbarFun h)) := fun h seq hlim ↦ by
    have h0 := (csC
      (hScau h (hdV h).choose (hdV h).choose_spec)).choose_spec
    have hzt : Tendsto (fun n ↦ Real.sqrt (C 2) * ‖(seq n).1 - ((hdV h).choose n).1‖)
        atTop (𝓝 0) := by
      have hn0 : Tendsto (fun n ↦ ‖(seq n).1 - ((hdV h).choose n).1‖) atTop (𝓝 0) := by
        simpa [sub_self] using (hlim.sub (hdV h).choose_spec).norm
      simpa only [mul_zero] using hn0.const_mul (Real.sqrt (C 2))
    have hdiff : Tendsto (fun n ↦ Sfun (seq n) - Sfun ((hdV h).choose n)) atTop (𝓝 0) :=
      squeeze_zero_norm (fun n ↦ by
        have heq : Sfun (seq n) - Sfun ((hdV h).choose n) =
            Sfun (seq n + (-1 : ℝ) • (hdV h).choose n) := by
          rw [hSa, hSs, neg_one_smul, sub_eq_add_neg]
        rw [heq]
        simpa [sub_eq_add_neg] using hSn (seq n + (-1 : ℝ) • (hdV h).choose n)) hzt
    simpa using hdiff.add h0
  let Sbar : HU →L[ℝ] E := LinearMap.mkContinuous
    { toFun := SbarFun
      map_add' := fun h₁ h₂ ↦ by
        obtain ⟨s₁, hs₁⟩ := hdV h₁; obtain ⟨s₂, hs₂⟩ := hdV h₂
        exact tNU (hSbar_lim (h₁ + h₂) (fun n ↦ s₁ n + s₂ n) (hs₁.add hs₂))
          (((hSbar_lim h₁ s₁ hs₁).add (hSbar_lim h₂ s₂ hs₂)).congr fun n ↦ (hSa _ _).symm)
      map_smul' := fun a h ↦ by
        obtain ⟨s, hs⟩ := hdV h
        exact tNU (hSbar_lim (a • h) (fun n ↦ a • s n) (hs.const_smul a))
          (((hSbar_lim h s hs).const_smul a).congr fun n ↦ (hSs _ _).symm) }
    (Real.sqrt (C 2))
    (fun h ↦ by
      obtain ⟨s, hs⟩ := hdV h
      exact le_of_tendsto_of_tendsto' (hSbar_lim h s hs).norm
        (hs.norm.const_mul (Real.sqrt (C 2))) fun n ↦ hSn (s n))
  have hSbar_ySeq : ∀ (h : HU) (r : ℕ), ySeq r (Sbar h) = ⟪h.1, KL2 r⟫ := by
    intro h r; obtain ⟨s, hs⟩ := hdV h
    have ht1 : Tendsto (fun n ↦ ySeq r (Sfun (s n))) atTop (𝓝 (ySeq r (Sbar h))) :=
      (ySeq r).continuous.continuousAt.tendsto.comp (hSbar_lim h s hs)
    have ht2 : Tendsto (fun n ↦ ⟪(s n).1, KL2 r⟫) atTop (𝓝 ⟪h.1, KL2 r⟫) :=
      hs.inner tendsto_const_nhds
    exact tNU ht1 (ht2.congr fun n ↦ (hSfun_ySeq (s n) r).symm)
  have hHU_complete : CompleteSpace HU :=
    (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  let T₂ : H2 →L[ℝ] E := Sbar.comp HU.orthogonalProjectionOnto
  have hT₂_ySeq : ∀ (g : H2) (r : ℕ),
      ySeq r (T₂ g) = ∫ z : UI2, g z * K r z := by
    intro g r; change ySeq r (Sbar (HU.orthogonalProjectionOnto g)) = _
    rw [hSbar_ySeq, show (HU.orthogonalProjectionOnto g : H2) = HU.starProjection g from rfl]
    have horth : ⟪g - HU.starProjection g, KL2 r⟫ = 0 := by
      have hmem_perp : g - HU.starProjection g ∈ HUᗮ := by
        rw [show g - HU.starProjection g = HUᗮ.starProjection g by
          have hsp : HU.starProjection g + HUᗮ.starProjection g = g :=
            Submodule.starProjection_add_starProjection_orthogonal g
          exact (eq_sub_of_add_eq' hsp).symm]
        exact Submodule.starProjection_apply_mem HUᗮ g
      rw [real_inner_comm]; exact Submodule.inner_right_of_mem_orthogonal (hKmem r) hmem_perp
    have heq_in : ⟪HU.starProjection g, KL2 r⟫ = ⟪g, KL2 r⟫ := by
      rw [inner_sub_left] at horth; linarith
    rw [heq_in, L2.inner_def]; refine iCA ?_
    filter_upwards [(memLp_two_sq (hKm r) (hK2 r)).coeFn_toLp] with z hz
    change (KL2 r) z * g z = g z * K r z; rw [hz, mul_comm]
  let ER (R : ℕ) : Set UI2 := {z : UI2 | u z ≤ (R : ℝ)}
  have hER_ms : ∀ R, MeasurableSet (ER R) := fun R ↦ measurableSet_le hum measurable_const
  let mulER (R : ℕ) : H2 →L[ℝ] H2 := by
    have hmem : ∀ g : H2, MemLp ((ER R).indicator g) 2 volume := fun g ↦
      (Lp.memLp g).indicator (hER_ms R)
    refine LinearMap.mkContinuous
      { toFun := fun g ↦ (hmem g).toLp ((ER R).indicator g)
        map_add' := fun g₁ g₂ ↦ by
          rw [Lp.ext_iff]
          filter_upwards [(hmem (g₁ + g₂)).coeFn_toLp,
            Lp.coeFn_add ((hmem g₁).toLp _) ((hmem g₂).toLp _),
            (hmem g₁).coeFn_toLp, (hmem g₂).coeFn_toLp, Lp.coeFn_add g₁ g₂]
            with z h12 hadd h1 h2 hg
          simp only [h12, hadd, Pi.add_apply, h1, h2]
          by_cases hz : z ∈ ER R
          · rw [iOM hz, iOM hz, iOM hz]; exact hg
          · simp [hz]
        map_smul' := fun a g ↦ by
          rw [Lp.ext_iff]
          filter_upwards [(hmem (a • g)).coeFn_toLp, Lp.coeFn_smul a ((hmem g).toLp _),
            (hmem g).coeFn_toLp, Lp.coeFn_smul a g] with z ha hsm h1 hg
          simp only [RingHom.id_apply, ha, hsm, Pi.smul_apply, smul_eq_mul, h1]
          by_cases hz : z ∈ ER R <;> simp [hz, hg] }
      1
      (fun g ↦ by
        rw [one_mul]
        have hsq : ‖(hmem g).toLp ((ER R).indicator g)‖ ^ 2 ≤ ‖g‖ ^ 2 := by
          have ha := L2.inner_def (𝕜 := ℝ) ((hmem g).toLp ((ER R).indicator g))
            ((hmem g).toLp ((ER R).indicator g))
          have hb := L2.inner_def (𝕜 := ℝ) g g; rw [iNS] at ha hb; rw [ha, hb]
          refine integral_mono_ae ((Lp.memLp _).integrable_mul (Lp.memLp _))
            ((Lp.memLp g).integrable_mul (Lp.memLp g)) ?_
          filter_upwards [(hmem g).coeFn_toLp] with z hz
          simp only [RCLike.inner_apply, conj_trivial, hz]
          by_cases h : z ∈ ER R <;> simp [h, mul_self_nonneg]
        exact nSQ (norm_nonneg g) (by rwa [sq, sq] at hsq))
  have hmER : ∀ (R : ℕ) (g : H2),
      ∀ᵐ z : UI2 ∂volume, (mulER R g) z = (ER R).indicator g z := fun R g ↦
    ((Lp.memLp g).indicator (hER_ms R)).coeFn_toLp
  have hTRex : ∀ R : ℕ, ∃ WR : UI2 → E, MemLp WR ⊤ volume ∧
      ∀ᵐ z : UI2 ∂volume, ∀ r : ℕ, ySeq r (WR z) = (ER R).indicator (K r) z := by
    intro R
    let SR : H2 →L[ℝ] E := T₂.comp (mulER R)
    have hSR_bd : ∀ g : H2, ‖SR g‖ ≤ (R : ℝ) * ∫ z : UI2, |g z| := by
      intro g; rw [hy_sup]; refine ciSup_le fun r ↦ ?_
      change |ySeq r (T₂ (mulER R g))| ≤ _; rw [hT₂_ySeq]
      have hcongr : ∫ z : UI2, (mulER R g) z * K r z =
          ∫ z : UI2, (ER R).indicator (fun z ↦ g z * K r z) z := by
        refine iCA ?_
        filter_upwards [hmER R g] with z hz
        rw [hz]
        by_cases h : z ∈ ER R <;> simp [h]
      rw [hcongr]; refine (aII).trans ?_
      rw [← iCM]
      refine integral_mono
        (((Lp.memLp g).integrable_mul (Lp.memLp (KL2 r))).congr (by
          filter_upwards [(memLp_two_sq (hKm r) (hK2 r)).coeFn_toLp] with z hz
          change g z * (KL2 r) z = g z * K r z; rw [hz]) |>.indicator (hER_ms R) |>.abs)
        ((l2_int g).abs.const_mul (R : ℝ)) fun z ↦ ?_
      by_cases hz : z ∈ ER R
      · rw [iOM hz, abs_mul, mul_comm]; exact mlR ((hKle r z).trans hz) (abs_nonneg _)
      · rw [iNM hz, abs_zero]; positivity
    obtain ⟨WR, hWm, hWi⟩ := rnp_UI2 hE_rnp (R : ℝ) (Nat.cast_nonneg R) SR
      hSR_bd
    refine ⟨WR, hWm, ae_all_iff.mpr fun r ↦ ?_⟩
    let diff (z : UI2) : ℝ := ySeq r (WR z) - (ER R).indicator (K r) z
    have hdiff_mem : MemLp diff 2 volume :=
      (((ySeq r).comp_memLp' hWm).mono_exponent (by norm_num)).sub
        (MemLp.of_bound (((hKm r).indicator (hER_ms R)).aestronglyMeasurable) (R : ℝ)
          (evF fun z ↦ by
            rw [rnA]
            by_cases hz : z ∈ ER R
            · rw [iOM hz]; exact (hKle r z).trans hz
            · rw [iNM hz, abs_zero]; positivity))
    let g : H2 := hdiff_mem.toLp diff
    have h1 : ySeq r (SR g) = ∫ z : UI2, g z * ySeq r (WR z) := by
      rw [hWi g, ← (ySeq r).integral_comp_comm (top_smul hWm (l2_int g))]
      simp [map_smul, smul_eq_mul]
    have h2 : ySeq r (SR g) = ∫ z : UI2, g z * (ER R).indicator (K r) z := by
      change ySeq r (T₂ (mulER R g)) = _; rw [hT₂_ySeq]; refine iCA ?_
      filter_upwards [hmER R g] with z hz
      rw [hz]
      by_cases h : z ∈ ER R <;> simp [h]
    have hsq0 : ∫ z : UI2, (diff z) ^ 2 = 0 := by
      have hi1 : Integrable (fun z : UI2 ↦ g z * ySeq r (WR z)) volume :=
        (Lp.memLp g).integrable_mul
          (MemLp.of_bound ((ySeq r).continuous.comp_aestronglyMeasurable hWm.1)
            (‖ySeq r‖ * (eLpNorm WR ⊤ volume).toReal)
            ((ae_le_eLpNormEssSup (f := WR) (μ := volume)).mono fun z hz ↦
              ((ySeq r).le_opNorm (WR z)).trans (mlL
                (by
                  have hlt : eLpNorm WR ⊤ volume ≠ ⊤ := hWm.2.ne; rw [eLpNorm_exponent_top] at hlt ⊢
                  exact (ENNReal.ofReal_le_iff_le_toReal hlt).mp (by rwa [ofReal_norm]))
                (norm_nonneg (ySeq r)))) : MemLp _ 2 volume)
      have hi2 : Integrable (fun z : UI2 ↦ g z * (ER R).indicator (K r) z) volume :=
        (Lp.memLp g).integrable_mul ((memLp_two_sq (hKm r) (hK2 r)).indicator (hER_ms R))
      have hsub0 : ∫ z : UI2, (g z * ySeq r (WR z) - g z * (ER R).indicator (K r) z) = 0 := by
        rw [integral_sub hi1 hi2, ← h1, ← h2, sub_self]
      rw [← hsub0]; refine iCA ?_
      filter_upwards [hdiff_mem.coeFn_toLp] with z hz
      rw [hz]; dsimp only [diff]; ring
    have hae0 := (integral_eq_zero_iff_of_nonneg_ae
      (evF fun _ ↦ sq_nonneg _) hdiff_mem.integrable_sq).mp hsq0
    filter_upwards [hae0] with z hz using sub_eq_zero.mp (sq_eq_zero_iff.mp hz)
  choose WR hWm hWR_ae using hTRex
  let W₀ (z : UI2) : E := WR (⌊u z⌋₊ + 1) z
  let slice (m : ℕ) : Set UI2 := {z : UI2 | ⌊u z⌋₊ = m}
  have hslice_ms : ∀ m, MeasurableSet (slice m) := fun m ↦
    m_natFl hum hunn (measurableSet_singleton m)
  have hW₀_aesm : AEStronglyMeasurable W₀ volume := by
    let partW (M : ℕ) (z : UI2) : E :=
      ∑ m ∈ Finset.range M, (slice m).indicator (WR (m + 1)) z
    have hp_aesm : ∀ M, AEStronglyMeasurable (partW M) volume := fun M ↦
      Finset.aestronglyMeasurable_fun_sum _ fun m _ ↦ (hWm (m + 1)).1.indicator (hslice_ms m)
    refine aestronglyMeasurable_of_tendsto_ae atTop hp_aesm (evF fun z ↦ ?_)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (⌊u z⌋₊ + 1)] with M hM
    dsimp only [partW, W₀]; have hmz : z ∈ slice ⌊u z⌋₊ := rfl; rw [fSS ⌊u z⌋₊, iOM hmz]
    · intro m _ hne; exact iNM (fun h : z ∈ slice m ↦ hne (h : ⌊u z⌋₊ = m).symm) _
    · exact fun h ↦ (h (Finset.mem_range.mpr hM)).elim
  have hW₀_ySeq : ∀ᵐ z : UI2 ∂volume, ∀ r : ℕ, ySeq r (W₀ z) = K r z := by
    filter_upwards [ae_all_iff.mpr hWR_ae] with z hz r
    have hmem : z ∈ ER (⌊u z⌋₊ + 1) := by
      change u z ≤ ((⌊u z⌋₊ + 1 : ℕ) : ℝ); push_cast; exact (Nat.lt_floor_add_one (u z)).le
    simpa [W₀, iOM hmem] using hz (⌊u z⌋₊ + 1) r
  have hW₀_sym : ∀ᵐ z : UI2 ∂volume, W₀ z = W₀ (z.2, z.1) := by
    filter_upwards [hW₀_ySeq,
      mp_swap2.quasiMeasurePreserving.ae hW₀_ySeq] with z hz1 hz2
    refine sub_eq_zero.mp (norm_eq_zero.mp ?_)
    rw [hy_sup]
    have h0 : ∀ r, |ySeq r (W₀ z - W₀ (z.2, z.1))| = 0 := fun r ↦ by
      have hz2' : ySeq r (W₀ (z.2, z.1)) = K r (z.2, z.1) := hz2 r
      rw [map_sub, hz1 r, hz2', hKs r z, sub_self, abs_zero]
    simp_rw [h0, ciSup_const]
  have hW₀_norm_le : ∀ᵐ z : UI2 ∂volume, ‖W₀ z‖ ≤ u z := by
    filter_upwards [hW₀_ySeq] with z hz
    rw [hy_sup]; exact ciSup_le fun r ↦ by rw [hz r]; exact hKle r z
  have hW₀_memLp : ∀ p : ℝ, 1 ≤ p → MemLp W₀ (ENNReal.ofReal p) volume := by
    intro p hp
    have hp0 : 0 < p := by linarith
    refine ⟨hW₀_aesm, ?_⟩
    rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by simp [hp0]) ENNReal.ofReal_ne_top]
    simp only [eTR hp0.le]
    have hle : ∫⁻ z : UI2, ‖W₀ z‖ₑ ^ p ∂volume ≤
        ∫⁻ z : UI2, ENNReal.ofReal ((u z) ^ p) ∂volume := by
      refine lintegral_mono_ae ?_
      filter_upwards [hW₀_norm_le] with z hz
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg _) hz hp0.le)
    refine lt_of_le_of_lt hle ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (huint p hp).1
      (evF fun z ↦ Real.rpow_nonneg (hunn z) p)]
    exact ENNReal.ofReal_lt_top
  have hW₀_yconv : ∀ (F : Test E) (idx : Fin F.size × Fin F.size → ℕ),
      (∀ e ∈ F.edges, F.label e = ySeq (idx e)) →
      Tendsto (fun n ↦ density F (G₀ n)) atTop (𝓝 (graphonDensity F W₀)) := by
    intro F idx hlab
    have hgd : graphonDensity F W₀ =
        ∫ x : Fin F.size → UI, ∏ e ∈ F.edges, K (idx e) (x e.1, x e.2) := by
      unfold graphonDensity; refine iCA ?_
      have hall : ∀ᵐ x : Fin F.size → UI ∂volume, ∀ e ∈ F.edges,
          ∀ r : ℕ, ySeq r (W₀ (x e.1, x e.2)) = K r (x e.1, x e.2) :=
        (ae_ball_iff (Finset.countable_toSet F.edges)).mpr fun e he ↦
          (mp_pair (F.ordered e he).ne).quasiMeasurePreserving.ae hW₀_ySeq
      filter_upwards [hall] with x hx
      exact Finset.prod_congr rfl fun e he ↦ by rw [hlab e he, hx e he (idx e)]
    rw [hgd]; exact hKc F idx hlab
  have hW₀_all : ∀ F : Test E,
      Tendsto (fun n ↦ density F (G₀ n)) atTop (𝓝 (graphonDensity F W₀)) := by
    intro F
    classical
    have hind : ∀ (q : ℕ) (S : Finset (Fin F.size × Fin F.size)), S ⊆ F.edges → S.card = q →
        ∀ (lab : Fin F.size × Fin F.size → (E →L[ℝ] ℝ)),
        (∀ e ∈ F.edges \ S, ∃ r : ℕ, lab e = ySeq r) →
        let F' : Test E := ⟨F.size, F.edges, F.ordered, lab⟩
        Tendsto (fun n ↦ density F' (G₀ n)) atTop (𝓝 (graphonDensity F' W₀)) := by
      intro q; induction q with
      | zero =>
        intro S _ hcard lab hrest; have hem : S = ∅ := Finset.card_eq_zero.mp hcard; subst hem
        have hex : ∀ e : Fin F.size × Fin F.size, ∃ r : ℕ, e ∈ F.edges → lab e = ySeq r := by
          intro e
          by_cases he : e ∈ F.edges
          · obtain ⟨r, hr⟩ := hrest e (by simp [he]); exact ⟨r, fun _ ↦ hr⟩
          · exact ⟨0, fun h ↦ (he h).elim⟩
        choose idx hidx using hex
        exact hW₀_yconv ⟨F.size, F.edges, F.ordered, lab⟩ idx fun e he ↦ hidx e he
      | succ q' ih =>
        intro S hSF hcard lab hrest; obtain ⟨e₀, he₀S⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
        have he₀F : e₀ ∈ F.edges := hSF he₀S
        let S' := S.erase e₀
        have hS'F : S' ⊆ F.edges := (Finset.erase_subset e₀ S).trans hSF
        have hS'card : S'.card = q' := by rw [Finset.card_erase_of_mem he₀S, hcard]; omega
        let modTest (ψ : E →L[ℝ] ℝ) : Test E :=
          ⟨F.size, F.edges, F.ordered, fun e ↦ if e = e₀ then ψ else lab e⟩
        let aSeq (n : ℕ) : E :=
          (((((G₀ n).sizePred + 1 : ℕ) : ℝ) ^ F.size)⁻¹) •
            ∑ φ : Fin F.size → Fin ((G₀ n).sizePred + 1),
              (∏ e ∈ F.edges.erase e₀, lab e ((G₀ n).label (φ e.1) (φ e.2))) •
                (G₀ n).label (φ e₀.1) (φ e₀.2)
        have haSeq : ∀ (ψ : E →L[ℝ] ℝ) (n : ℕ), density (modTest ψ) (G₀ n) = ψ (aSeq n) := by
          intro ψ n
          simp only [density, modTest, aSeq, map_smul, map_sum, smul_eq_mul, inv_mul_eq_div]
          congr 1; refine Finset.sum_congr rfl fun φ _ ↦ ?_
          rw [← Finset.mul_prod_erase F.edges _ he₀F]; simp only [↓reduceIte, mul_comm (ψ _)]
          congr 1
          exact Finset.prod_congr rfl fun e he ↦ by rw [if_neg (Finset.mem_erase.mp he).1]
        obtain ⟨aVec, haVec⟩ := hE_wsc aSeq fun ψ ↦ by
          obtain ⟨a, ha⟩ := hconv₀ (modTest ψ)
          exact (ha.congr fun n ↦ haSeq ψ n).cauchySeq
        let bFun (x : Fin F.size → UI) : E :=
          (∏ e ∈ F.edges.erase e₀, lab e (W₀ (x e.1, x e.2))) • W₀ (x e₀.1, x e₀.2)
        have hbFun_int : Integrable bFun volume := by
          have := prob_pi F.size; set m := F.edges.card; have hne : F.edges.Nonempty := ⟨e₀, he₀F⟩
          have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hne.card_pos
          set Bop : ℝ := ∏ e ∈ F.edges.erase e₀, ‖lab e‖
          have haesm : AEStronglyMeasurable bFun volume :=
            (Finset.aestronglyMeasurable_fun_prod _ fun e he ↦
              (lab e).continuous.comp_aestronglyMeasurable (hW₀_aesm.comp_measurePreserving
                  (mp_pair (F.ordered e (Finset.mem_of_mem_erase he)).ne))).smul
              (hW₀_aesm.comp_measurePreserving (mp_pair (F.ordered e₀ he₀F).ne))
          have hdom : Integrable (fun x : Fin F.size → UI ↦
              Bop * ((∑ e ∈ F.edges, (u (x e.1, x e.2)) ^ (m : ℝ)) / (m : ℝ))) volume :=
            ((gFS _ fun e he ↦ int_mp (huint m hm1).1
                (mp_pair (F.ordered e he).ne)).div_const _).const_mul Bop
          have hall_u : ∀ᵐ x : Fin F.size → UI ∂volume, ∀ e ∈ F.edges,
              ‖W₀ (x e.1, x e.2)‖ ≤ u (x e.1, x e.2) :=
            (ae_ball_iff (Finset.countable_toSet F.edges)).mpr fun e he ↦
              (mp_pair (F.ordered e he).ne).quasiMeasurePreserving.ae hW₀_norm_le
          refine Integrable.mono' hdom haesm ?_
          filter_upwards [hall_u] with x hx
          dsimp only [bFun]; rw [norm_smul, rnA, Finset.abs_prod]
          calc (∏ e ∈ F.edges.erase e₀, |lab e (W₀ (x e.1, x e.2))|) * ‖W₀ (x e₀.1, x e₀.2)‖
              ≤ (∏ e ∈ F.edges.erase e₀, (‖lab e‖ * u (x e.1, x e.2))) * u (x e₀.1, x e₀.2) :=
                mul_le_mul (fprod_le (fun _ _ ↦ abs_nonneg _) fun e he ↦
                    ((lab e).le_opNorm _).trans (mlL
                      (hx e (Finset.mem_of_mem_erase he)) (norm_nonneg _)))
                  (hx e₀ he₀F) (norm_nonneg _)
                  (Finset.prod_nonneg fun e _ ↦ mul_nonneg (norm_nonneg (lab e)) (hunn _))
            _ = Bop * ∏ e ∈ F.edges, u (x e.1, x e.2) := by
                rw [Finset.prod_mul_distrib, mul_assoc, Finset.prod_erase_mul F.edges (fun e ↦ u (x
                  e.1, x e.2)) he₀F]
            _ ≤ Bop * ((∑ e ∈ F.edges, (u (x e.1, x e.2)) ^ (m : ℝ)) / (m : ℝ)) := by
                refine mlL ?_ (Finset.prod_nonneg fun e _ ↦ norm_nonneg (lab e))
                simpa only [Real.rpow_natCast] using
                  prod_mp F.edges hne (fun e ↦ u (x e.1, x e.2)) fun _ _ ↦ hunn _
        let bVec : E := ∫ x : Fin F.size → UI, bFun x
        have hbVec : ∀ ψ : E →L[ℝ] ℝ, graphonDensity (modTest ψ) W₀ = ψ bVec := by
          intro ψ; rw [← ψ.integral_comp_comm hbFun_int]; unfold graphonDensity
          refine iCA (evF fun x ↦ ?_)
          simp only [modTest, bFun, map_smul, smul_eq_mul]
          rw [← Finset.mul_prod_erase F.edges _ he₀F]; simp only [↓reduceIte, mul_comm (ψ _)]
          congr 1
          exact Finset.prod_congr rfl fun e he ↦ by rw [if_neg (Finset.mem_erase.mp he).1]
        have hab_eq : aVec = bVec := by
          refine sub_eq_zero.mp (norm_eq_zero.mp ?_)
          rw [hy_sup]
          have h0 : ∀ r : ℕ, |ySeq r (aVec - bVec)| = 0 := by
            intro r
            have hih := ih S' hS'F hS'card (fun e ↦ if e = e₀ then ySeq r else lab e) (by
              intro e he
              by_cases hee : e = e₀
              · exact ⟨r, if_pos hee⟩
              · rw [if_neg hee]
                exact hrest e (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp he).1,
                  fun hS ↦ (Finset.mem_sdiff.mp he).2 (Finset.mem_erase.mpr ⟨hee, hS⟩)⟩))
            have heq_yr : ySeq r aVec = ySeq r bVec := by
              rw [← hbVec (ySeq r)]
              exact tNU ((haVec (ySeq r)).congr fun n ↦ (haSeq (ySeq r) n).symm) hih
            rw [map_sub, heq_yr, sub_self, abs_zero]
          simp_rw [h0, ciSup_const]
        have hmt : modTest (lab e₀) = ⟨F.size, F.edges, F.ordered, lab⟩ := by
          simp only [modTest]; congr; ext e; split_ifs with h <;> simp [h]
        have ht := haVec (lab e₀); rw [hab_eq, ← hbVec (lab e₀)] at ht
        simpa only [← hmt] using ht.congr fun n ↦ (haSeq (lab e₀) n).symm
    exact hind F.edges.card F.edges (Finset.Subset.refl _) rfl F.label (by simp)
  let W (z : UI2) : X := (W₀ z : X)
  refine ⟨W, ⟨E.subtypeL.continuous.comp_aestronglyMeasurable hW₀_aesm,
    hW₀_sym.mono fun z hz ↦ congr_arg Subtype.val hz,
    fun p hp ↦ E.subtypeL.comp_memLp' (hW₀_memLp p hp)⟩, fun F ↦ ?_⟩
  let F₀ : Test E := ⟨F.size, F.edges, F.ordered, fun e ↦ (F.label e).comp E.subtypeL⟩
  exact hW₀_all F₀

/-! ## Section 6: Necessity (`wsc_of_represents`, `hasRNP_of_represents`) and main equivalence -/

/-- Necessity of weak sequential completeness (Otsuka Proposition 3.1), in every universe `u`. -/
theorem wsc_of_represents (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (hrep : Represents X) : WeaklySeqComplete X := by
  have := prob_1; have := prob_2; intro x hx
  let evalCLM (n : ℕ) : (X →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ (x n)
  have hpt_bdd : ∀ f : X →L[ℝ] ℝ, ∃ C : ℝ, ∀ n : ℕ, ‖evalCLM n f‖ ≤ C := by
    intro f; obtain ⟨C, hC⟩ := (hx f).isBounded_range.exists_norm_le
    exact ⟨C, fun n ↦ hC _ ⟨n, rfl⟩⟩
  obtain ⟨M, hM⟩ := banach_steinhaus hpt_bdd
  have hx_le : ∀ n : ℕ, ‖x n‖ ≤ max 0 M := fun n ↦ by
    obtain ⟨f, hf1, hfx⟩ := exists_dual_vector'' ℝ (x n)
    have h1 : |f (x n)| ≤ M * ‖f‖ := by
      simpa [evalCLM, rnA] using ((evalCLM n).le_opNorm f).trans (mlR (hM n) (norm_nonneg f))
    have hfx' : f (x n) = ‖x n‖ := hfx; rw [hfx', abs_of_nonneg (norm_nonneg _)] at h1
    rcases le_total 0 M with hM0 | hM0
    · rw [max_eq_right hM0]; exact h1.trans (by simpa using mlL hf1 hM0)
    · rw [max_eq_left hM0]; exact h1.trans (mul_nonpos_of_nonpos_of_nonneg hM0 (norm_nonneg f))
  let G (n : ℕ) : Target X := ⟨0, fun _ _ ↦ x n, fun _ _ ↦ rfl⟩
  have hmom : ∀ p : ℝ, 1 ≤ p → ∃ C : ℝ, ∀ n, moment p (G n) ≤ C := fun p hp ↦
    ⟨(max 0 M) ^ p, fun n ↦ by
      simp only [moment, G, Nat.zero_add, Nat.cast_one, one_pow, div_one, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, one_smul]
      exact Real.rpow_le_rpow (norm_nonneg _) (hx_le n) (by linarith)⟩
  have hconv : ∀ F : Test X, ∃ a : ℝ, Tendsto (fun n ↦ density F (G n)) atTop (𝓝 a) := by
    intro F
    choose limF hlimF using fun e ↦ csC (hx (F.label e))
    refine ⟨∏ e ∈ F.edges, limF e, ?_⟩
    have hd : ∀ n, density F (G n) = ∏ e ∈ F.edges, F.label e (x n) := fun n ↦ by simp [density, G]
    simp_rw [hd]
    exact tendsto_finsetProd F.edges fun e _ ↦ hlimF e
  obtain ⟨W, hW, hWconv⟩ := hrep G hmom hconv
  have hW_int : Integrable W volume := (hW.2.2 1 (by simp)).integrable (by simp)
  refine ⟨∫ z : UI2, W z, fun f ↦ ?_⟩
  let Ff : Test X :=
    { size := 2
      edges := {(0, 1)}
      ordered := fun e he ↦ by rw [Finset.mem_singleton.mp he]; change (0 : ℕ) < 1; omega
      label := fun _ ↦ f }
  have ht := hWconv Ff
  have hd : ∀ n, density Ff (G n) = f (x n) := fun n ↦ by simp [density, Ff, G]
  have hgd : graphonDensity Ff W = f (∫ z : UI2, W z) := by
    rw [← f.integral_comp_comm hW_int]; unfold graphonDensity; simp only [Ff, Finset.prod_singleton]
    exact mp_int (mp_pair (Fin.zero_ne_one : (0 : Fin 2) ≠ 1))
      (f.continuous.comp_aestronglyMeasurable hW_int.aestronglyMeasurable)
  simp_rw [hd] at ht; rwa [hgd] at ht

/-- Stone-Weierstrass and metrizable-product closed-set equality on `[-M, M]^ℕ`: if two measurable
maps `qMap, hMap : UI → (ℕ → Icc (-M) M)` agree on all finite coordinate-product moments, then
they induce the same pushforward measure on every closed subset of `[-M, M]^ℕ`. -/
private lemma kbox_cl_eq (M : ℝ) (qMap hMap : UI → (ℕ → Icc (-M) M))
    (hqm : Measurable qMap) (hhm : Measurable hMap)
    (hmom : ∀ L : List ℕ, (∫ x : UI, ∏ r : Fin L.length, ((qMap x (L.get r) : Icc (-M) M) : ℝ)) =
      (∫ x : UI, ∏ r : Fin L.length, ((hMap x (L.get r) : Icc (-M) M) : ℝ)))
    (F : Set (ℕ → Icc (-M) M)) (hF : IsClosed F) :
    M1 (qMap ⁻¹' F) = M1 (hMap ⁻¹' F) := by
  rcases F.eq_empty_or_nonempty with rfl | hFne
  · simp
  let Kbox := ℕ → Icc (-M) M
  have hi : ∀ (Φ : C(Kbox, ℝ)) (m : UI → Kbox), Measurable m →
      Integrable (fun x ↦ Φ (m x)) volume := fun Φ m hm ↦
    (integrable_const ‖Φ‖).mono' (Φ.continuous.measurable.comp hm).aestronglyMeasurable
      (evF fun _ ↦ ContinuousMap.norm_coe_le_norm Φ _)
  have hC : ∀ Φ : C(Kbox, ℝ), ∫ x : UI, Φ (qMap x) = ∫ x : UI, Φ (hMap x) := by
    let cd (j : ℕ) : C(Kbox, ℝ) := ⟨fun t ↦ (t j : ℝ), continuous_subtype_val.comp (continuous_apply
      j)⟩
    have hlp : ∀ (L : List ℕ) (t : Kbox),
        (L.map cd).prod t = ∏ r : Fin L.length, (t (L.get r) : ℝ) := fun L t ↦ by
      induction L with
      | nil => simp
      | cons j L' ih =>
        rw [List.map_cons, List.prod_cons, ContinuousMap.mul_apply, ih]
        exact (Fin.prod_univ_succ fun r : Fin (L'.length + 1) ↦ (t ((j :: L').get r) : ℝ)).symm
    let A := Algebra.adjoin ℝ (range cd)
    have htop := ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints A
      fun t₁ t₂ hne ↦ let ⟨j, hj⟩ := Function.ne_iff.mp hne
        ⟨cd j, ⟨cd j, Algebra.subset_adjoin ⟨j, rfl⟩, rfl⟩, fun h ↦ hj (Subtype.ext h)⟩
    let Lf (m : UI → Kbox) (hm : Measurable m) : C(Kbox, ℝ) →L[ℝ] ℝ := LinearMap.mkContinuous
      { toFun := fun Φ ↦ ∫ x : UI, Φ (m x)
        map_add' := fun Φ Ψ ↦ integral_add (hi Φ m hm) (hi Ψ m hm)
        map_smul' := fun c Φ ↦ by simpa using iCM c (fun x ↦ Φ (m x)) }
      1 (fun Φ ↦ (rnA _ ▸ aII).trans ((integral_mono (hi Φ m hm).abs (integrable_const ‖Φ‖) fun _ ↦
          rnA _ ▸ ContinuousMap.norm_coe_le_norm Φ _).trans_eq (by simp)))
    have hcl : IsClosed {Φ : C(Kbox, ℝ) | Lf qMap hqm Φ = Lf hMap hhm Φ} :=
      isClosed_eq (Lf qMap hqm).continuous (Lf hMap hhm).continuous
    have hA : (A : Set C(Kbox, ℝ)) ⊆ {Φ | Lf qMap hqm Φ = Lf hMap hhm Φ} := by
      have hM : ∀ Φ, Φ ∈ Submonoid.closure (range cd) →
          ∃ L : List ℕ, Φ = (L.map cd).prod := fun Φ hΦ ↦
        Submonoid.closure_induction (fun _ ⟨j, hj⟩ ↦ ⟨[j], by simp [← hj]⟩) ⟨[], by simp⟩
          (fun _ _ _ _ ⟨L₁, h₁⟩ ⟨L₂, h₂⟩ ↦ ⟨L₁ ++ L₂, by simp [h₁, h₂]⟩) hΦ
      intro Φ hΦ; have hΦ' : Φ ∈ Submodule.span ℝ (Submonoid.closure (range cd)) := by
        rwa [← Algebra.adjoin_eq_span]
      refine Submodule.span_induction (fun Ψ hΨ ↦ ?_) (by simp)
        (fun _ _ _ _ h₁ h₂ ↦ by change Lf qMap hqm _ = Lf hMap hhm _; rw [map_add, map_add, h₁, h₂])
        (fun c _ _ h₁ ↦ by change Lf qMap hqm _ = Lf hMap hhm _; rw [map_smul, map_smul, h₁]) hΦ'
      obtain ⟨L, rfl⟩ := hM Ψ hΨ
      change ∫ x : UI, (L.map cd).prod (qMap x) = ∫ x : UI, (L.map cd).prod (hMap x)
      simp_rw [hlp L]; exact hmom L
    exact fun Φ ↦ closure_minimal hA hcl (show Φ ∈ (A.topologicalClosure : Set C(Kbox, ℝ)) from
      htop.symm ▸ mem_univ Φ)
  have hw_sum : Summable (fun j : ℕ ↦ (1 : ℝ) / (2 : ℝ) ^ (j + 1)) := sum_2pow
  let pd (t s : Kbox) : ℝ := ∑' j : ℕ, (1 / (2 : ℝ) ^ (j + 1)) * min 1 |(t j : ℝ) - (s j : ℝ)|
  have hpd_s : ∀ t s : Kbox, Summable (fun j : ℕ ↦ (1 / (2 : ℝ) ^ (j + 1)) * min 1 |(t j : ℝ) - (s j
    : ℝ)|) :=
    fun t s ↦ Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (by positivity) (by positivity))
      (fun j ↦ m1R (by positivity) (min_le_left _ _)) hw_sum
  have hpd_c : Continuous (fun p : Kbox × Kbox ↦ pd p.1 p.2) :=
    continuous_tsum (fun j ↦ continuous_const.mul (continuous_const.min
      (((continuous_subtype_val.comp ((continuous_apply j).comp continuous_fst)).sub
        (continuous_subtype_val.comp ((continuous_apply j).comp continuous_snd))).abs)))
      hw_sum (fun j _ ↦ by
        rw [rnA, abs_of_nonneg (mul_nonneg (by positivity) (by positivity))]
        exact m1R (by positivity) (min_le_left _ _))
  have hpd_nn : ∀ t s, 0 ≤ pd t s := fun _ _ ↦
    tsum_nonneg fun _ ↦ mul_nonneg (by positivity) (by positivity)
  have hpd_tri : ∀ a b c, pd a c ≤ pd a b + pd b c := fun a b c ↦ by
    rw [← (hpd_s a b).tsum_add (hpd_s b c)]
    refine Summable.tsum_le_tsum (fun j ↦ ?_) (hpd_s a c) ((hpd_s a b).add (hpd_s b c))
    rw [← mul_add]; refine mlL ((min_le_min_left 1
      (abs_sub_le (a j : ℝ) (b j : ℝ) (c j : ℝ))).trans ?_) (by positivity)
    have n1 : 0 ≤ min (1 : ℝ) |(a j : ℝ) - (b j : ℝ)| := le_min zero_le_one (abs_nonneg _)
    have n2 : 0 ≤ min (1 : ℝ) |(b j : ℝ) - (c j : ℝ)| := le_min zero_le_one (abs_nonneg _)
    by_cases h1 : 1 ≤ |(a j : ℝ) - (b j : ℝ)|
    · linarith [min_eq_left h1, min_le_left (1 : ℝ) (|(a j : ℝ) - (b j : ℝ)| + |(b j : ℝ) - (c j :
        ℝ)|)]
    · by_cases h2 : 1 ≤ |(b j : ℝ) - (c j : ℝ)|
      · linarith [min_eq_left h2, min_le_left (1 : ℝ) (|(a j : ℝ) - (b j : ℝ)| + |(b j : ℝ) - (c j :
          ℝ)|)]
      · linarith [min_eq_right (le_of_not_ge h1), min_eq_right (le_of_not_ge h2),
          min_le_right (1 : ℝ) (|(a j : ℝ) - (b j : ℝ)| + |(b j : ℝ) - (c j : ℝ)|)]
  let dF (t : Kbox) : ℝ := ⨅ s : F, pd t s.1
  have : Nonempty F := hFne.to_subtype
  have hdF_nn : ∀ t, 0 ≤ dF t := fun t ↦ Real.iInf_nonneg fun s ↦ hpd_nn t s.1
  have hdF_c : Continuous dF := continuous_iff_continuousAt.mpr fun t₀ ↦
    Metric.tendsto_nhds.mpr fun ε hε ↦ (by
      have hcf : Continuous (fun t : Kbox ↦ pd t t₀) :=
        hpd_c.comp (continuous_id.prodMk continuous_const)
      have hct : Tendsto (fun t ↦ pd t t₀) (𝓝 t₀) (𝓝 0) := by
        have h0 : pd t₀ t₀ = 0 := by simp [pd]
        simpa only [h0] using hcf.tendsto t₀
      exact (hct.eventually (Metric.ball_mem_nhds (0 : ℝ) hε)).mono fun t ht ↦ by
        have hpt : pd t t₀ < ε := by
          have hm : dist (pd t t₀) 0 < ε := ht
          rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hpd_nn t t₀)] at hm
        have hpt' : pd t₀ t < ε := by
          rwa [show pd t₀ t = pd t t₀ from tsum_congr fun j ↦ by rw [abs_sub_comm]]
        have hbd : ∀ a, BddBelow (range fun s : F ↦ pd a s.1) := fun a ↦
          ⟨0, by rintro _ ⟨u, rfl⟩; exact hpd_nn a u.1⟩
        have hsub : ∀ a b, dF a - pd a b ≤ dF b := fun a b ↦ le_ciInf fun s : F ↦
          sub_le_iff_le_add'.mpr ((ciInf_le (hbd a) s).trans (hpd_tri a b s.1))
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith [hsub t₀ t], by linarith [hsub t t₀]⟩)
  have hdF_pos : ∀ {t}, t ∉ F → 0 < dF t := fun {t} ht ↦ by
    obtain ⟨s₀, hs₀F, hmin⟩ := hF.isCompact.exists_isMinOn hFne
      (hpd_c.comp (continuous_const.prodMk continuous_id)).continuousOn
    have hle : pd t s₀ ≤ dF t := le_ciInf fun s : F ↦ hmin s.2; refine lt_of_lt_of_le ?_ hle
    obtain ⟨j, hj⟩ := Function.ne_iff.mp (fun h : t = s₀ ↦ ht (h ▸ hs₀F))
    have hjp : 0 < (1 / (2 : ℝ) ^ (j + 1)) * min 1 |(t j : ℝ) - (s₀ j : ℝ)| :=
      mul_pos (by positivity) (lt_min zero_lt_one (abs_pos.mpr (sub_ne_zero.mpr
        (Subtype.coe_ne_coe.mpr hj))))
    exact lt_of_lt_of_le hjp ((hpd_s t s₀).le_tsum j fun _ _ ↦ mul_nonneg (by positivity) (by
      positivity))
  have hdF_z : ∀ {t}, t ∈ F → dF t = 0 := fun {t} ht ↦ le_antisymm
    ((ciInf_le ⟨0, by rintro _ ⟨u, rfl⟩; exact hpd_nn t u.1⟩ ⟨t, ht⟩).trans_eq (by simp [pd]))
      (hdF_nn t)
  let φn (n : ℕ) : C(Kbox, ℝ) := ⟨fun t ↦ max 0 (1 - ((n + 1 : ℕ) : ℝ) * dF t),
    continuous_const.max (continuous_const.sub (continuous_const.mul hdF_c))⟩
  have hlim : ∀ (m : UI → Kbox), Measurable m →
      Tendsto (fun n ↦ ∫ x : UI, φn n (m x)) atTop (𝓝 ((M1 (m ⁻¹' F)).toReal)) :=
    fun m hm ↦ by
      have hind : ∫ x : UI, (m ⁻¹' F).indicator (fun _ ↦ (1 : ℝ)) x =
          (M1 (m ⁻¹' F)).toReal := by
        rw [iIC _ (hF.measurableSet.preimage hm), smul_eq_mul, mul_one]; rfl
      rw [← hind]
      refine tDC (fun _ ↦ 1)
        (fun n ↦ ((φn n).continuous.measurable.comp hm).aestronglyMeasurable) (integrable_const 1)
        (fun n ↦ evF fun x ↦ by
          rw [rnA, abs_of_nonneg (le_max_left _ _)]
          exact max_le zero_le_one (sub_le_self _ (mul_nonneg (by positivity) (hdF_nn _))))
        (evF fun x ↦ ?_)
      by_cases hx : m x ∈ F
      · simp [φn, hx, hdF_z hx]
      · have hd : 0 < dF (m x) := hdF_pos hx; simp only [mem_preimage, hx, not_false_eq_true, iNM]
        refine tendsto_const_nhds.congr' (eventually_atTop.mpr ?_)
        obtain ⟨N, hN⟩ := exists_nat_gt (1 / dF (m x)); refine ⟨N, fun n hn ↦ (max_eq_left ?_).symm⟩
        have : (1 : ℝ) < ((n + 1 : ℕ) : ℝ) * dF (m x) := by
          have h1 : (1 : ℝ) < (N : ℝ) * dF (m x) := (div_lt_iff₀ hd).mp hN
          have h2 : (N : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : N ≤ n + 1)
          nlinarith
        linarith
  exact (ENNReal.toReal_eq_toReal_iff' (mNT _ _) (mNT _ _)).mp
    (tNU (hlim qMap hqm) ((hlim hMap hhm).congr fun n ↦ (hC (φn n)).symm))

private lemma ex_l1_dens {X : Type u} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (T : B1 →L[ℝ] X) (M : ℝ) (hMpos : 0 < M)
    (hTM : ‖T‖ ≤ M) (φ : X →L[ℝ] ℝ) :
    ∃ h : UI → ℝ, Measurable h ∧ (∀ x : UI, |h x| ≤ ‖φ‖ * M) ∧
      ∀ f : B1, φ (T f) = ∫ x : UI, f x * h x := by
  let inc : H1 →L[ℝ] B1 := LinearMap.mkContinuous
    { toFun := fun g ↦ ((Lp.memLp g).mono_exponent one_le_two).toLp g
      map_add' := fun g₁ g₂ ↦ by
        rw [Lp.ext_iff]
        filter_upwards [((Lp.memLp (g₁ + g₂)).mono_exponent one_le_two).coeFn_toLp,
          Lp.coeFn_add g₁ g₂, Lp.coeFn_add (((Lp.memLp g₁).mono_exponent one_le_two).toLp g₁)
            (((Lp.memLp g₂).mono_exponent one_le_two).toLp g₂),
          ((Lp.memLp g₁).mono_exponent one_le_two).coeFn_toLp,
          ((Lp.memLp g₂).mono_exponent one_le_two).coeFn_toLp] with x h12 ha ha' h1 h2
        simp only [Pi.add_apply] at ha ha'; rw [h12, ha, ha', h1, h2]
      map_smul' := fun c g ↦ by
        rw [Lp.ext_iff]
        filter_upwards [((Lp.memLp (c • g)).mono_exponent one_le_two).coeFn_toLp,
          Lp.coeFn_smul c g, Lp.coeFn_smul c (((Lp.memLp g).mono_exponent one_le_two).toLp g),
          ((Lp.memLp g).mono_exponent one_le_two).coeFn_toLp] with x hcg hs hs' hg
        simp only [RingHom.id_apply, Pi.smul_apply] at hs hs' ⊢; rw [hcg, hs, hs', hg] }
    1 (fun g ↦ by
      rw [one_mul, L1.norm_eq_integral_norm]
      refine (le_of_eq (iCA (((Lp.memLp g).mono_exponent one_le_two).coeFn_toLp.mono
        fun x h ↦ by
          change ‖(((Lp.memLp g).mono_exponent one_le_two).toLp g) x‖ = |g x|
          rw [h, rnA]))).trans (l1_le_l2 g))
  let ℓ : H1 →L[ℝ] ℝ := (φ.comp T).comp inc
  have hrz : ∃ hL : H1, ∀ g : H1, ⟪hL, g⟫ = ℓ g := by
    by_cases h0 : ℓ = 0
    · exact ⟨0, fun _ ↦ by simp [h0]⟩
    · obtain ⟨u₀, hu₀⟩ : ∃ u₀, ℓ u₀ ≠ 0 := by
        by_contra h; exact h0 (ContinuousLinearMap.ext fun g ↦ not_not.mp fun hg ↦ h ⟨g, hg⟩)
      let K0 : Submodule ℝ H1 := LinearMap.ker ℓ.toLinearMap
      have : K0.HasOrthogonalProjection := @Submodule.HasOrthogonalProjection.ofCompleteSpace
        ℝ _ _ _ _ K0 ((isClosed_singleton.preimage ℓ.continuous).completeSpace_coe)
      let v : H1 := K0ᗮ.starProjection u₀
      have hℓv : ℓ v ≠ 0 := by
        have h1 : ℓ (K0.starProjection u₀ + v) = ℓ u₀ := congr_arg ℓ (by simp [v])
        have h2 : ℓ (K0.starProjection u₀) = 0 := K0.starProjection_apply_mem u₀
        rw [map_add, h2, zero_add] at h1; rwa [h1]
      have hv0 : v ≠ 0 := fun h ↦ hℓv (by simp [h]); refine ⟨(ℓ v / ‖v‖ ^ 2) • v, fun g ↦ ?_⟩
      have ho : ⟪v, g - (ℓ g / ℓ v) • v⟫ = 0 := (Submodule.mem_orthogonal' K0 v).mp
        (K0ᗮ.starProjection_apply_mem u₀) _ (by
          change ℓ _ = 0; rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hℓv, sub_self])
      rw [inner_sub_right, inner_smul_right, iNS, sub_eq_zero] at ho
      have : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv0)
      rw [inner_smul_left, conj_trivial, ho]; field_simp
  let hL : H1 := hrz.choose
  have hℓ_eq : ∀ g : H1, ℓ g = ∫ x : UI, g x * hL x := fun g ↦ by
    rw [← hrz.choose_spec g, L2.inner_def]; exact iCA (evF
      fun z ↦ by change g z * hL z = g z * hL z; rfl)
  have hℓ_bd : ∀ g : H1, |∫ x : UI, g x * hL x| ≤ ‖φ‖ * M * ∫ x : UI, |g x| := by
    intro g; rw [← hℓ_eq g]
    calc |ℓ g| ≤ ‖φ‖ * ‖T (inc g)‖ := φ.le_opNorm _
      _ ≤ ‖φ‖ * (M * ‖inc g‖) := mlL
          ((T.le_opNorm _).trans (mlR hTM (norm_nonneg _))) (norm_nonneg _)
      _ = ‖φ‖ * M * ∫ x : UI, |g x| := by
          have hn : ‖inc g‖ = ∫ x : UI, |g x| := (L1.norm_eq_integral_norm _).trans
            (iCA (((Lp.memLp g).mono_exponent one_le_two).coeFn_toLp.mono fun x h ↦ by
              change ‖(((Lp.memLp g).mono_exponent one_le_two).toLp g) x‖ = |g x|
              rw [h, rnA]))
          rw [hn, mul_assoc]
  let hr : UI → ℝ := (lpM hL).mk hL
  have hrm : Measurable hr := (lpM hL).measurable_mk
  have hra : hr =ᵐ[volume] hL := (lpM hL).ae_eq_mk.symm
  have hrl : ∀ᵐ x : UI ∂volume, |hr x| ≤ ‖φ‖ * M := by
    have hε : ∀ n : ℕ, ∀ᵐ x : UI ∂volume, |hr x| ≤ ‖φ‖ * M + 1 / ((n + 1 : ℕ) : ℝ) := fun n ↦ by
      set B := ‖φ‖ * M + 1 / ((n + 1 : ℕ) : ℝ)
      have h0 : ∀ (S : Set UI) (s : ℝ), MeasurableSet S → |s| = 1 →
          (∀ x ∈ S, B < s * hr x) → M1 S = 0 := fun S s hSm hs1 hSg ↦ by
        have hm : MemLp (S.indicator fun _ : UI ↦ s) 2 volume :=
          MemLp.of_bound (measurable_const.indicator hSm).aestronglyMeasurable 1
            (evF fun x ↦ by by_cases hx : x ∈ S <;> simp [hx, hs1])
        have hi1 : ∫ x : UI, |(hm.toLp _) x| = (M1 S).toReal :=
          (iCA (g := S.indicator fun _ ↦ (1 : ℝ)) (hm.coeFn_toLp.mono fun x hx ↦ by
            rw [hx]; by_cases h : x ∈ S <;> simp [h, hs1])).trans
            (by rw [iIC _ hSm, smul_eq_mul, mul_one]; rfl)
        have hi2 : B * (M1 S).toReal ≤ ∫ x : UI, (hm.toLp _) x * hL x := by
          rw [show B * (M1 S).toReal = ∫ x : UI, S.indicator (fun _ ↦ B) x by
            rw [iIC _ hSm, smul_eq_mul, mul_comm]; rfl]
          refine integral_mono_ae ((integrable_const B).indicator hSm)
            ((Lp.memLp (hm.toLp _)).integrable_mul (Lp.memLp hL)) ?_
          filter_upwards [hm.coeFn_toLp, hra] with x hx hrx
          rw [hx, ← hrx]; by_cases h : x ∈ S <;> simp [h, fun hh : x ∈ S ↦ (hSg x hh).le]
        have hle := hi2.trans ((le_abs_self _).trans (hi1 ▸ hℓ_bd (hm.toLp _)))
        have hBp : ‖φ‖ * M < B := by linarith [show (0 : ℝ) < 1 / ((n + 1 : ℕ) : ℝ) by positivity]
        exact ((ENNReal.toReal_eq_zero_iff _).mp
          (by nlinarith [@ENNReal.toReal_nonneg (M1 S)])).resolve_right
          (mNT _ _)
      refine mem_ae_iff.mpr (measure_mono_null (fun x hx ↦ ?_) (measure_union_null
        (h0 {x | B < hr x} 1 (measurableSet_lt measurable_const hrm) (by norm_num)
          fun x (hx : B < hr x) ↦ by linarith)
        (h0 {x | hr x < -B} (-1) (measurableSet_lt hrm measurable_const) (by norm_num)
          fun x (hx : hr x < -B) ↦ by linarith)))
      rcases lt_abs.mp (not_le.mp (show ¬ |hr x| ≤ B from hx)) with h | h
      · exact Or.inl h
      · exact Or.inr (show hr x < -B by linarith)
    filter_upwards [ae_all_iff.mpr hε] with x hx
    exact ge_of_tendsto (by simpa only [one_div, Nat.cast_add, Nat.cast_one, add_zero] using
      (tendsto_const_nhds (x := ‖φ‖ * M)).add t1D)
      (evF hx)
  set C := ‖φ‖ * M; have hC0 : 0 ≤ C := mul_nonneg (norm_nonneg φ) hMpos.le
  let h (x : UI) : ℝ := max (-C) (min C (hr x))
  have hhm : Measurable h := measurable_const.max (measurable_const.min hrm)
  have hhb : ∀ x, |h x| ≤ C := fun x ↦ abs_le.mpr ⟨le_max_left _ _, max_le (by linarith)
    (min_le_left _ _)⟩
  have hha : h =ᵐ[volume] hL := by
    filter_upwards [hra, hrl] with x hrx hle
    rcases abs_le.mp hle with ⟨h1, h2⟩; dsimp only [h]; rw [min_eq_right h2, max_eq_right h1, hrx]
  have hfi : ∀ f : B1, Integrable (fun x : UI ↦ f x * h x) volume :=
    fun f ↦ Integrable.mono' ((L1.integrable_coeFn f).norm.mul_const C)
      ((lpM f).mul hhm.aestronglyMeasurable)
      (evF fun x ↦ by
        simp only [rnA, abs_mul]
        exact mlL (hhb x) (abs_nonneg _))
  let Λ : B1 →L[ℝ] ℝ := LinearMap.mkContinuous
    { toFun := fun f ↦ ∫ x : UI, f x * h x
      map_add' := fun f₁ f₂ ↦ by
        rw [← integral_add (hfi f₁) (hfi f₂)]
        exact iCA ((Lp.coeFn_add f₁ f₂).mono fun x hx ↦ by dsimp at hx ⊢; rw [hx, add_mul])
      map_smul' := fun a f ↦ by
        change ∫ x : UI, (a • f) x * h x = a * ∫ x : UI, f x * h x; rw [← iCM]
        exact iCA ((Lp.coeFn_smul a f).mono fun x hx ↦ by
          change (a • f) x * h x = a * (f x * h x)
          rw [hx, Pi.smul_apply, smul_eq_mul, mul_assoc]) }
    C (fun f ↦ (rnA _ ▸ aII).trans <|
      (integral_mono (hfi f).abs ((L1.integrable_coeFn f).norm.const_mul C) fun x ↦ by
        simp only [abs_mul, rnA, mul_comm C]
        exact mlL (hhb x) (abs_nonneg _)).trans_eq
      (by rw [iCM, L1.norm_eq_integral_norm]))
  refine ⟨h, hhm, hhb, fun f ↦ congr_fun ((ContinuousMap.toLp_denseRange (α := UI) (E := ℝ)
    M1 ℝ (p := 1) ENNReal.one_ne_top).equalizer (φ.comp T).continuous
    Λ.continuous (funext fun c ↦ ?_)) f⟩
  have hinc : inc (ContinuousMap.toLp 2 M1 ℝ c) =
      ContinuousMap.toLp 1 M1 ℝ c := by
    rw [Lp.ext_iff]
    filter_upwards [((Lp.memLp (ContinuousMap.toLp 2 M1 ℝ c)).mono_exponent
      one_le_two).coeFn_toLp, cTL (p := 2) (μ := M1)
      (𝕜 := ℝ) c, cTL (p := 1) (μ := M1) (𝕜 := ℝ) c]
      with x h1 h2 h3
    exact (h1.trans h2).trans h3.symm
  change φ (T (ContinuousMap.toLp 1 M1 ℝ c)) = _; rw [← hinc]; refine (hℓ_eq _).trans (iCA ?_)
  filter_upwards [cTL (p := 2) (μ := M1) (𝕜 := ℝ) c,
    cTL (p := 1) (μ := M1) (𝕜 := ℝ) c, hha] with x h2 h1 hh
  exact congr_arg₂ (· * ·) (h2.trans h1.symm) hh.symm

private lemma int_fprod_UI : ∀ (k : ℕ) (g : Fin k → UI → ℝ), (∀ r, Integrable (g r) volume) →
    (∫ y : Fin k → UI, ∏ r : Fin k, g r (y r)) = ∏ r : Fin k, ∫ t : UI, g r t
  | 0, _, _ => by simp
  | k + 1, g, hgi => by
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ M1) 0
    have htail : Integrable (fun z : Fin k → UI ↦ ∏ r : Fin k, g r.succ (z r)) volume := by
      clear hmp
      induction k with
      | zero => simp
      | succ m ih =>
        have hmp' := measurePreserving_piFinSuccAbove
          (fun _ : Fin (m + 1) ↦ M1) 0
        have hp : Integrable (fun p : UI × (Fin m → UI) ↦
            g (Fin.succ 0) p.1 * ∏ r : Fin m, g r.succ.succ (p.2 r)) volume :=
          (hgi _).mul_prod (ih (fun r ↦ g r.succ) (fun r ↦ hgi r.succ))
        exact ((hmp'.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mpr hp).congr
          (evF fun z ↦ (Fin.prod_univ_succ fun r : Fin (m + 1) ↦ g r.succ (z r)).symm)
    let fn (p : UI × (Fin k → UI)) : ℝ := g 0 p.1 * ∏ r : Fin k, g r.succ (p.2 r)
    have hfn_i : Integrable fn volume := (hgi 0).mul_prod htail
    have h1 : (∫ y : Fin (k + 1) → UI, ∏ r : Fin (k + 1), g r (y r)) = ∫ p, fn p :=
      (iCA (evF fun y ↦ Fin.prod_univ_succ _)).trans
        (hmp.integral_comp (MeasurableEquiv.measurableEmbedding _) fn)
    rw [h1, show (∫ p, fn p) = ∫ t : UI, ∫ z : Fin k → UI, fn (t, z) from integral_prod fn hfn_i,
      Fin.prod_univ_succ]
    simp_rw [fn, iCM]
    rw [iMC, int_fprod_UI k (fun r ↦ g r.succ) (fun r ↦ hgi r.succ)]

private def rCell (n : ℕ) (i : Fin (2 ^ n)) : Set UI :=
  {x : UI | (i.1 : ℝ) / (2 : ℝ) ^ n ≤ (x : ℝ) ∧ (x : ℝ) < ((i.1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n}

private noncomputable def rAvg (h : UI → ℝ) (n : ℕ) (x : UI) : ℝ :=
  ∑ i : Fin (2 ^ n), (rCell n i).indicator (fun _ ↦ (2 : ℝ) ^ n * ∫ y in rCell n i, h y) x

private lemma rAvg_th : (∀ n i, MeasurableSet (rCell n i)) ∧
    (∀ n (i j : Fin (2 ^ n)), i ≠ j → Disjoint (rCell n i) (rCell n j)) ∧
    (∀ n (i : Fin (2 ^ n)), M1 (rCell n i) = ENNReal.ofReal (1 / (2 : ℝ) ^ n)) ∧
    (∀ n i, MemLp ((rCell n i).indicator fun _ : UI ↦ (1 : ℝ)) 1 volume) ∧
    (∀ (h : UI → ℝ) (B : ℝ), Measurable h → 0 ≤ B → (∀ x, |h x| ≤ B) →
      (∀ n, Measurable (rAvg h n)) ∧ (∀ n x, |rAvg h n x| ≤ B) ∧
      Tendsto (fun n ↦ ∫ x : UI, |rAvg h n x - h x|) atTop (𝓝 0)) := by
  have hms : ∀ n (i : Fin (2 ^ n)), MeasurableSet (rCell n i) := fun n i ↦
    ms_dyCell n i.1
  have hdj : ∀ n (i j : Fin (2 ^ n)), i ≠ j → Disjoint (rCell n i) (rCell n j) :=
    fun n i j h ↦ dj_dyCell n (Fin.val_ne_of_ne h)
  have hvol : ∀ n (i : Fin (2 ^ n)),
      M1 (rCell n i) = ENNReal.ofReal (1 / (2 : ℝ) ^ n) := fun n i ↦ by
    rw [rCell, vol_UI_sub (by positivity)
      (dLR (by exact_mod_cast i.1.le_succ) (by positivity))
      ((div_le_one (by positivity)).mpr (by exact_mod_cast Nat.succ_le_of_lt i.2))]
    congr 1; push_cast; ring
  have hvr : ∀ n (i : Fin (2 ^ n)), M1.real (rCell n i) = 1 / (2 : ℝ) ^ n :=
    fun n i ↦ by rw [Measure.real, hvol n i, eTR (by positivity)]
  have hm1 : ∀ n i, MemLp ((rCell n i).indicator fun _ : UI ↦ (1 : ℝ)) 1 volume := fun n i ↦
    (memLp_const (1 : ℝ)).indicator (hms n i)
  have hgm : ∀ (g : UI → ℝ) (n : ℕ), Measurable (rAvg g n) := fun g n ↦
    Finset.measurable_sum _ fun i _ ↦ measurable_const.indicator (hms n i)
  have hl1 : ∀ (g : UI → ℝ), Integrable g volume → ∀ n,
      ∫ x : UI, |rAvg g n x| ≤ ∫ x : UI, |g x| := fun g hgi n ↦ by
    have hpt : ∀ x, |rAvg g n x| ≤
        ∑ i : Fin (2 ^ n), (rCell n i).indicator
          (fun _ ↦ (2 : ℝ) ^ n * ∫ y in rCell n i, |g y|) x := fun x ↦
      (fsA _ _).trans (fsL fun i _ ↦ by
        by_cases hx : x ∈ rCell n i
        · simp only [iOM hx, abs_mul, abs_of_pos (show (0 : ℝ) < (2 : ℝ) ^ n by positivity)]
          exact mlL aII (by positivity)
        · simp [hx])
    refine (integral_mono ((gFS _ fun i _ ↦
      (integrable_const _).indicator (hms n i)).mono' (hgm g n).norm.aestronglyMeasurable
      (evF fun x ↦ (rnA _).trans_le ((abs_of_nonneg (abs_nonneg _)).trans_le (hpt x))))
      (gFS _ fun i _ ↦ (integrable_const _).indicator (hms n i)) hpt).trans ?_
    rw [iFS _ fun i _ ↦ (integrable_const _).indicator (hms n i)]
    have hcn : ∀ i : Fin (2 ^ n), M1.real (rCell n i) *
        ((2 : ℝ) ^ n * ∫ y in rCell n i, |g y|) = ∫ y in rCell n i, |g y| := fun i ↦ by
      rw [hvr n i]; field_simp
    simp_rw [iIC _ (hms n _), smul_eq_mul, hcn]
    have hpdj : (↑(Finset.univ : Finset (Fin (2 ^ n))) : Set (Fin (2 ^ n))).PairwiseDisjoint
        (rCell n) := fun i _ j _ h ↦ hdj n i j h
    rw [← integral_biUnion_finset Finset.univ (fun i _ ↦ hms n i) hpdj (fun _ _ ↦
      hgi.abs.integrableOn)]
    exact setIntegral_le_integral hgi.abs (evF fun _ ↦ abs_nonneg _)
  refine ⟨hms, hdj, hvol, hm1, fun h B hhm hB hhb ↦ ⟨hgm h, fun n x ↦ ?_, ?_⟩⟩
  · by_cases hex : ∃ i : Fin (2 ^ n), x ∈ rCell n i
    · obtain ⟨i, hi⟩ := hex
      rw [rAvg, fSS i (fun j _ hj ↦ iNM
        (disjoint_left.mp (hdj n i j hj.symm) hi) _) (fun h ↦ (h (Finset.mem_univ i)).elim),
        iOM hi, abs_mul, abs_of_pos (show (0 : ℝ) < (2 : ℝ) ^ n by positivity)]
      refine (mlL (aII.trans
        ((setIntegral_mono_on ((integrable_const B).mono' hhm.aestronglyMeasurable
          (evF fun y ↦ (rnA _).trans_le (hhb y))).abs.integrableOn
          (integrable_const B).integrableOn (hms n i) fun y _ ↦ hhb y).trans_eq
          (by rw [setIntegral_const, smul_eq_mul, hvr n i]))) (by positivity)).trans_eq ?_
      field_simp
    · rw [rAvg, fSZ fun i _ ↦ iNM (fun hi ↦ hex ⟨i, hi⟩) _, abs_zero]; exact hB
  · have hhi : Integrable h volume := (integrable_const B).mono' hhm.aestronglyMeasurable
      (evF fun x ↦ (rnA _).trans_le (hhb x))
    have hhm1 : MemLp h 1 volume := memLp_one_iff_integrable.mpr hhi; refine mTA.mpr fun ε hε ↦ ?_
    obtain ⟨_, ⟨c, rfl⟩, hhc⟩ := mCl.mp
      (ContinuousMap.toLp_denseRange (α := UI) (E := ℝ) M1 ℝ (p := 1) ENNReal.one_ne_top
        (hhm1.toLp h)) (ε / 3) (by positivity)
    have hci : Integrable (fun x : UI ↦ c x) volume :=
      (L1.integrable_coeFn (ContinuousMap.toLp 1 M1 ℝ c)).congr (cTL (p := 1) (μ := M1) (𝕜 := ℝ) c)
    have hdif : ∫ x : UI, |h x - c x| < ε / 3 := by
      rw [dist_eq_norm, L1.norm_eq_integral_norm] at hhc; refine (le_of_eq (iCA ?_)).trans_lt hhc
      filter_upwards [Lp.coeFn_sub (hhm1.toLp h) (ContinuousMap.toLp 1 M1 ℝ c),
        hhm1.coeFn_toLp, cTL (p := 1) (μ := M1)
          (𝕜 := ℝ) c] with x hs h1 h2
      have hx : ((hhm1.toLp h - ContinuousMap.toLp 1 M1 ℝ c) : B1) x = h x - c x :=
        hs.trans (congr_arg₂ (· - ·) h1 h2)
      change |h x - c x| = _; rw [hx, rnA]
    obtain ⟨η, hη, huc⟩ := Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous c.continuous) (ε / 3) (by positivity)
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / η); refine ⟨N, fun n hn ↦ ?_⟩
    have h1n : (1 : ℝ) / (2 : ℝ) ^ n < η := (div_lt_iff₀ (by positivity)).mpr (by
      have h1 : (1 : ℝ) < (N : ℝ) * η := (div_lt_iff₀ hη).mp hN
      have h2 : (N : ℝ) ≤ (2 : ℝ) ^ n := (Nat.cast_le.mpr hn).trans
        (by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le)
      nlinarith)
    have hc_le : ∀ᵐ x : UI ∂volume, |rAvg c n x - c x| ≤ ε / 3 := by
      filter_upwards [mem_ae_iff.mpr vol_UI_lt1] with x (hx1 : (x : ℝ) < 1)
      have h2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      have hnn : 0 ≤ (2 : ℝ) ^ n * (x : ℝ) := mul_nonneg h2.le x.2.1
      let i : Fin (2 ^ n) := ⟨⌊(2 : ℝ) ^ n * (x : ℝ)⌋₊,
        (Nat.floor_lt hnn).mpr (by simpa using mul_lt_mul_of_pos_left hx1 h2)⟩
      have hfl1 : (2 : ℝ) ^ n * (x : ℝ) < ((i.1 + 1 : ℕ) : ℝ) := by
        dsimp only [i]; exact_mod_cast Nat.lt_floor_add_one ((2 : ℝ) ^ n * (x : ℝ))
      have hxi : x ∈ rCell n i := ⟨(div_le_iff₀ h2).mpr (by linarith [Nat.floor_le hnn]),
        (lt_div_iff₀ h2).mpr (by linarith)⟩
      rw [rAvg, fSS i (fun j _ hj ↦ iNM
        (disjoint_left.mp (hdj n i j hj.symm) hxi) _) (fun h ↦ (h (Finset.mem_univ i)).elim),
        iOM hxi]
      have hcx : c x = (2 : ℝ) ^ n * ∫ _ in rCell n i, c x := by
        rw [setIntegral_const, smul_eq_mul, hvr n i]; field_simp
      conv_lhs => rw [hcx]
      rw [← mul_sub, ← integral_sub hci.integrableOn (integrable_const _).integrableOn,
        abs_mul, abs_of_pos h2]
      refine (mlL (aII.trans ((setIntegral_mono_on (hci.sub (integrable_const _)).abs.integrableOn
          (integrable_const (ε / 3)).integrableOn (hms n i) fun y hy ↦ ?_).trans_eq
          (by rw [setIntegral_const, smul_eq_mul, hvr n i]))) h2.le).trans_eq (by field_simp)
      refine (huc (show dist y x < η from ?_)).le
      rw [Subtype.dist_eq, Real.dist_eq]
      exact (abs_lt.mpr ⟨by linarith [hy.1, hxi.2, show ((i.1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n -
        (i.1 : ℝ) / (2 : ℝ) ^ n = 1 / (2 : ℝ) ^ n by push_cast; ring],
        by linarith [hy.2, hxi.1, show ((i.1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n -
          (i.1 : ℝ) / (2 : ℝ) ^ n = 1 / (2 : ℝ) ^ n by push_cast; ring]⟩).trans h1n
    have hsub : ∀ x, rAvg h n x - rAvg c n x = rAvg (fun y ↦ h y - c y) n x := fun x ↦ by
      simp only [rAvg, ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hx : x ∈ rCell n i
      · simp [hx, ← mul_sub, integral_sub hhi.integrableOn hci.integrableOn]
      · simp [hx]
    have hdi1 : Integrable (fun x : UI ↦ |rAvg (fun y ↦ h y - c y) n x|) volume :=
      (gFS _ fun i _ ↦ (integrable_const _).indicator (hms n i)).abs.congr (evF fun _ ↦ rfl)
    have hdi2 : Integrable (fun x : UI ↦ |rAvg c n x - c x|) volume :=
      ((gFS _ fun i _ ↦ (integrable_const _).indicator (hms n i)).sub hci).abs
    have htri : ∫ x : UI, |rAvg h n x - h x| ≤
        (∫ x : UI, |rAvg (fun y ↦ h y - c y) n x|) +
        (∫ x : UI, |rAvg c n x - c x|) + ∫ x : UI, |h x - c x| := by
      have hdi12 : Integrable (fun x : UI ↦ |rAvg (fun y ↦ h y - c y) n x| +
          |rAvg c n x - c x|) volume := hdi1.add hdi2
      refine (integral_mono ((gFS _ fun i _ ↦ (integrable_const _).indicator (hms n i)).sub hhi).abs
        (hdi12.add (hhi.sub hci).abs) fun x ↦ ?_).trans_eq
        ((integral_add hdi12 (hhi.sub hci).abs).trans (by rw [integral_add hdi1 hdi2]; rfl))
      dsimp; rw [← hsub x]
      have h3 := abs_add_three (rAvg h n x - rAvg c n x) (rAvg c n x - c x) (c x - h x)
      rw [abs_sub_comm (c x) (h x)] at h3; exact (le_of_eq (by congr 1; ring)).trans h3
    have hc_int : ∫ x : UI, |rAvg c n x - c x| ≤ ε / 3 :=
      (integral_mono_ae hdi2 (integrable_const _) hc_le).trans_eq (by simp)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)]
    linarith [hl1 (fun y ↦ h y - c y) (hhi.sub hci) n]

private lemma ex_rnp_gr {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hrep : Represents X) (T : (UI →₁[volume] ℝ) →L[ℝ] X) (M : ℝ) (hMpos : 0 < M)
    (hT_le : ∀ f, ‖T f‖ ≤ M * ‖f‖)
    (hRep : (X →L[ℝ] ℝ) → UI → ℝ)
    (hh_meas : ∀ φ, Measurable (hRep φ))
    (hh_bds : ∀ φ x, |hRep φ x| ≤ ‖φ‖ * M)
    (hh_int : ∀ φ (f : UI →₁[volume] ℝ), φ (T f) = ∫ x : UI, f x * hRep φ x) :
    ∃ W : UI2 → X, IsGraphon W ∧ ∀ F : Test X,
      graphonDensity F W = ∫ x : Fin F.size → UI, ∏ e ∈ F.edges,
        ((hRep (F.label e) (x e.1) + hRep (F.label e) (x e.2)) / 2) := by
  have := prob_1
  let dyCell := rCell
  let dyAvg := rAvg
  obtain ⟨hdy_ms, hdjD, hdy_vol, hdy_mem1, hdAp⟩ := rAvg_th
  let bVec (n : ℕ) (i : Fin (2 ^ n)) : X :=
    ((2 : ℝ) ^ n) • T ((hdy_mem1 n i).toLp _)
  have hbNrm : ∀ n i, ‖bVec n i‖ ≤ M := by
    intro n i
    simp only [bVec, norm_smul, rnA, abs_of_pos (show (0 : ℝ) < (2 : ℝ) ^ n by positivity)]
    have hn1 : ‖(hdy_mem1 n i).toLp ((dyCell n i).indicator fun _ ↦ (1 : ℝ))‖ =
        (1 : ℝ) / (2 : ℝ) ^ n := by
      rw [L1.norm_eq_integral_norm]
      calc _ = ∫ x : UI, (dyCell n i).indicator (fun _ ↦ (1 : ℝ)) x := iCA
            ((hdy_mem1 n i).coeFn_toLp.mono fun x hx ↦ by
              rw [hx]; dsimp only [dyCell]
              by_cases h : x ∈ rCell n i <;> simp [h])
        _ = (1 : ℝ) / (2 : ℝ) ^ n := by
            rw [iIC _ (hdy_ms n i), smul_eq_mul, mul_one]; change (M1 (dyCell n i)).toReal = _
            rw [hdy_vol n i, eTR (by positivity)]
    calc (2 : ℝ) ^ n * ‖T ((hdy_mem1 n i).toLp _)‖
        ≤ (2 : ℝ) ^ n * (M * ((1 : ℝ) / (2 : ℝ) ^ n)) :=
          mlL (hn1 ▸ hT_le _) (by positivity)
      _ = M := by field_simp
  have hbPhi : ∀ φ n i, φ (bVec n i) = (2 : ℝ) ^ n * ∫ x in dyCell n i, hRep φ x := by
    intro φ n i; simp only [bVec, map_smul, smul_eq_mul, hh_int]; congr 1
    rw [← integral_indicator (hdy_ms n i)]; refine iCA ?_
    filter_upwards [(hdy_mem1 n i).coeFn_toLp] with x hx
    rw [hx]
    by_cases h : x ∈ rCell n i <;> simp [h]
  let G (n : ℕ) : Target X :=
    { sizePred := 2 ^ n - 1
      label := fun i j ↦
        let e : Fin (2 ^ n - 1 + 1) ≃ Fin (2 ^ n) := finCongr (by
          have : 1 ≤ 2 ^ n := Nat.one_le_two_pow; omega)
        (1 / 2 : ℝ) • (bVec n (e i) + bVec n (e j))
      symm := fun i j ↦ congr_arg ((1 / 2 : ℝ) • ·) (add_comm _ _) }
  have hG_mom : ∀ p : ℝ, 1 ≤ p → ∃ C : ℝ, ∀ n, moment p (G n) ≤ C := fun p hp ↦
    ⟨M ^ p, fun n ↦ by
      unfold moment
      have hle : ∀ i j : Fin ((G n).sizePred + 1), ‖(G n).label i j‖ ^ p ≤ M ^ p := fun i j ↦ by
        refine Real.rpow_le_rpow (norm_nonneg _) ?_ (by linarith)
        dsimp only [G]; rw [norm_smul, rnA, show |(1 / 2 : ℝ)| = 1 / 2 by norm_num]
        let ec : Fin (2 ^ n - 1 + 1) ≃ Fin (2 ^ n) :=
          finCongr (Nat.sub_add_cancel Nat.one_le_two_pow)
        linarith [norm_add_le (bVec n (ec i)) (bVec n (ec j)), hbNrm n (ec i), hbNrm n (ec j)]
      calc _ ≤ (∑ _i : Fin ((G n).sizePred + 1), ∑ _j : Fin ((G n).sizePred + 1), M ^ p) /
            (((G n).sizePred + 1 : ℕ) : ℝ) ^ 2 :=
            dLR
              (fsL fun i _ ↦ fsL fun j _ ↦ hle i j) (by positivity)
        _ = M ^ p := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              Nat.cast_add, Nat.cast_one, ← mul_assoc, ← sq]
            rw [mul_div_cancel_left₀ _ (by positivity)]⟩
  have hG_den : ∀ (F : Test X) (n : ℕ), density F (G n) =
      ∫ x : Fin F.size → UI, ∏ e ∈ F.edges,
        ((dyAvg (hRep (F.label e)) n (x e.1) + dyAvg (hRep (F.label e)) n (x e.2)) / 2) := by
    intro F n; have := prob_pi F.size
    have hcard : (G n).sizePred + 1 = 2 ^ n := by
      dsimp [G]; have : 1 ≤ 2 ^ n := Nat.one_le_two_pow; omega
    have hae : ∀ᵐ x : Fin F.size → UI ∂volume, ∀ i : Fin F.size, (x i : ℝ) < 1 :=
      ae_all_iff.mpr fun i ↦ (mp_eval i).quasiMeasurePreserving.ae (mem_ae_iff.mpr vol_UI_lt1)
    let eFin : Fin ((G n).sizePred + 1) ≃ Fin (2 ^ n) := finCongr hcard
    have hdisj := hdjD n
    have hcongr : (fun x : Fin F.size → UI ↦ ∏ e ∈ F.edges,
        ((dyAvg (hRep (F.label e)) n (x e.1) + dyAvg (hRep (F.label e)) n (x e.2)) / 2))
        =ᵐ[volume] fun x ↦ ∑ ψ : Fin F.size → Fin (2 ^ n),
          (univ.pi fun i ↦ dyCell n (ψ i)).indicator (fun _ ↦ ∏ e ∈ F.edges,
              ((F.label e (bVec n (ψ e.1)) + F.label e (bVec n (ψ e.2))) / 2)) x := by
      filter_upwards [hae] with x hx
      have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      let ψ₀ (i : Fin F.size) : Fin (2 ^ n) := ⟨⌊(2 : ℝ) ^ n * (x i : ℝ)⌋₊,
        Nat.floor_lt (mul_nonneg hpos.le (x i).2.1) |>.mpr (by have := hx i; push_cast; nlinarith)⟩
      have hmem₀ : x ∈ univ.pi fun i ↦ dyCell n (ψ₀ i) := fun i _ ↦
        ⟨(div_le_iff₀ hpos).mpr
          (by linarith [Nat.floor_le (mul_nonneg hpos.le (x i).2.1)]),
         (lt_div_iff₀ hpos).mpr
          (by push_cast; linarith [Nat.lt_floor_add_one ((2 : ℝ) ^ n * (x i : ℝ))])⟩
      rw [fSS ψ₀, iOM hmem₀]
      · refine Finset.prod_congr rfl fun e _ ↦ ?_
        have hon : ∀ (g : UI → ℝ) (j : Fin (2 ^ n)) {u : UI}, u ∈ dyCell n j →
            dyAvg g n u = (2 : ℝ) ^ n * ∫ y in dyCell n j, g y := fun g j {u} hu ↦ by
          dsimp only [dyAvg, rAvg]; rw [fSS j, iOM hu]
          · intro j' _ hne; exact iNM (fun h' ↦ disjoint_left.mp (hdjD n j' j hne) h' hu) _
          · exact fun h ↦ (h (Finset.mem_univ j)).elim
        rw [hon _ (ψ₀ e.1) (hmem₀ e.1 (mem_univ _)),
          hon _ (ψ₀ e.2) (hmem₀ e.2 (mem_univ _)), ← hbPhi, ← hbPhi]
      · intro ψ _ hne; refine iNM (fun h ↦ hne (funext fun i ↦ ?_)) _
        by_contra hi
        exact disjoint_left.mp (hdisj (ψ i) (ψ₀ i) hi) (h i (mem_univ i)) (hmem₀ i (mem_univ i))
      · exact fun h ↦ (h (Finset.mem_univ ψ₀)).elim
    rw [iCA hcongr, iFS _ fun ψ _ ↦
      (integrable_const _).indicator (MeasurableSet.univ_pi fun i ↦ hdy_ms n (ψ i))]
    rw [Finset.sum_congr rfl fun ψ _ ↦ (iIC _ (MeasurableSet.univ_pi fun i ↦ hdy_ms n (ψ i))).trans
        (smul_eq_mul _ _)]
    have hvol_pi : ∀ ψ : Fin F.size → Fin (2 ^ n),
        ((volume : Measure (Fin F.size → UI)) (univ.pi fun i ↦ dyCell n (ψ i))).toReal =
          1 / ((2 ^ n : ℕ) : ℝ) ^ F.size := fun ψ ↦ by
      change ((Measure.pi fun _ : Fin F.size ↦ M1) _).toReal = _
      rw [Measure.pi_pi]; simp only [dyCell, hdy_vol]
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ← ENNReal.ofReal_pow (by positivity), eTR (by positivity)]
      simp [one_div, inv_pow]
    have hcon_s : (∑ ψ : Fin F.size → Fin (2 ^ n),
        (volume : Measure (Fin F.size → UI)).real (univ.pi fun i ↦ rCell n (ψ i)) * ∏ e ∈ F.edges,
            ((F.label e (bVec n (ψ e.1)) + F.label e (bVec n (ψ e.2))) / 2)) =
        (∑ ψ : Fin F.size → Fin (2 ^ n), ∏ e ∈ F.edges,
            ((F.label e (bVec n (ψ e.1)) + F.label e (bVec n (ψ e.2))) / 2)) /
          ((2 ^ n : ℕ) : ℝ) ^ F.size := by
      rw [← one_div_mul_eq_div, Finset.mul_sum]
      exact Finset.sum_congr rfl fun ψ _ ↦ by rw [Measure.real, hvol_pi ψ]
    rw [hcon_s]; symm
    unfold density; refine congr_arg₂ (· / ·) ?_ (by rw [hcard])
    exact Fintype.sum_equiv (Equiv.piCongrRight fun _ ↦ eFin.symm) _ _ fun φ ↦
      Finset.prod_congr rfl fun e _ ↦ by
        simp [G, eFin, map_smul, map_add, smul_eq_mul, div_eq_inv_mul, mul_add]
  have hG_conv : ∀ F : Test X, Tendsto (fun n ↦ density F (G n)) atTop
      (𝓝 (∫ x : Fin F.size → UI, ∏ e ∈ F.edges,
        ((hRep (F.label e) (x e.1) + hRep (F.label e) (x e.2)) / 2))) := by
    intro F; have := prob_pi F.size; simp_rw [hG_den F]
    set B : ℝ := 1 + ∑ e ∈ F.edges, ‖F.label e‖ * M
    have hB1 : 1 ≤ B := by
      dsimp only [B]; linarith [Finset.sum_nonneg fun e (_ : e ∈ F.edges) ↦
        mul_nonneg (norm_nonneg (F.label e)) hMpos.le]
    have hle_B : ∀ e ∈ F.edges, ‖F.label e‖ * M ≤ B := fun e he ↦ by
      dsimp only [B]
      linarith [Finset.single_le_sum (fun e' _ ↦ mul_nonneg (norm_nonneg (F.label e')) hMpos.le) he]
    have hpLip : ∀ (S : Finset (Fin F.size × Fin F.size)) (a b : Fin F.size × Fin F.size → ℝ),
        (∀ e ∈ S, |a e| ≤ B) → (∀ e ∈ S, |b e| ≤ B) →
        |(∏ e ∈ S, a e) - (∏ e ∈ S, b e)| ≤ B ^ S.card * ∑ e ∈ S, |a e - b e| := by
      intro S; classical
      refine Finset.induction_on S (by simp) fun e S he ih a b ha hb ↦ ?_
      rw [Finset.prod_insert he, Finset.prod_insert he]
      have hpb : |∏ e' ∈ S, b e'| ≤ B ^ S.card := by
        rw [Finset.abs_prod]
        calc ∏ e' ∈ S, |b e'| ≤ ∏ _e' ∈ S, B :=
              fprod_le (fun _ _ ↦ abs_nonneg _) fun e' he' ↦ hb e' (Finset.mem_insert_of_mem he')
          _ = B ^ S.card := by simp
      have hae : |a e| ≤ B := ha e (Finset.mem_insert_self e S)
      have hih := ih a b (fun e' h ↦ ha e' (Finset.mem_insert_of_mem h))
        (fun e' h ↦ hb e' (Finset.mem_insert_of_mem h))
      calc |a e * ∏ e' ∈ S, a e' - b e * ∏ e' ∈ S, b e'|
          = |(a e - b e) * (∏ e' ∈ S, b e') + a e * ((∏ e' ∈ S, a e') - (∏ e' ∈ S, b e'))| :=
            congr_arg abs (by ring)
        _ ≤ |a e - b e| * |∏ e' ∈ S, b e'| +
              |a e| * |(∏ e' ∈ S, a e') - (∏ e' ∈ S, b e')| := by
            rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
        _ ≤ |a e - b e| * B ^ S.card + B * (B ^ S.card * ∑ e' ∈ S, |a e' - b e'|) :=
            add_le_add (mlL hpb (abs_nonneg _))
              (mul_le_mul hae hih (abs_nonneg _) (by positivity))
        _ ≤ B ^ (S.card + 1) * |a e - b e| + B ^ (S.card + 1) * ∑ e' ∈ S, |a e' - b e'| := by
            refine add_le_add ?_ (le_of_eq (by rw [pow_succ]; ring))
            rw [mul_comm]; exact mlR (pow_le_pow_right₀ hB1 (Nat.le_succ _)) (abs_nonneg _)
        _ = B ^ (insert e S).card * ∑ e' ∈ insert e S, |a e' - b e'| := by
            rw [Finset.card_insert_of_notMem he, Finset.sum_insert he, mul_add]
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero_norm
      (a := fun n ↦ B ^ F.edges.card * ∑ e ∈ F.edges,
        ∫ t : UI, |dyAvg (hRep (F.label e)) n t - hRep (F.label e) t|)
      (fun n ↦ ?_) ?_)
    · have hi1 : Integrable (fun x : Fin F.size → UI ↦ ∏ e ∈ F.edges,
          ((dyAvg (hRep (F.label e)) n (x e.1) + dyAvg (hRep (F.label e)) n (x e.2)) / 2))
          volume := MemLp.of_bound
        ((Finset.measurable_prod _ fun e _ ↦
          ((((hdAp _ _ (hh_meas _) (by positivity) (hh_bds _)).1 n).comp
            (measurable_pi_apply e.1)).add
          (((hdAp _ _ (hh_meas _) (by positivity) (hh_bds _)).1 n).comp
            (measurable_pi_apply e.2))).div_const 2).aestronglyMeasurable)
        (B ^ F.edges.card) (evF fun x ↦ by
          rw [rnA, Finset.abs_prod]
          calc _ ≤ ∏ _e ∈ F.edges, B := fprod_le (fun _ _ ↦ abs_nonneg _) fun e he ↦ by
                have h1 := ((hdAp _ _ (hh_meas _) (by positivity) (hh_bds _)).2.1 n (x e.1)).trans
                  (hle_B e he)
                have h2 := ((hdAp _ _ (hh_meas _) (by positivity) (hh_bds _)).2.1 n (x e.2)).trans
                  (hle_B e he)
                change |(dyAvg (hRep (F.label e)) n (x e.1) +
                  dyAvg (hRep (F.label e)) n (x e.2)) / 2| ≤ B
                rw [abs_div, show |(2 : ℝ)| = 2 by norm_num]
                linarith [abs_add_le (dyAvg (hRep (F.label e)) n (x e.1))
                  (dyAvg (hRep (F.label e)) n (x e.2))]
            _ = B ^ F.edges.card := by simp) |>.integrable le_rfl
      have hi2 : Integrable (fun x : Fin F.size → UI ↦ ∏ e ∈ F.edges,
          ((hRep (F.label e) (x e.1) + hRep (F.label e) (x e.2)) / 2)) volume :=
        MemLp.of_bound ((Finset.measurable_prod _ fun e _ ↦
            (((hh_meas _).comp (measurable_pi_apply e.1)).add
              ((hh_meas _).comp (measurable_pi_apply e.2))).div_const 2).aestronglyMeasurable)
          (B ^ F.edges.card) (evF fun x ↦ by
            rw [rnA, Finset.abs_prod]
            calc _ ≤ ∏ _e ∈ F.edges, B := fprod_le (fun _ _ ↦ abs_nonneg _) fun e he ↦ by
                  have h1 := (hh_bds (F.label e) (x e.1)).trans (hle_B e he)
                  have h2 := (hh_bds (F.label e) (x e.2)).trans (hle_B e he)
                  change |(hRep (F.label e) (x e.1) + hRep (F.label e) (x e.2)) / 2| ≤ B
                  rw [abs_div, show |(2 : ℝ)| = 2 by norm_num]
                  linarith [abs_add_le (hRep (F.label e) (x e.1)) (hRep (F.label e) (x e.2))]
              _ = B ^ F.edges.card := by simp) |>.integrable le_rfl
      rw [norm_norm, rnA, ← integral_sub hi1 hi2]; refine aII.trans ?_
      have hterm_i : ∀ (e : Fin F.size × Fin F.size) (v : Fin F.size),
          Integrable (fun x : Fin F.size → UI ↦
            |dyAvg (hRep (F.label e)) n (x v) - hRep (F.label e) (x v)|) volume := fun e v ↦
        (MemLp.of_bound (((continuous_abs.measurable.comp
            (((hdAp _ _ (hh_meas _) (by positivity) (hh_bds _)).1 n).sub
              (hh_meas _))).comp (measurable_pi_apply v)).aestronglyMeasurable)
          (2 * (‖F.label e‖ * M)) (evF fun x ↦ by
            simp only [Function.comp_apply, Pi.sub_apply]; rw [rnA, abs_abs]
            have hd1 := (hdAp (hRep (F.label e)) (‖F.label e‖ * M)
              (hh_meas (F.label e)) (by positivity) (hh_bds (F.label e))).2.1 n (x v)
            have hd2 := hh_bds (F.label e) (x v)
            have htr := abs_sub_le (rAvg (hRep (F.label e)) n (x v)) 0 (hRep (F.label e) (x v))
            rw [sub_zero, zero_sub, abs_neg] at htr
            linarith)).integrable le_rfl
      calc _ ≤ ∫ x : Fin F.size → UI, B ^ F.edges.card * ∑ e ∈ F.edges,
              (|dyAvg (hRep (F.label e)) n (x e.1) - hRep (F.label e) (x e.1)| +
               |dyAvg (hRep (F.label e)) n (x e.2) - hRep (F.label e) (x e.2)|) / 2 := by
            refine integral_mono (hi1.sub hi2).abs ((gFS _ fun e _ ↦
                ((hterm_i e e.1).add (hterm_i e e.2)).div_const 2).const_mul _) fun x ↦ ?_
            refine (hpLip F.edges _ _ (fun e he ↦ ?_) (fun e he ↦ ?_)).trans
              (mlL (fsL fun e _ ↦ ?_) (by positivity))
            · have h1 := ((hdAp _ _ (hh_meas _) (by positivity) (hh_bds _)).2.1 n (x e.1)).trans
                (hle_B e he)
              have h2 := ((hdAp _ _ (hh_meas _) (by positivity) (hh_bds _)).2.1 n (x e.2)).trans
                (hle_B e he)
              rw [abs_div, show |(2 : ℝ)| = 2 by norm_num]
              linarith [abs_add_le (dyAvg (hRep (F.label e)) n (x e.1))
                (dyAvg (hRep (F.label e)) n (x e.2))]
            · have h1 := (hh_bds (F.label e) (x e.1)).trans (hle_B e he)
              have h2 := (hh_bds (F.label e) (x e.2)).trans (hle_B e he)
              rw [abs_div, show |(2 : ℝ)| = 2 by norm_num]
              linarith [abs_add_le (hRep (F.label e) (x e.1)) (hRep (F.label e) (x e.2))]
            · have hid : (dyAvg (hRep (F.label e)) n (x e.1) +
                  dyAvg (hRep (F.label e)) n (x e.2)) / 2 -
                  (hRep (F.label e) (x e.1) + hRep (F.label e) (x e.2)) / 2 =
                ((dyAvg (hRep (F.label e)) n (x e.1) - hRep (F.label e) (x e.1)) +
                 (dyAvg (hRep (F.label e)) n (x e.2) - hRep (F.label e) (x e.2))) / 2 := by ring
              rw [hid, abs_div, show |(2 : ℝ)| = 2 by norm_num]
              exact dLR (abs_add_le _ _) (by norm_num)
        _ = B ^ F.edges.card * ∑ e ∈ F.edges,
              ∫ t : UI, |dyAvg (hRep (F.label e)) n t - hRep (F.label e) t| := by
            rw [iCM, iFS F.edges (f := fun e (x : Fin F.size → UI) ↦
                (|dyAvg (hRep (F.label e)) n (x e.1) - hRep (F.label e) (x e.1)| +
                 |dyAvg (hRep (F.label e)) n (x e.2) - hRep (F.label e) (x e.2)|) / 2)
              fun e _ ↦ ((hterm_i e e.1).add (hterm_i e e.2)).div_const 2]
            congr 1; refine Finset.sum_congr rfl fun e _ ↦ ?_
            have hev : ∀ v : Fin F.size,
                (∫ x : Fin F.size → UI, |dyAvg (hRep (F.label e)) n (x v) - hRep (F.label e) (x v)|)
                  =
                  ∫ t : UI, |dyAvg (hRep (F.label e)) n t - hRep (F.label e) t| := fun v ↦ by
              have hgm : AEStronglyMeasurable
                  (fun t : UI ↦ |dyAvg (hRep (F.label e)) n t - hRep (F.label e) t|) volume :=
                (continuous_abs.measurable.comp
                  (((hdAp _ _ (hh_meas _) (by positivity) (hh_bds _)).1 n).sub
                    (hh_meas _))).aestronglyMeasurable
              have hm := integral_map (mp_eval v).measurable.aemeasurable
                (f := fun t : UI ↦ |dyAvg (hRep (F.label e)) n t - hRep (F.label e) t|)
                (by rwa [(mp_eval v).map_eq])
              rw [(mp_eval v).map_eq] at hm; exact hm.symm
            rw [integral_div, integral_add (hterm_i e e.1) (hterm_i e e.2), hev e.1, hev e.2]; ring
    · simpa using (tFS F.edges fun e _ ↦
        (hdAp _ _ (hh_meas _) (by positivity) (hh_bds _)).2.2).const_mul (B ^ F.edges.card)
  obtain ⟨W, hW_gr, hW_cv⟩ := hrep G hG_mom fun F ↦ ⟨_, hG_conv F⟩
  exact ⟨W, hW_gr, fun F ↦ tNU (hW_cv F) (hG_conv F)⟩

/-- Necessity of the Radon-Nikodym property (Otsuka Theorem 3.6 and Corollary 3.9), proved in every
universe `u` via dyadic half-sum target graphs, star-density moments, Stone-Weierstrass on
`[-M, M]^ℕ`, and an explicit `F_{σδ}` Cauchy-set construction (without Lusin-Souslin). -/
theorem hasRNP_of_represents (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (hrep : Represents X) : HasRNP X := by
  have := prob_1; have := prob_2; intro T
  by_cases hT0 : ‖T‖ = 0
  · refine ⟨fun _ ↦ 0, by simp, fun f ↦ by simp [norm_eq_zero.mp hT0]⟩
  set M : ℝ := ‖T‖; have hMpos : 0 < M := lt_of_le_of_ne (norm_nonneg T) (Ne.symm hT0)
  have hL1_cd : ∃ D₀ : Set B1, D₀.Countable ∧ Dense D₀ := by
    let xMap : C(UI, ℝ) := ⟨Subtype.val, continuous_subtype_val⟩
    let Aalg : Subalgebra ℝ C(UI, ℝ) := Algebra.adjoin ℝ ({xMap} : Set C(UI, ℝ))
    have hsepA : Aalg.SeparatesPoints := fun u v huv ↦
      ⟨xMap, ⟨xMap, Algebra.subset_adjoin (mem_singleton xMap), rfl⟩, Subtype.coe_ne_coe.mpr huv⟩
    have htopA : Aalg.topologicalClosure = ⊤ :=
      ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints Aalg hsepA
    have hspan : (Aalg : Set C(UI, ℝ)) ⊆
        (Submodule.span ℝ (range fun k : ℕ ↦ xMap ^ k) : Set C(UI, ℝ)) := fun f hf ↦
      Algebra.adjoin_induction
        (fun g hg ↦ by
          rw [mem_singleton_iff.mp hg]
          exact Submodule.subset_span (show xMap ∈ range fun k : ℕ ↦ xMap ^ k from ⟨1, pow_one
            xMap⟩))
        (fun r ↦ by
          rw [Algebra.algebraMap_eq_smul_one]
          exact Submodule.smul_mem _ r
            (Submodule.subset_span (show (1 : C(UI, ℝ)) ∈ range fun k : ℕ ↦ xMap ^ k from ⟨0,
              pow_zero xMap⟩)))
        (fun _ _ _ _ h1 h2 ↦ Submodule.add_mem _ h1 h2)
        (fun _ _ _ _ h1 h2 ↦ Submodule.span_induction (fun _ ⟨i, hi⟩ ↦
            Submodule.span_induction (fun _ ⟨j, hj⟩ ↦ by
                rw [← hi, ← hj, ← pow_add]; exact Submodule.subset_span ⟨i + j, rfl⟩)
              (by simp) (fun _ _ _ _ ha hb ↦ by rw [mul_add]; exact Submodule.add_mem _ ha hb)
              (fun c _ _ ha ↦ by rw [mul_smul_comm]; exact Submodule.smul_mem _ c ha) h2)
            (by simp) (fun _ _ _ _ ha hb ↦ by rw [add_mul]; exact Submodule.add_mem _ ha hb)
            (fun c _ _ ha ↦ by rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ha) h1) hf
    obtain ⟨C₀, _, hC₀_cnt, hC₀_cl⟩ :=
      (sep_span (countable_range fun k : ℕ ↦ xMap ^ k)).closure.exists_countable_dense_subset
    have hC₀_dense : Dense C₀ := fun f ↦ hC₀_cl <|
      closure_mono hspan (show f ∈ (Aalg.topologicalClosure : Set C(UI, ℝ)) by rw [htopA]; trivial)
    let toL1 : C(UI, ℝ) →L[ℝ] B1 :=
      ContinuousMap.toLp (E := ℝ) 1 M1 ℝ
    exact ⟨toL1 '' C₀, hC₀_cnt.image (fun f ↦ toL1 f),
      (ContinuousMap.toLp_denseRange ℝ M1 ℝ (p := 1)
        ENNReal.one_ne_top).dense_image toL1.continuous hC₀_dense⟩
  obtain ⟨D₀, hD₀_cnt, hD₀_dense⟩ := hL1_cd
  let E : Submodule ℝ X := (Submodule.span ℝ (T '' D₀)).topologicalClosure
  have hE_closed : IsClosed (E : Set X) := Submodule.isClosed_topologicalClosure _
  have hE_comp : CompleteSpace E := hE_closed.completeSpace_coe
  have hE_sep : TopologicalSpace.SeparableSpace E :=
    TopologicalSpace.IsSeparable.separableSpace (sep_span (Set.Countable.image hD₀_cnt T)).closure
  have hT_mem : ∀ f, T f ∈ E := fun f ↦ by
    obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.mp (hD₀_dense f)
    exact hE_closed.mem_of_tendsto (T.continuous.continuousAt.tendsto.comp hlim) (evF fun n ↦
        Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨u n, hu n, rfl⟩))
  have hscalar : ∀ φ : X →L[ℝ] ℝ, ∃ h : UI → ℝ, Measurable h ∧
      (∀ x : UI, |h x| ≤ ‖φ‖ * M) ∧
      (∀ f : B1, φ (T f) = ∫ x : UI, f x * h x) := by
    exact ex_l1_dens T M hMpos le_rfl
  choose hRep hh_meas hh_bds hh_int using hscalar
  let dyCell := rCell
  let dyAvg := rAvg
  obtain ⟨hdy_ms, hdjD, hdy_vol, hdy_mem1, hdAp⟩ := rAvg_th
  obtain ⟨W, hW, hWhf⟩ := ex_rnp_gr hrep T M hMpos
    (fun f ↦ (T.le_opNorm f).trans (mlR
      (by linarith) (norm_nonneg f)))
    hRep hh_meas hh_bds hh_int
  have hW_eq : ∀ F : Test X, graphonDensity F W =
      ∫ x : Fin F.size → UI, ∏ e ∈ F.edges,
        ((hRep (F.label e) (x e.1) + hRep (F.label e) (x e.2)) / 2) :=
    fun F ↦ hWhf F
  have hone_mem1 : MemLp (fun _ : UI ↦ (1 : ℝ)) 1 volume := memLp_const 1
  let oneL1 : B1 := hone_mem1.toLp _
  let D (x : UI) : X := (2 : ℝ) • (∫ y : UI, W (x, y)) - T oneL1
  have hD_aesm : AEStronglyMeasurable D volume :=
    (hW.1.integral_prod_right'.const_smul 2).sub aestronglyMeasurable_const
  have hW_int : ∀ m : ℕ, 1 ≤ m → Integrable (fun z : UI2 ↦ ‖W z‖ ^ m) volume := fun m hm ↦ by
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hmem := hW.2.2 m hm1
    exact (hmem.integrable_norm_rpow (by positivity : (ENNReal.ofReal (m : ℝ)) ≠ 0)
      ENNReal.ofReal_ne_top).congr (evF fun z ↦ by
        dsimp only; rw [eTR (Nat.cast_nonneg m), Real.rpow_natCast])
  have hDni : ∀ m : ℕ, 1 ≤ m → Integrable (fun x : UI ↦ ‖D x‖ ^ m) volume := by
    intro m hm
    have hmw_int : Integrable (fun x : UI ↦ ‖∫ y : UI, W (x, y)‖ ^ m) volume := by
      have hdom : Integrable (fun x : UI ↦ ∫ y : UI, ‖W (x, y)‖ ^ m) volume :=
        (hW_int m hm).integral_prod_left
      refine Integrable.mono' hdom (hW.1.integral_prod_right'.norm.pow m) ?_
      filter_upwards [((hW.2.2 1 (by simp)).integrable (by simp)).norm.prod_right_ae,
        (hW_int m hm).prod_right_ae] with x h1 hm'
      rw [rnA, abs_of_nonneg (by positivity)]
      have hjen : (∫ y : UI, ‖W (x, y)‖) ^ m ≤ ∫ y : UI, ‖W (x, y)‖ ^ m := by
        rcases eq_or_lt_of_le hm with rfl | hm2
        · simp
        · set I := ∫ y : UI, ‖W (x, y)‖; have hI0 : 0 ≤ I := integral_nonneg fun _ ↦ norm_nonneg _
          by_cases hIp : I = 0
          · rw [hIp, zero_pow (by omega)]; exact integral_nonneg fun _ ↦ by positivity
          · have hIpos : 0 < I := lt_of_le_of_ne hI0 (Ne.symm hIp)
            have hmp : (0 : ℝ) < (m : ℝ) := by positivity
            have hyoung : ∀ a : ℝ, 0 ≤ a →
                a ≤ (((m : ℝ) - 1) / m) * I + (1 / (m : ℝ)) * (a ^ m / I ^ (m - 1)) := fun a ha ↦ by
              have hw1 : 0 ≤ (1 : ℝ) / m := by positivity
              have hm1' : (1 : ℝ) ≤ m := by exact_mod_cast hm
              have hw2 : 0 ≤ ((m : ℝ) - 1) / m := div_nonneg (by linarith) hmp.le
              have hgm := Real.geom_mean_le_arith_mean2_weighted hw1 hw2
                (show 0 ≤ a ^ m / I ^ (m - 1) by positivity) hI0 (by field_simp; ring)
              have hlhs : (a ^ m / I ^ (m - 1)) ^ ((1 : ℝ) / m) * I ^ (((m : ℝ) - 1) / m) = a := by
                rw [Real.div_rpow (pow_nonneg ha m) (pow_nonneg hI0 _),
                  ← Real.rpow_natCast a m, ← Real.rpow_mul ha, mul_one_div_cancel hmp.ne',
                  Real.rpow_one, ← Real.rpow_natCast I (m - 1), ← Real.rpow_mul hI0,
                  div_mul_eq_mul_div, mul_div_assoc, ← Real.rpow_sub hIpos,
                  Nat.cast_sub hm, Nat.cast_one,
                  show ((m : ℝ) - 1) / m - ((m : ℝ) - 1) * (1 / m) = 0 by ring,
                  Real.rpow_zero, mul_one]
              linarith
            have hterm : Integrable (fun y : UI ↦
                (1 / (m : ℝ)) * (‖W (x, y)‖ ^ m / I ^ (m - 1))) volume :=
              (hm'.div_const _).const_mul _
            have hle_I : I ≤ (((m : ℝ) - 1) / m) * I +
                (1 / (m : ℝ)) * ((∫ y : UI, ‖W (x, y)‖ ^ m) / I ^ (m - 1)) :=
              (integral_mono h1 ((integrable_const _).add hterm)
                fun y ↦ hyoung _ (norm_nonneg _)).trans_eq
                (by
                  have ha := integral_add (μ := M1)
                    (integrable_const (((m : ℝ) - 1) / m * I)) hterm
                  refine ha.trans ?_
                  rw [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one,
                    smul_eq_mul, one_mul, iCM, integral_div])
            have h1m : (1 / (m : ℝ)) * I ≤
                (1 / (m : ℝ)) * ((∫ y : UI, ‖W (x, y)‖ ^ m) / I ^ (m - 1)) := by
              have : I - (((m : ℝ) - 1) / m) * I = (1 / (m : ℝ)) * I := by field_simp; ring
              linarith
            have hI_le := le_of_mul_le_mul_left h1m (show (0 : ℝ) < 1 / m by positivity)
            rwa [le_div_iff₀ (pow_pos hIpos _), ← pow_succ',
              show m - 1 + 1 = m by omega] at hI_le
      have _ := trivial; exact (pow_le_pow_left₀ (norm_nonneg _) (nII _) m).trans hjen
    have hpt : ∀ x, ‖D x‖ ^ m ≤ (2 : ℝ) ^ m *
        ((2 : ℝ) ^ m * ‖∫ y : UI, W (x, y)‖ ^ m + ‖T oneL1‖ ^ m) := fun x ↦ by
      have h1 : ‖D x‖ ≤ 2 * max (2 * ‖∫ y : UI, W (x, y)‖) ‖T oneL1‖ := by
        have htr := norm_sub_le ((2 : ℝ) • ∫ y : UI, W (x, y)) (T oneL1)
        rw [norm_smul, rnA, show |(2 : ℝ)| = 2 by norm_num] at htr; dsimp only [D]
        linarith [le_max_left (2 * ‖∫ y : UI, W (x, y)‖) ‖T oneL1‖,
          le_max_right (2 * ‖∫ y : UI, W (x, y)‖) ‖T oneL1‖]
      calc ‖D x‖ ^ m ≤ (2 * max (2 * ‖∫ y : UI, W (x, y)‖) ‖T oneL1‖) ^ m :=
            pow_le_pow_left₀ (norm_nonneg _) h1 m
        _ = (2 : ℝ) ^ m * (max (2 * ‖∫ y : UI, W (x, y)‖) ‖T oneL1‖) ^ m := mul_pow _ _ _
        _ ≤ _ := mlL (by
            rcases max_cases (2 * ‖∫ y : UI, W (x, y)‖) ‖T oneL1‖ with ⟨h, _⟩ | ⟨h, _⟩
            · rw [h, mul_pow]; linarith [pow_nonneg (norm_nonneg (T oneL1)) m]
            · rw [h]; linarith [show 0 ≤ (2 : ℝ) ^ m * ‖∫ y : UI, W (x, y)‖ ^ m by positivity])
            (by positivity)
    exact Integrable.mono' (((hmw_int.const_mul _).add (integrable_const _)).const_mul _)
      (hD_aesm.norm.pow m)
      (evF fun x ↦ by
        rw [rnA, abs_of_nonneg (by positivity)]; exact hpt x)
  have hStS : ∀ (k : ℕ) (φ : Fin k → (X →L[ℝ] ℝ)),
      (∫ x : UI, ∏ r : Fin k, (φ r (D x) + φ r (T oneL1))) =
      (∫ x : UI, ∏ r : Fin k, (hRep (φ r) x + φ r (T oneL1))) := by
    intro k φ; rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    let Fstar : Test X :=
      { size := k + 1
        edges := (Finset.univ : Finset (Fin k)).image fun r ↦ (0, r.succ)
        ordered := fun e he ↦ by obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp he; exact Fin.succ_pos r
        label := fun e ↦ if h : 0 < e.2.1 then φ ⟨e.2.1 - 1, by omega⟩ else 0 }
    have hid := hW_eq Fstar; have := prob_pi k
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ M1) 0
    have hlab_r : ∀ r : Fin k, Fstar.label (0, r.succ) = φ r := fun r ↦ by simp [Fstar]
    have hc_eq : ∀ r : Fin k, ∫ y : UI, hRep (φ r) y = φ r (T oneL1) := fun r ↦ by
      rw [hh_int (φ r) oneL1]; refine iCA ?_
      filter_upwards [hone_mem1.coeFn_toLp] with y hy
      rw [hy, one_mul]
    let rhsFun (p : UI × (Fin k → UI)) : ℝ :=
      ∏ r : Fin k, ((hRep (φ r) p.1 + hRep (φ r) (p.2 r)) / 2)
    have hrhs_eq : (∫ x : Fin (k + 1) → UI, ∏ e ∈ Fstar.edges,
        ((hRep (Fstar.label e) (x e.1) + hRep (Fstar.label e) (x e.2)) / 2)) =
        ((1 / 2 : ℝ) ^ k) * ∫ x₀ : UI, ∏ r : Fin k, (hRep (φ r) x₀ + φ r (T oneL1)) := by
      have hfeq : ∀ x : Fin (k + 1) → UI,
          ∏ e ∈ Fstar.edges, ((hRep (Fstar.label e) (x e.1) + hRep (Fstar.label e) (x e.2)) / 2) =
          rhsFun (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ UI) 0 x) := by
        intro x; rw [Finset.prod_image fun r₁ _ r₂ _ h ↦ Fin.succ_injective _ (Prod.mk.inj h).2]
        exact Finset.prod_congr rfl fun r _ ↦ by rw [hlab_r r]; rfl
      have hrhs_int : Integrable rhsFun volume := MemLp.of_bound
        ((Finset.measurable_prod _ fun r _ ↦ (((hh_meas _).comp measurable_fst).add
            ((hh_meas _).comp ((measurable_pi_apply r).comp measurable_snd))).div_const
            2).aestronglyMeasurable)
        (∏ r : Fin k, (‖φ r‖ * M)) (evF fun p ↦ by
          rw [rnA, Finset.abs_prod]
          exact fprod_le (fun _ _ ↦ abs_nonneg _) fun r _ ↦ by
            rw [abs_div, show |(2 : ℝ)| = 2 by norm_num]
            have h1 := (abs_add_le (hRep (φ r) p.1) (hRep (φ r) (p.2 r))).trans
              (add_le_add (hh_bds (φ r) p.1) (hh_bds (φ r) (p.2 r)))
            exact (dLR h1 zero_le_two).trans_eq (by ring)) |>.integrable le_rfl
      simp_rw [hfeq]
      have h1 : (∫ x : Fin (k + 1) → UI, rhsFun (MeasurableEquiv.piFinSuccAbove (fun _ ↦ UI) 0 x)) =
          ∫ p : UI × (Fin k → UI), rhsFun p :=
        hmp.integral_comp (MeasurableEquiv.measurableEmbedding _) rhsFun
      have h2 : (∫ p : UI × (Fin k → UI), rhsFun p) = ∫ x₀ : UI, ∫ y : Fin k → UI, rhsFun (x₀, y) :=
        integral_prod rhsFun hrhs_int
      rw [h1, h2, ← iCM]; refine iCA (evF fun x₀ ↦ ?_)
      dsimp only [rhsFun]
      have hpi_prod : (∫ y : Fin k → UI,
          ∏ r : Fin k, ((hRep (φ r) x₀ + hRep (φ r) (y r)) / 2)) =
          ∏ r : Fin k, ∫ t : UI, ((hRep (φ r) x₀ + hRep (φ r) t) / 2) :=
        int_fprod_UI k _ fun r ↦
          (MemLp.of_bound (((hh_meas (φ r)).const_add _).div_const 2).aestronglyMeasurable
            (‖φ r‖ * M)
              (evF fun t ↦ by
                rw [rnA, abs_div, show |(2 : ℝ)| = 2 by norm_num]
                linarith [abs_add_le (hRep (φ r) x₀) (hRep (φ r) t),
                  hh_bds (φ r) x₀, hh_bds (φ r) t])).integrable le_rfl
      rw [hpi_prod]
      have hfac : ∀ r : Fin k, ∫ t : UI, ((hRep (φ r) x₀ + hRep (φ r) t) / 2) =
          (1 / 2 : ℝ) * (hRep (φ r) x₀ + φ r (T oneL1)) := fun r ↦ by
        have hri : Integrable (hRep (φ r)) volume :=
          (MemLp.of_bound (hh_meas _).aestronglyMeasurable (‖φ r‖ * M)
            (evF fun t ↦ by
              simpa [rnA] using hh_bds (φ r) t)).integrable le_rfl
        rw [integral_div, integral_add (integrable_const _) hri, integral_const,
          Measure.real_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul, hc_eq r,
            one_div_mul_eq_div]
      simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    let lhsFun (p : UI × (Fin k → UI)) : ℝ := ∏ r : Fin k, φ r (W (p.1, p.2 r))
    have hlhs_eq : graphonDensity Fstar W =
        ((1 / 2 : ℝ) ^ k) * ∫ x₀ : UI, ∏ r : Fin k, (φ r (D x₀) + φ r (T oneL1)) := by
      unfold graphonDensity
      have hfeq : ∀ x : Fin (k + 1) → UI,
          ∏ e ∈ Fstar.edges, Fstar.label e (W (x e.1, x e.2)) =
          lhsFun (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ UI) 0 x) := fun x ↦ by
        rw [Finset.prod_image fun r₁ _ r₂ _ h ↦ Fin.succ_injective _ (Prod.mk.inj h).2]
        exact Finset.prod_congr rfl fun r _ ↦ by rw [hlab_r r]; rfl
      have hf_int : Integrable (fun x : Fin (k + 1) → UI ↦
          ∏ e ∈ Fstar.edges, Fstar.label e (W (x e.1, x e.2))) volume := by
        have := prob_pi (k + 1)
        have hne : Fstar.edges.Nonempty :=
          ⟨(0, (⟨0, hk⟩ : Fin k).succ), Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
        set d := Fstar.edges.card; set Bop := ∏ e ∈ Fstar.edges, ‖Fstar.label e‖
        exact Integrable.mono' (((gFS _ fun e he ↦ int_mp (hW_int d hne.card_pos)
              (mp_pair (Fstar.ordered e he).ne)).div_const _).const_mul Bop)
          (Finset.aestronglyMeasurable_fun_prod _ fun e he ↦
            (Fstar.label e).continuous.comp_aestronglyMeasurable
              (hW.1.comp_measurePreserving (mp_pair (Fstar.ordered e he).ne)))
          (evF fun x ↦ by
            rw [rnA, Finset.abs_prod]
            calc ∏ e ∈ Fstar.edges, |Fstar.label e (W (x e.1, x e.2))|
                ≤ ∏ e ∈ Fstar.edges, (‖Fstar.label e‖ * ‖W (x e.1, x e.2)‖) :=
                  fprod_le (fun _ _ ↦ abs_nonneg _) fun e _ ↦ (Fstar.label e).le_opNorm _
              _ = Bop * ∏ e ∈ Fstar.edges, ‖W (x e.1, x e.2)‖ := Finset.prod_mul_distrib
              _ ≤ _ := mlL (prod_mp Fstar.edges hne _ fun _ _ ↦ norm_nonneg _)
                  (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))
      have hlhs_int : Integrable lhsFun volume :=
        (hmp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mp
          (hf_int.congr (evF hfeq))
      simp_rw [hfeq]
      have h1 : (∫ x : Fin (k + 1) → UI, lhsFun (MeasurableEquiv.piFinSuccAbove (fun _ ↦ UI) 0 x)) =
          ∫ p : UI × (Fin k → UI), lhsFun p :=
        hmp.integral_comp (MeasurableEquiv.measurableEmbedding _) lhsFun
      have h2 : (∫ p : UI × (Fin k → UI), lhsFun p) = ∫ x₀ : UI, ∫ y : Fin k → UI, lhsFun (x₀, y) :=
        integral_prod lhsFun hlhs_int
      rw [h1, h2, ← iCM]; refine iCA ?_
      filter_upwards [((hW.2.2 1 (by simp)).integrable (by simp)).prod_right_ae] with x₀ hx₀
      dsimp only [lhsFun]; rw [int_fprod_UI k _ fun r ↦ (φ r).integrable_comp hx₀]
      have hfac : ∀ r : Fin k, ∫ t : UI, φ r (W (x₀, t)) =
          (1 / 2 : ℝ) * (φ r (D x₀) + φ r (T oneL1)) := fun r ↦ by
        rw [(φ r).integral_comp_comm hx₀]; simp only [D, map_sub, map_smul, smul_eq_mul]; ring
      simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hlhs_eq, hrhs_eq] at hid
    exact mul_left_cancel₀ (by positivity : ((1 / 2 : ℝ) ^ k) ≠ 0) hid
  have hmoments : ∀ (k : ℕ) (φ : Fin k → (X →L[ℝ] ℝ)),
      (∫ x : UI, ∏ r : Fin k, φ r (D x)) = (∫ x : UI, ∏ r : Fin k, hRep (φ r) x) := by
    intro k φ
    let c (r : Fin k) : ℝ := φ r (T oneL1)
    have hexp : ∀ (a : Fin k → ℝ),
        ∏ r : Fin k, a r =
          ∑ S : Finset (Fin k), (∏ r ∈ Sᶜ, (-c r)) * (∏ r ∈ S, (a r + c r)) := by
      intro a
      have h1 : ∏ r : Fin k, a r = ∏ r : Fin k, ((a r + c r) + (-c r)) :=
        Finset.prod_congr rfl fun r _ ↦ by ring
      rw [h1, Fintype.prod_add]; exact Finset.sum_congr rfl fun S _ ↦ mul_comm _ _
    have hsub_int1 : ∀ S : Finset (Fin k),
        Integrable (fun x : UI ↦ ∏ r ∈ S, (φ r (D x) + c r)) volume := by
      intro S; rcases S.eq_empty_or_nonempty with rfl | hne
      · simp
      have hterm : ∀ r : Fin k, Integrable (fun x : UI ↦ |φ r (D x) + c r| ^ S.card) volume := by
        intro r
        have hpt : ∀ x, |φ r (D x) + c r| ^ S.card ≤ (2 : ℝ) ^ S.card *
            (‖φ r‖ ^ S.card * ‖D x‖ ^ S.card + |c r| ^ S.card) := fun x ↦ by
          have habs : |φ r (D x) + c r| ≤ 2 * max (‖φ r‖ * ‖D x‖) |c r| := by
            have := (abs_add_le (φ r (D x)) (c r)).trans (add_le_add ((φ r).le_opNorm _) le_rfl)
            linarith [le_max_left (‖φ r‖ * ‖D x‖) |c r|, le_max_right (‖φ r‖ * ‖D x‖) |c r|]
          calc _ ≤ (2 * max (‖φ r‖ * ‖D x‖) |c r|) ^ S.card :=
                pow_le_pow_left₀ (abs_nonneg _) habs _
            _ = (2 : ℝ) ^ S.card * (max (‖φ r‖ * ‖D x‖) |c r|) ^ S.card := mul_pow _ _ _
            _ ≤ _ := mlL (by
                rcases max_cases (‖φ r‖ * ‖D x‖) |c r| with ⟨h, _⟩ | ⟨h, _⟩
                · rw [h, mul_pow]; linarith [pow_nonneg (abs_nonneg (c r)) S.card]
                · rw [h]; linarith [show 0 ≤ ‖φ r‖ ^ S.card * ‖D x‖ ^ S.card by positivity])
                (by positivity)
        exact Integrable.mono'
          ((((hDni S.card hne.card_pos).const_mul _).add (integrable_const _)).const_mul _)
          ((((φ r).continuous.comp_aestronglyMeasurable hD_aesm).add
            aestronglyMeasurable_const).norm.pow _)
          (evF fun x ↦ by
            rw [rnA, abs_of_nonneg (by positivity)]; exact hpt x)
      exact Integrable.mono' ((gFS S fun r _ ↦ hterm r).div_const _)
        (Finset.aestronglyMeasurable_fun_prod S fun r _ ↦
          ((φ r).continuous.comp_aestronglyMeasurable hD_aesm).add aestronglyMeasurable_const)
        (evF fun x ↦ by
          rw [rnA, Finset.abs_prod]
          exact prod_mp S hne _ fun _ _ ↦ abs_nonneg _)
    have hsub_int2 : ∀ S : Finset (Fin k),
        Integrable (fun x : UI ↦ ∏ r ∈ S, (hRep (φ r) x + c r)) volume := fun S ↦
      (MemLp.of_bound
        ((Finset.measurable_prod S fun r _ ↦ (hh_meas (φ r)).add_const _).aestronglyMeasurable)
        (∏ r ∈ S, (‖φ r‖ * M + |c r|)) (evF fun x ↦ by
          rw [rnA, Finset.abs_prod]
          exact fprod_le (fun _ _ ↦ abs_nonneg _) fun r _ ↦
            (abs_add_le _ _).trans (add_le_add (hh_bds (φ r) x) le_rfl))).integrable le_rfl
    conv_lhs => arg 2; ext x; rw [hexp (fun r ↦ φ r (D x))]
    conv_rhs => arg 2; ext x; rw [hexp (fun r ↦ hRep (φ r) x)]
    rw [iFS _ fun S _ ↦ (hsub_int1 S).const_mul _, iFS _ fun S _ ↦ (hsub_int2 S).const_mul _]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [iCM, iCM]; congr 1
    let eS : Fin S.card ≃ S := S.equivFin.symm
    have hS1 : ∀ x, ∏ r ∈ S, (φ r (D x) + c r) =
        ∏ i : Fin S.card, (φ (eS i).1 (D x) + φ (eS i).1 (T oneL1)) := fun x ↦
      (Finset.prod_coe_sort S fun r ↦ φ r (D x) + c r).symm.trans
        (Fintype.prod_equiv eS.symm _ _ fun r ↦ by simp [c])
    have hS2 : ∀ x, ∏ r ∈ S, (hRep (φ r) x + c r) =
        ∏ i : Fin S.card, (hRep (φ (eS i).1) x + φ (eS i).1 (T oneL1)) := fun x ↦
      (Finset.prod_coe_sort S fun r ↦ hRep (φ r) x + c r).symm.trans
        (Fintype.prod_equiv eS.symm _ _ fun r ↦ by simp [c])
    simp_rw [hS1, hS2]
    exact hStS S.card fun i ↦ φ (eS i).1
  have hD_in_E : ∀ᵐ x : UI ∂volume, D x ∈ E := by
    obtain ⟨SD, hSD_sep, hSD_ae⟩ := hD_aesm.isSeparable_ae_range
    obtain ⟨CD, _, hCD_cnt, hCD_cl⟩ := hSD_sep.exists_countable_dense_subset
    let mkX : X →L[ℝ] (X ⧸ E) :=
      E.mkQ.mkContinuous 1 (fun v ↦ by simpa using Submodule.Quotient.norm_mk_le E v)
    let Qsep : Submodule ℝ (X ⧸ E) := (Submodule.span ℝ (mkX '' CD)).topologicalClosure
    have : TopologicalSpace.SeparableSpace Qsep :=
      TopologicalSpace.IsSeparable.separableSpace (sep_span (hCD_cnt.image (fun v ↦ mkX v))).closure
    obtain ⟨η₀, _, hη₀_sup⟩ := ex_norming (E := Qsep)
    choose η₁ hη₁_ext _ using fun r ↦ exists_extension_norm_eq Qsep (η₀ r)
    let φE : ℕ → (X →L[ℝ] ℝ) := fun r ↦ (η₁ r).comp mkX
    have hφE_zero : ∀ r, ∀ᵐ x : UI ∂volume, φE r (D x) = 0 := fun r ↦ by
      have hzero_f : ∀ f : B1, ∫ x : UI, f x * hRep (φE r) x = 0 :=
        fun f ↦ by
          rw [← hh_int (φE r) f]
          have hq : (E.mkQ (T f)) = 0 := (Submodule.Quotient.mk_eq_zero E).mpr (hT_mem f)
          simp [φE, mkX, hq]
      have hmem1 : MemLp (hRep (φE r)) 1 volume :=
        MemLp.of_bound (hh_meas (φE r)).aestronglyMeasurable (‖φE r‖ * M)
          (evF fun x ↦ by
            simpa [rnA] using hh_bds (φE r) x)
      have hsq0 : ∫ x : UI, (hRep (φE r) x) ^ 2 = 0 := by
        rw [← hzero_f (hmem1.toLp _)]
        exact iCA (hmem1.coeFn_toLp.mono fun x hx ↦ by dsimp only; rw [hx, sq])
      have hD_sq0 : ∫ x : UI, (φE r (D x)) ^ 2 = 0 := by
        have hm := hmoments 2 (fun _ ↦ φE r)
        have hl : (fun x : UI ↦ ∏ _i : Fin 2, φE r (D x)) = fun x ↦ (φE r (D x)) ^ 2 := by
          ext x; simp [sq]
        have hr : (fun x : UI ↦ ∏ _i : Fin 2, hRep (φE r) x) = fun x ↦ (hRep (φE r) x) ^ 2 := by
          ext x; simp [sq]
        rw [hl, hr, hsq0] at hm; exact hm
      have hD_sqi : Integrable (fun x : UI ↦ (φE r (D x)) ^ 2) volume :=
        Integrable.mono' ((hDni 2 (by omega)).const_mul (‖φE r‖ ^ 2))
          (((φE r).continuous.comp_aestronglyMeasurable hD_aesm).pow 2)
          (evF fun x ↦ by
            rw [rnA, abs_pow, ← mul_pow]
            exact pow_le_pow_left₀ (abs_nonneg _) ((φE r).le_opNorm _) 2)
      filter_upwards [(integral_eq_zero_iff_of_nonneg_ae
        (evF fun _ ↦ sq_nonneg _) hD_sqi).mp hD_sq0] with x hx
      exact sq_eq_zero_iff.mp hx
    filter_upwards [hSD_ae, ae_all_iff.mpr hφE_zero] with x hxS h0
    have hq_mem : mkX (D x) ∈ Qsep :=
      closure_minimal (fun _ hq ↦ Submodule.le_topologicalClosure _ (Submodule.subset_span hq))
        (Submodule.isClosed_topologicalClosure _)
        (image_closure_subset_closure_image mkX.continuous ⟨D x, hCD_cl hxS, rfl⟩)
    let q : Qsep := ⟨mkX (D x), hq_mem⟩
    have hq0 : ‖q‖ = 0 := by
      rw [hη₀_sup q]
      have : ∀ r, |η₀ r q| = 0 := fun r ↦ by rw [← hη₁_ext r q]; simpa [q, φE] using h0 r
      simp [this]
    have hmk0 : Submodule.Quotient.mk (p := E) (D x) = 0 :=
      Subtype.ext_iff.mp (norm_eq_zero.mp hq0)
    exact (Submodule.Quotient.mk_eq_zero E).mp hmk0
  obtain ⟨ψ₀, hψ₀_norm, hψ₀_sup⟩ := ex_norming (E := E)
  choose ψ hψ_ext hψ_norm_eq using fun j ↦ exists_extension_norm_eq E (ψ₀ j)
  have hψ_le1 : ∀ j, ‖ψ j‖ ≤ 1 := fun j ↦ (hψ_norm_eq j).trans_le (hψ₀_norm j)
  let Kbox : Type := ℕ → Icc (-M) M
  let clampM (t : ℝ) : Icc (-M) M :=
    ⟨max (-M) (min M t), le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hclC : Continuous clampM :=
    (continuous_const.max (continuous_const.min continuous_id)).subtype_mk _
  have hclI : ∀ t : ℝ, |t| ≤ M → (clampM t : ℝ) = t := fun t ht ↦ by
    obtain ⟨h1, h2⟩ := abs_le.mp ht; simp [clampM, min_eq_right h2, max_eq_right h1]
  let hMap (x : UI) : Kbox := fun j ↦ clampM (hRep (ψ j) x)
  have hhMm : Measurable hMap := measurable_pi_lambda _ fun j ↦
    hclC.measurable.comp (hh_meas (ψ j))
  have hhMap_val : ∀ x j, (hMap x j : ℝ) = hRep (ψ j) x := fun x j ↦
    hclI _ ((hh_bds (ψ j) x).trans (by nlinarith [hψ_le1 j]))
  have hq_le_M : ∀ j : ℕ, ∀ᵐ x : UI ∂volume, |ψ j (D x)| ≤ M := by
    intro j
    have hε : ∀ n : ℕ, M1 {x | M + 1 / ((n + 1 : ℕ) : ℝ) < |ψ j (D x)|} = 0 := by
      intro n; set a := M + 1 / ((n + 1 : ℕ) : ℝ)
      have hapos : 0 < a := by dsimp [a]; positivity
      have hr_lt : M / a < 1 := (div_lt_one hapos).mpr (by
        dsimp [a]; linarith [show (0 : ℝ) < 1 / ((n + 1 : ℕ) : ℝ) by positivity])
      have hle_m : ∀ m : ℕ, 1 ≤ m →
          (M1 {x | a < |ψ j (D x)|}).toReal ≤ (M / a) ^ (2 * m) := by
        intro m hm; have hm2m := hmoments (2 * m) fun _ ↦ ψ j
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hm2m
        have hrhs_le : ∫ x : UI, (hRep (ψ j) x) ^ (2 * m) ≤ M ^ (2 * m) := by
          calc _ ≤ ∫ _x : UI, M ^ (2 * m) := integral_mono
                ((MemLp.of_bound (((hh_meas _).pow_const _).aestronglyMeasurable) (M ^ (2 * m))
                  (evF fun x ↦ by
                    rw [rnA, abs_pow]
                    exact pow_le_pow_left₀ (abs_nonneg _)
                      ((hh_bds _ x).trans (by nlinarith [hψ_le1 j])) _)).integrable le_rfl)
                (integrable_const _) fun x ↦ by
                  rw [← abs_of_nonneg (show 0 ≤ (hRep (ψ j) x) ^ (2 * m) by
                    rw [pow_mul]; exact pow_nonneg (sq_nonneg _) m),
                    abs_pow]
                  exact pow_le_pow_left₀ (abs_nonneg _)
                    ((hh_bds _ x).trans (by nlinarith [hψ_le1 j])) _
            _ = M ^ (2 * m) := by simp
        have hdi : Integrable (fun x : UI ↦ (ψ j (D x)) ^ (2 * m)) volume :=
          Integrable.mono' ((hDni (2 * m) (by omega)).const_mul 1)
            (((ψ j).continuous.comp_aestronglyMeasurable hD_aesm).pow _)
            (evF fun x ↦ by
              rw [one_mul, rnA, abs_pow]
              exact pow_le_pow_left₀ (abs_nonneg _) (((ψ j).le_opNorm _).trans
                  (m1L (norm_nonneg _) (hψ_le1 j))) _)
        have hlint_le : ENNReal.ofReal (a ^ (2 * m)) *
            M1 {x | a < |ψ j (D x)|} ≤ ENNReal.ofReal (M ^ (2 * m)) := by
          have hnn : ∀ x : UI, 0 ≤ (ψ j (D x)) ^ (2 * m) := fun x ↦ by
            rw [pow_mul]; exact pow_nonneg (sq_nonneg _) m
          calc _ ≤ ∫⁻ x : UI, ENNReal.ofReal ((ψ j (D x)) ^ (2 * m)) ∂volume :=
                (mul_le_mul_right (measure_mono fun x (hx : a < |ψ j (D x)|) ↦ show
                    ENNReal.ofReal (a ^ (2 * m)) ≤ ENNReal.ofReal ((ψ j (D x)) ^ (2 * m)) from
                    ENNReal.ofReal_le_ofReal (by
                      have he : |ψ j (D x)| ^ (2 * m) = (ψ j (D x)) ^ (2 * m) := by
                        rw [← abs_pow, abs_of_nonneg (hnn x)]
                      rw [← he]; exact pow_le_pow_left₀ hapos.le hx.le _)) _).trans
                  (mul_meas_ge_le_lintegral₀ (ENNReal.measurable_ofReal.comp_aemeasurable
                    hdi.aestronglyMeasurable.aemeasurable) _)
            _ = ENNReal.ofReal (∫ x : UI, (ψ j (D x)) ^ (2 * m)) :=
                (ofReal_integral_eq_lintegral_ofReal hdi (evF hnn)).symm
            _ ≤ ENNReal.ofReal (M ^ (2 * m)) := ENNReal.ofReal_le_ofReal (hm2m ▸ hrhs_le)
        have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint_le
        rw [ENNReal.toReal_mul, eTR (by positivity),
          eTR (by positivity)] at htr
        rw [div_pow, le_div_iff₀ (by positivity)]; linarith
      have h0 : (M1 {x | a < |ψ j (D x)|}).toReal = 0 :=
        le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds (by
          have hp : Tendsto (fun m : ℕ ↦ ((M / a) ^ 2) ^ m) atTop (𝓝 0) :=
            tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg _) (by
              have : 0 ≤ M / a := by positivity
              nlinarith)
          simpa only [← pow_mul] using hp)
          ((eventually_ge_atTop 1).mono hle_m)) ENNReal.toReal_nonneg
      exact (ENNReal.toReal_eq_zero_iff _).mp h0 |>.resolve_right (mNT _ _)
    have hall : ∀ᵐ x : UI ∂volume, ∀ n : ℕ, |ψ j (D x)| ≤ M + 1 / ((n + 1 : ℕ) : ℝ) :=
      ae_all_iff.mpr fun n ↦ mem_ae_iff.mpr (by
        have heq : {x : UI | |ψ j (D x)| ≤ M + 1 / ((n + 1 : ℕ) : ℝ)}ᶜ =
            {x : UI | M + 1 / ((n + 1 : ℕ) : ℝ) < |ψ j (D x)|} := by
          ext x; simp [not_le]
        rw [heq]; exact hε n)
    filter_upwards [hall] with x hx
    have hlimM : Tendsto (fun n : ℕ ↦ M + 1 / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 M) := by
      simpa only [Nat.cast_add, Nat.cast_one, add_zero] using (tendsto_const_nhds (x := M)).add t1D
    exact ge_of_tendsto hlimM (evF hx)
  have hψD_aem : ∀ j : ℕ, AEMeasurable (fun x : UI ↦ ψ j (D x)) volume :=
    fun j ↦ ((ψ j).continuous.comp_aestronglyMeasurable hD_aesm).aemeasurable
  let qMap (x : UI) : Kbox := fun j ↦ clampM ((hψD_aem j).mk (fun y ↦ ψ j (D y)) x)
  have hqMm : Measurable qMap :=
    measurable_pi_lambda _ fun j ↦ hclC.measurable.comp (hψD_aem j).measurable_mk
  have hqMap_ae : ∀ᵐ x : UI ∂volume, ∀ j : ℕ, (qMap x j : ℝ) = ψ j (D x) := by
    filter_upwards [ae_all_iff.mpr fun j ↦ (hψD_aem j).ae_eq_mk,
      ae_all_iff.mpr hq_le_M] with x hmk hle j
    dsimp only [qMap]; rw [← hmk j]; exact hclI _ (hle j)
  have hclE : ∀ F : Set Kbox, IsClosed F →
      M1 (qMap ⁻¹' F) = M1 (hMap ⁻¹' F) :=
    kbox_cl_eq M qMap hMap hqMm hhMm fun L ↦ by
      have h1 : (∫ x : UI, ∏ r : Fin L.length, (qMap x (L.get r) : ℝ)) =
          ∫ x : UI, ∏ r : Fin L.length, ψ (L.get r) (D x) :=
        iCA (hqMap_ae.mono fun x hx ↦ Finset.prod_congr rfl fun r _ ↦ hx _)
      have h2 : (∫ x : UI, ∏ r : Fin L.length, (hMap x (L.get r) : ℝ)) =
          ∫ x : UI, ∏ r : Fin L.length, hRep (ψ (L.get r)) x :=
        iCA (evF fun x ↦ Finset.prod_congr rfl fun r _ ↦ hhMap_val x _)
      rw [h1, h2]; exact hmoments L.length fun r ↦ ψ (L.get r)
  have hE_ne : Nonempty E := ⟨0⟩; obtain ⟨zSeq, hz_dense⟩ := TopologicalSpace.exists_dense_seq E
  let ballK (m k : ℕ) : Set Kbox :=
    {t : Kbox | ∀ j : ℕ, |(t j : ℝ) - ψ₀ j (zSeq m)| ≤ 1 / ((k + 1 : ℕ) : ℝ)}
  have hbKc : ∀ m k, IsClosed (ballK m k) := fun m k ↦ by
    have : ballK m k = ⋂ j : ℕ,
        {t : Kbox | |(t j : ℝ) - ψ₀ j (zSeq m)| ≤ 1 / ((k + 1 : ℕ) : ℝ)} := by
      ext t; simp [ballK]
    rw [this]
    exact isClosed_iInter fun j ↦ isClosed_le
      (((continuous_subtype_val.comp (continuous_apply j)).sub continuous_const).abs)
      continuous_const
  have hhUn : ∀ k : ℕ, ∀ᵐ x : UI ∂volume, ∃ m : ℕ, hMap x ∈ ballK m k := by
    intro k
    let FM (N : ℕ) : Set Kbox := ⋃ m ∈ Finset.range (N + 1), ballK m k
    have hFM_cl : ∀ N, IsClosed (FM N) := fun N ↦
      (Finset.range (N + 1)).finite_toSet.isClosed_biUnion fun m _ ↦ hbKc m k
    have hFM_mono : Monotone FM := fun a b h ↦
      iUnion₂_mono' fun m hm ↦ ⟨m, Finset.mem_range.mpr
        (lt_of_lt_of_le (Finset.mem_range.mp hm) (by omega)), Subset.rfl⟩
    have hunion_eq : ∀ (f : UI → Kbox),
        (⋃ N : ℕ, f ⁻¹' FM N) = {x : UI | ∃ m : ℕ, f x ∈ ballK m k} := by
      intro f; ext x; simp only [mem_iUnion, mem_preimage, FM, Finset.mem_range, mem_ofPred]
      exact ⟨fun ⟨_, m, _, h⟩ ↦ ⟨m, h⟩, fun ⟨m, h⟩ ↦ ⟨m, m, Nat.lt_succ_self m, h⟩⟩
    have hq_ae : ∀ᵐ x : UI ∂volume, ∃ m : ℕ, qMap x ∈ ballK m k := by
      filter_upwards [hD_in_E, hqMap_ae] with x hxE hqx
      obtain ⟨m, hm⟩ := Metric.denseRange_iff.mp hz_dense ⟨D x, hxE⟩
        (1 / ((k + 1 : ℕ) : ℝ)) (by positivity)
      rw [dist_eq_norm] at hm; refine ⟨m, fun j ↦ ?_⟩
      have he : ψ j (D x) = ψ₀ j ⟨D x, hxE⟩ := hψ_ext j ⟨D x, hxE⟩; rw [hqx j, he, ← map_sub]
      calc |ψ₀ j (⟨D x, hxE⟩ - zSeq m)|
          ≤ ‖ψ₀ j‖ * ‖⟨D x, hxE⟩ - zSeq m‖ := (ψ₀ j).le_opNorm _
        _ ≤ 1 * (1 / ((k + 1 : ℕ) : ℝ)) := mul_le_mul (hψ₀_norm j) hm.le (norm_nonneg _) zero_le_one
        _ = _ := one_mul _
    have hq_vol1 : M1 {x | ∃ m, qMap x ∈ ballK m k} = 1 := by
      have hc0 : M1 ({x | ∃ m, qMap x ∈ ballK m k}ᶜ) = 0 :=
        mem_ae_iff.mp hq_ae
      have hms : MeasurableSet {x | ∃ m, qMap x ∈ ballK m k} := by
        rw [← hunion_eq qMap]
        exact MeasurableSet.iUnion fun N ↦ (hFM_cl N).measurableSet.preimage hqMm
      have := prob_add_prob_compl (μ := M1) hms; rw [hc0, add_zero] at this; exact this
    have hh_vol1 : M1 {x | ∃ m, hMap x ∈ ballK m k} = 1 := by
      have hm_h : Monotone (fun N ↦ hMap ⁻¹' FM N) := fun _ _ h ↦ preimage_mono (hFM_mono h)
      have hm_q : Monotone (fun N ↦ qMap ⁻¹' FM N) := fun _ _ h ↦ preimage_mono (hFM_mono h)
      rw [← hunion_eq hMap, hm_h.measure_iUnion]; simp_rw [← hclE _ (hFM_cl _)]
      rw [← hm_q.measure_iUnion, hunion_eq qMap, hq_vol1]
    have hms_h : MeasurableSet {x | ∃ m, hMap x ∈ ballK m k} := by
      rw [← hunion_eq hMap]
      exact MeasurableSet.iUnion fun N ↦ (hFM_cl N).measurableSet.preimage hhMm
    refine mem_ae_iff.mpr ?_
    have := prob_add_prob_compl (μ := M1) hms_h; rw [hh_vol1] at this
    exact nonpos_iff_eq_zero.mp ((ENNReal.add_le_add_iff_left ENNReal.one_ne_top).mp
      (by simpa [add_zero] using this.le))
  classical
  let gStep (k : ℕ) (x : UI) : E :=
    if hex : ∃ m : ℕ, hMap x ∈ ballK m k then zSeq (Nat.find hex) else 0
  have hgSa : ∀ k, AEStronglyMeasurable (gStep k) volume := by
    intro k
    have hm_set : ∀ m, MeasurableSet {x : UI | hMap x ∈ ballK m k} := fun m ↦
      (hbKc m k).measurableSet.preimage hhMm
    let partG (N : ℕ) (x : UI) : E :=
      ∑ m ∈ Finset.range N,
        ({x : UI | hMap x ∈ ballK m k ∧ ∀ m' < m, hMap x ∉ ballK m' k}).indicator
          (fun _ ↦ zSeq m) x
    have hp_aesm : ∀ N, AEStronglyMeasurable (partG N) volume := fun N ↦
      (Finset.range N).aestronglyMeasurable_fun_sum fun m _ ↦ aestronglyMeasurable_const.indicator
        (by
          have heq : {x : UI | hMap x ∈ ballK m k ∧ ∀ m' < m, hMap x ∉ ballK m' k} =
              {x | hMap x ∈ ballK m k} ∩ ⋂ m' ∈ Finset.range m, ({x | hMap x ∈ ballK m' k}ᶜ) := by
            ext x; simp
          rw [heq]
          exact (hm_set m).inter (Finset.measurableSet_biInter _ fun m' _ ↦ (hm_set m').compl))
    refine aestronglyMeasurable_of_tendsto_ae atTop hp_aesm (evF fun x ↦ ?_)
    by_cases hex : ∃ m : ℕ, hMap x ∈ ballK m k
    · set m₀ := Nat.find hex
      have hm₀ : hMap x ∈ ballK m₀ k ∧ ∀ m' < m₀, hMap x ∉ ballK m' k :=
        ⟨Nat.find_spec hex, fun m' hm' ↦ Nat.find_min hex hm'⟩
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (m₀ + 1)] with N hN
      simp only [partG, gStep, dif_pos hex]
      have hm₀' : x ∈ {y : UI | hMap y ∈ ballK m₀ k ∧ ∀ m' < m₀, hMap y ∉ ballK m' k} := hm₀
      rw [fSS m₀, iOM hm₀']
      · intro m _ hne
        refine iNM
          (fun hm : x ∈ {y : UI | hMap y ∈ ballK m k ∧ ∀ m' < m, hMap y ∉ ballK m' k} ↦ ?_) _
        rcases lt_or_gt_of_ne hne with h | h
        · exact hm₀.2 m h hm.1
        · exact hm.2 m₀ h hm₀.1
      · exact fun h ↦ (h (Finset.mem_range.mpr hN)).elim
    · simp only [gStep, dif_neg hex]
      refine tendsto_const_nhds.congr fun N ↦ (fSZ fun m _ ↦ iNM
          (fun hm : x ∈ {y : UI | hMap y ∈ ballK m k ∧ ∀ m' < m, hMap y ∉ ballK m' k} ↦
            hex ⟨m, hm.1⟩) _).symm
  have hgSc : ∀ x : UI, (∀ k : ℕ, ∃ m : ℕ, hMap x ∈ ballK m k) →
      ∃ v : E, Tendsto (fun k ↦ gStep k x) atTop (𝓝 v) ∧
        (∀ j : ℕ, ψ₀ j v = hRep (ψ j) x) ∧ ‖v‖ ≤ M := by
    intro x hall
    have hball : ∀ k j, |hRep (ψ j) x - ψ₀ j (gStep k x)| ≤ 1 / ((k + 1 : ℕ) : ℝ) := by
      intro k j; simp only [gStep, dif_pos (hall k), ← hhMap_val x j]
      exact Nat.find_spec (hall k) j
    have hcau : CauchySeq (fun k ↦ gStep k x) := by
      rw [mCS]; intro ε hε; obtain ⟨N, hN⟩ := exists_nat_gt (2 / ε); refine ⟨N, fun a ha b hb ↦ ?_⟩
      rw [dist_eq_norm, hψ₀_sup]
      have hlt1 : 1 / ((a + 1 : ℕ) : ℝ) + 1 / ((b + 1 : ℕ) : ℝ) < ε := by
        have ha' : 1 / ((a + 1 : ℕ) : ℝ) < ε / 2 := by
          rw [div_lt_iff₀ (by positivity)]
          have := (div_lt_iff₀ hε).mp (lt_of_lt_of_le hN (Nat.cast_le.mpr (show N ≤ a + 1
            by omega)))
          linarith
        have hb' : 1 / ((b + 1 : ℕ) : ℝ) < ε / 2 := by
          rw [div_lt_iff₀ (by positivity)]
          have := (div_lt_iff₀ hε).mp (lt_of_lt_of_le hN (Nat.cast_le.mpr (show N ≤ b + 1
            by omega)))
          linarith
        linarith
      refine lt_of_le_of_lt (ciSup_le fun j ↦ ?_) hlt1
      rw [map_sub]
      calc |ψ₀ j (gStep a x) - ψ₀ j (gStep b x)|
          = |(hRep (ψ j) x - ψ₀ j (gStep b x)) - (hRep (ψ j) x - ψ₀ j (gStep a x))| := congr_arg abs
            (by ring)
        _ ≤ |hRep (ψ j) x - ψ₀ j (gStep b x)| + |hRep (ψ j) x - ψ₀ j (gStep a x)| := abs_sub _ _
        _ ≤ _ := by linarith [hball a j, hball b j]
    obtain ⟨v, hv⟩ := csC hcau
    have hψv : ∀ j, ψ₀ j v = hRep (ψ j) x := fun j ↦ by
      have ht1 : Tendsto (fun k ↦ ψ₀ j (gStep k x)) atTop (𝓝 (ψ₀ j v)) :=
        (ψ₀ j).continuous.continuousAt.tendsto.comp hv
      have ht2 : Tendsto (fun k ↦ ψ₀ j (gStep k x)) atTop (𝓝 (hRep (ψ j) x)) :=
        tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero_norm
          (fun k ↦ by
            rw [rnA, rnA, abs_abs, abs_sub_comm]; simpa only [Nat.cast_add, Nat.cast_one] using
              hball k j)
          t1D)
      exact tNU ht1 ht2
    have hvn : ‖v‖ ≤ M := by
      rw [hψ₀_sup]; refine ciSup_le fun j ↦ ?_
      rw [hψv j]; exact (hh_bds (ψ j) x).trans (by nlinarith [hψ_le1 j])
    exact ⟨v, hv, hψv, hvn⟩
  let g₀ (x : UI) : E :=
    if hall : ∀ k, ∃ m, hMap x ∈ ballK m k then (hgSc x hall).choose else 0
  have hall_ae : ∀ᵐ x : UI ∂volume, ∀ k : ℕ, ∃ m : ℕ, hMap x ∈ ballK m k :=
    ae_all_iff.mpr hhUn
  have hg₀_aesm : AEStronglyMeasurable g₀ volume :=
    aestronglyMeasurable_of_tendsto_ae atTop hgSa
      (hall_ae.mono fun x hx ↦ by
        simp only [g₀, dif_pos hx]; exact (hgSc x hx).choose_spec.1)
  have hg₀_mem : MemLp g₀ ⊤ volume := MemLp.of_bound hg₀_aesm M
    (evF fun x ↦ by
      dsimp only [g₀]; split_ifs with hx
      · exact (hgSc x hx).choose_spec.2.2
      · simp [hMpos.le])
  let g (x : UI) : X := (g₀ x : X)
  have hg_mem : MemLp g ⊤ volume := E.subtypeL.comp_memLp' hg₀_mem; refine ⟨g, hg_mem, fun f ↦ ?_⟩
  have hint_fg : Integrable (fun x : UI ↦ f x • g₀ x) volume :=
    top_smul hg₀_mem (L1.integrable_coeFn f)
  have hdiff_zero : (⟨T f, hT_mem f⟩ : E) = ∫ x : UI, f x • g₀ x := by
    refine sub_eq_zero.mp (norm_eq_zero.mp ?_)
    rw [hψ₀_sup]
    have h0 : ∀ j, |ψ₀ j (⟨T f, hT_mem f⟩ - ∫ x : UI, f x • g₀ x)| = 0 := fun j ↦ by
      rw [map_sub, ← (ψ₀ j).integral_comp_comm hint_fg]
      have hlhs : ψ₀ j ⟨T f, hT_mem f⟩ = ∫ x : UI, f x * hRep (ψ j) x := by
        rw [← hψ_ext j ⟨T f, hT_mem f⟩]; exact hh_int (ψ j) f
      have hrhs : ∫ x : UI, ψ₀ j (f x • g₀ x) = ∫ x : UI, f x * hRep (ψ j) x :=
        iCA (hall_ae.mono fun x hx ↦ by
          simp only [map_smul, smul_eq_mul, g₀, dif_pos hx, (hgSc x hx).choose_spec.2.1 j])
      rw [hlhs, hrhs, sub_self, abs_zero]
    simp_rw [h0, ciSup_const]
  have hcoe := congr_arg (E.subtypeL) hdiff_zero
  rw [← E.subtypeL.integral_comp_comm hint_fg] at hcoe; exact hcoe

/-- **Complete Characterization of the Graphon Representation Property (Otsuka Def. 2.2 &
Remark 4.6)**: A real Banach space `X` (in any universe `u`) has the unbounded (`⋂_{p < ∞} L^p`)
graphon representation property if and only if `X` is weakly sequentially complete and has the
Radon-Nikodym property. -/
theorem represents_iff (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] :
    Represents X ↔ WeaklySeqComplete X ∧ HasRNP X :=
  ⟨fun h ↦ ⟨wsc_of_represents X h, hasRNP_of_represents X h⟩,
   fun ⟨hw, hr⟩ ↦ represents_of_wsc_of_hasRNP X hw hr⟩

/-- **Negative Resolution of Otsuka's Existence Question (`arXiv:2607.26687`, Section 4.3,
Remark 4.6)**: In every universe `u`, there does not exist a real Banach space with weak sequential
completeness and the Radon-Nikodym property that fails the graphon representation property. -/
theorem arxiv_2607_26687 :
    ¬ ∃ (X : Type u) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X) (_ : CompleteSpace X),
        WeaklySeqComplete X ∧ HasRNP X ∧ ¬ Represents X := by
  rintro ⟨X, hG, hS, hC, hwsc, hrnp, hnrep⟩
  exact hnrep (@represents_of_wsc_of_hasRNP X hG hS hC hwsc hrnp)

end Arxiv260726687

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2607_26687.main) := by
  rintro ⟨X, hG, hS, hC, hwsc, hrnp, hnrep⟩
  apply hnrep
  let _ := hG; let _ := hS; let _ := hC
  intro G hmom hconv
  let G' (n : ℕ) : Arxiv260726687.Target X := ⟨(G n).sizePred, (G n).label, (G n).symm⟩
  have hrep' : Arxiv260726687.Represents X :=
    Arxiv260726687.represents_of_wsc_of_hasRNP X hwsc hrnp
  obtain ⟨W, hW, hWconv⟩ := hrep' G' hmom
    (fun F' ↦ hconv ⟨F'.size, F'.edges, F'.ordered, F'.label⟩)
  exact ⟨W, hW, fun F ↦ hWconv ⟨F.size, F.edges, F.ordered, F.label⟩⟩
