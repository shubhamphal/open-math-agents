import OMAStatements.S_mo_286612
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

namespace Mathoverflow286612

/-- The infinite q-Pochhammer symbol `(a; q)_inf = prod'_{n : Nat} (1 - a * q ^ n)`. -/
noncomputable def qPochhammer (a q : ℂ) : ℂ :=
  ∏' n : ℕ, (1 - a * q ^ n)

/-- The modified Jacobi theta function
`theta_q(z) = (q; q)_inf * (z; q)_inf * (q / z; q)_inf`. -/
noncomputable def thetaQ (q z : ℂ) : ℂ :=
  qPochhammer q q * qPochhammer z q * qPochhammer (q / z) q

/-- Jackson's q-Gamma function
`Gamma_q(z) = ((q; q)_inf / (q ^ z; q)_inf) * (1 - q) ^ (1 - z)`. -/
noncomputable def gammaQ (q z : ℂ) : ℂ :=
  (qPochhammer q q / qPochhammer (q ^ z) q) * (1 - q) ^ (1 - z)

/-- The modular-dual nome `q_1 = exp (-4 * pi ^ 2 / log (1 / q))` for `q in (0, 1)`. -/
noncomputable def dualBase (q : ℝ) : ℝ :=
  Real.exp (-4 * Real.pi ^ 2 / Real.log (1 / q))

/-- The logarithmic theta series
`zeta_q(w) = sum'_{n : Nat} (w * q ^ n / (1 - w * q ^ n))
  - sum'_{n : Nat} (q ^ (n + 1) / w / (1 - q ^ (n + 1) / w))`,
which equals `-w * theta_q'(w) / theta_q(w)` away from the zeros `w in q ^ Z`. -/
noncomputable def zetaQ (q w : ℂ) : ℂ :=
  (∑' n : ℕ, w * q ^ n / (1 - w * q ^ n)) -
    (∑' n : ℕ, (q ^ (n + 1) / w) / (1 - q ^ (n + 1) / w))

private noncomputable def g3 (q : ℝ) : ℝ := 4 * Real.pi ^ 2 / Real.log (1 / q)

private theorem g5 {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) : 0 < Real.log (1 / q) := by
  rw [one_div, Real.log_inv]; exact neg_pos.mpr (Real.log_neg hq0 hq1)

private theorem g6 {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) : 0 < g3 q :=
  div_pos (by positivity) (g5 hq0 hq1)

private theorem g7 (q : ℝ) : dualBase q = Real.exp (-g3 q) := by
  simp only [dualBase, g3, neg_div, neg_mul]

private theorem g8 (q : ℝ) : 0 < dualBase q := Real.exp_pos _

private theorem g9 {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) : dualBase q < 1 := by
  rw [g7, Real.exp_lt_one_iff]; exact neg_neg_of_pos (g6 hq0 hq1)

private theorem k0 {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) : dualBase (dualBase q) = q := by
  have hL : 0 < Real.log (1 / q) := g5 hq0 hq1; have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  rw [dualBase, one_div, g7, ← Real.exp_neg, neg_neg, Real.log_exp]; unfold g3
  have hEq : -4 * Real.pi ^ 2 / (4 * Real.pi ^ 2 / Real.log (1 / q)) = Real.log q := by
    have h1 : Real.log (1 / q) = -Real.log q := by rw [one_div, Real.log_inv]
    rw [h1]; field_simp
  rw [hEq, Real.exp_log hq0]

open Filter Topology in
private theorem k1 : Tendsto dualBase (𝓝[<] (1 : ℝ)) (𝓝 0) := by
  rw [Metric.tendsto_nhdsWithin_nhds]; intro e hε; have hpos : 0 < e := hε
  set M : ℝ := max 1 (-Real.log (min (e / 2) (1 / 2)))
  have f0 : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _); set η : ℝ := 4 * Real.pi ^ 2 / M
  have hη_pos : 0 < η := div_pos (by positivity) f0; set d : ℝ := min (1 / 2) (1 - Real.exp (-η))
  have hδ_pos : 0 < d := lt_min (by norm_num) (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith)))
  refine ⟨d, hδ_pos, fun q hq hdist => ?_⟩
  have f1 : q < 1 := hq; rw [Real.dist_eq, abs_of_neg (sub_neg.mpr f1)] at hdist
  have f2 : 0 < q := by
    have : d ≤ 1 / 2 := min_le_left _ _; linarith
  have f3 : Real.exp (-η) < q := by
    have : d ≤ 1 - Real.exp (-η) := min_le_right _ _; linarith
  have f4 : Real.log (1 / q) < η := by
    rw [one_div, Real.log_inv, neg_lt]; rw [← Real.log_exp (-η)]
    exact Real.log_lt_log (Real.exp_pos _) f3
  have f5 : 0 < Real.log (1 / q) := g5 f2 f1; have f6 : M < g3 q := by
    unfold g3; have hMη : M = 4 * Real.pi ^ 2 / η := by unfold η; field_simp
    rw [hMη]; exact div_lt_div_of_pos_left (by positivity) f5 f4
  rw [Real.dist_eq, sub_zero, abs_of_pos (g8 q), g7]
  have f7 : 0 < min (e / 2) (1 / 2) := lt_min (half_pos hε) (by norm_num)
  have hle : -g3 q < Real.log (min (e / 2) (1 / 2)) := by
    have : -Real.log (min (e / 2) (1 / 2)) ≤ M := le_max_right _ _; linarith
  calc Real.exp (-g3 q)
      < Real.exp (Real.log (min (e / 2) (1 / 2))) := Real.exp_lt_exp.mpr hle
    _ = min (e / 2) (1 / 2) := Real.exp_log f7
    _ ≤ e / 2 := min_le_left _ _
    _ < e := half_lt_self hε

open Complex in
private theorem k2 {q : ℝ} (hq : 0 < q) (z : ℂ) : (q : ℂ) ^ z = exp (z * (Real.log q : ℂ)) := by
  rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr hq.ne'), ofReal_log hq.le, mul_comm]

open Complex in
private theorem k3 {q : ℝ} (hq : 0 < q) (z : ℂ) : ‖(q : ℂ) ^ z‖ = q ^ z.re := by
  rw [k2 hq, norm_exp]; have hre : (z * (Real.log q : ℂ)).re = z.re * Real.log q := by simp [mul_re]
  rw [hre, Real.rpow_def_of_pos hq, mul_comm]

open Complex in
private theorem k4 {q : ℝ} (hq : 0 < q) (w z : ℂ) : (q : ℂ) ^ (w + z) = (q : ℂ) ^ w * (q : ℂ) ^ z :=
  cpow_add w z (ofReal_ne_zero.mpr hq.ne')

open Complex in
open Real (pi) in
private theorem k5 {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (z : ℂ) :
    (q : ℂ) ^ ((z + (g3 q : ℂ)) / (2 * ↑pi * I)) = (q : ℂ) ^ (z / (2 * ↑pi * I)) := by
  have hpi : (pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hL : Real.log (1 / q) ≠ 0 := (g5 hq0 hq1).ne'
  have hLc : (Real.log (1 / q) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hL; rw [add_div, k4 hq0]
  suffices h1 : (q : ℂ) ^ ((g3 q : ℂ) / (2 * ↑pi * I)) = 1 by
    rw [h1, mul_one]
  rw [k2 hq0]; have f0 : (Real.log q : ℂ) = -(Real.log (1 / q) : ℂ) := by
    push_cast [one_div, Real.log_inv]; ring
  have f1 : (g3 q : ℂ) / (2 * ↑pi * I) * (Real.log q : ℂ) = 2 * ↑pi * I := by
    unfold g3; rw [f0]; push_cast; have hI : I ≠ 0 := I_ne_zero
    have f2 : (Real.log q⁻¹ : ℂ) ≠ 0 := by rw [← one_div]; exact ofReal_ne_zero.mpr (g5 hq0 hq1).ne'
    rw [one_div] at *
    field_simp [f2]; ring_nf; simp only [I_sq, mul_inv_cancel₀ f2]; norm_num
  rw [f1, exp_two_pi_mul_I]

open Complex in
open Real (pi) in
private theorem k6 {q : ℝ} (hq0 : 0 < q) (z : ℂ) : (q : ℂ) ^ ((z + 2 * ↑pi * I) / (2 * ↑pi * I)) =
      (q : ℂ) * (q : ℂ) ^ (z / (2 * ↑pi * I)) := by
  have f0 : (2 * ↑pi * I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  rw [add_div, div_self f0, k4 hq0, cpow_one, mul_comm]

private theorem k7 {w : ℂ} (hw : ‖w‖ ≤ 1 / 2) : ‖Complex.log (1 - w)‖ ≤ 2 * ‖w‖ := by
  have hlt : ‖-w‖ < 1 := by rw [norm_neg]; linarith
  have h := Complex.norm_log_one_add_le hlt; rw [sub_eq_add_neg]; have hn : ‖-w‖ = ‖w‖ := norm_neg w
  rw [hn] at h; have f0 : (1 - ‖w‖)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have hsq : ‖w‖ ^ 2 * (1 - ‖w‖)⁻¹ ≤ ‖w‖ ^ 2 * 2 := mul_le_mul_of_nonneg_left f0 (sq_nonneg _)
  have hw2 : ‖w‖ ^ 2 ≤ ‖w‖ := by
    calc ‖w‖ ^ 2 = ‖w‖ * ‖w‖ := sq ‖w‖
      _ ≤ ‖w‖ * 1 := mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg w)
      _ = ‖w‖ := mul_one _
  linarith

private theorem k8 {f : ℕ → ℂ} {p₁ p₂ : ℂ} (h₁ : HasProd f p₁) (h₂ : HasProd f p₂) : p₁ = p₂ :=
  tendsto_nhds_unique h₁ h₂

open Filter Finset in
private theorem k9 {f : ℕ → ℂ} {p : ℂ} (N : ℕ) (h : HasProd (fun k : ℕ => f (k + N)) p) :
    HasProd f (p * ∏ i ∈ range N, f i) := by
  unfold HasProd at h ⊢; set f0 : ℕ ↪ ℕ := ⟨fun k => k + N, fun _ _ hab => Nat.add_right_cancel hab⟩
  set H : ℂ := ∏ i ∈ range N, f i
  have hmul : Tendsto (fun t : Finset ℕ => (∏ k ∈ t, f (k + N)) * H)
      atTop (nhds (p * H)) := h.mul_const H
  rw [SummationFilter.unconditional_filter]; rw [Filter.tendsto_atTop'] at hmul ⊢; intro U hU
  obtain ⟨t₀, ht₀⟩ := hmul U hU; refine ⟨range N ∪ t₀.map f0, fun s hs => ?_⟩
  set t : Finset ℕ := (s.filter (fun n => N ≤ n)).image (fun n => n - N); have f1 : t₀ ⊆ t := by
    intro k hk
    have f2 : k + N ∈ s := hs (Finset.mem_union_right _ (Finset.mem_map.mpr ⟨k, hk, rfl⟩))
    exact Finset.mem_image.mpr ⟨k + N, Finset.mem_filter.mpr ⟨f2, Nat.le_add_left N k⟩,
      Nat.add_sub_cancel k N⟩
  have f3 : Disjoint (t.map f0) (range N) := by
    rw [Finset.disjoint_left]; intro n hn hr; obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp hn
    have hlt : k + N < N := mem_range.mp hr; omega
  have f4 : s = t.map f0 ∪ range N := by
    ext n
    simp only [Finset.mem_union, Finset.mem_map, mem_range, t, Finset.mem_image, Finset.mem_filter]
    constructor
    · intro hns
      by_cases hlt : n < N
      · exact Or.inr hlt
      · exact Or.inl ⟨n - N, ⟨n, ⟨hns, Nat.le_of_not_lt hlt⟩, rfl⟩,
          Nat.sub_add_cancel (Nat.le_of_not_lt hlt)⟩
    · rintro (⟨k, ⟨m, ⟨hms, hmN⟩, rfl⟩, rfl⟩ | hlt)
      · change m - N + N ∈ s; rwa [Nat.sub_add_cancel hmN]
      · exact hs (Finset.mem_union_left _ (mem_range.mpr hlt))
  have f5 : (∏ n ∈ s, f n) = (∏ k ∈ t, f (k + N)) * H := by
    rw [f4, Finset.prod_union f3, Finset.prod_map]; rfl
  rw [f5]; exact ht₀ t f1

open Complex Filter Finset in
private theorem m0 {f : ℕ → ℂ} (hf : Summable fun n => ‖f n‖) :
    ∃ p : ℂ, HasProd (fun n => 1 - f n) p ∧ (p = 0 ↔ ∃ n : ℕ, f n = 1) := by
  have hlim : Tendsto (fun n => ‖f n‖) atTop (nhds 0) := hf.tendsto_atTop_zero
  rw [Metric.tendsto_atTop] at hlim; obtain ⟨N, hN⟩ := hlim (1 / 2) (by norm_num)
  have hle : ∀ k : ℕ, ‖f (k + N)‖ ≤ 1 / 2 := fun k => by
    have hk := hN (k + N) (Nat.le_add_left N k)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hk; exact hk.le
  have f0 : Summable fun k : ℕ => Complex.log (1 - f (k + N)) :=
    Summable.of_norm_bounded ((hf.comp_injective (add_left_injective N)).mul_left 2)
      fun k => k7 (hle k)
  have f1 : HasProd (fun k : ℕ => 1 - f (k + N)) (exp (∑' k : ℕ, Complex.log (1 - f (k + N)))) := by
    have hfn : (fun k : ℕ => 1 - f (k + N)) = fun k : ℕ => exp (Complex.log (1 - f (k + N))) := by
      ext k; refine (Complex.exp_log ?_).symm
      intro h0; have h1 : f (k + N) = 1 := (sub_eq_zero.mp h0).symm; have h2 := hle k
      rw [h1, norm_one] at h2; norm_num at h2
    rw [hfn]; exact f0.hasSum.cexp
  set tail : ℂ := exp (∑' k : ℕ, Complex.log (1 - f (k + N)))
  set head : ℂ := ∏ i ∈ range N, (1 - f i)
  have f2 : HasProd (fun n : ℕ => 1 - f n) (tail * head) := k9 N f1; refine ⟨tail * head, f2, ?_⟩
  have f3 : tail ≠ 0 := exp_ne_zero _; rw [mul_eq_zero, or_iff_right f3, prod_eq_zero_iff]
  constructor
  · rintro ⟨i, _, hi⟩
    exact ⟨i, (sub_eq_zero.mp hi).symm⟩
  · rintro ⟨n, hn⟩
    by_cases hlt : n < N
    · exact ⟨n, mem_range.mpr hlt, by rw [hn, sub_self]⟩
    · exfalso
      have h2 := hle (n - N); rw [Nat.sub_add_cancel (not_lt.mp hlt), hn, norm_one] at h2
      norm_num at h2

private theorem m1 (a : ℂ) {q : ℂ} (hq : ‖q‖ < 1) : Summable fun n : ℕ => ‖a * q ^ n‖ := by
  simp_rw [norm_mul, norm_pow]; exact (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left ‖a‖

private theorem m2 (a : ℂ) {q : ℂ} (hq : ‖q‖ < 1) :
    HasProd (fun n : ℕ => 1 - a * q ^ n) (qPochhammer a q) := by
  obtain ⟨p, hp, _⟩ := m0 (m1 a hq); unfold qPochhammer; rwa [hp.tprod_eq]

private theorem m3 (a : ℂ) {q : ℂ} (hq : ‖q‖ < 1) :
    qPochhammer a q = 0 ↔ ∃ n : ℕ, a * q ^ n = 1 := by
  obtain ⟨p, hp, h0⟩ := m0 (m1 a hq); unfold qPochhammer; rwa [hp.tprod_eq]

private theorem m4 {a q : ℂ} (ha : ‖a‖ < 1) (hq : ‖q‖ < 1) : qPochhammer a q ≠ 0 := by
  rw [ne_eq, m3 a hq]; rintro ⟨n, hn⟩; have h1 : ‖a * q ^ n‖ < 1 := by
    rw [norm_mul, norm_pow]
    calc ‖a‖ * ‖q‖ ^ n ≤ ‖a‖ * 1 :=
          mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg q) hq.le) (norm_nonneg a)
      _ = ‖a‖ := mul_one _
      _ < 1 := ha
  rw [hn, norm_one] at h1; exact lt_irrefl 1 h1

private theorem m5 (q : ℂ) : qPochhammer 0 q = 1 := by
  simp [qPochhammer]

private theorem m6 {q : ℂ} (hq : ‖q‖ < 1) : qPochhammer 1 q = 0 := (m3 1 hq).mpr ⟨0, by simp⟩

open Finset in
private theorem m7 (a : ℂ) {q : ℂ} (hq : ‖q‖ < 1) :
    qPochhammer a q = (1 - a) * qPochhammer (a * q) q := by
  have hfn : (fun n : ℕ => 1 - a * q ^ (n + 1)) = fun n : ℕ => 1 - a * q * q ^ n := by
    ext n; rw [pow_succ']; ring
  have htail : HasProd (fun n : ℕ => 1 - a * q ^ (n + 1)) (qPochhammer (a * q) q) := by
    rw [hfn]; exact m2 (a * q) hq
  have f0 := k9 (f := fun n => 1 - a * q ^ n) 1 htail
  rw [prod_range_one, pow_zero, mul_one, mul_comm] at f0; exact k8 (m2 a hq) f0

private theorem m8 {q : ℂ} (hq : ‖q‖ < 1) : qPochhammer q q ≠ 0 := m4 hq hq

open Filter Finset in
private theorem m9 (a : ℂ) {q : ℂ} (hq : ‖q‖ < 1) :
    ‖qPochhammer a q - 1‖ ≤ Real.exp (‖a‖ / (1 - ‖q‖)) - 1 := by
  have f0 : ∀ k : ℕ, ‖(∏ n ∈ range k, (1 - a * q ^ n)) - 1‖ ≤
      (∏ n ∈ range k, (1 + ‖a‖ * ‖q‖ ^ n)) - 1 := fun k => by
    induction k with
    | zero => simp
    | succ k ihk =>
      set P : ℂ := ∏ n ∈ range k, (1 - a * q ^ n); set Q : ℝ := ∏ n ∈ range k, (1 + ‖a‖ * ‖q‖ ^ n)
      have hP : ‖P‖ ≤ Q := by
        calc ‖P‖ ≤ ‖P - 1‖ + ‖(1 : ℂ)‖ := by simpa using norm_add_le (P - 1) 1
          _ ≤ (Q - 1) + 1 := by rw [norm_one]; linarith
          _ = Q := sub_add_cancel Q 1
      rw [prod_range_succ, prod_range_succ]
      have f1 : P * (1 - a * q ^ k) - 1 = (P - 1) - P * (a * q ^ k) := by ring
      rw [f1]
      calc ‖(P - 1) - P * (a * q ^ k)‖
          ≤ ‖P - 1‖ + ‖P * (a * q ^ k)‖ := norm_sub_le _ _
        _ = ‖P - 1‖ + ‖P‖ * (‖a‖ * ‖q‖ ^ k) := by rw [norm_mul, norm_mul, norm_pow]
        _ ≤ (Q - 1) + Q * (‖a‖ * ‖q‖ ^ k) :=
            add_le_add ihk (mul_le_mul_of_nonneg_right hP (by positivity))
        _ = Q * (1 + ‖a‖ * ‖q‖ ^ k) - 1 := by ring
  have hgs : Summable fun n : ℕ => ‖a‖ * ‖q‖ ^ n :=
    (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left ‖a‖
  have f2 : ∀ N : ℕ, ‖(∏ n ∈ range N, (1 - a * q ^ n)) - 1‖ ≤
      Real.exp (‖a‖ / (1 - ‖q‖)) - 1 := fun N => by
    calc ‖(∏ n ∈ range N, (1 - a * q ^ n)) - 1‖
        ≤ (∏ n ∈ range N, (1 + ‖a‖ * ‖q‖ ^ n)) - 1 := f0 N
      _ ≤ (∏ n ∈ range N, Real.exp (‖a‖ * ‖q‖ ^ n)) - 1 := by
          refine sub_le_sub_right (prod_le_prod (fun n _ => ?_) (fun n _ => ?_)) 1
          · positivity
          · linarith [Real.add_one_le_exp (‖a‖ * ‖q‖ ^ n)]
      _ = Real.exp (∑ n ∈ range N, ‖a‖ * ‖q‖ ^ n) - 1 := by rw [Real.exp_sum]
      _ ≤ Real.exp (‖a‖ / (1 - ‖q‖)) - 1 := by
          gcongr
          calc ∑ n ∈ range N, ‖a‖ * ‖q‖ ^ n
              ≤ ∑' n : ℕ, ‖a‖ * ‖q‖ ^ n := hgs.sum_le_tsum _ fun _ _ => by positivity
            _ = ‖a‖ / (1 - ‖q‖) := by
                rw [tsum_mul_left, tsum_geometric_of_lt_one (norm_nonneg q) hq, div_eq_mul_inv]
  have f3 : Tendsto (fun N : ℕ => ‖(∏ n ∈ range N, (1 - a * q ^ n)) - 1‖)
      atTop (nhds ‖qPochhammer a q - 1‖) :=
    ((m2 a hq).tendsto_prod_nat.sub tendsto_const_nhds).norm
  exact le_of_tendsto_of_tendsto' f3 tendsto_const_nhds f2

open Complex in
private theorem n0 {a q : ℂ} (hq : ‖q‖ < 1) (ha : ‖a‖ ≤ 1 - ‖q‖) :
    ‖qPochhammer a q - 1‖ ≤ 2 * ‖a‖ / (1 - ‖q‖) := by
  have f0 : 0 < 1 - ‖q‖ := sub_pos.mpr hq; set t : ℝ := ‖a‖ / (1 - ‖q‖)
  have f1 : 0 ≤ t := div_nonneg (norm_nonneg a) f0.le; have ht1 : t ≤ 1 := (div_le_one f0).mpr ha
  calc ‖qPochhammer a q - 1‖ ≤ Real.exp t - 1 := m9 a hq
    _ = ‖exp (t : ℂ) - 1‖ := by
        have f2 : 0 ≤ Real.exp t - 1 := sub_nonneg.mpr (Real.one_le_exp f1)
        rw [← ofReal_exp, ← ofReal_one, ← ofReal_sub, norm_real, Real.norm_of_nonneg f2]
    _ ≤ 2 * ‖(t : ℂ)‖ := Complex.norm_exp_sub_one_le (by
        rw [norm_real, Real.norm_of_nonneg f1]; exact ht1)
    _ = 2 * ‖a‖ / (1 - ‖q‖) := by rw [norm_real, Real.norm_of_nonneg f1]; unfold t; ring

open Complex Filter Metric circleIntegral in
open Real (pi_pos) in
private theorem n4 {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ} {a : ℂ} {r : ℝ} (hr : 0 < r)
    (hF : ∀ n : ℕ, DifferentiableOn ℂ (F n) (closedBall a r))
    (hunif : TendstoUniformlyOn F f atTop (closedBall a r)) :
    HasDerivAt f ((2 * ↑Real.pi * I)⁻¹ * ∮ w in C(a, r), ((w - a) ^ 2)⁻¹ * f w) a := by
  have hf_cont : ContinuousOn f (closedBall a r) :=
    hunif.continuousOn (Filter.Frequently.of_forall fun n => (hF n).continuousOn)
  have hsp_sub : sphere a r ⊆ closedBall a r := sphere_subset_closedBall
  have hw_ne : ∀ w ∈ sphere a r, w - a ≠ 0 := fun w hw he => by
    rw [sub_eq_zero.mp he, mem_sphere, dist_self] at hw; linarith
  have f0 : (2 * ↑Real.pi * I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  have hcauchy_pt : ∀ (n : ℕ) {z : ℂ}, z ∈ ball a r →
      F n z = (2 * ↑Real.pi * I)⁻¹ * ∮ w in C(a, r), (w - z)⁻¹ * F n w := by
    intro n z hz
    have h := Complex.circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
      Set.countable_empty hz (hF n).continuousOn
      (fun w hw => (hF n).differentiableAt (Metric.closedBall_mem_nhds_of_mem hw.1))
    simp only [smul_eq_mul] at h; rw [h, inv_mul_cancel_left₀ f0]
  have f1 : ∀ {z : ℂ}, z ∈ ball a r → f z = (2 * ↑Real.pi * I)⁻¹ * ∮ w in C(a, r), (w - z)⁻¹ *
    f w := by
    intro z hz; have hdz : 0 < r - dist z a := sub_pos.mpr (mem_ball.mp hz)
    have hwz_low : ∀ w ∈ sphere a r, r - dist z a ≤ ‖w - z‖ := fun w hw => by
      have h1 : dist w a ≤ dist w z + dist z a := dist_triangle w z a
      rw [mem_sphere.mp hw, dist_eq_norm] at h1; linarith
    have f2 : Tendsto (fun n : ℕ => F n z) atTop (nhds (f z)) :=
      hunif.tendsto_at (ball_subset_closedBall hz)
    have f3 : Tendsto (fun n : ℕ => (2 * ↑Real.pi * I)⁻¹ * ∮ w in C(a, r), (w - z)⁻¹ * F n w) atTop
        (nhds ((2 * ↑Real.pi * I)⁻¹ * ∮ w in C(a, r), (w - z)⁻¹ * f w)) := by
      refine Tendsto.const_mul _ ?_
      rw [Metric.tendsto_nhds]; intro e hε; set d : ℝ := e * (r - dist z a) / (4 * Real.pi * r)
      have hδ : 0 < d := by positivity
      have f4 : ContinuousOn (fun w : ℂ => (w - z)⁻¹) (sphere a r) :=
        ContinuousOn.inv₀ (continuousOn_id.sub continuousOn_const) fun w hw h0 => by
          have := hwz_low w hw; rw [h0, norm_zero] at this; linarith
      filter_upwards [tendstoUniformlyOn_iff.mp (hunif.mono hsp_sub) d hδ] with n hn
      rw [dist_eq_norm, ← integral_sub
        ((f4.fun_mul ((hF n).continuousOn.mono hsp_sub)).circleIntegrable hr.le)
        ((f4.fun_mul (hf_cont.mono hsp_sub)).circleIntegrable hr.le)]
      have hb : ‖∮ w in C(a, r), ((w - z)⁻¹ * F n w - (w - z)⁻¹ * f w)‖ ≤
          2 * Real.pi * r * (d / (r - dist z a)) := by
        refine norm_integral_le_of_norm_le_const hr.le fun w hw => ?_
        rw [← mul_sub, norm_mul, norm_inv, inv_mul_eq_div]; have hd : ‖F n w - f w‖ ≤ d := by
          have := hn w hw; rw [dist_eq_norm, norm_sub_rev] at this; exact this.le
        exact div_le_div₀ hδ.le hd hdz (hwz_low w hw)
      have f5 : 2 * Real.pi * r * (d / (r - dist z a)) = e / 2 := by
        simp only [d]; have := pi_pos; field_simp; ring
      linarith
    exact tendsto_nhds_unique f2 (f3.congr fun n => (hcauchy_pt n hz).symm)
  rw [hasDerivAt_iff_tendsto_slope]
  obtain ⟨M, hM⟩ := (isCompact_sphere a r).exists_bound_of_continuousOn (hf_cont.mono hsp_sub)
  set M' : ℝ := max M 1; have hM' : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have f6 : ContinuousOn (fun w : ℂ => ((w - a) ^ 2)⁻¹ * f w) (sphere a r) :=
    (ContinuousOn.inv₀ ((continuousOn_id.sub continuousOn_const).pow 2)
      fun w hw => pow_ne_zero 2 (hw_ne w hw)).fun_mul (hf_cont.mono hsp_sub)
  rw [Metric.tendsto_nhds]; intro e hε; set η : ℝ := min (r / 2) (e * r ^ 2 / (4 * M'))
  have hη : 0 < η := lt_min (half_pos hr) (by positivity)
  filter_upwards [Filter.inter_mem (nhdsWithin_le_nhds (isOpen_ball.mem_nhds (mem_ball_self hη)))
    self_mem_nhdsWithin] with z ⟨hzη, hza⟩
  have f7 : ‖z - a‖ < η := by simpa [mem_ball, dist_eq_norm] using hzη
  have f8 : ‖z - a‖ < r / 2 := f7.trans_le (min_le_left _ _); have f9 : z ∈ ball a r := by
    rw [mem_ball, dist_eq_norm]; linarith
  have hwz_ne : ∀ w ∈ sphere a r, w - z ≠ 0 := fun w hw h0 => by
    have hwa : ‖w - a‖ = r := by simpa [mem_sphere, dist_eq_norm] using hw
    have : w - a = (w - z) + (z - a) := by ring
    rw [this, h0, zero_add] at hwa; linarith
  have hwz_low : ∀ w ∈ sphere a r, r / 2 ≤ ‖w - z‖ := fun w hw => by
    have hwa : ‖w - a‖ = r := by simpa [mem_sphere, dist_eq_norm] using hw
    have h1 := norm_add_le (w - z) (z - a); have : (w - z) + (z - a) = w - a := by ring
    rw [this, hwa] at h1; linarith
  have j0 : slope f a z - (2 * ↑Real.pi * I)⁻¹ * ∮ w in C(a, r), ((w - a) ^ 2)⁻¹ * f w =
      (2 * ↑Real.pi * I)⁻¹ * ∮ w in C(a, r), (z - a) * ((w - z) * (w - a) ^ 2)⁻¹ * f w := by
    rw [slope_def_field, f1 f9, f1 (mem_ball_self hr)]
    have j1 : CircleIntegrable (fun w : ℂ => (w - z)⁻¹ * f w) a r :=
      ((ContinuousOn.inv₀ (continuousOn_id.sub continuousOn_const) hwz_ne).fun_mul
        (hf_cont.mono hsp_sub)).circleIntegrable hr.le
    have j2 : CircleIntegrable (fun w : ℂ => (w - a)⁻¹ * f w) a r :=
      ((ContinuousOn.inv₀ (continuousOn_id.sub continuousOn_const) hw_ne).fun_mul
        (hf_cont.mono hsp_sub)).circleIntegrable hr.le
    have j3 : ((2 * ↑Real.pi * I)⁻¹ * ∮ w in C(a, r), (w - z)⁻¹ * f w) -
        ((2 * ↑Real.pi * I)⁻¹ * ∮ w in C(a, r), (w - a)⁻¹ * f w) =
        (2 * ↑Real.pi * I)⁻¹ * ∮ w in C(a, r), ((w - z)⁻¹ * f w - (w - a)⁻¹ * f w) := by
      rw [← mul_sub, integral_sub j1 j2]
    rw [j3]; have hza0 : z - a ≠ 0 := sub_ne_zero.mpr hza
    have j4 : ((2 * ↑Real.pi * I)⁻¹ * ∮ w in C(a, r), ((w - z)⁻¹ * f w - (w - a)⁻¹ * f w)) / (z -
      a) =
        (2 * ↑Real.pi * I)⁻¹ * ∮ w in C(a, r), ((w - z) * (w - a))⁻¹ * f w := by
      rw [mul_div_assoc, div_eq_inv_mul, ← integral_const_mul]; congr 1
      refine integral_congr hr.le fun w hw => ?_
      have h1 := hwz_ne w hw; have h2 := hw_ne w hw; field_simp; ring
    have j5 : CircleIntegrable (fun w : ℂ => ((w - z) * (w - a))⁻¹ * f w) a r :=
      ((ContinuousOn.inv₀ ((continuousOn_id.sub continuousOn_const).mul
          (continuousOn_id.sub continuousOn_const))
          fun w hw => mul_ne_zero (hwz_ne w hw) (hw_ne w hw)).fun_mul
        (hf_cont.mono hsp_sub)).circleIntegrable hr.le
    rw [j4, ← mul_sub, ← integral_sub j5 (f6.circleIntegrable hr.le)]; congr 1
    refine integral_congr hr.le fun w hw => ?_
    have h1 := hwz_ne w hw; have h2 := hw_ne w hw; field_simp; ring
  rw [dist_eq_norm, j0, norm_mul]; have j6 : ‖(2 * ↑Real.pi * I)⁻¹‖ = (2 * Real.pi)⁻¹ := by
    rw [norm_inv, norm_mul, norm_mul, norm_I, mul_one, norm_ofNat,
      norm_real, Real.norm_of_nonneg pi_pos.le]
  rw [j6]
  have j7 : ‖∮ w in C(a, r), (z - a) * ((w - z) * (w - a) ^ 2)⁻¹ * f w‖ ≤
      2 * Real.pi * r * (2 * M' * ‖z - a‖ / r ^ 3) := by
    refine norm_integral_le_of_norm_le_const hr.le fun w hw => ?_
    have hwa : ‖w - a‖ = r := by simpa [mem_sphere, dist_eq_norm] using hw
    have hfw : ‖f w‖ ≤ M' := (hM w hw).trans (le_max_left _ _)
    rw [norm_mul, norm_mul, norm_inv, norm_mul, norm_pow, hwa]
    have j8 : r ^ 3 / 2 ≤ ‖w - z‖ * r ^ 2 := by
      calc r ^ 3 / 2 = (r / 2) * r ^ 2 := by ring
        _ ≤ ‖w - z‖ * r ^ 2 := mul_le_mul_of_nonneg_right (hwz_low w hw) (sq_nonneg r)
    calc ‖z - a‖ * (‖w - z‖ * r ^ 2)⁻¹ * ‖f w‖
        = ‖z - a‖ * ‖f w‖ / (‖w - z‖ * r ^ 2) := by ring
      _ ≤ ‖z - a‖ * M' / (r ^ 3 / 2) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hfw (norm_nonneg _))
            (by positivity) j8
      _ = 2 * M' * ‖z - a‖ / r ^ 3 := by ring
  have j9 : 0 < Real.pi := pi_pos
  have l0 : ‖z - a‖ < e * r ^ 2 / (4 * M') := f7.trans_le (min_le_right _ _)
  calc (2 * Real.pi)⁻¹ * ‖∮ w in C(a, r), (z - a) * ((w - z) * (w - a) ^ 2)⁻¹ * f w‖
      ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * r * (2 * M' * ‖z - a‖ / r ^ 3)) :=
        mul_le_mul_of_nonneg_left j7 (by positivity)
    _ = 2 * M' * ‖z - a‖ / r ^ 2 := by field_simp
    _ ≤ 2 * M' * (e * r ^ 2 / (4 * M')) / r ^ 2 := by gcongr
    _ = e / 2 := by field_simp; ring
    _ < e := half_lt_self hε

open Filter Finset Metric in
private theorem n5 {q : ℂ} (hq : ‖q‖ < 1) : Differentiable ℂ (fun a : ℂ => qPochhammer a q) := by
  intro a₀; set R : ℝ := ‖a₀‖ + 1; have hR : 0 < R := by positivity
  have hfin_diff : ∀ N : ℕ, DifferentiableOn ℂ
      (fun a : ℂ => ∏ n ∈ range N, (1 - a * q ^ n)) (ball 0 R) := fun N =>
    by
      induction N with
      | zero => simp [differentiableOn_const]
      | succ m ih =>
        have f0 : (fun a : ℂ => ∏ n ∈ range (m + 1), (1 - a * q ^ n)) =
            fun a : ℂ => (∏ n ∈ range m, (1 - a * q ^ n)) * (1 - a * q ^ m) := by
          ext a; exact prod_range_succ _ m
        rw [f0]
        exact ih.mul ((differentiableOn_const (1 : ℂ)).sub (differentiableOn_id.mul_const (q ^ m)))
  have hunif : TendstoUniformlyOn (fun N : ℕ => fun a : ℂ => ∏ n ∈ range N, (1 - a * q ^ n))
      (fun a : ℂ => qPochhammer a q) atTop (ball 0 R) := by
    rw [tendstoUniformlyOn_iff]; intro e hε; have h1q : 0 < 1 - ‖q‖ := sub_pos.mpr hq
    set M : ℝ := Real.exp (R / (1 - ‖q‖)); have hM : 0 < M := Real.exp_pos _
    have f1 : Tendsto (fun N : ℕ => ‖q‖ ^ N) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq
    have hev : ∀ᶠ N : ℕ in atTop,
        R * ‖q‖ ^ N ≤ 1 - ‖q‖ ∧ M * (2 * (R * ‖q‖ ^ N) / (1 - ‖q‖)) < e := by
      refine (f1.const_mul R |>.eventually (ge_mem_nhds (by simpa using h1q))).and ?_
      have h0 : Tendsto (fun N : ℕ => M * (2 * (R * ‖q‖ ^ N) / (1 - ‖q‖))) atTop (nhds 0) := by
        simpa using ((f1.const_mul R).const_mul 2 |>.div_const (1 - ‖q‖)).const_mul M
      exact h0.eventually (gt_mem_nhds hε)
    filter_upwards [hev] with N ⟨hN1, hN2⟩ a ha
    have f2 : ‖a‖ ≤ R := by
      have : ‖a‖ < R := by simpa [mem_ball, dist_zero_right] using ha
      exact this.le
    have f3 : qPochhammer a q = (∏ n ∈ range N, (1 - a * q ^ n)) * qPochhammer (a * q ^ N) q := by
      have htail : HasProd (fun k : ℕ => 1 - a * q ^ (k + N)) (qPochhammer (a * q ^ N) q) := by
        have hfn : (fun k : ℕ => 1 - a * q ^ (k + N)) = fun k : ℕ => 1 - a * q ^ N * q ^ k := by
          ext k; rw [pow_add]; ring
        rw [hfn]; exact m2 (a * q ^ N) hq
      have f4 := k9 (f := fun n => 1 - a * q ^ n) N htail; rw [k8 (m2 a hq) f4, mul_comm]
    set P : ℂ := ∏ n ∈ range N, (1 - a * q ^ n); have hP : ‖P‖ ≤ M := by
      calc ‖P‖ ≤ ∏ n ∈ range N, ‖1 - a * q ^ n‖ := norm_prod_le _ _
        _ ≤ ∏ n ∈ range N, (1 + ‖a‖ * ‖q‖ ^ n) :=
            prod_le_prod (fun _ _ => norm_nonneg _) fun n _ => by
              calc ‖1 - a * q ^ n‖ ≤ ‖(1 : ℂ)‖ + ‖a * q ^ n‖ := norm_sub_le _ _
                _ = 1 + ‖a‖ * ‖q‖ ^ n := by rw [norm_one, norm_mul, norm_pow]
        _ ≤ ∏ n ∈ range N, Real.exp (‖a‖ * ‖q‖ ^ n) :=
            prod_le_prod (fun _ _ => by positivity) fun n _ => by
              linarith [Real.add_one_le_exp (‖a‖ * ‖q‖ ^ n)]
        _ = Real.exp (∑ n ∈ range N, ‖a‖ * ‖q‖ ^ n) := (Real.exp_sum _ _).symm
        _ ≤ M := by
            apply Real.exp_le_exp.mpr
            have hgs : Summable fun n : ℕ => R * ‖q‖ ^ n :=
              (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left R
            calc ∑ n ∈ range N, ‖a‖ * ‖q‖ ^ n
                ≤ ∑ n ∈ range N, R * ‖q‖ ^ n := sum_le_sum fun n _ =>
                    mul_le_mul_of_nonneg_right f2 (pow_nonneg (norm_nonneg q) n)
              _ ≤ ∑' n : ℕ, R * ‖q‖ ^ n := hgs.sum_le_tsum _ fun _ _ => by positivity
              _ = R / (1 - ‖q‖) := by
                  rw [tsum_mul_left, tsum_geometric_of_lt_one (norm_nonneg q) hq, div_eq_mul_inv]
    have haq : ‖a * q ^ N‖ ≤ R * ‖q‖ ^ N := by
      rw [norm_mul, norm_pow]; exact mul_le_mul_of_nonneg_right f2 (pow_nonneg (norm_nonneg q) N)
    rw [dist_eq_norm, f3]
    have hsub : P * qPochhammer (a * q ^ N) q - P = P * (qPochhammer (a * q ^ N) q - 1) := by ring
    rw [hsub, norm_mul]
    calc ‖P‖ * ‖qPochhammer (a * q ^ N) q - 1‖
        ≤ M * (2 * ‖a * q ^ N‖ / (1 - ‖q‖)) := mul_le_mul hP (n0 hq (haq.trans hN1))
            (norm_nonneg _) hM.le
      _ ≤ M * (2 * (R * ‖q‖ ^ N) / (1 - ‖q‖)) := by gcongr
      _ < e := hN2
  have hsub : closedBall a₀ (1 / 2) ⊆ ball 0 R := fun z hz => by
    rw [mem_closedBall, dist_eq_norm] at hz; rw [mem_ball, dist_zero_right]
    calc ‖z‖ ≤ ‖z - a₀‖ + ‖a₀‖ := by simpa using norm_add_le (z - a₀) a₀
      _ < R := by unfold R; linarith
  exact (n4 (by norm_num : (0 : ℝ) < 1 / 2)
    (fun N => (hfin_diff N).mono hsub) (hunif.mono hsub)).differentiableAt

open Finset in
private theorem n6 (a q : ℂ) (M : ℕ) (hne : ∀ i ∈ range M, 1 - a * q ^ i ≠ 0) :
    HasDerivAt (fun w : ℂ => ∏ i ∈ range M, (1 - w * q ^ i)) (-(∏ i ∈ range M, (1 - a * q ^ i)) *
        ∑ i ∈ range M, q ^ i / (1 - a * q ^ i)) a := by
  induction M with
  | zero => simpa using hasDerivAt_const a (1 : ℂ)
  | succ m ih =>
    have f0 := ih fun i hi => hne i (mem_range.mpr (Nat.lt_succ_of_lt (mem_range.mp hi)))
    have f1 : HasDerivAt (fun w : ℂ => 1 - w * q ^ m) (-q ^ m) a := by
      simpa using ((hasDerivAt_id a).mul_const (q ^ m)).const_sub (1 : ℂ)
    have hhm : 1 - a * q ^ m ≠ 0 := hne m (mem_range.mpr (Nat.lt_succ_self m))
    have f2 : (-(∏ i ∈ range m, (1 - a * q ^ i)) *
            ∑ i ∈ range m, q ^ i / (1 - a * q ^ i)) * (1 - a * q ^ m) +
          (∏ i ∈ range m, (1 - a * q ^ i)) * (-q ^ m) =
        -(∏ i ∈ range (m + 1), (1 - a * q ^ i)) * ∑ i ∈ range (m + 1), q ^ i / (1 - a * q ^ i) := by
      rw [prod_range_succ, sum_range_succ, mul_add]; field_simp [hhm]
    have hmul := (f0.mul f1).congr_deriv f2
    have hfn : (fun w : ℂ => ∏ i ∈ range (m + 1), (1 - w * q ^ i)) =
        fun w : ℂ => (∏ i ∈ range m, (1 - w * q ^ i)) * (1 - w * q ^ m) := by
      ext w; exact prod_range_succ _ m
    rwa [hfn]

open Filter Finset Metric in
private theorem n7 {q : ℂ} (hq : ‖q‖ < 1) (R : ℝ) : TendstoUniformlyOn
      (fun M : ℕ => fun w : ℂ => ∏ n ∈ range M, (1 - w * q ^ n))
      (fun w : ℂ => qPochhammer w q) atTop (ball 0 R) := by
  rw [tendstoUniformlyOn_iff]; intro e hε; have h1q : 0 < 1 - ‖q‖ := sub_pos.mpr hq
  set R' : ℝ := max R 1; have hR' : 0 < R' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  set B : ℝ := Real.exp (R' / (1 - ‖q‖)); have hB : 0 < B := Real.exp_pos _
  have f0 : Tendsto (fun M : ℕ => ‖q‖ ^ M) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq
  have hev : ∀ᶠ M : ℕ in atTop,
      R' * ‖q‖ ^ M ≤ 1 - ‖q‖ ∧ B * (2 * (R' * ‖q‖ ^ M) / (1 - ‖q‖)) < e := by
    refine ((f0.const_mul R').eventually (ge_mem_nhds (by simpa using h1q))).and ?_
    have h0 : Tendsto (fun M : ℕ => B * (2 * (R' * ‖q‖ ^ M) / (1 - ‖q‖))) atTop (nhds 0) := by
      simpa using (((f0.const_mul R').const_mul 2).div_const (1 - ‖q‖)).const_mul B
    exact h0.eventually (gt_mem_nhds hε)
  filter_upwards [hev] with M ⟨hM1, hM2⟩ w hw
  have f1 : ‖w‖ ≤ R' :=
    (by simpa [mem_ball, dist_zero_right] using hw : ‖w‖ < R).le.trans (le_max_left _ _)
  have f2 : qPochhammer w q = (∏ n ∈ range M, (1 - w * q ^ n)) * qPochhammer (w * q ^ M) q := by
    have hfn : (fun k : ℕ => 1 - w * q ^ (k + M)) = fun k : ℕ => 1 - w * q ^ M * q ^ k := by
      ext k; rw [pow_add]; ring
    have htail : HasProd (fun k : ℕ => 1 - w * q ^ (k + M)) (qPochhammer (w * q ^ M) q) := by
      rw [hfn]; exact m2 (w * q ^ M) hq
    have f3 := k9 (f := fun n => 1 - w * q ^ n) M htail; rw [k8 (m2 w hq) f3, mul_comm]
  set P : ℂ := ∏ n ∈ range M, (1 - w * q ^ n); have hP : ‖P‖ ≤ B := by
    calc ‖P‖ ≤ ∏ n ∈ range M, ‖1 - w * q ^ n‖ := norm_prod_le _ _
      _ ≤ ∏ n ∈ range M, (1 + ‖w‖ * ‖q‖ ^ n) :=
          prod_le_prod (fun _ _ => norm_nonneg _) fun n _ => by
            calc ‖1 - w * q ^ n‖ ≤ ‖(1 : ℂ)‖ + ‖w * q ^ n‖ := norm_sub_le _ _
              _ = 1 + ‖w‖ * ‖q‖ ^ n := by rw [norm_one, norm_mul, norm_pow]
      _ ≤ ∏ n ∈ range M, Real.exp (‖w‖ * ‖q‖ ^ n) :=
          prod_le_prod (fun _ _ => by positivity) fun n _ => by
            linarith [Real.add_one_le_exp (‖w‖ * ‖q‖ ^ n)]
      _ = Real.exp (∑ n ∈ range M, ‖w‖ * ‖q‖ ^ n) := (Real.exp_sum _ _).symm
      _ ≤ B := by
          apply Real.exp_le_exp.mpr
          have hgs : Summable fun n : ℕ => R' * ‖q‖ ^ n :=
            (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left R'
          calc ∑ n ∈ range M, ‖w‖ * ‖q‖ ^ n
              ≤ ∑ n ∈ range M, R' * ‖q‖ ^ n := sum_le_sum fun n _ =>
                  mul_le_mul_of_nonneg_right f1 (pow_nonneg (norm_nonneg q) n)
            _ ≤ ∑' n : ℕ, R' * ‖q‖ ^ n := hgs.sum_le_tsum _ fun _ _ => by positivity
            _ = R' / (1 - ‖q‖) := by
                rw [tsum_mul_left, tsum_geometric_of_lt_one (norm_nonneg q) hq, div_eq_mul_inv]
  have hwq : ‖w * q ^ M‖ ≤ R' * ‖q‖ ^ M := by
    rw [norm_mul, norm_pow]; exact mul_le_mul_of_nonneg_right f1 (pow_nonneg (norm_nonneg q) M)
  rw [dist_eq_norm, f2, show P * qPochhammer (w * q ^ M) q - P =
    P * (qPochhammer (w * q ^ M) q - 1) by ring, norm_mul]
  calc ‖P‖ * ‖qPochhammer (w * q ^ M) q - 1‖
      ≤ B * (2 * ‖w * q ^ M‖ / (1 - ‖q‖)) := mul_le_mul hP (n0 hq (hwq.trans hM1))
          (norm_nonneg _) hB.le
    _ ≤ B * (2 * (R' * ‖q‖ ^ M) / (1 - ‖q‖)) := by gcongr
    _ < e := hM2

open Complex Filter Finset Metric circleIntegral in
open Real (pi_pos) in
private theorem n8 {a q : ℂ} (hq : ‖q‖ < 1) (hne : qPochhammer a q ≠ 0) :
    HasDerivAt (fun w : ℂ => qPochhammer w q)
      (-qPochhammer a q * ∑' n : ℕ, q ^ n / (1 - a * q ^ n)) a := by
  have hne_n : ∀ n : ℕ, 1 - a * q ^ n ≠ 0 := fun n h0 =>
    hne ((m3 a hq).mpr ⟨n, (sub_eq_zero.mp h0).symm⟩)
  set R : ℝ := ‖a‖ + 1; have f0 : a ∈ ball (0 : ℂ) R := by
    simp only [mem_ball, dist_zero_right]; unfold R; linarith
  have f1 := n7 hq R
  have f2 : ∀ M : ℕ, Differentiable ℂ (fun w : ℂ => ∏ n ∈ range M, (1 - w * q ^ n)) := fun M => by
    induction M with
    | zero => simp [differentiable_const]
    | succ m ih =>
      have hfn : (fun w : ℂ => ∏ n ∈ range (m + 1), (1 - w * q ^ n)) =
          fun w : ℂ => (∏ n ∈ range m, (1 - w * q ^ n)) * (1 - w * q ^ m) := by
        ext w; exact prod_range_succ _ m
      rw [hfn]
      exact ih.mul ((differentiable_const (1 : ℂ)).sub (differentiable_id.mul_const (q ^ m)))
  have f3 : Tendsto (fun M : ℕ => deriv (fun w : ℂ => ∏ n ∈ range M, (1 - w * q ^ n)) a)
      atTop (nhds (deriv (fun w : ℂ => qPochhammer w q) a)) := by
    have hr : (0 : ℝ) < 1 / 2 := by norm_num
    have f4 : sphere a (1 / 2) ⊆ ball 0 R := fun z hz => by
      rw [mem_sphere, dist_eq_norm] at hz; rw [mem_ball, dist_zero_right]
      calc ‖z‖ ≤ ‖z - a‖ + ‖a‖ := by simpa using norm_add_le (z - a) a
        _ < R := by unfold R; linarith
    have hz_ne : ∀ z ∈ sphere a (1 / 2), z - a ≠ 0 := fun z hz he => by
      rw [sub_eq_zero.mp he, mem_sphere, dist_self] at hz; norm_num at hz
    have f5 : ContinuousOn (fun z : ℂ => (z - a) ^ (-2 : ℤ)) (sphere a (1 / 2)) :=
      ContinuousOn.zpow₀ (continuousOn_id.sub continuousOn_const) (-2)
        fun z hz => Or.inl (hz_ne z hz)
    have f6 : ∀ g : ℂ → ℂ, Differentiable ℂ g → deriv g a = (2 * ↑Real.pi * I)⁻¹ *
          (∮ z in C(a, 1 / 2), (z - a) ^ (-2 : ℤ) * g z) := by
      intro g hg
      have hds : Differentiable ℂ (dslope g a) := fun z =>
        ((Complex.differentiableOn_dslope (isOpen_univ.mem_nhds (Set.mem_univ a))).mpr
          hg.differentiableOn).differentiableAt (isOpen_univ.mem_nhds (Set.mem_univ z))
      have f7 := Complex.circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
        (c := a) (w := a) Set.countable_empty (mem_ball_self hr)
        hds.continuous.continuousOn (fun _ _ => hds.differentiableAt)
      rw [dslope_same g a] at f7
      have f8 : (∮ z in C(a, 1 / 2), (z - a)⁻¹ • dslope g a z) =
          (∮ z in C(a, 1 / 2), (z - a) ^ (-2 : ℤ) * g z) -
            (∮ z in C(a, 1 / 2), (z - a) ^ (-2 : ℤ) * g a) := by
        have hc : (∮ z in C(a, 1 / 2), (z - a)⁻¹ • dslope g a z) =
            ∮ z in C(a, 1 / 2), ((z - a) ^ (-2 : ℤ) * g z - (z - a) ^ (-2 : ℤ) * g a) := by
          refine integral_congr hr.le fun z hz => ?_
          have hza : z - a ≠ 0 := hz_ne z hz
          rw [dslope_of_ne g (fun he => hza (sub_eq_zero.mpr he)), slope_def_field, smul_eq_mul,
            zpow_neg, show (2 : ℤ) = (2 : ℕ) from rfl, zpow_natCast]
          field_simp
        rw [hc]
        exact integral_sub ((f5.fun_mul hg.continuous.continuousOn).circleIntegrable hr.le)
          ((f5.fun_mul continuousOn_const).circleIntegrable hr.le)
      have f9 : (∮ z in C(a, 1 / 2), (z - a) ^ (-2 : ℤ) * g a) = 0 := by
        refine integral_eq_zero_of_hasDerivWithinAt'
          (f := fun w : ℂ => -(g a * (w - a)⁻¹)) fun z hz => ?_
        have hza : z - a ≠ 0 := hz_ne z (by rwa [abs_of_pos hr] at hz)
        have h1 := ((((hasDerivAt_id z).sub_const a).inv hza).const_mul (g a)).neg
        refine (h1.congr_deriv ?_).hasDerivWithinAt
        dsimp only [id]; rw [zpow_neg, show (2 : ℤ) = (2 : ℕ) from rfl, zpow_natCast]; field_simp
      rw [f9, sub_zero] at f8; rw [f8] at f7
      have j0 : (2 * ↑Real.pi * I) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
      rw [f7, smul_eq_mul, inv_mul_cancel_left₀ j0]
    rw [Metric.tendsto_nhds]; intro e hε
    have hunif_sp := tendstoUniformlyOn_iff.mp (f1.mono f4) (e / 4) (by positivity)
    filter_upwards [hunif_sp] with M hM
    rw [dist_eq_norm, f6 _ (f2 M), f6 _ (n5 hq), ← mul_sub, norm_mul, ← integral_sub
        ((f5.fun_mul (f2 M).continuous.continuousOn).circleIntegrable hr.le)
        ((f5.fun_mul (n5 hq).continuous.continuousOn).circleIntegrable hr.le)]
    have j1 : ‖∮ z in C(a, 1 / 2), ((z - a) ^ (-2 : ℤ) * (∏ n ∈ range M, (1 - z * q ^ n)) -
          (z - a) ^ (-2 : ℤ) * qPochhammer z q)‖ ≤
        2 * Real.pi * (1 / 2) * (4 * (e / 4)) := by
      refine norm_integral_le_of_norm_le_const hr.le fun z hz => ?_
      rw [← mul_sub, norm_mul, norm_zpow,
        show ‖z - a‖ = 1 / 2 by simpa [mem_sphere, dist_eq_norm] using hz,
        show ((1 / 2 : ℝ) ^ (-2 : ℤ)) = 4 by norm_num]
      have hd := hM z hz; rw [dist_eq_norm, norm_sub_rev] at hd
      exact mul_le_mul_of_nonneg_left hd.le (by norm_num)
    have j2 : ‖(2 * ↑Real.pi * I)⁻¹‖ = (2 * Real.pi)⁻¹ := by
      rw [norm_inv, norm_mul, norm_mul, norm_I, mul_one, norm_ofNat,
        norm_real, Real.norm_of_nonneg pi_pos.le]
    rw [j2]; have j3 : 0 < Real.pi := pi_pos
    calc (2 * Real.pi)⁻¹ * ‖∮ z in C(a, 1 / 2), ((z - a) ^ (-2 : ℤ) * (∏ n ∈ range M, (1 - z *
      q ^ n)) -
            (z - a) ^ (-2 : ℤ) * qPochhammer z q)‖
        ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * (1 / 2) * (4 * (e / 4))) :=
          mul_le_mul_of_nonneg_left j1 (by positivity)
      _ = e / 2 := by field_simp
      _ < e := half_lt_self hε
  have j4 : Summable fun n : ℕ => q ^ n / (1 - a * q ^ n) := by
    have h0 : Tendsto (fun n : ℕ => ‖a‖ * ‖q‖ ^ n) atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq).const_mul ‖a‖
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (h0.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
    rw [← summable_nat_add_iff N]
    refine Summable.of_norm_bounded
      ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left (2 * ‖q‖ ^ N)) fun k => ?_
    have hle : ‖a * q ^ (k + N)‖ ≤ 1 / 2 := by
      rw [norm_mul, norm_pow]; exact hN (k + N) (Nat.le_add_left N k)
    have j5 : (1 / 2 : ℝ) ≤ ‖1 - a * q ^ (k + N)‖ := by
      have h1 := norm_sub_norm_le (1 : ℂ) (a * q ^ (k + N)); rw [norm_one] at h1; linarith
    rw [norm_div, norm_pow, pow_add, div_le_iff₀ (by positivity)]
    calc ‖q‖ ^ k * ‖q‖ ^ N = (2 * ‖q‖ ^ N * ‖q‖ ^ k) * (1 / 2) := by ring
      _ ≤ (2 * ‖q‖ ^ N * ‖q‖ ^ k) * ‖1 - a * q ^ (k + N)‖ :=
          mul_le_mul_of_nonneg_left j5 (by positivity)
  have j6 : Tendsto (fun M : ℕ => deriv (fun w : ℂ => ∏ n ∈ range M, (1 - w * q ^ n)) a)
      atTop (nhds (-qPochhammer a q * ∑' n : ℕ, q ^ n / (1 - a * q ^ n))) := by
    have h1 : Tendsto (fun M : ℕ => -(∏ n ∈ range M, (1 - a * q ^ n)))
        atTop (nhds (-qPochhammer a q)) := (f1.tendsto_at f0).neg
    have h2 : Tendsto (fun M : ℕ => ∑ n ∈ range M, q ^ n / (1 - a * q ^ n))
        atTop (nhds (∑' n : ℕ, q ^ n / (1 - a * q ^ n))) :=
      j4.hasSum.tendsto_sum_nat
    exact (h1.mul h2).congr fun M => ((n6 a q M fun i _ => hne_n i).deriv).symm
  rw [← tendsto_nhds_unique f3 j6]; exact (n5 hq).differentiableAt.hasDerivAt

private theorem n9 {q z : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hz : z ≠ 0) :
    thetaQ q z = 0 ↔ ∃ n : ℤ, z = q ^ n := by
  unfold thetaQ
  rw [mul_eq_zero, mul_eq_zero, or_iff_right (m8 hq), m3 z hq, m3 (q / z) hq]; constructor
  · rintro (⟨n, hn⟩ | ⟨n, hn⟩)
    · refine ⟨-(n : ℤ), ?_⟩
      rw [zpow_neg, zpow_natCast]; exact eq_inv_of_mul_eq_one_left hn
    · refine ⟨(n + 1 : ℕ), ?_⟩
      rw [zpow_natCast, pow_succ']; have h1 : q * q ^ n = z := by
        rw [div_mul_eq_mul_div, div_eq_one_iff_eq hz] at hn; exact hn
      exact h1.symm
  · rintro ⟨n, rfl⟩
    rcases Int.lt_or_le 0 n with hpos | hnonpos
    · right
      obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = (k + 1 : ℕ) := ⟨(n - 1).toNat, by omega⟩; refine ⟨k, ?_⟩
      rw [zpow_natCast, pow_succ', div_mul_eq_mul_div,
        div_self (mul_ne_zero hq0 (pow_ne_zero k hq0))]
    · left
      obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = -(k : ℤ) := ⟨(-n).toNat, by omega⟩; refine ⟨k, ?_⟩
      rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero k hq0)]

private theorem p0 {q : ℂ} (hq : ‖q‖ < 1) : thetaQ q 1 = 0 := by
  simp [thetaQ, m6 hq]

private theorem p5 {q z : ℂ} (hq : ‖q‖ < 1) (hz : z ≠ 0) : thetaQ q z⁻¹ = -z⁻¹ * thetaQ q z := by
  unfold thetaQ; rw [div_inv_eq_mul, m7 z⁻¹ hq, m7 z hq]
  have h1 : z⁻¹ * q = q / z := by rw [div_eq_mul_inv, mul_comm]
  have h2 : 1 - z⁻¹ = -z⁻¹ * (1 - z) := by field_simp; ring
  rw [h1, h2, mul_comm q z]; ring

private theorem p6 {q z : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hz : z ≠ 0) :
    thetaQ q (q * z) = -z⁻¹ * thetaQ q z := by
  unfold thetaQ; have f0 : q / (q * z) = z⁻¹ := by field_simp
  rw [f0, m7 z⁻¹ hq, m7 z hq]; have h1 : z⁻¹ * q = q / z := by rw [div_eq_mul_inv, mul_comm]
  have h2 : 1 - z⁻¹ = -z⁻¹ * (1 - z) := by field_simp; ring
  rw [h1, h2, mul_comm q z]; ring

private theorem p7 {q z : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hz : z ≠ 0) :
    thetaQ q (z / q) = -(z / q) * thetaQ q z := by
  have h := p6 hq0 hq (div_ne_zero hz hq0); have hqz : q * (z / q) = z := mul_div_cancel₀ z hq0
  rw [hqz] at h; have hne : -(z / q)⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero (div_ne_zero hz hq0))
  calc thetaQ q (z / q) = (-(z / q)) * (-(z / q)⁻¹ * thetaQ q (z / q)) := by field_simp
    _ = -(z / q) * thetaQ q z := by rw [← h]

private theorem p8 {q : ℂ} (hq : ‖q‖ < 1) : DifferentiableOn ℂ (fun z : ℂ => thetaQ q z) {0}ᶜ := by
  unfold thetaQ; refine ((differentiableOn_const _).mul (n5 hq).differentiableOn).mul ?_
  intro z (hz : z ≠ 0)
  exact ((n5 hq).differentiableAt.comp z
    ((differentiableAt_const q).div differentiableAt_id hz)).differentiableWithinAt

private theorem p9 {q z : ℂ} (hq : ‖q‖ < 1) (hz : z ≠ 0) (hne : thetaQ q z ≠ 0) :
    HasDerivAt (fun w : ℂ => thetaQ q w) (-(thetaQ q z / z) * zetaQ q z) z := by
  have f0 : qPochhammer z q ≠ 0 := fun h0 => hne (by simp [thetaQ, h0])
  have f1 : qPochhammer (q / z) q ≠ 0 := fun h0 => hne (by simp [thetaQ, h0])
  have hd1 : HasDerivAt (fun w : ℂ => qPochhammer w q)
      (-qPochhammer z q * ∑' n : ℕ, q ^ n / (1 - z * q ^ n)) z :=
    n8 hq f0
  have f2 : HasDerivAt (fun w : ℂ => q / w) (-q / z ^ 2) z := by
    simpa [div_eq_mul_inv, sq, neg_mul, mul_neg] using (hasDerivAt_inv hz).const_mul q
  have hd2 : HasDerivAt (fun w : ℂ => qPochhammer (q / w) q)
      ((-qPochhammer (q / z) q * ∑' n : ℕ, q ^ n / (1 - (q / z) * q ^ n)) * (-q / z ^ 2)) z :=
    (n8 hq f1).comp z f2
  have hd := ((hd1.const_mul (qPochhammer q q)).mul hd2)
  change HasDerivAt (fun w : ℂ => thetaQ q w) _ z at hd; refine hd.congr_deriv ?_
  unfold zetaQ thetaQ
  have hs1 : z * (∑' n : ℕ, q ^ n / (1 - z * q ^ n)) = ∑' n : ℕ, z * q ^ n / (1 - z * q ^ n) := by
    rw [← tsum_mul_left]; refine tsum_congr fun n => by ring
  have hs2 : (q / z) * (∑' n : ℕ, q ^ n / (1 - (q / z) * q ^ n)) =
      ∑' n : ℕ, (q ^ (n + 1) / z) / (1 - q ^ (n + 1) / z) := by
    rw [← tsum_mul_left]; refine tsum_congr fun n => by rw [pow_succ']; ring
  rw [← hs1, ← hs2]; field_simp; ring_nf

private theorem q0 {q : ℂ} (hq : ‖q‖ < 1) :
    HasDerivAt (fun w : ℂ => thetaQ q w) (-(qPochhammer q q ^ 3)) 1 := by
  have heq : (fun w : ℂ => thetaQ q w) =
      fun w : ℂ => (1 - w) * (qPochhammer q q * qPochhammer (w * q) q * qPochhammer (q / w) q) := by
    ext w; unfold thetaQ; rw [m7 w hq]; ring
  rw [heq]
  set G : ℂ → ℂ := fun w => qPochhammer q q * qPochhammer (w * q) q * qPochhammer (q / w) q
  have hG : DifferentiableAt ℂ G 1 := by
    refine (((differentiableAt_const _).mul ((n5 hq).differentiableAt.comp 1
        (differentiableAt_id.mul_const q))).mul
      ((n5 hq).differentiableAt.comp 1
        ((differentiableAt_const q).div differentiableAt_id one_ne_zero)))
  have h1 : HasDerivAt (fun w : ℂ => 1 - w) (-1) 1 := by
    simpa using (hasDerivAt_id (1 : ℂ)).const_sub (1 : ℂ)
  have hd := h1.mul hG.hasDerivAt; refine hd.congr_deriv ?_
  simp only [G, sub_self, zero_mul, add_zero, one_mul, div_one, neg_one_mul, neg_inj]; ring

open Filter in
private theorem q2 {q w : ℂ} (hq : ‖q‖ < 1) (hno : ∀ n : ℕ, 1 - w * q ^ n ≠ 0) :
    Summable fun n : ℕ => w * q ^ n / (1 - w * q ^ n) := by
  have hpow0 : Tendsto (fun n : ℕ => ‖w‖ * ‖q‖ ^ n) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq).const_mul ‖w‖
  obtain ⟨N, hN⟩ := (hpow0.eventually (ge_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))).exists
  rw [← summable_nat_add_iff N]
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left (2 * ‖w‖ * ‖q‖ ^ N)) fun k => ?_
  have hle : ‖w * q ^ (k + N)‖ ≤ 1 / 2 := by
    rw [norm_mul, norm_pow, pow_add]
    calc ‖w‖ * (‖q‖ ^ k * ‖q‖ ^ N) = ‖q‖ ^ k * (‖w‖ * ‖q‖ ^ N) := by ring
      _ ≤ 1 * (1 / 2) :=
          mul_le_mul (pow_le_one₀ (norm_nonneg q) hq.le) hN (by positivity) zero_le_one
      _ = 1 / 2 := one_mul _
  have f0 : (1 / 2 : ℝ) ≤ ‖1 - w * q ^ (k + N)‖ := by
    have := norm_sub_norm_le (1 : ℂ) (w * q ^ (k + N)); rw [norm_one] at this; linarith
  have _ := hno (k + N)
  rw [norm_div, norm_mul, norm_pow, pow_add, div_le_iff₀ (lt_of_lt_of_le (by norm_num) f0)]
  calc ‖w‖ * (‖q‖ ^ k * ‖q‖ ^ N) = (2 * ‖w‖ * ‖q‖ ^ N * ‖q‖ ^ k) * (1 / 2) := by ring
    _ ≤ (2 * ‖w‖ * ‖q‖ ^ N * ‖q‖ ^ k) * ‖1 - w * q ^ (k + N)‖ :=
        mul_le_mul_of_nonneg_left f0 (by positivity)

private theorem q4 {q w : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hw : w ≠ 0) (hne : thetaQ q w ≠ 0) :
    zetaQ q (q * w) = zetaQ q w + 1 := by
  have f0 : ∀ n : ℕ, 1 - w * q ^ n ≠ 0 := fun n h0 => hne ((n9 hq0 hq hw).mpr ⟨-(n : ℤ), by
      rw [zpow_neg, zpow_natCast]; exact eq_inv_of_mul_eq_one_left (sub_eq_zero.mp h0).symm⟩)
  have f1 : ∀ n : ℕ, 1 - (q / w) * q ^ n ≠ 0 := fun n h0 => hne ((n9 hq0 hq hw).mpr ⟨(n + 1 : ℕ), by
      rw [zpow_natCast, pow_succ']; have h1 := (sub_eq_zero.mp h0).symm
      rw [div_mul_eq_mul_div, div_eq_one_iff_eq hw] at h1
      exact h1.symm⟩)
  have hs1 := q2 hq f0
  have hs2 : Summable fun n : ℕ => (q ^ (n + 1) / w) / (1 - q ^ (n + 1) / w) := by
    refine (q2 hq f1).congr fun n => ?_
    rw [pow_succ', div_mul_eq_mul_div]
  unfold zetaQ
  have hA : (∑' n : ℕ, q * w * q ^ n / (1 - q * w * q ^ n)) =
      (∑' n : ℕ, w * q ^ n / (1 - w * q ^ n)) - w / (1 - w) := by
    have heq : (fun n : ℕ => q * w * q ^ n / (1 - q * w * q ^ n)) =
        fun n : ℕ => w * q ^ (n + 1) / (1 - w * q ^ (n + 1)) := by
      ext n; rw [pow_succ']; ring
    rw [heq]; have hsp := (hs1.sum_add_tsum_nat_add 1).symm
    simp only [Finset.sum_range_one, pow_zero, mul_one] at hsp; linear_combination -hsp
  have hB : (∑' n : ℕ, (q ^ (n + 1) / (q * w)) / (1 - q ^ (n + 1) / (q * w))) =
      w⁻¹ / (1 - w⁻¹) + ∑' n : ℕ, (q ^ (n + 1) / w) / (1 - q ^ (n + 1) / w) := by
    have f2 : ∀ n : ℕ, q ^ (n + 1) / (q * w) = q ^ n / w := fun n => by
      rw [pow_succ']; field_simp
    simp_rw [f2]
    have f3 : Summable fun n : ℕ => (q ^ n / w) / (1 - q ^ n / w) := (summable_nat_add_iff 1).mp hs2
    have hsp := f3.sum_add_tsum_nat_add 1
    simp only [Finset.sum_range_one, pow_zero, one_div] at hsp; exact hsp.symm
  rw [hA, hB]; have h1w : 1 - w ≠ 0 := by simpa using f0 0
  have h1wi : 1 - w⁻¹ ≠ 0 := fun h0 => h1w (by
    have : w⁻¹ = 1 := (sub_eq_zero.mp h0).symm
    rw [inv_eq_one.mp this, sub_self])
  have f4 : -(w / (1 - w)) - w⁻¹ / (1 - w⁻¹) = 1 := by
    have hw1 : w - 1 ≠ 0 := fun h0 => h1w (by linear_combination -h0); field_simp; ring
  linear_combination f4

private theorem q5 {q w : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hw : w ≠ 0) (hne : thetaQ q w ≠ 0) :
    zetaQ q w⁻¹ = -1 - zetaQ q w := by
  have hqw := q4 hq0 hq (inv_ne_zero hw) (by
    rw [p5 hq hw]
    exact mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero hw)) hne)
  have f0 : zetaQ q (q * w⁻¹) = -zetaQ q w := by
    unfold zetaQ
    have h1 : (fun n : ℕ => q * w⁻¹ * q ^ n / (1 - q * w⁻¹ * q ^ n)) =
        fun n : ℕ => (q ^ (n + 1) / w) / (1 - q ^ (n + 1) / w) := by
      ext n; rw [pow_succ', div_eq_mul_inv]; ring
    have h2 : (fun n : ℕ => (q ^ (n + 1) / (q * w⁻¹)) / (1 - q ^ (n + 1) / (q * w⁻¹))) =
        fun n : ℕ => w * q ^ n / (1 - w * q ^ n) := by
      ext n; rw [pow_succ']; field_simp
    rw [h1, h2, neg_sub]
  linear_combination f0 - hqw

open Complex in
private theorem q6 {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (z : ℂ) (hne : thetaQ ↑q ((q : ℂ) ^ z) ≠ 0) :
    gammaQ ↑q z * gammaQ ↑q (1 - z) =
      qPochhammer ↑q ↑q ^ 3 * (1 - (q : ℂ)) / thetaQ ↑q ((q : ℂ) ^ z) := by
  have hqc : ‖(q : ℂ)‖ < 1 := by rwa [norm_real, Real.norm_of_nonneg hq0.le]
  have f0 : (q : ℂ) ^ (1 - z) = (q : ℂ) / (q : ℂ) ^ z := by
    rw [sub_eq_add_neg, k4 hq0, cpow_one, cpow_neg, div_eq_mul_inv]
  have f1 : 0 < 1 - q := sub_pos.mpr hq1; have f2 : (1 - (q : ℂ)) ≠ 0 := by
    rw [← ofReal_one, ← ofReal_sub]; exact ofReal_ne_zero.mpr f1.ne'
  have f3 : (1 - (q : ℂ)) ^ (1 - z) * (1 - (q : ℂ)) ^ (1 - (1 - z)) = 1 - (q : ℂ) := by
    rw [← cpow_add _ _ f2]; have : (1 - z) + (1 - (1 - z)) = (1 : ℂ) := by ring
    rw [this, cpow_one]
  unfold gammaQ thetaQ; rw [f0]
  have hne1 : qPochhammer ((q : ℂ) ^ z) ↑q ≠ 0 := fun h0 => hne (by simp [thetaQ, h0])
  have hne2 : qPochhammer ((q : ℂ) / (q : ℂ) ^ z) ↑q ≠ 0 := fun h0 => hne (by simp [thetaQ, h0])
  have hne0 : qPochhammer ↑q ↑q ≠ 0 := m8 hqc
  calc (qPochhammer ↑q ↑q / qPochhammer ((q : ℂ) ^ z) ↑q * (1 - (q : ℂ)) ^ (1 - z)) *
        (qPochhammer ↑q ↑q / qPochhammer ((q : ℂ) / (q : ℂ) ^ z) ↑q * (1 - (q : ℂ)) ^ (1 - (1 - z)))
      = (qPochhammer ↑q ↑q / qPochhammer ((q : ℂ) ^ z) ↑q) *
          (qPochhammer ↑q ↑q / qPochhammer ((q : ℂ) / (q : ℂ) ^ z) ↑q) *
          ((1 - (q : ℂ)) ^ (1 - z) * (1 - (q : ℂ)) ^ (1 - (1 - z))) := by ring
    _ = (qPochhammer ↑q ↑q / qPochhammer ((q : ℂ) ^ z) ↑q) *
          (qPochhammer ↑q ↑q / qPochhammer ((q : ℂ) / (q : ℂ) ^ z) ↑q) *
          (1 - (q : ℂ)) := by rw [f3]
    _ = qPochhammer ↑q ↑q ^ 3 * (1 - (q : ℂ)) / (qPochhammer ↑q ↑q * qPochhammer ((q : ℂ) ^ z) ↑q *
            qPochhammer ((q : ℂ) / (q : ℂ) ^ z) ↑q) := by field_simp

open Complex in
private theorem q7 {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) : ‖(q : ℂ)‖ < 1 := by
  rwa [norm_real, Real.norm_of_nonneg hq0.le]

open Complex in
private theorem q8 {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (z : ℂ) : thetaQ ↑(dualBase q) (exp z) = 0 ↔
      ∃ m n : ℤ, z = (m : ℂ) * (g3 q : ℂ) + (n : ℂ) * (2 * ↑Real.pi * I) := by
  have f0 := g8 q; have f1 := g9 hq0 hq1
  rw [n9 (ofReal_ne_zero.mpr f0.ne') (q7 f0 f1) (exp_ne_zero z)]; constructor
  · rintro ⟨k, hk⟩
    have h1 : exp z = exp (-(k : ℂ) * (g3 q : ℂ)) := by
      rw [hk, g7, ofReal_exp, ← exp_int_mul]; congr 1; push_cast; ring
    rw [exp_eq_exp_iff_exists_int] at h1; obtain ⟨n, hn⟩ := h1
    exact ⟨-k, n, by push_cast; linear_combination hn⟩
  · rintro ⟨m, n, rfl⟩
    refine ⟨-m, ?_⟩
    rw [g7, ofReal_exp, ← exp_int_mul, exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    congr 1; push_cast; ring

open Complex in
open Real (pi) in
private theorem q9 {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (z : ℂ) :
    thetaQ ↑q ((q : ℂ) ^ (z / (2 * ↑pi * I))) = 0 ↔ ∃ m n : ℤ, z = (m : ℂ) * (g3 q : ℂ) +
        (n : ℂ) * (2 * ↑pi * I) := by
  have hpi : (pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hL : (Real.log (1 / q) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (g5 hq0 hq1).ne'
  have f0 : (Real.log q : ℂ) = -(Real.log (1 / q) : ℂ) := by push_cast [one_div, Real.log_inv]; ring
  rw [n9 (ofReal_ne_zero.mpr hq0.ne') (q7 hq0 hq1) (by rw [k2 hq0]; exact exp_ne_zero _)]
  constructor
  · rintro ⟨n, hn⟩
    have h1 : exp (z / (2 * ↑pi * I) * (Real.log q : ℂ)) = exp ((n : ℂ) * (Real.log q : ℂ)) := by
      rw [← k2 hq0, hn, ← Complex.ofReal_zpow,
        ← Real.exp_log (zpow_pos hq0 n), Real.log_zpow, ofReal_exp]
      push_cast; rfl
    rw [exp_eq_exp_iff_exists_int] at h1; obtain ⟨m, hm⟩ := h1; refine ⟨m, n, ?_⟩
    unfold g3; have f1 : (Real.log q : ℂ) ≠ 0 := by rw [f0]; exact neg_ne_zero.mpr hL
    have hI : I ≠ 0 := I_ne_zero
    have hz : z = (2 * ↑pi * I) * ((n : ℂ) + (m : ℂ) * (2 * ↑pi * I) / (Real.log q : ℂ)) := by
      field_simp at hm ⊢; linear_combination hm
    rw [hz, f0]; have hLc2 : (Real.log q⁻¹ : ℂ) ≠ 0 := by simpa [one_div] using hL
    rw [one_div] at *
    push_cast; field_simp [hLc2]; ring_nf; simp only [I_sq, inv_eq_one_div]; field_simp [hLc2]; ring
  · rintro ⟨m, n, rfl⟩
    refine ⟨n, ?_⟩
    rw [k2 hq0, ← Complex.ofReal_zpow, ← Real.exp_log (zpow_pos hq0 n), Real.log_zpow, ofReal_exp]
    have f2 : (((m : ℂ) * (g3 q : ℂ) + (n : ℂ) * (2 * ↑pi * I)) /
        (2 * ↑pi * I)) * (Real.log q : ℂ) =
        (n : ℂ) * (Real.log q : ℂ) + (m : ℂ) * (2 * ↑pi * I) := by
      unfold g3; rw [f0]; push_cast; have hI : I ≠ 0 := I_ne_zero
      have hLc2 : (Real.log q⁻¹ : ℂ) ≠ 0 := by simpa [one_div] using hL
      rw [one_div] at *
      field_simp [hLc2]; ring_nf; simp only [I_sq]
      have h1 : (Real.log q⁻¹ : ℂ) * (Real.log q⁻¹ : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hLc2
      have h2 : (Real.log q⁻¹ : ℂ) * (m : ℂ) * (pi : ℂ) * (Real.log q⁻¹ : ℂ)⁻¹ =
          (m : ℂ) * (pi : ℂ) := by linear_combination (m : ℂ) * (pi : ℂ) * h1
      rw [h2]; ring
    rw [f2, exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]; push_cast; rfl

open Complex in
open Real (pi) in
private theorem r0 {f : ℂ → ℂ} {ω : ℝ} (hω : 0 < ω) (hdiff : Differentiable ℂ f)
    (hp1 : ∀ z : ℂ, f (z + (ω : ℂ)) = f z)
    (hp2 : ∀ z : ℂ, f (z + 2 * ↑pi * I) = f z) :
    ∃ c : ℂ, ∀ z : ℂ, f z = c := by
  have f0 : ∀ (z : ℂ) (m : ℤ), f (z + (m : ℂ) * (ω : ℂ)) = f z := by
    intro z m
    induction m using Int.induction_on with
    | zero => simp
    | succ k ih =>
      have h2 : z + (((k : ℤ) + 1 : ℤ) : ℂ) * (ω : ℂ) =
          (z + ((k : ℤ) : ℂ) * (ω : ℂ)) + (ω : ℂ) := by push_cast; ring
      rw [h2, hp1, ih]
    | pred k ih =>
      have hsub : ∀ w : ℂ, f (w - (ω : ℂ)) = f w := fun w => by
        have h0 := hp1 (w - (ω : ℂ)); rw [sub_add_cancel] at h0; exact h0.symm
      have h2 : z + ((-((k : ℤ)) - 1 : ℤ) : ℂ) * (ω : ℂ) =
          (z + ((-(k : ℤ) : ℤ) : ℂ) * (ω : ℂ)) - (ω : ℂ) := by push_cast; ring
      have hk : (-(k : ℕ) - 1 : ℤ) = -((k : ℤ)) - 1 := rfl
      rw [show ((-(k : ℤ) - 1 : ℤ) : ℂ) = (-((k : ℤ)) - 1 : ℂ) by push_cast; ring]
      rw [show z + (-((k : ℤ)) - 1 : ℂ) * (ω : ℂ) =
          (z + (-(k : ℤ) : ℂ) * (ω : ℂ)) - (ω : ℂ) by ring, hsub]
      simpa using ih
  have f1 : ∀ (z : ℂ) (n : ℤ), f (z + (n : ℂ) * (2 * ↑pi * I)) = f z := by
    intro z n; have hsub : ∀ w : ℂ, f (w - 2 * ↑pi * I) = f w := fun w => by
      have h0 := hp2 (w - 2 * ↑pi * I); rw [sub_add_cancel] at h0; exact h0.symm
    induction n using Int.induction_on with
    | zero => simp
    | succ k ih =>
      rw [show (((k : ℤ) + 1 : ℤ) : ℂ) = (k : ℂ) + 1 by push_cast; ring,
        show z + ((k : ℂ) + 1) * (2 * ↑pi * I) =
          (z + (k : ℂ) * (2 * ↑pi * I)) + 2 * ↑pi * I by ring,
        hp2]
      simpa using ih
    | pred k ih =>
      rw [show ((-(k : ℤ) - 1 : ℤ) : ℂ) = -(k : ℂ) - 1 by push_cast; ring,
        show z + (-(k : ℂ) - 1) * (2 * ↑pi * I) = (z + (-(k : ℂ)) * (2 * ↑pi * I)) -
            2 * ↑pi * I by ring,
        hsub]
      simpa using ih
  set K : Set ℂ := (fun p : ℝ × ℝ => (p.1 : ℂ) + (p.2 : ℂ) * I) ''
      (Set.Icc 0 ω ×ˢ Set.Icc 0 (2 * pi))
  have f2 : IsCompact K := (isCompact_Icc.prod isCompact_Icc).image
      (continuous_ofReal.comp continuous_fst |>.add
        ((continuous_ofReal.comp continuous_snd).mul continuous_const))
  have f3 : Set.range f ⊆ f '' K := by
    rintro _ ⟨z, rfl⟩; set m : ℤ := ⌊z.re / ω⌋; set n : ℤ := ⌊z.im / (2 * pi)⌋
    set z0 : ℂ := z - (m : ℂ) * (ω : ℂ) - (n : ℂ) * (2 * ↑pi * I)
    have f4 : 0 < 2 * pi := by positivity
    have f5 : 0 ≤ z0.re ∧ z0.re ≤ ω := by
      have hre : z0.re = z.re - (m : ℝ) * ω := by simp [z0]
      rw [hre]; have h1 : (m : ℝ) * ω ≤ z.re := (le_div_iff₀ hω).mp (Int.floor_le _)
      have h2 : z.re < ((m : ℝ) + 1) * ω := (div_lt_iff₀ hω).mp (Int.lt_floor_add_one _)
      constructor <;> linarith
    have f6 : 0 ≤ z0.im ∧ z0.im ≤ 2 * pi := by
      have him : z0.im = z.im - (n : ℝ) * (2 * pi) := by simp [z0]
      rw [him]; have h1 : (n : ℝ) * (2 * pi) ≤ z.im := (le_div_iff₀ f4).mp (Int.floor_le _)
      have h2 : z.im < ((n : ℝ) + 1) * (2 * pi) := (div_lt_iff₀ f4).mp (Int.lt_floor_add_one _)
      constructor <;> linarith
    have hzK : z0 ∈ K := ⟨(z0.re, z0.im), ⟨f5, f6⟩, re_add_im z0⟩; refine ⟨z0, hzK, ?_⟩
    have hz : z = (z0 + (m : ℂ) * (ω : ℂ)) + (n : ℂ) * (2 * ↑pi * I) := by simp only [z0]; ring
    conv_rhs => rw [hz]
    rw [f1, f0]
  exact hdiff.exists_const_forall_eq_of_bounded ((f2.image hdiff.continuous).isBounded.subset f3)

open Complex in
private noncomputable def r8 (q : ℝ) (z a : ℂ) : ℂ :=
  exp (a / 2 + (a ^ 2 + 2 * a * (z - ↑Real.pi * I)) / (2 * (g3 q : ℂ)))

open Complex in
private noncomputable def r9 (q : ℝ) (z : ℂ) : ℂ := thetaQ ↑(dualBase q) (exp z) /
    thetaQ ↑q ((q : ℂ) ^ (z / (2 * ↑Real.pi * I)))

open Complex in
private theorem t0 {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    Differentiable ℂ (fun z : ℂ => thetaQ ↑q (exp z)) := by
  intro z
  exact ((p8 (q7 hq0 hq1)).differentiableAt
    (isOpen_compl_singleton.mem_nhds (exp_ne_zero z))).comp z
    differentiable_exp.differentiableAt

open Complex in
private theorem t4 {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) : Differentiable ℂ
      (fun z : ℂ => thetaQ ↑q ((q : ℂ) ^ (z / (2 * ↑Real.pi * I)))) := by
  have f0 : (fun z : ℂ => thetaQ ↑q ((q : ℂ) ^ (z / (2 * ↑Real.pi * I)))) = fun z : ℂ => thetaQ ↑q
        (exp (z / (2 * ↑Real.pi * I) * (Real.log q : ℂ))) := by
    ext z; rw [k2 hq0]
  rw [f0]; intro z; refine (t0 hq0 hq1).differentiableAt.comp z ?_
  exact (differentiableAt_id.div_const _).mul_const _

open Classical Complex Filter Metric in
open Real (pi_pos) in
private theorem t5 {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (a z : ℂ) (hz : thetaQ ↑(dualBase q) (exp z) ≠ 0) :
    thetaQ ↑(dualBase q) (exp (z + a)) / thetaQ ↑(dualBase q) (exp z) = r8 q z a *
        (thetaQ ↑q ((q : ℂ) ^ ((z + a) / (2 * ↑Real.pi * I))) /
          thetaQ ↑q ((q : ℂ) ^ (z / (2 * ↑Real.pi * I)))) := by
  have hω : 0 < g3 q := g6 hq0 hq1; have hωc : (g3 q : ℂ) ≠ 0 := ofReal_ne_zero.mpr hω.ne'
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero; have hI : I ≠ 0 := I_ne_zero
  have f0 := g8 q; have f1 := g9 hq0 hq1; have f2 := q7 hq0 hq1; have f3 := q7 f0 f1
  have f4 : (q : ℂ) ≠ 0 := ofReal_ne_zero.mpr hq0.ne'
  have f5 : (dualBase q : ℂ) ≠ 0 := ofReal_ne_zero.mpr f0.ne'
  set numF : ℂ → ℂ := fun w => thetaQ ↑(dualBase q) (exp w)
  set denF : ℂ → ℂ := fun w => thetaQ ↑q ((q : ℂ) ^ (w / (2 * ↑Real.pi * I)))
  set S : Set ℂ := {w : ℂ | numF w = 0}
  have f6 : ∀ w : ℂ, denF w = 0 ↔ numF w = 0 := fun w => (q9 hq0 hq1 w).trans (q8 hq0 hq1 w).symm
  have f7 : Differentiable ℂ numF := t0 f0 f1; have f8 : Differentiable ℂ denF := t4 hq0 hq1
  set phi : ℂ → ℂ := fun w => exp (w / 2 + (w ^ 2 - 2 * ↑Real.pi * I * w) / (2 * (g3 q : ℂ)))
  have f9 : ∀ w : ℂ, phi w ≠ 0 := fun _ => exp_ne_zero _; have j0 : Differentiable ℂ phi := by
    intro w; refine differentiable_exp.differentiableAt.comp w ?_
    exact (differentiableAt_id.div_const _).add
      (((differentiableAt_id.pow 2).sub (differentiableAt_id.const_mul _)).div_const _)
  have j1 : ∀ w b : ℂ, phi (w + b) / phi w = r8 q w b := by
    intro w b; simp only [phi, r8, ← exp_sub]; congr 1; field_simp; ring
  set psi : ℂ → ℂ := fun w => phi w * denF w; have j2 : Differentiable ℂ psi := j0.mul f8
  have hnum_p1 : ∀ w : ℂ, numF (w + (g3 q : ℂ)) = -exp (w + (g3 q : ℂ)) * numF w := by
    intro w; simp only [numF]; have j3 : exp (w + (g3 q : ℂ)) = exp w / (dualBase q : ℂ) := by
      rw [g7, ofReal_exp]; push_cast; rw [exp_neg, div_eq_mul_inv, inv_inv, ← exp_add]
    conv_lhs => rw [j3]
    rw [p7 f5 f3 (exp_ne_zero w), ← j3]
  have hpsi_p1 : ∀ w : ℂ, psi (w + (g3 q : ℂ)) = -exp (w + (g3 q : ℂ)) * psi w := by
    intro w; simp only [psi, denF, k5 hq0 hq1 w]
    have hph : phi (w + (g3 q : ℂ)) = -exp (w + (g3 q : ℂ)) * phi w := by
      have h1 := j1 w (g3 q : ℂ); rw [div_eq_iff (f9 w)] at h1; rw [h1]; congr 1; unfold r8
      have j4 : (g3 q : ℂ) / 2 + ((g3 q : ℂ) ^ 2 + 2 * (g3 q : ℂ) * (w - ↑Real.pi * I)) /
            (2 * (g3 q : ℂ)) =
          (w + (g3 q : ℂ)) - ↑Real.pi * I := by
        field_simp; ring
      rw [j4, sub_eq_add_neg, exp_add]; have j5 : exp (-(↑Real.pi * I)) = -1 := by
        rw [exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
      rw [j5]; ring
    rw [hph, mul_assoc]
  have j6 : ∀ w : ℂ, numF (w + 2 * ↑Real.pi * I) = numF w := by
    intro w; simp only [numF, exp_add, exp_two_pi_mul_I, mul_one]
  have j7 : ∀ w : ℂ, psi (w + 2 * ↑Real.pi * I) = psi w := by
    intro w; simp only [psi, denF, k6 hq0 w]; have j8 : (q : ℂ) ^ (w / (2 * ↑Real.pi * I)) ≠ 0 := by
      rw [k2 hq0]; exact exp_ne_zero _
    rw [p6 f4 f2 j8]
    have hph : phi (w + 2 * ↑Real.pi * I) * (-((q : ℂ) ^ (w / (2 * ↑Real.pi * I)))⁻¹) = phi w := by
      have h1 := j1 w (2 * ↑Real.pi * I); rw [div_eq_iff (f9 w)] at h1; rw [h1, k2 hq0]
      suffices hmul : r8 q w (2 * ↑Real.pi * I) *
          (-(exp (w / (2 * ↑Real.pi * I) * (Real.log q : ℂ)))⁻¹) = 1 by
        linear_combination (phi w) * hmul
      unfold r8; have j9 : (Real.log q : ℂ) = -4 * (Real.pi : ℂ) ^ 2 / (g3 q : ℂ) := by
        unfold g3; have hL : (Real.log (1 / q) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (g5 hq0 hq1).ne'
        have hl2 : (Real.log q : ℂ) = -(Real.log (1 / q) : ℂ) := by
          push_cast [one_div, Real.log_inv]; ring
        rw [hl2]; push_cast; field_simp
      rw [← exp_neg, mul_neg, ← exp_add]
      have l0 : 2 * ↑Real.pi * I / 2 + ((2 * ↑Real.pi * I) ^ 2 + 2 * (2 * ↑Real.pi * I) * (w -
        ↑Real.pi * I)) /
            (2 * (g3 q : ℂ)) +
          -(w / (2 * ↑Real.pi * I) * (Real.log q : ℂ)) =
          ↑Real.pi * I := by
        rw [j9]; field_simp; ring_nf; simp only [I_sq]; ring
      rw [l0, Complex.exp_pi_mul_I, neg_neg]
    calc phi (w + 2 * ↑Real.pi * I) * (-((q : ℂ) ^ (w / (2 * ↑Real.pi * I)))⁻¹ *
            thetaQ ↑q ((q : ℂ) ^ (w / (2 * ↑Real.pi * I))))
        = (phi (w + 2 * ↑Real.pi * I) * (-((q : ℂ) ^ (w / (2 * ↑Real.pi * I)))⁻¹)) *
            thetaQ ↑q ((q : ℂ) ^ (w / (2 * ↑Real.pi * I))) := by ring
      _ = phi w * thetaQ ↑q ((q : ℂ) ^ (w / (2 * ↑Real.pi * I))) := by rw [hph]
  set Q : ℂ → ℂ := fun w => if numF w = 0 then deriv numF w / deriv psi w else numF w / psi w
  have l1 : deriv psi 0 ≠ 0 := by
    have l2 : HasDerivAt denF (-(qPochhammer ↑q ↑q ^ 3) *
          ((Real.log q : ℂ) / (2 * ↑Real.pi * I))) 0 := by
      have l3 : denF = fun w : ℂ => thetaQ ↑q (exp (w * ((Real.log q : ℂ) / (2 * ↑Real.pi *
        I)))) := by
        ext w; simp only [denF, k2 hq0]; ring_nf
      rw [l3]
      have l4 : HasDerivAt (fun w : ℂ => exp (w * ((Real.log q : ℂ) / (2 * ↑Real.pi * I))))
          ((Real.log q : ℂ) / (2 * ↑Real.pi * I)) 0 := by
        simpa using ((hasDerivAt_id (0 : ℂ)).mul_const ((Real.log q : ℂ) / (2 * ↑Real.pi * I))).cexp
      have h0 : exp ((0 : ℂ) * ((Real.log q : ℂ) / (2 * ↑Real.pi * I))) = 1 := by simp
      have ht : HasDerivAt (fun u : ℂ => thetaQ ↑q u) (-(qPochhammer ↑q ↑q ^ 3))
          (exp ((0 : ℂ) * ((Real.log q : ℂ) / (2 * ↑Real.pi * I)))) := by
        rw [h0]; exact q0 f2
      exact ht.comp 0 l4
    have l5 : denF 0 = 0 := by simp [denF, p0 f2]
    have l6 := (j0.differentiableAt.hasDerivAt.mul l2); change HasDerivAt psi _ 0 at l6
    rw [l6.deriv, l5, mul_zero, zero_add]
    have l7 : (Real.log q : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.log_neg hq0 hq1).ne
    exact mul_ne_zero (f9 0) (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 3 (m8 f2)))
        (div_ne_zero l7 (mul_ne_zero (mul_ne_zero two_ne_zero hpi) hI)))
  have hQ_p1 : ∀ w : ℂ, Q (w + (g3 q : ℂ)) = Q w := by
    intro w
    have l8 : -exp (w + (g3 q : ℂ)) ≠ 0 := neg_ne_zero.mpr (exp_ne_zero _); by_cases hw : numF w = 0
    · have hw1 : numF (w + (g3 q : ℂ)) = 0 := by rw [hnum_p1, hw, mul_zero]
      have hpw : psi w = 0 := by simp only [psi, (f6 w).mpr hw, mul_zero]
      simp only [Q, hw, hw1, ↓reduceIte]
      have hd1 : deriv numF (w + (g3 q : ℂ)) = -exp (w + (g3 q : ℂ)) * deriv numF w := by
        have hfn : (fun u : ℂ => numF (u + (g3 q : ℂ))) =
            fun u : ℂ => -exp (u + (g3 q : ℂ)) * numF u := funext hnum_p1
        have hA : HasDerivAt (fun u : ℂ => numF (u + (g3 q : ℂ)))
            (deriv numF (w + (g3 q : ℂ))) w := by
          exact (HasDerivAt.comp w f7.differentiableAt.hasDerivAt
            ((hasDerivAt_id w).add_const (g3 q : ℂ))).congr_deriv (mul_one _)
        have hB : HasDerivAt (fun u : ℂ => -exp (u + (g3 q : ℂ)) * numF u)
            ((-exp (w + (g3 q : ℂ))) * numF w + (-exp (w + (g3 q : ℂ))) * deriv numF w) w := by
          have hde : HasDerivAt (fun u : ℂ => -exp (u + (g3 q : ℂ))) (-exp (w + (g3 q : ℂ))) w :=
            (((hasDerivAt_id w).add_const (g3 q : ℂ)).cexp.congr_deriv (mul_one _)).neg
          exact hde.mul f7.differentiableAt.hasDerivAt
        rw [hfn] at hA; rw [hA.unique hB, hw, mul_zero, zero_add]
      have hd2 : deriv psi (w + (g3 q : ℂ)) = -exp (w + (g3 q : ℂ)) * deriv psi w := by
        have hfn : (fun u : ℂ => psi (u + (g3 q : ℂ))) =
            fun u : ℂ => -exp (u + (g3 q : ℂ)) * psi u := funext hpsi_p1
        have hA : HasDerivAt (fun u : ℂ => psi (u + (g3 q : ℂ)))
            (deriv psi (w + (g3 q : ℂ))) w := by
          exact (HasDerivAt.comp w j2.differentiableAt.hasDerivAt
            ((hasDerivAt_id w).add_const (g3 q : ℂ))).congr_deriv (mul_one _)
        have hB : HasDerivAt (fun u : ℂ => -exp (u + (g3 q : ℂ)) * psi u)
            ((-exp (w + (g3 q : ℂ))) * psi w + (-exp (w + (g3 q : ℂ))) * deriv psi w) w := by
          have hde : HasDerivAt (fun u : ℂ => -exp (u + (g3 q : ℂ))) (-exp (w + (g3 q : ℂ))) w :=
            (((hasDerivAt_id w).add_const (g3 q : ℂ)).cexp.congr_deriv (mul_one _)).neg
          exact hde.mul j2.differentiableAt.hasDerivAt
        rw [hfn] at hA; rw [hA.unique hB, hpw, mul_zero, zero_add]
      rw [hd1, hd2, mul_div_mul_left _ _ l8]
    · have hw1 : numF (w + (g3 q : ℂ)) ≠ 0 := by
        rw [hnum_p1]; exact mul_ne_zero l8 hw
      simp only [Q, if_neg hw1, if_neg hw, hnum_p1, hpsi_p1, mul_div_mul_left _ _ l8]
  have hQ_p2 : ∀ w : ℂ, Q (w + 2 * ↑Real.pi * I) = Q w := by
    intro w; by_cases hw : numF w = 0
    · have hw1 : numF (w + 2 * ↑Real.pi * I) = 0 := by rw [j6, hw]
      simp only [Q, hw, hw1, ↓reduceIte]
      have hd1 : deriv numF (w + 2 * ↑Real.pi * I) = deriv numF w := by
        have hA : HasDerivAt (fun u : ℂ => numF (u + 2 * ↑Real.pi * I))
            (deriv numF (w + 2 * ↑Real.pi * I)) w := by
          exact (HasDerivAt.comp w f7.differentiableAt.hasDerivAt
            ((hasDerivAt_id w).add_const _)).congr_deriv (mul_one _)
        rw [funext j6] at hA; exact hA.unique f7.differentiableAt.hasDerivAt
      have hd2 : deriv psi (w + 2 * ↑Real.pi * I) = deriv psi w := by
        have hA : HasDerivAt (fun u : ℂ => psi (u + 2 * ↑Real.pi * I))
            (deriv psi (w + 2 * ↑Real.pi * I)) w := by
          exact (HasDerivAt.comp w j2.differentiableAt.hasDerivAt
            ((hasDerivAt_id w).add_const _)).congr_deriv (mul_one _)
        rw [funext j7] at hA; exact hA.unique j2.differentiableAt.hasDerivAt
      rw [hd1, hd2]
    · have hw1 : numF (w + 2 * ↑Real.pi * I) ≠ 0 := by rwa [j6]
      simp only [Q, hw, ↓reduceIte, j6, j7]
  have hopen_off : IsOpen {w : ℂ | numF w ≠ 0} := isOpen_compl_singleton.preimage f7.continuous
  have hQ_diff_off : ∀ w : ℂ, numF w ≠ 0 → DifferentiableAt ℂ Q w := by
    intro w hw; have hpsi_ne : psi w ≠ 0 := mul_ne_zero (f9 w) (mt (f6 w).mp hw)
    have hd : DifferentiableAt ℂ (fun u : ℂ => numF u / psi u) w :=
      f7.differentiableAt.div j2.differentiableAt hpsi_ne
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [hopen_off.mem_nhds hw] with u (hu : numF u ≠ 0)
    simp [Q, hu]
  have l9 : DifferentiableAt ℂ Q 0 := by
    set d : ℝ := min (g3 q / 2) Real.pi; have hδ : 0 < d := lt_min (half_pos hω) pi_pos
    have hiso : ∀ w ∈ ball (0 : ℂ) d \ {0}, numF w ≠ 0 := by
      rintro w ⟨hw, hw0⟩ h0; rw [mem_ball, dist_zero_right] at hw; rw [Set.mem_singleton_iff] at hw0
      obtain ⟨m, n, hmn⟩ := (q8 hq0 hq1 w).mp h0; have hre : w.re = (m : ℝ) * g3 q := by simp [hmn]
      have him : w.im = (n : ℝ) * (2 * Real.pi) := by simp [hmn]
      have hm0 : m = 0 := by
        by_contra hne
        have h1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hne
        have h2 : g3 q ≤ |w.re| := by
          rw [hre, abs_mul, abs_of_pos hω]
          calc g3 q = 1 * g3 q := (one_mul _).symm
            _ ≤ |(m : ℝ)| * g3 q := mul_le_mul_of_nonneg_right h1 hω.le
        have h3 : |w.re| < g3 q / 2 := (abs_re_le_norm w).trans_lt (hw.trans_le (min_le_left _ _))
        linarith
      have hn0 : n = 0 := by
        by_contra hne
        have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hne
        have h2 : 2 * Real.pi ≤ |w.im| := by
          rw [him, abs_mul, abs_of_pos Real.two_pi_pos]
          calc 2 * Real.pi = 1 * (2 * Real.pi) := (one_mul _).symm
            _ ≤ |(n : ℝ)| * (2 * Real.pi) := mul_le_mul_of_nonneg_right h1 (by positivity)
        have h3 : |w.im| < Real.pi := (abs_im_le_norm w).trans_lt (hw.trans_le (min_le_right _ _))
        linarith [pi_pos]
      apply hw0
      simp [hmn, hm0, hn0]
    have hnum0 : numF 0 = 0 := by simp [numF, p0 f3]
    have hpsi0 : psi 0 = 0 := by simp [psi, denF, p0 f2]
    have hcont : ContinuousAt Q 0 := by
      rw [← continuousWithinAt_compl_self]
      have hQ0 : Q 0 = deriv numF 0 / deriv psi 0 := by simp [Q, hnum0]
      rw [ContinuousWithinAt, hQ0]
      have hdf : Tendsto (fun w : ℂ => w⁻¹ * numF w) (nhdsWithin 0 {0}ᶜ) (nhds (deriv numF 0)) := by
        have h0 := hasDerivAt_iff_tendsto_slope.mp (f7.differentiableAt (x := (0 : ℂ))).hasDerivAt
        exact h0.congr fun w => by rw [slope_def_field, hnum0, sub_zero, sub_zero, div_eq_inv_mul]
      have hdg : Tendsto (fun w : ℂ => w⁻¹ * psi w) (nhdsWithin 0 {0}ᶜ) (nhds (deriv psi 0)) := by
        have h0 := hasDerivAt_iff_tendsto_slope.mp (j2.differentiableAt (x := (0 : ℂ))).hasDerivAt
        exact h0.congr fun w => by rw [slope_def_field, hpsi0, sub_zero, sub_zero, div_eq_inv_mul]
      refine (hdf.div hdg l1).congr' ?_
      have hmem : ball (0 : ℂ) d \ {0} ∈ nhdsWithin (0 : ℂ) {0}ᶜ := Filter.inter_mem
          (nhdsWithin_le_nhds (isOpen_ball.mem_nhds (mem_ball_self hδ)))
          self_mem_nhdsWithin
      filter_upwards [hmem] with w hw
      have hnw : numF w ≠ 0 := hiso w hw; have hw0 : w ≠ 0 := hw.2; dsimp only [Pi.div_apply]
      simp only [Q, hnw, ↓reduceIte]; field_simp
    have s0 : DifferentiableOn ℂ Q (ball 0 d) :=
      (Complex.differentiableOn_compl_singleton_and_continuousAt_iff
        (isOpen_ball.mem_nhds (mem_ball_self hδ))).mp
        ⟨fun w hw => (hQ_diff_off w (hiso w hw)).differentiableWithinAt, hcont⟩
    exact s0.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hδ))
  have hQ_diff : Differentiable ℂ Q := by
    intro w; by_cases hw : numF w = 0
    · obtain ⟨m, n, rfl⟩ := (q8 hq0 hq1 w).mp hw
      set L : ℂ := (m : ℂ) * (g3 q : ℂ) + (n : ℂ) * (2 * ↑Real.pi * I)
      have s1 : ∀ u : ℂ, Q (u + L) = Q u := by
        intro u; have s2 : ∀ (v : ℂ) (k : ℤ), Q (v + (k : ℂ) * (g3 q : ℂ)) = Q v := by
          intro v k
          induction k using Int.induction_on with
          | zero => simp
          | succ j ih =>
            push_cast
            rw [show v + ((j : ℂ) + 1) * (g3 q : ℂ) =
              (v + (j : ℂ) * (g3 q : ℂ)) + (g3 q : ℂ) by ring, hQ_p1]
            exact ih
          | pred j ih =>
            have hs : ∀ x : ℂ, Q (x - (g3 q : ℂ)) = Q x := fun x => by
              have h0 := hQ_p1 (x - (g3 q : ℂ)); rw [sub_add_cancel] at h0; exact h0.symm
            push_cast at ih ⊢
            rw [show v + (-(j : ℂ) - 1) * (g3 q : ℂ) =
              (v + (-(j : ℂ)) * (g3 q : ℂ)) - (g3 q : ℂ) by ring, hs]
            exact ih
        have s3 : ∀ (v : ℂ) (k : ℤ), Q (v + (k : ℂ) * (2 * ↑Real.pi * I)) = Q v := by
          intro v k
          induction k using Int.induction_on with
          | zero => simp
          | succ j ih =>
            push_cast at ih ⊢
            rw [show v + ((j : ℂ) + 1) * (2 * ↑Real.pi * I) = (v + (j : ℂ) * (2 * ↑Real.pi * I)) +
                2 * ↑Real.pi * I by ring, hQ_p2]
            exact ih
          | pred j ih =>
            have hs : ∀ x : ℂ, Q (x - 2 * ↑Real.pi * I) = Q x := fun x => by
              have h0 := hQ_p2 (x - 2 * ↑Real.pi * I); rw [sub_add_cancel] at h0; exact h0.symm
            push_cast at ih ⊢
            rw [show v + (-(j : ℂ) - 1) * (2 * ↑Real.pi * I) = (v + (-(j : ℂ)) * (2 * ↑Real.pi *
              I)) -
                2 * ↑Real.pi * I by ring, hs]
            exact ih
        simp only [L, ← add_assoc, s3, s2]
      have hcomp : Q = fun v : ℂ => Q (v - L) := funext fun v => by
        have := s1 (v - L); rwa [sub_add_cancel] at this
      have hsub_d : DifferentiableAt ℂ (fun v : ℂ => v - L) L := differentiableAt_fun_id.sub_const L
      have h0L : DifferentiableAt ℂ Q (L - L) := by rw [sub_self]; exact l9
      have hcd : DifferentiableAt ℂ (Q ∘ fun v : ℂ => v - L) L :=
        DifferentiableAt.comp (g := Q) (f := fun v : ℂ => v - L) L h0L hsub_d
      exact hcd.congr_of_eventuallyEq (Eventually.of_forall fun v => congr_fun hcomp v)
    · exact hQ_diff_off w hw
  obtain ⟨c, hc⟩ := r0 hω hQ_diff hQ_p1 hQ_p2; have s4 : c ≠ 0 := by
    have h0 := hc 0; have hnum0 : numF 0 = 0 := by simp [numF, p0 f3]
    have s5 : deriv numF 0 = -(qPochhammer (dualBase q : ℂ) (dualBase q : ℂ) ^ 3) := by
      have ht : HasDerivAt numF (-(qPochhammer (dualBase q : ℂ) (dualBase q : ℂ) ^ 3) * 1) 0 := by
        have h1 : HasDerivAt (fun u : ℂ => thetaQ ↑(dualBase q) u)
            (-(qPochhammer (dualBase q : ℂ) (dualBase q : ℂ) ^ 3)) (exp 0) := by
          rw [exp_zero]; exact q0 f3
        have he0 : HasDerivAt exp 1 0 := by simpa using hasDerivAt_exp 0
        exact HasDerivAt.comp (0 : ℂ) h1 he0
      simpa using ht.deriv
    rw [← h0]; simp only [Q, hnum0, ↓reduceIte, s5]
    exact div_ne_zero (neg_ne_zero.mpr (pow_ne_zero 3 (m8 f3))) l1
  have s6 : ∀ w : ℂ, numF w = c * (phi w * denF w) := by
    intro w; by_cases hw : numF w = 0
    · rw [hw, (f6 w).mpr hw, mul_zero, mul_zero]
    · have hpsi_ne : psi w ≠ 0 := mul_ne_zero (f9 w) (mt (f6 w).mp hw)
      have s7 := hc w; simp only [Q, hw, ↓reduceIte] at s7; exact (div_eq_iff hpsi_ne).mp s7
  have s8 : denF z ≠ 0 := mt (f6 z).mp hz
  change numF (z + a) / numF z = r8 q z a * (denF (z + a) / denF z); rw [s6 (z + a), s6 z, ← j1 z a]
  have hphz := f9 z; field_simp

open Complex in
open Real (pi) in
/-- Exact cube-root-of-unity Jacobi modular ratio identity: for every `q in (0, 1)` and every
`z in C` outside the zero lattice of `theta_{q_1}(exp z)` (where `q_1 = dualBase q`),
`theta_{q_1}(exp (2 * pi * I / 3 + z)) / theta_{q_1}(exp z)
  = exp (pi * I / 3) * q ^ (-1 / 9 + z / (6 * pi * I))
      * theta_q(q ^ (1 / 3 + z / (2 * pi * I))) / theta_q(q ^ (z / (2 * pi * I)))`. -/
theorem thetaQ_modular_cube_ratio {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (z : ℂ)
    (hz : thetaQ (dualBase q : ℂ) (Complex.exp z) ≠ 0) :
    thetaQ (dualBase q : ℂ) (Complex.exp (2 * (Real.pi : ℂ) * Complex.I / 3 + z)) /
        thetaQ (dualBase q : ℂ) (Complex.exp z) =
      Complex.exp ((Real.pi : ℂ) * Complex.I / 3) *
        (q : ℂ) ^ ((-1 / 9 : ℂ) + z / (6 * (Real.pi : ℂ) * Complex.I)) *
        thetaQ (q : ℂ) ((q : ℂ) ^ ((1 / 3 : ℂ) + z / (2 * (Real.pi : ℂ) * Complex.I))) /
        thetaQ (q : ℂ) ((q : ℂ) ^ (z / (2 * (Real.pi : ℂ) * Complex.I))) := by
  have h := t5 hq0 hq1 (2 * ↑pi * I / 3) z hz; rw [add_comm (2 * ↑pi * I / 3) z]; rw [h]
  have hpi : (pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero; have hI : I ≠ 0 := I_ne_zero
  have f0 : (z + 2 * ↑pi * I / 3) / (2 * ↑pi * I) = (1 / 3 : ℂ) + z / (2 * ↑pi * I) := by
    field_simp; ring
  have f1 : r8 q z (2 * ↑pi * I / 3) = exp (↑pi * I / 3) *
        (q : ℂ) ^ ((-1 / 9 : ℂ) + z / (6 * ↑pi * I)) := by
    unfold r8 g3; rw [k2 hq0, ← exp_add]; congr 1
    have hL : (Real.log (1 / q) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (g5 hq0 hq1).ne'
    have f2 : (Real.log q : ℂ) = -(Real.log (1 / q) : ℂ) := by
      push_cast [one_div, Real.log_inv]; ring
    rw [f2]; rw [one_div] at *
    push_cast; have f3 : (Real.log q⁻¹ : ℂ) ≠ 0 := by simpa [one_div] using hL
    have hI3 : I ^ 3 = -I := by rw [pow_succ, I_sq]; ring
    field_simp [f3]; ring_nf; simp only [hI3, I_sq]; ring
  rw [f0, f1, ← mul_div_assoc]

open Complex in
open Real (pi) in
/-- Exact modular transformation of the logarithmic theta series `zeta_q`: for every `q in (0, 1)`
and every `v in C` with `theta_{q_1}(exp v) != 0` (`q_1 = dualBase q`),
`-zeta_{q_1}(exp v) = 1 / 2 + (v - pi * I) / (4 * pi ^ 2 / log (1 / q))
  - (2 * pi * I / (4 * pi ^ 2 / log (1 / q))) * zeta_q(q ^ (v / (2 * pi * I)))`. -/
theorem zetaQ_modular_transform {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (v : ℂ)
    (hv : thetaQ (dualBase q : ℂ) (Complex.exp v) ≠ 0) :
    -zetaQ (dualBase q : ℂ) (Complex.exp v) =
      (1 / 2 : ℂ) + (v - (Real.pi : ℂ) * Complex.I) / (4 * (Real.pi : ℂ) ^ 2 /
          (Real.log (1 / q) : ℂ)) -
        (2 * (Real.pi : ℂ) * Complex.I /
          (4 * (Real.pi : ℂ) ^ 2 / (Real.log (1 / q) : ℂ))) *
          zetaQ (q : ℂ) ((q : ℂ) ^ (v / (2 * (Real.pi : ℂ) * Complex.I))) := by
  have f0 := g8 q; have f1 := g9 hq0 hq1; have hqc := q7 hq0 hq1; have f2 := q7 f0 f1
  have hω : (g3 q : ℂ) ≠ 0 := ofReal_ne_zero.mpr (g6 hq0 hq1).ne'
  have hpi : (pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero; have hI : I ≠ 0 := I_ne_zero
  have f3 : thetaQ ↑q ((q : ℂ) ^ (v / (2 * ↑pi * I))) ≠ 0 :=
    mt (q9 hq0 hq1 v).mp (mt (q8 hq0 hq1 v).mpr hv)
  have f4 : HasDerivAt (fun a : ℂ => thetaQ ↑(dualBase q) (exp (v + a)) /
        thetaQ ↑(dualBase q) (exp v))
      (-zetaQ ↑(dualBase q) (exp v)) 0 := by
    have f5 : HasDerivAt (fun a : ℂ => exp (v + a)) (exp v) 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).const_add v).cexp
    have hth : HasDerivAt (fun w : ℂ => thetaQ ↑(dualBase q) w)
        (-(thetaQ ↑(dualBase q) (exp v) / exp v) * zetaQ ↑(dualBase q) (exp v)) (exp (v + 0)) := by
      rw [add_zero]; exact p9 f2 (exp_ne_zero v) hv
    refine ((hth.comp 0 f5).div_const (thetaQ ↑(dualBase q) (exp v))).congr_deriv ?_
    have hev : exp v ≠ 0 := exp_ne_zero v; field_simp
  have f6 : HasDerivAt (fun a : ℂ => r8 q v a) ((1 / 2 : ℂ) + (v - ↑pi * I) / (g3 q : ℂ)) 0 := by
    unfold r8
    have f7 : HasDerivAt (fun a : ℂ => a / 2 + (a ^ 2 + 2 * a * (v - ↑pi * I)) / (2 * (g3 q : ℂ)))
        ((1 / 2 : ℂ) + (v - ↑pi * I) / (g3 q : ℂ)) 0 := by
      have h1 : HasDerivAt (fun a : ℂ => a / 2) (1 / 2 : ℂ) 0 := by
        simpa using (hasDerivAt_id (0 : ℂ)).div_const (2 : ℂ)
      have h2 : HasDerivAt (fun a : ℂ => a ^ 2) 0 0 := by simpa using (hasDerivAt_pow 2 (0 : ℂ))
      have h3 : HasDerivAt (fun a : ℂ => 2 * a * (v - ↑pi * I)) (2 * (v - ↑pi * I)) 0 := by
        simpa using ((hasDerivAt_id (0 : ℂ)).const_mul (2 : ℂ)).mul_const (v - ↑pi * I)
      refine (h1.add ((h2.add h3).div_const (2 * (g3 q : ℂ)))).congr_deriv ?_
      field_simp; ring
    simpa using f7.cexp
  set uv : ℂ := (q : ℂ) ^ (v / (2 * ↑pi * I))
  have f8 : uv ≠ 0 := by simp only [uv, k2 hq0]; exact exp_ne_zero _
  have f9 : HasDerivAt (fun a : ℂ => thetaQ ↑q ((q : ℂ) ^ ((v + a) / (2 * ↑pi * I))) / thetaQ ↑q uv)
      (-((Real.log q : ℂ) / (2 * ↑pi * I)) * zetaQ ↑q uv) 0 := by
    have hcp : HasDerivAt (fun a : ℂ => (q : ℂ) ^ ((v + a) / (2 * ↑pi * I)))
        (uv * ((Real.log q : ℂ) / (2 * ↑pi * I))) 0 := by
      have j0 : (fun a : ℂ => (q : ℂ) ^ ((v + a) / (2 * ↑pi * I))) =
          fun a : ℂ => exp ((v + a) / (2 * ↑pi * I) * (Real.log q : ℂ)) := by
        ext a; rw [k2 hq0]
      rw [j0]
      have hl : HasDerivAt (fun a : ℂ => (v + a) / (2 * ↑pi * I) * (Real.log q : ℂ))
          ((Real.log q : ℂ) / (2 * ↑pi * I)) 0 := by
        simpa [div_eq_mul_inv, mul_comm, mul_left_comm] using
          (((hasDerivAt_id (0 : ℂ)).const_add v).div_const (2 * ↑pi * I)).mul_const (Real.log q : ℂ)
      simpa [uv, k2 hq0] using hl.cexp
    have hth : HasDerivAt (fun w : ℂ => thetaQ ↑q w) (-(thetaQ ↑q uv / uv) * zetaQ ↑q uv)
        ((q : ℂ) ^ ((v + 0) / (2 * ↑pi * I))) := by
      rw [add_zero]; exact p9 hqc f8 f3
    refine ((hth.comp 0 hcp).div_const (thetaQ ↑q uv)).congr_deriv ?_
    field_simp
  have j1 : HasDerivAt (fun a : ℂ => r8 q v a * (thetaQ ↑q ((q : ℂ) ^ ((v + a) / (2 * ↑pi * I))) /
          thetaQ ↑q uv))
      ((1 / 2 : ℂ) + (v - ↑pi * I) / (4 * (pi : ℂ) ^ 2 / (Real.log (1 / q) : ℂ)) - (2 * ↑pi * I /
          (4 * (pi : ℂ) ^ 2 / (Real.log (1 / q) : ℂ))) * zetaQ ↑q uv) 0 := by
    have j2 : r8 q v 0 = 1 := by simp [r8]
    have j3 : thetaQ ↑q ((q : ℂ) ^ ((v + 0) / (2 * ↑pi * I))) /
        thetaQ ↑q uv = 1 := by rw [add_zero]; exact div_self f3
    refine (f6.mul f9).congr_deriv ?_
    rw [j2, j3, mul_one, one_mul]
    have hL : (Real.log (1 / q) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (g5 hq0 hq1).ne'
    have j4 : (Real.log q : ℂ) = -(Real.log (1 / q) : ℂ) := by
      push_cast [one_div, Real.log_inv]; ring
    have hdp : (g3 q : ℂ) = 4 * (pi : ℂ) ^ 2 / (Real.log (1 / q) : ℂ) := by
      unfold g3; push_cast; rfl
    rw [hdp, j4]; rw [one_div] at *
    field_simp; ring_nf; simp only [I_sq]; ring
  have j5 : (fun a : ℂ => thetaQ ↑(dualBase q) (exp (v + a)) / thetaQ ↑(dualBase q) (exp v)) =
      fun a : ℂ => r8 q v a * (thetaQ ↑q ((q : ℂ) ^ ((v + a) / (2 * ↑pi * I))) / thetaQ ↑q uv) :=
    funext fun a => t5 hq0 hq1 a v hv
  rw [j5] at f4; exact f4.unique j1

/-- A formal theta monomial `coeff * exp (a_1 x + a_2 y + a_3 z) * prod theta_q(zeta * exp (...))`
with `q`-independent complex coefficient and phases and integer exponential weights, so `q`
enters exclusively through the base of `theta_q`. -/
structure ThetaTerm where
  /-- The `q`-independent complex scalar coefficient. -/
  coeff : ℂ
  /-- The integer weights `(a_1, a_2, a_3)` in `exp (a_1 x + a_2 y + a_3 z)`. -/
  expWeight : ℤ × ℤ × ℤ
  /-- Finite list of `(zeta, m_1, m_2, m_3)` encoding factors
  `theta_q(zeta * exp (m_1 x + m_2 y + m_3 z))`. -/
  factors : List (ℂ × ℤ × ℤ × ℤ)

/-- Evaluation of a single `ThetaTerm` at base `q` and complex arguments `(x, y, z)`. -/
noncomputable def ThetaTerm.eval (t : ThetaTerm) (q : ℝ) (x y z : ℂ) : ℂ :=
  t.coeff *
    Complex.exp ((t.expWeight.1 : ℂ) * x + (t.expWeight.2.1 : ℂ) * y +
      (t.expWeight.2.2 : ℂ) * z) *
    (t.factors.map fun p =>
      thetaQ (q : ℂ) (p.1 * Complex.exp ((p.2.1 : ℂ) * x + (p.2.2.1 : ℂ) * y +
        (p.2.2.2 : ℂ) * z))).prod

/-- Evaluation of a finite formal sum of `ThetaTerm` entries. -/
noncomputable def evalThetaSum (ts : List ThetaTerm) (q : ℝ) (x y z : ℂ) : ℂ :=
  (ts.map fun t => t.eval q x y z).sum

/-- A function `f : R -> C -> C -> C -> C` is a finite rational combination of modified Jacobi
theta functions `theta_q` (with `q` entering solely as the base of `theta_q`) if it agrees on
every `q in (0, 1)`, off the zero locus of a nondegenerate denominator `den`, with the quotient
`evalThetaSum num q x y z / evalThetaSum den q x y z` for fixed `q`-independent finite lists
`num` and `den`. -/
def IsFiniteThetaRational (f : ℝ → ℂ → ℂ → ℂ → ℂ) : Prop :=
  ∃ num den : List ThetaTerm,
    (∀ q : ℝ, 0 < q → q < 1 → ∃ x y z : ℂ, evalThetaSum den q x y z ≠ 0) ∧
    ∀ (q : ℝ) (x y z : ℂ), 0 < q → q < 1 → evalThetaSum den q x y z ≠ 0 →
      f q x y z = evalThetaSum num q x y z / evalThetaSum den q x y z

open Complex in
private noncomputable def t6 : ℂ := exp (2 * ↑Real.pi * I / 3)

/-- The explicit closed-form three-term cyclic Jacobi-theta function solving the problem:
`f_q(x, y, z) = sum_{cyc (x, y, z)} exp x
  * theta_q(exp (2 * pi * I / 3 + y - x)) * theta_q(exp (2 * pi * I / 3 + z - x))
  / (theta_q(exp (y - x)) * theta_q(exp (z - x)))`. -/
noncomputable def fClosedForm (q : ℝ) (x y z : ℂ) : ℂ :=
  Complex.exp x *
      (thetaQ (q : ℂ) (Complex.exp (2 * (Real.pi : ℂ) * Complex.I / 3 + y - x)) *
        thetaQ (q : ℂ) (Complex.exp (2 * (Real.pi : ℂ) * Complex.I / 3 + z - x))) /
      (thetaQ (q : ℂ) (Complex.exp (y - x)) * thetaQ (q : ℂ) (Complex.exp (z - x))) +
    Complex.exp y *
      (thetaQ (q : ℂ) (Complex.exp (2 * (Real.pi : ℂ) * Complex.I / 3 + z - y)) *
        thetaQ (q : ℂ) (Complex.exp (2 * (Real.pi : ℂ) * Complex.I / 3 + x - y))) /
      (thetaQ (q : ℂ) (Complex.exp (z - y)) * thetaQ (q : ℂ) (Complex.exp (x - y))) +
    Complex.exp z *
      (thetaQ (q : ℂ) (Complex.exp (2 * (Real.pi : ℂ) * Complex.I / 3 + x - z)) *
        thetaQ (q : ℂ) (Complex.exp (2 * (Real.pi : ℂ) * Complex.I / 3 + y - z))) /
      (thetaQ (q : ℂ) (Complex.exp (x - z)) * thetaQ (q : ℂ) (Complex.exp (y - z)))

/-- Exact all-order dual modular representation of `f_q(x, y, z)` in terms of `q_1 = dualBase q`. -/
noncomputable def fDualModularForm (q₁ : ℝ) (x y z : ℂ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I / 3) * (q₁ : ℂ) ^ (-2 / 9 : ℂ) *
    (Complex.exp x * (q₁ : ℂ) ^ ((y + z - 2 * x) / (6 * (Real.pi : ℂ) * Complex.I)) *
        (thetaQ (q₁ : ℂ) ((q₁ : ℂ) ^ ((1 / 3 : ℂ) + (y - x) / (2 * (Real.pi : ℂ) * Complex.I))) *
          thetaQ (q₁ : ℂ) ((q₁ : ℂ) ^ ((1 / 3 : ℂ) + (z - x) / (2 * (Real.pi : ℂ) * Complex.I)))) /
        (thetaQ (q₁ : ℂ) ((q₁ : ℂ) ^ ((y - x) / (2 * (Real.pi : ℂ) * Complex.I))) *
          thetaQ (q₁ : ℂ) ((q₁ : ℂ) ^ ((z - x) / (2 * (Real.pi : ℂ) * Complex.I)))) +
      Complex.exp y * (q₁ : ℂ) ^ ((z + x - 2 * y) / (6 * (Real.pi : ℂ) * Complex.I)) *
        (thetaQ (q₁ : ℂ) ((q₁ : ℂ) ^ ((1 / 3 : ℂ) + (z - y) / (2 * (Real.pi : ℂ) * Complex.I))) *
          thetaQ (q₁ : ℂ) ((q₁ : ℂ) ^ ((1 / 3 : ℂ) + (x - y) / (2 * (Real.pi : ℂ) * Complex.I)))) /
        (thetaQ (q₁ : ℂ) ((q₁ : ℂ) ^ ((z - y) / (2 * (Real.pi : ℂ) * Complex.I))) *
          thetaQ (q₁ : ℂ) ((q₁ : ℂ) ^ ((x - y) / (2 * (Real.pi : ℂ) * Complex.I)))) +
      Complex.exp z * (q₁ : ℂ) ^ ((x + y - 2 * z) / (6 * (Real.pi : ℂ) * Complex.I)) *
        (thetaQ (q₁ : ℂ) ((q₁ : ℂ) ^ ((1 / 3 : ℂ) + (x - z) / (2 * (Real.pi : ℂ) * Complex.I))) *
          thetaQ (q₁ : ℂ) ((q₁ : ℂ) ^ ((1 / 3 : ℂ) + (y - z) / (2 * (Real.pi : ℂ) * Complex.I)))) /
        (thetaQ (q₁ : ℂ) ((q₁ : ℂ) ^ ((x - z) / (2 * (Real.pi : ℂ) * Complex.I))) *
          thetaQ (q₁ : ℂ) ((q₁ : ℂ) ^ ((y - z) / (2 * (Real.pi : ℂ) * Complex.I)))))

/-- The leading `q^0` term `exp x + exp y + exp z` in property (3). -/
noncomputable def smallQLeading (x y z : ℂ) : ℂ :=
  Complex.exp x + Complex.exp y + Complex.exp z

/-- The linear `q^1` coefficient in property (3). -/
noncomputable def smallQFirstCoeff (x y z : ℂ) : ℂ :=
  (3 / 2 : ℂ) * (Complex.exp x + Complex.exp y + Complex.exp z) *
      (1 + Complex.exp (x - y) + Complex.exp (y - x) + Complex.exp (y - z) +
        Complex.exp (z - y) + Complex.exp (z - x) + Complex.exp (x - z)) +
    Complex.I * ((Real.sqrt 3 : ℂ) / 2) *
      (Complex.exp (-x) + Complex.exp (-y) + Complex.exp (-z)) *
      (Complex.exp (2 * x) + Complex.exp (2 * y) + Complex.exp (2 * z))

/-- The three-term numerator of the dual `q_1 -> 0^+` asymptotic in property (4). -/
noncomputable def dualAsympNum (q₁ : ℝ) (x y z : ℂ) : ℂ :=
  (Complex.exp z - Complex.exp y) *
      (q₁ : ℂ) ^ ((-2 * x + y + z) / (6 * (Real.pi : ℂ) * Complex.I)) +
    (Complex.exp x - Complex.exp z) *
      (q₁ : ℂ) ^ ((x - 2 * y + z) / (6 * (Real.pi : ℂ) * Complex.I)) +
    (Complex.exp y - Complex.exp x) *
      (q₁ : ℂ) ^ ((x + y - 2 * z) / (6 * (Real.pi : ℂ) * Complex.I))

/-- The three-factor Vandermonde-type denominator of the dual asymptotic in property (4). -/
noncomputable def dualAsympDen (q₁ : ℝ) (x y z : ℂ) : ℂ :=
  (1 - (q₁ : ℂ) ^ ((x - y) / (2 * (Real.pi : ℂ) * Complex.I))) *
    (1 - (q₁ : ℂ) ^ ((z - x) / (2 * (Real.pi : ℂ) * Complex.I))) *
    (1 - (q₁ : ℂ) ^ ((y - z) / (2 * (Real.pi : ℂ) * Complex.I)))

/-- The full leading dual asymptotic expression of property (4). -/
noncomputable def dualAsympLeading (q₁ : ℝ) (x y z : ℂ) : ℂ :=
  Complex.exp (-((Real.pi : ℂ) * Complex.I) / 3) * (q₁ : ℂ) ^ (-2 / 9 : ℂ) *
    (dualAsympNum q₁ x y z / dualAsympDen q₁ x y z)

open Complex in
open Real (pi) in
private theorem t7 : t6 = (-1 / 2 : ℂ) + I * ((Real.sqrt 3 : ℂ) / 2) := by
  unfold t6; have f0 : 2 * ↑pi * I / 3 = ((2 * pi / 3 : ℝ) : ℂ) * I := by push_cast; ring
  rw [f0, exp_mul_I, ← ofReal_cos, ← ofReal_sin]; have f1 : Real.cos (2 * pi / 3) = -1 / 2 := by
    have : 2 * pi / 3 = pi - pi / 3 := by ring
    rw [this, Real.cos_pi_sub, Real.cos_pi_div_three]; ring
  have f2 : Real.sin (2 * pi / 3) = Real.sqrt 3 / 2 := by
    have : 2 * pi / 3 = pi - pi / 3 := by ring
    rw [this, Real.sin_pi_sub, Real.sin_pi_div_three]
  rw [f1, f2]; push_cast; ring

open Complex in
private theorem t8 : t6 ^ 3 = 1 := by
  unfold t6; rw [← exp_nat_mul]; have : (3 : ℕ) * (2 * ↑Real.pi * I / 3) = 2 * ↑Real.pi * I := by
    push_cast; ring
  rw [this, exp_two_pi_mul_I]

open Complex in
private theorem t9 : t6 ^ 2 + t6 + 1 = 0 := by
  rw [t7]; have hs : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  ring_nf; simp only [I_sq, hs]; ring

open Complex in
private theorem v0 : t6 ≠ 0 := exp_ne_zero _

private theorem v1 : t6⁻¹ = t6 ^ 2 := by
  refine inv_eq_of_mul_eq_one_right ?_
  simpa [pow_succ'] using t8

open Complex in
private theorem v2 : t6 ^ 2 = exp (4 * ↑Real.pi * I / 3) := by
  unfold t6; rw [← exp_nat_mul]; congr 1; push_cast; ring

open Complex in
private theorem v3 (a b : ℂ) : exp (2 * ↑Real.pi * I / 3 + a - b) = t6 * exp (a - b) := by
  unfold t6; rw [← exp_add]; congr 1; ring

open Complex in
open Real (pi) in
/-- The closed-form solution `fClosedForm` is a finite rational combination of modified Jacobi
theta functions `theta_q` in which `q` enters solely as the base of `theta_q` (three numerator
terms over a single three-factor product denominator). -/
theorem fClosedForm_isFiniteThetaRational : IsFiniteThetaRational fClosedForm := by
  set t1 : ThetaTerm := ⟨1, (1, 0, 0), [(t6, -1, 1, 0), (t6, -1, 0, 1), (1, 0, -1, 1)]⟩
  set t2 : ThetaTerm := ⟨-1, (-1, 2, 0), [(t6, 0, -1, 1), (t6, 1, -1, 0), (1, -1, 0, 1)]⟩
  set t3 : ThetaTerm := ⟨1, (-1, -1, 3), [(t6, 1, 0, -1), (t6, 0, 1, -1), (1, -1, 1, 0)]⟩
  set td : ThetaTerm := ⟨1, (0, 0, 0), [(1, -1, 1, 0), (1, -1, 0, 1), (1, 0, -1, 1)]⟩
  have f0 : ∀ (q : ℝ) (x y z : ℂ), evalThetaSum [td] q x y z =
      thetaQ ↑q (exp (y - x)) * thetaQ ↑q (exp (z - x)) * thetaQ ↑q (exp (z - y)) := by
    intro q x y z
    simp only [evalThetaSum, td, ThetaTerm.eval, List.map, List.prod_cons, List.prod_nil,
      List.sum_cons, List.sum_nil, Int.cast_zero, Int.cast_one, Int.cast_neg, zero_mul, add_zero,
      exp_zero, one_mul, mul_one, neg_one_mul]
    have h1 : -x + y = y - x := by ring
    have h2 : -x + z = z - x := by ring
    have h3 : 0 + -y + z = z - y := by ring
    rw [h1, h2, h3]; ring
  refine ⟨[t1, t2, t3], [td], ?_, ?_⟩
  · intro q hq0 hq1
    have hqc := q7 hq0 hq1; have hq0c : (q : ℂ) ≠ 0 := ofReal_ne_zero.mpr hq0.ne'
    refine ⟨0, ↑pi * I / 2, ↑pi * I, ?_⟩
    rw [f0]; have f1 : ∀ t : ℝ, Real.sin t ≠ 0 → thetaQ ↑q (exp ((t : ℂ) * I)) ≠ 0 := by
      intro t hsin h0; obtain ⟨n, hn⟩ := (n9 hq0c hqc (exp_ne_zero _)).mp h0
      have him := congr_arg Complex.im hn; rw [← Complex.ofReal_zpow] at hn
      have him := congr_arg Complex.im hn; rw [Complex.exp_ofReal_mul_I_im, ofReal_im] at him
      exact hsin him
    have ha : ↑pi * I / 2 - 0 = ((pi / 2 : ℝ) : ℂ) * I := by push_cast; ring
    have hb : ↑pi * I - 0 = ((pi : ℝ) : ℂ) * I := by ring
    have hc : ↑pi * I - ↑pi * I / 2 = ((pi / 2 : ℝ) : ℂ) * I := by push_cast; ring
    have f2 : thetaQ ↑q (exp (((pi : ℝ) : ℂ) * I)) ≠ 0 := by
      intro h0; obtain ⟨n, hn⟩ := (n9 hq0c hqc (exp_ne_zero _)).mp h0
      have f3 := congr_arg Complex.re hn; rw [Complex.exp_pi_mul_I, ← Complex.ofReal_zpow] at f3
      simp only [neg_re, one_re, ofReal_re] at f3; linarith [zpow_pos hq0 n]
    rw [ha, hb, hc]; refine mul_ne_zero (mul_ne_zero ?_ f2) ?_
    · exact f1 (pi / 2) (by rw [Real.sin_pi_div_two]; exact one_ne_zero)
    · exact f1 (pi / 2) (by rw [Real.sin_pi_div_two]; exact one_ne_zero)
  · intro q x y z hq0 hq1 hden
    have hqc := q7 hq0 hq1; rw [f0] at hden ⊢
    have hyx : thetaQ ↑q (exp (y - x)) ≠ 0 := fun h => hden (by simp [h])
    have hzx : thetaQ ↑q (exp (z - x)) ≠ 0 := fun h => hden (by simp [h])
    have hzy : thetaQ ↑q (exp (z - y)) ≠ 0 := fun h => hden (by simp [h])
    have f4 : thetaQ ↑q (exp (x - y)) = -exp (x - y) * thetaQ ↑q (exp (y - x)) := by
      have : exp (x - y) = (exp (y - x))⁻¹ := by rw [← exp_neg]; congr 1; ring
      rw [this, p5 hqc (exp_ne_zero _)]
    have f5 : thetaQ ↑q (exp (x - z)) = -exp (x - z) * thetaQ ↑q (exp (z - x)) := by
      have : exp (x - z) = (exp (z - x))⁻¹ := by rw [← exp_neg]; congr 1; ring
      rw [this, p5 hqc (exp_ne_zero _)]
    have f6 : thetaQ ↑q (exp (y - z)) = -exp (y - z) * thetaQ ↑q (exp (z - y)) := by
      have : exp (y - z) = (exp (z - y))⁻¹ := by rw [← exp_neg]; congr 1; ring
      rw [this, p5 hqc (exp_ne_zero _)]
    have f7 : evalThetaSum [t1, t2, t3] q x y z = exp x * thetaQ ↑q (t6 * exp (y - x)) *
            thetaQ ↑q (t6 * exp (z - x)) *
            thetaQ ↑q (exp (z - y)) -
          exp (-x + 2 * y) * thetaQ ↑q (t6 * exp (z - y)) * thetaQ ↑q (t6 * exp (x - y)) *
            thetaQ ↑q (exp (z - x)) +
          exp (-x - y + 3 * z) * thetaQ ↑q (t6 * exp (x - z)) * thetaQ ↑q (t6 * exp (y - z)) *
            thetaQ ↑q (exp (y - x)) := by
      simp only [evalThetaSum, t1, t2, t3, ThetaTerm.eval, List.map, List.prod_cons,
        List.prod_nil, List.sum_cons, List.sum_nil, Int.cast_zero, Int.cast_one, Int.cast_neg,
        Int.cast_ofNat, zero_mul, add_zero, zero_add, one_mul, mul_one, neg_one_mul]
      have r1 : -x + y = y - x := by ring
      have r2 : -x + z = z - x := by ring
      have r3 : -y + z = z - y := by ring
      have r4 : x + -y = x - y := by ring
      have r5 : x + -z = x - z := by ring
      have r6 : y + -z = y - z := by ring
      have r7 : -x + -y + 3 * z = -x - y + 3 * z := by ring
      rw [r1, r2, r3, r4, r5, r6, r7]; ring
    rw [f7]; unfold fClosedForm; simp only [v3]; rw [f4, f5, f6]
    have he2 : exp (-x + 2 * y) = exp y / exp (x - y) := by rw [← exp_sub]; congr 1; ring
    have he3 : exp (-x - y + 3 * z) = exp z / (exp (x - z) * exp (y - z)) := by
      rw [← exp_add, ← exp_sub]; congr 1; ring
    rw [he2, he3]; have hex1 : exp (x - y) ≠ 0 := exp_ne_zero _
    have hex2 : exp (x - z) ≠ 0 := exp_ne_zero _; have hex3 : exp (y - z) ≠ 0 := exp_ne_zero _
    field_simp; ring

open Complex in
/-- Full `S_3` permutation symmetry and property (1) (additive shift covariance
`f_q(x + c, y + c, z + c) = exp c * f_q(x, y, z)`) of `fClosedForm`. -/
theorem fClosedForm_symmetric_and_shift (q : ℝ) (x y z c : ℂ) :
    fClosedForm q y x z = fClosedForm q x y z ∧
      fClosedForm q x z y = fClosedForm q x y z ∧
      fClosedForm q y z x = fClosedForm q x y z ∧
      fClosedForm q (x + c) (y + c) (z + c) = Complex.exp c * fClosedForm q x y z := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold fClosedForm; ring
  · unfold fClosedForm; ring
  · unfold fClosedForm; ring
  · unfold fClosedForm
    have d1 : (y + c) - (x + c) = y - x := by ring
    have d2 : (z + c) - (x + c) = z - x := by ring
    have d3 : (z + c) - (y + c) = z - y := by ring
    have d4 : (x + c) - (y + c) = x - y := by ring
    have d5 : (x + c) - (z + c) = x - z := by ring
    have d6 : (y + c) - (z + c) = y - z := by ring
    simp only [v3, d1, d2, d3, d4, d5, d6, exp_add]; ring

open Complex in
open Real (pi) in
/-- Property (2): exact boundary evaluation of `fClosedForm q (2 * pi * I / 3) 0 z` in both the
direct `theta_q` form and the modular-dual `theta_{q_1}` form (`q_1 = dualBase q`). -/
theorem fClosedForm_special_value {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (z : ℂ)
    (hz1 : thetaQ (q : ℂ) (Complex.exp (-z)) ≠ 0)
    (hz2 : thetaQ (q : ℂ) (Complex.exp (2 * (Real.pi : ℂ) * Complex.I / 3 - z)) ≠ 0) :
    fClosedForm q (2 * (Real.pi : ℂ) * Complex.I / 3) 0 z =
        (Complex.exp z - 1) *
          thetaQ (q : ℂ) (Complex.exp (4 * (Real.pi : ℂ) * Complex.I / 3 - z)) /
          thetaQ (q : ℂ) (Complex.exp (-z)) ∧
      fClosedForm q (2 * (Real.pi : ℂ) * Complex.I / 3) 0 z =
        (Complex.exp z - 1) * Complex.exp (-((Real.pi : ℂ) * Complex.I) / 3) *
          (dualBase q : ℂ) ^ ((-1 / 9 : ℂ) + z / (6 * (Real.pi : ℂ) * Complex.I)) *
          thetaQ (dualBase q : ℂ)
            ((dualBase q : ℂ) ^ ((1 / 3 : ℂ) + z / (2 * (Real.pi : ℂ) * Complex.I))) /
          thetaQ (dualBase q : ℂ)
            ((dualBase q : ℂ) ^ (z / (2 * (Real.pi : ℂ) * Complex.I))) := by
  have hqc := q7 hq0 hq1; have hq0c : (q : ℂ) ≠ 0 := ofReal_ne_zero.mpr hq0.ne'
  have f0 : fClosedForm q (2 * ↑pi * I / 3) 0 z = (exp z - 1) *
        thetaQ ↑q (exp (4 * ↑pi * I / 3 - z)) /
        thetaQ ↑q (exp (-z)) := by
    unfold fClosedForm; have ht1 : thetaQ ↑q (exp (2 * ↑pi * I / 3 + 0 - 2 * ↑pi * I / 3)) = 0 := by
      have : 2 * ↑pi * I / 3 + 0 - 2 * ↑pi * I / 3 = 0 := by ring
      rw [this, exp_zero, p0 hqc]
    rw [ht1, zero_mul, mul_zero, zero_div, zero_add]
    have f1 : 2 * ↑pi * I / 3 + 2 * ↑pi * I / 3 - z = 4 * ↑pi * I / 3 - z := by ring
    have f2 : 2 * ↑pi * I / 3 + 0 - z = 2 * ↑pi * I / 3 - z := by ring
    have f3 : 0 - z = -z := by ring
    rw [f1, f2, f3]
    have f4 : exp z * (thetaQ ↑q (exp (4 * ↑pi * I / 3 - z)) *
          thetaQ ↑q (exp (2 * ↑pi * I / 3 - z))) /
        (thetaQ ↑q (exp (2 * ↑pi * I / 3 - z)) * thetaQ ↑q (exp (-z))) =
        exp z * thetaQ ↑q (exp (4 * ↑pi * I / 3 - z)) / thetaQ ↑q (exp (-z)) := by
      rw [mul_div_assoc, mul_comm (thetaQ _ _), mul_div_mul_left _ _ hz2, ← mul_div_assoc]
    rw [f4]
    have f5 : thetaQ ↑q (exp (2 * ↑pi * I / 3 + z - 0)) = -exp (2 * ↑pi * I / 3 + z) *
          thetaQ ↑q (exp (4 * ↑pi * I / 3 - z)) := by
      have heq : exp (2 * ↑pi * I / 3 + z - 0) = (exp (4 * ↑pi * I / 3 - z))⁻¹ := by
        rw [← exp_neg, exp_eq_exp_iff_exists_int]; exact ⟨1, by ring⟩
      rw [heq, p5 hqc (exp_ne_zero _), ← heq, sub_zero]
    have f6 : thetaQ ↑q (exp (2 * ↑pi * I / 3 + 2 * ↑pi * I / 3 - 0)) = -t6 ^ 2 * thetaQ ↑q t6 := by
      have heq : exp (2 * ↑pi * I / 3 + 2 * ↑pi * I / 3 - 0) = t6⁻¹ := by rw [v1, v2]; congr 1; ring
      rw [heq, p5 hqc v0, v1]
    have f7 : thetaQ ↑q (exp (z - 0)) = -exp z * thetaQ ↑q (exp (-z)) := by
      have heq : exp (z - 0) = (exp (-z))⁻¹ := by rw [← exp_neg, neg_neg, sub_zero]
      rw [heq, p5 hqc (exp_ne_zero _), ← exp_neg, neg_neg]
    have f8 : thetaQ ↑q (exp (2 * ↑pi * I / 3 - 0)) = thetaQ ↑q t6 := by unfold t6; rw [sub_zero]
    have f9 : thetaQ ↑q t6 ≠ 0 := by
      intro h0; obtain ⟨n, hn⟩ := (n9 hq0c hqc v0).mp h0; have j0 := congr_arg Complex.im hn
      rw [t7, ← Complex.ofReal_zpow] at j0; simp only [add_im, mul_im, I_re, I_im, ofReal_im] at j0
      have hs3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
      have j1 : ((-1 / 2 : ℂ)).im = 0 := by norm_num
      have j2 : (((Real.sqrt 3 : ℂ) / 2)).re = Real.sqrt 3 / 2 := by
        rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_re, ofReal_re]
      rw [j1, j2] at j0; linarith
    rw [exp_zero, one_mul, f5, f6, f7, f8]
    have j3 : exp (2 * ↑pi * I / 3 + z) * t6 ^ 2 = exp z := by
      rw [exp_add]; change t6 * exp z * t6 ^ 2 = exp z
      calc t6 * exp z * t6 ^ 2 = t6 ^ 3 * exp z := by ring
        _ = exp z := by rw [t8, one_mul]
    have hez : exp z ≠ 0 := exp_ne_zero z
    have j4 : (-exp (2 * ↑pi * I / 3 + z) * thetaQ ↑q (exp (4 * ↑pi * I / 3 - z)) *
          (-t6 ^ 2 * thetaQ ↑q t6)) /
        (-exp z * thetaQ ↑q (exp (-z)) * thetaQ ↑q t6) =
        -(thetaQ ↑q (exp (4 * ↑pi * I / 3 - z)) / thetaQ ↑q (exp (-z))) := by
      have j5 : -exp (2 * ↑pi * I / 3 + z) * thetaQ ↑q (exp (4 * ↑pi * I / 3 - z)) *
          (-t6 ^ 2 * thetaQ ↑q t6) =
          exp z * thetaQ ↑q (exp (4 * ↑pi * I / 3 - z)) * thetaQ ↑q t6 := by
        linear_combination (thetaQ ↑q (exp (4 * ↑pi * I / 3 - z)) * thetaQ ↑q t6) * j3
      rw [j5]; field_simp
    rw [j4]; ring
  refine ⟨f0, ?_⟩
  rw [f0]; set q1 : ℝ := dualBase q; have j6 : 0 < q1 := g8 q; have j7 : q1 < 1 := g9 hq0 hq1
  have j8 : dualBase q1 = q := k0 hq0 hq1
  have j9 := thetaQ_modular_cube_ratio j6 j7 z (by
    rw [j8]; intro h0; apply hz1
    rw [exp_neg, p5 hqc (exp_ne_zero z), h0, mul_zero])
  rw [j8] at j9
  have l0 : thetaQ ↑q (exp (4 * ↑pi * I / 3 - z)) / thetaQ ↑q (exp (-z)) =
      exp (-(2 * ↑pi * I / 3)) * (thetaQ ↑q (exp (2 * ↑pi * I / 3 + z)) / thetaQ ↑q (exp z)) := by
    have hn : exp (4 * ↑pi * I / 3 - z) = (exp (2 * ↑pi * I / 3 + z))⁻¹ := by
      rw [← exp_neg, exp_eq_exp_iff_exists_int]; exact ⟨1, by ring⟩
    have hd : exp (-z) = (exp z)⁻¹ := exp_neg z
    have l1 : thetaQ ↑q (exp z) ≠ 0 := fun h0 =>
      hz1 (by rw [hd, p5 hqc (exp_ne_zero z), h0, mul_zero])
    rw [hn, hd, p5 hqc (exp_ne_zero _), p5 hqc (exp_ne_zero _)]
    have he1 : exp (2 * ↑pi * I / 3 + z) = exp (2 * ↑pi * I / 3) * exp z := exp_add _ _
    rw [he1, exp_neg]; have ha : exp (2 * ↑pi * I / 3) ≠ 0 := exp_ne_zero _
    have hb : exp z ≠ 0 := exp_ne_zero _; field_simp
  have l2 : exp (-(2 * ↑pi * I / 3)) * exp (↑pi * I / 3) = exp (-(↑pi * I) / 3) := by
    rw [← exp_add]; congr 1; ring
  rw [mul_div_assoc, l0, j9]
  calc (exp z - 1) * (exp (-(2 * ↑pi * I / 3)) * (exp (↑pi * I / 3) *
            (q1 : ℂ) ^ ((-1 / 9 : ℂ) + z / (6 * ↑pi * I)) *
            thetaQ ↑q1 ((q1 : ℂ) ^ ((1 / 3 : ℂ) + z / (2 * ↑pi * I))) /
            thetaQ ↑q1 ((q1 : ℂ) ^ (z / (2 * ↑pi * I)))))
      = (exp z - 1) * (exp (-(2 * ↑pi * I / 3)) * exp (↑pi * I / 3)) *
          (q1 : ℂ) ^ ((-1 / 9 : ℂ) + z / (6 * ↑pi * I)) *
          thetaQ ↑q1 ((q1 : ℂ) ^ ((1 / 3 : ℂ) + z / (2 * ↑pi * I))) /
          thetaQ ↑q1 ((q1 : ℂ) ^ (z / (2 * ↑pi * I))) := by ring
    _ = _ := by rw [l2]

private theorem v4 {w q : ℂ} (hq : ‖q‖ ≤ 1 / 2) (hwq : ‖w‖ * ‖q‖ ≤ 1 / 4) :
    ‖qPochhammer (w * q) q - (1 - w * q)‖ ≤ 5 * (‖w‖ ^ 2 + ‖w‖) * ‖q‖ ^ 2 := by
  have f0 : ‖q‖ < 1 := by linarith
  have h1q : (1 / 2 : ℝ) ≤ 1 - ‖q‖ := by linarith
  rw [m7 (w * q) f0]
  have f1 : (1 - w * q) * qPochhammer (w * q * q) q - (1 - w * q) =
      (1 - w * q) * (qPochhammer (w * q * q) q - 1) := by ring
  rw [f1, norm_mul]; have h1 : ‖1 - w * q‖ ≤ 5 / 4 := by
    calc ‖1 - w * q‖ ≤ ‖(1 : ℂ)‖ + ‖w * q‖ := norm_sub_le _ _
      _ = 1 + ‖w‖ * ‖q‖ := by rw [norm_one, norm_mul]
      _ ≤ 5 / 4 := by linarith
  have ha : ‖w * q * q‖ ≤ 1 - ‖q‖ := by
    rw [norm_mul, norm_mul]
    calc ‖w‖ * ‖q‖ * ‖q‖ ≤ (1 / 4) * (1 / 2) := mul_le_mul hwq hq (norm_nonneg q) (by norm_num)
      _ ≤ 1 - ‖q‖ := by linarith
  have h2 : ‖qPochhammer (w * q * q) q - 1‖ ≤ 4 * ‖w‖ * ‖q‖ ^ 2 := by
    calc ‖qPochhammer (w * q * q) q - 1‖
        ≤ 2 * ‖w * q * q‖ / (1 - ‖q‖) := n0 f0 ha
      _ ≤ 2 * ‖w * q * q‖ / (1 / 2) := div_le_div_of_nonneg_left (by positivity) (by norm_num) h1q
      _ = 4 * ‖w‖ * ‖q‖ ^ 2 := by rw [norm_mul, norm_mul]; ring
  calc ‖1 - w * q‖ * ‖qPochhammer (w * q * q) q - 1‖
      ≤ (5 / 4) * (4 * ‖w‖ * ‖q‖ ^ 2) := mul_le_mul h1 h2 (norm_nonneg _) (by norm_num)
    _ = 5 * ‖w‖ * ‖q‖ ^ 2 := by ring
    _ ≤ 5 * (‖w‖ ^ 2 + ‖w‖) * ‖q‖ ^ 2 := by
        have : 0 ≤ 5 * ‖w‖ ^ 2 * ‖q‖ ^ 2 := by positivity
        linarith

open Complex in
private theorem v5 (w : ℂ) (hw0 : w ≠ 0) (hw1 : w ≠ 1) :
    ∃ C : ℝ, ∃ d : ℝ, 0 < d ∧ ∀ q : ℝ, 0 < q → q < d → ‖thetaQ ↑q (t6 * w) / thetaQ ↑q w -
          ((1 - t6 * w) / (1 - w)) * (1 + ((1 - t6) * w + (1 - t6 ^ 2) * w⁻¹) * (q : ℂ))‖ ≤
        C * q ^ 2 := by
  have h1w : 1 - w ≠ 0 := sub_ne_zero.mpr hw1.symm; have f0 : ‖t6‖ = 1 := by
    unfold t6; have : 2 * ↑Real.pi * I / 3 = ((2 * Real.pi / 3 : ℝ) : ℂ) * I := by push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  set M : ℝ := max 1 (max ‖w‖ ‖w⁻¹‖); have hM : 1 ≤ M := le_max_left _ _
  have f1 : ‖w‖ ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have f2 : ‖w⁻¹‖ ≤ M := (le_max_right _ _).trans (le_max_right _ _); set d : ℝ := 1 / (20 * M)
  have hδ : 0 < d := by positivity
  have f3 : ∀ (u : ℂ) (q : ℝ), u ≠ 0 → ‖u‖ ≤ M → ‖u⁻¹‖ ≤ M → 0 < q → q < d →
      ‖qPochhammer (u * (q : ℂ)) ↑q * qPochhammer (u⁻¹ * (q : ℂ)) ↑q -
          (1 - (u + u⁻¹) * (q : ℂ))‖ ≤ (15 * M ^ 2 + 15 * M) * q ^ 2 := by
    intro u q _ hu hui hq0 hqd
    have hqn : ‖(q : ℂ)‖ = q := by rw [norm_real, Real.norm_of_nonneg hq0.le]
    have hMq : M * q ≤ 1 / 20 := by
      have : q < 1 / (20 * M) := hqd
      have h1 : q * (20 * M) < 1 := (lt_div_iff₀ (by positivity)).mp this; linarith
    have f4 : ‖(q : ℂ)‖ ≤ 1 / 2 := by
      rw [hqn]; linarith [(le_mul_of_one_le_left hq0.le hM).trans hMq]
    have huq : ‖u‖ * ‖(q : ℂ)‖ ≤ 1 / 4 := by
      rw [hqn]; calc ‖u‖ * q ≤ M * q := by gcongr
        _ ≤ 1 / 4 := by linarith
    have f5 : ‖u⁻¹‖ * ‖(q : ℂ)‖ ≤ 1 / 4 := by
      rw [hqn]; calc ‖u⁻¹‖ * q ≤ M * q := by gcongr
        _ ≤ 1 / 4 := by linarith
    set e1 : ℂ := qPochhammer (u * (q : ℂ)) ↑q - (1 - u * (q : ℂ))
    set e2 : ℂ := qPochhammer (u⁻¹ * (q : ℂ)) ↑q - (1 - u⁻¹ * (q : ℂ))
    have he1 : ‖e1‖ ≤ 5 * (M ^ 2 + M) * q ^ 2 := by
      calc ‖e1‖ ≤ 5 * (‖u‖ ^ 2 + ‖u‖) * ‖(q : ℂ)‖ ^ 2 := v4 f4 huq
        _ = 5 * (‖u‖ ^ 2 + ‖u‖) * q ^ 2 := by rw [hqn]
        _ ≤ 5 * (M ^ 2 + M) * q ^ 2 := by gcongr
    have he2 : ‖e2‖ ≤ 5 * (M ^ 2 + M) * q ^ 2 := by
      calc ‖e2‖ ≤ 5 * (‖u⁻¹‖ ^ 2 + ‖u⁻¹‖) * ‖(q : ℂ)‖ ^ 2 := v4 f4 f5
        _ = 5 * (‖u⁻¹‖ ^ 2 + ‖u⁻¹‖) * q ^ 2 := by rw [hqn]
        _ ≤ 5 * (M ^ 2 + M) * q ^ 2 := by gcongr
    have f6 : q ≤ 1 / 20 := (le_mul_of_one_le_left hq0.le hM).trans hMq
    have f7 : ‖e2‖ ≤ 1 / 4 := by
      have hsq1 : (M * q) ^ 2 ≤ (1 / 20) * (1 / 20) := by
        rw [sq]; exact mul_le_mul hMq hMq (by positivity) (by norm_num)
      have hsq2 : (M * q) * q ≤ (1 / 20) * (1 / 20) := mul_le_mul hMq f6 hq0.le (by norm_num)
      have hid : 5 * (M ^ 2 + M) * q ^ 2 = 5 * (M * q) ^ 2 + 5 * ((M * q) * q) := by ring
      linarith
    have f8 : qPochhammer (u * (q : ℂ)) ↑q * qPochhammer (u⁻¹ * (q : ℂ)) ↑q -
        (1 - (u + u⁻¹) * (q : ℂ)) =
        e1 * (1 - u⁻¹ * (q : ℂ) + e2) + (1 - u * (q : ℂ)) * e2 + (q : ℂ) ^ 2 := by
      have h1 : qPochhammer (u * (q : ℂ)) ↑q = 1 - u * (q : ℂ) + e1 := by simp [e1]
      have h2 : qPochhammer (u⁻¹ * (q : ℂ)) ↑q = 1 - u⁻¹ * (q : ℂ) + e2 := by simp [e2]
      have huu : u * u⁻¹ = 1 := mul_inv_cancel₀ ‹u ≠ 0›; rw [h1, h2]
      linear_combination (q : ℂ) ^ 2 * huu
    rw [f8]; have hb1 : ‖1 - u⁻¹ * (q : ℂ) + e2‖ ≤ 3 / 2 := by
      calc ‖1 - u⁻¹ * (q : ℂ) + e2‖
          ≤ ‖1 - u⁻¹ * (q : ℂ)‖ + ‖e2‖ := norm_add_le _ _
        _ ≤ ‖(1 : ℂ)‖ + ‖u⁻¹ * (q : ℂ)‖ + ‖e2‖ := by linarith [norm_sub_le (1 : ℂ) (u⁻¹ * (q : ℂ))]
        _ = 1 + ‖u⁻¹‖ * ‖(q : ℂ)‖ + ‖e2‖ := by rw [norm_one, norm_mul]
        _ ≤ 3 / 2 := by linarith
    have hb2 : ‖1 - u * (q : ℂ)‖ ≤ 5 / 4 := by
      calc ‖1 - u * (q : ℂ)‖ ≤ ‖(1 : ℂ)‖ + ‖u * (q : ℂ)‖ := norm_sub_le _ _
        _ = 1 + ‖u‖ * ‖(q : ℂ)‖ := by rw [norm_one, norm_mul]
        _ ≤ 5 / 4 := by linarith
    calc ‖e1 * (1 - u⁻¹ * (q : ℂ) + e2) + (1 - u * (q : ℂ)) * e2 + (q : ℂ) ^ 2‖
        ≤ ‖e1 * (1 - u⁻¹ * (q : ℂ) + e2)‖ + ‖(1 - u * (q : ℂ)) * e2‖ + ‖(q : ℂ) ^ 2‖ := by
          linarith [norm_add_le (e1 * (1 - u⁻¹ * (q : ℂ) + e2) + (1 - u * (q : ℂ)) * e2)
            ((q : ℂ) ^ 2),
            norm_add_le (e1 * (1 - u⁻¹ * (q : ℂ) + e2)) ((1 - u * (q : ℂ)) * e2)]
      _ = ‖e1‖ * ‖1 - u⁻¹ * (q : ℂ) + e2‖ + ‖1 - u * (q : ℂ)‖ * ‖e2‖ + q ^ 2 := by
          rw [norm_mul, norm_mul, norm_pow, hqn]
      _ ≤ (5 * (M ^ 2 + M) * q ^ 2) * (3 / 2) + (5 / 4) * (5 * (M ^ 2 + M) * q ^ 2) + q ^ 2 := by
          have hp1 : ‖e1‖ * ‖1 - u⁻¹ * (q : ℂ) + e2‖ ≤ (5 * (M ^ 2 + M) * q ^ 2) * (3 / 2) :=
            mul_le_mul he1 hb1 (norm_nonneg _) (by positivity)
          have hp2 : ‖1 - u * (q : ℂ)‖ * ‖e2‖ ≤ (5 / 4) * (5 * (M ^ 2 + M) * q ^ 2) :=
            mul_le_mul hb2 he2 (norm_nonneg _) (by norm_num)
          linarith
      _ ≤ (15 * M ^ 2 + 15 * M) * q ^ 2 := by
          have h1M : q ^ 2 ≤ M ^ 2 * q ^ 2 := by
            have h1 : (1 : ℝ) ≤ M ^ 2 := by
              calc (1 : ℝ) = 1 * 1 := by ring
                _ ≤ M * M := mul_le_mul hM hM zero_le_one (by linarith)
                _ = M ^ 2 := (sq M).symm
            exact le_mul_of_one_le_left (sq_nonneg q) h1
          have hMq2 : 0 ≤ M * q ^ 2 := by positivity
          have hM2q2 : 0 ≤ M ^ 2 * q ^ 2 := by positivity
          linarith
  set K : ℝ := ‖(1 - t6 * w) / (1 - w)‖ * (160 * M ^ 2); refine ⟨K, d, hδ, fun q hq0 hqd => ?_⟩
  have hMq : M * q ≤ 1 / 20 := by
    have h1 : q * (20 * M) < 1 := (lt_div_iff₀ (by positivity)).mp hqd; linarith
  have f9 : ‖(q : ℂ)‖ < 1 := by
    rw [norm_real, Real.norm_of_nonneg hq0.le]; have : q ≤ M * q := le_mul_of_one_le_left hq0.le hM
    linarith
  have hqn : ‖(q : ℂ)‖ = q := by rw [norm_real, Real.norm_of_nonneg hq0.le]
  set j0 : ℂ := qPochhammer (t6 * w * (q : ℂ)) ↑q * qPochhammer ((t6 * w)⁻¹ * (q : ℂ)) ↑q
  set j1 : ℂ := qPochhammer (w * (q : ℂ)) ↑q * qPochhammer (w⁻¹ * (q : ℂ)) ↑q
  have j2 : j1 ≠ 0 := by
    refine mul_ne_zero (m4 ?_ f9) (m4 ?_ f9)
    · rw [norm_mul, hqn]
      calc ‖w‖ * q ≤ M * q := by gcongr
        _ < 1 := by linarith
    · rw [norm_mul, hqn]
      calc ‖w⁻¹‖ * q ≤ M * q := by gcongr
        _ < 1 := by linarith
  have j3 : qPochhammer ↑q ↑q ≠ 0 := m8 f9
  have j4 : thetaQ ↑q (t6 * w) / thetaQ ↑q w = ((1 - t6 * w) / (1 - w)) * (j0 / j1) := by
    unfold thetaQ; rw [m7 (t6 * w) f9, m7 w f9]
    have hd1 : (q : ℂ) / (t6 * w) = (t6 * w)⁻¹ * (q : ℂ) := by rw [div_eq_mul_inv, mul_comm]
    have hd2 : (q : ℂ) / w = w⁻¹ * (q : ℂ) := by rw [div_eq_mul_inv, mul_comm]
    rw [hd1, hd2]
    change (qPochhammer ↑q ↑q * ((1 - t6 * w) * qPochhammer (t6 * w * (q : ℂ)) ↑q) *
        qPochhammer ((t6 * w)⁻¹ * (q : ℂ)) ↑q) /
      (qPochhammer ↑q ↑q * ((1 - w) * qPochhammer (w * (q : ℂ)) ↑q) *
        qPochhammer (w⁻¹ * (q : ℂ)) ↑q) = _
    have j5 : qPochhammer ↑q ↑q * ((1 - t6 * w) * qPochhammer (t6 * w * (q : ℂ)) ↑q) *
          qPochhammer ((t6 * w)⁻¹ * (q : ℂ)) ↑q =
        qPochhammer ↑q ↑q * ((1 - t6 * w) * j0) := by simp [j0]; ring
    have j6 : qPochhammer ↑q ↑q * ((1 - w) * qPochhammer (w * (q : ℂ)) ↑q) *
          qPochhammer (w⁻¹ * (q : ℂ)) ↑q =
        qPochhammer ↑q ↑q * ((1 - w) * j1) := by simp [j1]; ring
    rw [j5, j6, mul_div_mul_left _ _ j3, mul_div_mul_comm]
  rw [j4, ← mul_sub, norm_mul]; set a1 : ℂ := t6 * w + (t6 * w)⁻¹; set a2 : ℂ := w + w⁻¹
  have j7 : a2 - a1 = (1 - t6) * w + (1 - t6 ^ 2) * w⁻¹ := by
    simp only [a1, a2, mul_inv_rev, v1]; ring
  set r1 : ℂ := j0 - (1 - a1 * (q : ℂ)); set r2 : ℂ := j1 - (1 - a2 * (q : ℂ))
  have hr1 : ‖r1‖ ≤ 30 * M ^ 2 * q ^ 2 := by
    have h := f3 (t6 * w) q (mul_ne_zero v0 hw0) (by rw [norm_mul, f0, one_mul]; exact f1)
      (by rw [mul_inv_rev, norm_mul, norm_inv, norm_inv, f0, inv_one, mul_one,
        ← norm_inv]; exact f2) hq0 hqd
    have hM2 : M ≤ M ^ 2 := by
      calc M = M * 1 := (mul_one M).symm
        _ ≤ M * M := mul_le_mul_of_nonneg_left hM (by linarith)
        _ = M ^ 2 := (sq M).symm
    exact h.trans (by
      have : 15 * M ^ 2 + 15 * M ≤ 30 * M ^ 2 := by linarith
      exact mul_le_mul_of_nonneg_right this (sq_nonneg q))
  have hr2 : ‖r2‖ ≤ 30 * M ^ 2 * q ^ 2 := by
    have h := f3 w q hw0 f1 f2 hq0 hqd; have hM2 : M ≤ M ^ 2 := by
      calc M = M * 1 := (mul_one M).symm
        _ ≤ M * M := mul_le_mul_of_nonneg_left hM (by linarith)
        _ = M ^ 2 := (sq M).symm
    exact h.trans (by
      have : 15 * M ^ 2 + 15 * M ≤ 30 * M ^ 2 := by linarith
      exact mul_le_mul_of_nonneg_right this (sq_nonneg q))
  have hM2q2 : M ^ 2 * q ^ 2 ≤ 1 / 400 := by
    have : M ^ 2 * q ^ 2 = (M * q) * (M * q) := by ring
    rw [this]
    calc (M * q) * (M * q) ≤ (1 / 20) * (1 / 20) := mul_le_mul hMq hMq (by positivity) (by norm_num)
      _ = 1 / 400 := by norm_num
  have j8 : ‖a2‖ ≤ 2 * M := by
    calc ‖w + w⁻¹‖ ≤ ‖w‖ + ‖w⁻¹‖ := norm_add_le _ _
      _ ≤ 2 * M := by linarith
  have j9 : ‖a1‖ ≤ 2 * M := by
    calc ‖t6 * w + (t6 * w)⁻¹‖
        ≤ ‖t6 * w‖ + ‖(t6 * w)⁻¹‖ := norm_add_le _ _
      _ = ‖w‖ + ‖w⁻¹‖ := by
          rw [norm_mul, f0, one_mul, mul_inv_rev, norm_mul, norm_inv, norm_inv, f0,
            inv_one, mul_one, ← norm_inv]
      _ ≤ 2 * M := by linarith
  have l0 : (1 / 2 : ℝ) ≤ ‖j1‖ := by
    have hP : j1 = 1 - (a2 * (q : ℂ) - r2) := by simp [r2]; ring
    rw [hP]; have h1 := norm_sub_norm_le (1 : ℂ) (a2 * (q : ℂ) - r2); rw [norm_one] at h1
    have h2 : ‖a2 * (q : ℂ) - r2‖ ≤ ‖a2‖ * q + ‖r2‖ := by
      calc ‖a2 * (q : ℂ) - r2‖ ≤ ‖a2 * (q : ℂ)‖ + ‖r2‖ := norm_sub_le _ _
        _ = ‖a2‖ * q + ‖r2‖ := by rw [norm_mul, hqn]
    have h3 : ‖a2‖ * q ≤ 1 / 10 := by
      calc ‖a2‖ * q ≤ (2 * M) * q := mul_le_mul_of_nonneg_right j8 hq0.le
        _ ≤ 1 / 10 := by linarith
    linarith
  have l1 : j0 / j1 - (1 + (a2 - a1) * (q : ℂ)) =
      (r1 - r2 * (1 + (a2 - a1) * (q : ℂ)) + a2 * (a2 - a1) * (q : ℂ) ^ 2) / j1 := by
    field_simp [j2]; have h1 : j0 = 1 - a1 * (q : ℂ) + r1 := by simp [r1]
    have h2 : j1 = 1 - a2 * (q : ℂ) + r2 := by simp [r2]
    rw [h1, h2]; ring
  rw [← j7, l1, norm_div]; have l2 : ‖a2 - a1‖ ≤ 4 * M := by
    calc ‖a2 - a1‖ ≤ ‖a2‖ + ‖a1‖ := norm_sub_le _ _
      _ ≤ 4 * M := by linarith
  have l3 : ‖1 + (a2 - a1) * (q : ℂ)‖ ≤ 6 / 5 := by
    calc ‖1 + (a2 - a1) * (q : ℂ)‖
        ≤ ‖(1 : ℂ)‖ + ‖a2 - a1‖ * q := by
          simpa only [norm_mul, hqn] using norm_add_le (1 : ℂ) ((a2 - a1) * (q : ℂ))
      _ ≤ 1 + (4 * M) * q := by rw [norm_one]; gcongr
      _ ≤ 6 / 5 := by linarith
  have l4 : ‖r1 - r2 * (1 + (a2 - a1) * (q : ℂ)) + a2 * (a2 - a1) * (q : ℂ) ^ 2‖ ≤
      160 * M ^ 2 * q ^ 2 / 2 := by
    have h1 := norm_add_le (r1 - r2 * (1 + (a2 - a1) * (q : ℂ))) (a2 * (a2 - a1) * (q : ℂ) ^ 2)
    have h2 := norm_sub_le r1 (r2 * (1 + (a2 - a1) * (q : ℂ)))
    have ht2 : ‖r2 * (1 + (a2 - a1) * (q : ℂ))‖ ≤ 36 * M ^ 2 * q ^ 2 := by
      rw [norm_mul]
      calc ‖r2‖ * ‖1 + (a2 - a1) * (q : ℂ)‖
          ≤ (30 * M ^ 2 * q ^ 2) * (6 / 5) := mul_le_mul hr2 l3 (norm_nonneg _) (by positivity)
        _ = 36 * M ^ 2 * q ^ 2 := by ring
    have ht3 : ‖a2 * (a2 - a1) * (q : ℂ) ^ 2‖ ≤ 8 * M ^ 2 * q ^ 2 := by
      rw [norm_mul, norm_mul, norm_pow, hqn]
      calc ‖a2‖ * ‖a2 - a1‖ * q ^ 2
          ≤ ((2 * M) * (4 * M)) * q ^ 2 := mul_le_mul_of_nonneg_right
              (mul_le_mul j8 l2 (norm_nonneg _) (by positivity)) (sq_nonneg q)
        _ = 8 * M ^ 2 * q ^ 2 := by ring
    have l5 : 0 ≤ M ^ 2 * q ^ 2 := by positivity
    linarith [h1, h2, hr1, ht2, ht3]
  have l6 : ‖r1 - r2 * (1 + (a2 - a1) * (q : ℂ)) + a2 * (a2 - a1) * (q : ℂ) ^ 2‖ / ‖j1‖ ≤
      160 * M ^ 2 * q ^ 2 := by
    exact (div_le_div₀ (by positivity) l4 (by norm_num) l0).trans_eq (by ring)
  exact (mul_le_mul_of_nonneg_left (by simpa only [norm_div] using l6)
    (by positivity)).trans_eq (by simp only [K, norm_div]; ring)

open Complex in
private theorem v6 {g1 g2 c1 c2 r1 r2 : ℂ} {q K1 K2 : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hK1 : 0 ≤ K1) (hK2 : 0 ≤ K2)
    (hr1 : ‖r1‖ ≤ K1 * q ^ 2) (hr2 : ‖r2‖ ≤ K2 * q ^ 2) :
    ‖(g1 * (1 + c1 * (q : ℂ)) + r1) * (g2 * (1 + c2 * (q : ℂ)) + r2) -
        (g1 * g2 + g1 * g2 * (c1 + c2) * (q : ℂ))‖ ≤
      (‖g1 * g2 * c1 * c2‖ + ‖g1‖ * (1 + ‖c1‖) * K2 + ‖g2‖ * (1 + ‖c2‖) * K1 + K1 * K2) *
        q ^ 2 := by
  have f0 : ‖(q : ℂ)‖ = q := by rw [norm_real, Real.norm_of_nonneg hq0]
  have f1 : (g1 * (1 + c1 * (q : ℂ)) + r1) * (g2 * (1 + c2 * (q : ℂ)) + r2) -
      (g1 * g2 + g1 * g2 * (c1 + c2) * (q : ℂ)) =
      g1 * g2 * c1 * c2 * (q : ℂ) ^ 2 + g1 * (1 + c1 * (q : ℂ)) * r2 +
        g2 * (1 + c2 * (q : ℂ)) * r1 + r1 * r2 := by ring
  rw [f1]; have ht1 : ‖g1 * g2 * c1 * c2 * (q : ℂ) ^ 2‖ = ‖g1 * g2 * c1 * c2‖ * q ^ 2 := by
    rw [norm_mul, norm_pow, f0]
  have hb1 : ‖1 + c1 * (q : ℂ)‖ ≤ 1 + ‖c1‖ := by
    calc ‖1 + c1 * (q : ℂ)‖ ≤ ‖(1 : ℂ)‖ + ‖c1 * (q : ℂ)‖ := norm_add_le _ _
      _ = 1 + ‖c1‖ * q := by rw [norm_one, norm_mul, f0]
      _ ≤ 1 + ‖c1‖ * 1 := by gcongr
      _ = 1 + ‖c1‖ := by ring
  have hb2 : ‖1 + c2 * (q : ℂ)‖ ≤ 1 + ‖c2‖ := by
    calc ‖1 + c2 * (q : ℂ)‖ ≤ ‖(1 : ℂ)‖ + ‖c2 * (q : ℂ)‖ := norm_add_le _ _
      _ = 1 + ‖c2‖ * q := by rw [norm_one, norm_mul, f0]
      _ ≤ 1 + ‖c2‖ * 1 := by gcongr
      _ = 1 + ‖c2‖ := by ring
  have ht2 : ‖g1 * (1 + c1 * (q : ℂ)) * r2‖ ≤ ‖g1‖ * (1 + ‖c1‖) * K2 * q ^ 2 := by
    rw [norm_mul, norm_mul]
    calc ‖g1‖ * ‖1 + c1 * (q : ℂ)‖ * ‖r2‖
        ≤ (‖g1‖ * (1 + ‖c1‖)) * (K2 * q ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hb1 (norm_nonneg g1)) hr2
            (norm_nonneg r2) (by positivity)
      _ = ‖g1‖ * (1 + ‖c1‖) * K2 * q ^ 2 := by ring
  have ht3 : ‖g2 * (1 + c2 * (q : ℂ)) * r1‖ ≤ ‖g2‖ * (1 + ‖c2‖) * K1 * q ^ 2 := by
    rw [norm_mul, norm_mul]
    calc ‖g2‖ * ‖1 + c2 * (q : ℂ)‖ * ‖r1‖
        ≤ (‖g2‖ * (1 + ‖c2‖)) * (K1 * q ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hb2 (norm_nonneg g2)) hr1
            (norm_nonneg r1) (by positivity)
      _ = ‖g2‖ * (1 + ‖c2‖) * K1 * q ^ 2 := by ring
  have f2 : q ^ 2 ≤ 1 := by rw [sq]; exact mul_le_one₀ hq1 hq0 hq1
  have ht4 : ‖r1 * r2‖ ≤ K1 * K2 * q ^ 2 := by
    rw [norm_mul]
    have hq4 : q ^ 2 * q ^ 2 ≤ q ^ 2 :=
      (mul_le_mul_of_nonneg_left f2 (sq_nonneg q)).trans_eq (mul_one _)
    calc ‖r1‖ * ‖r2‖ ≤ (K1 * q ^ 2) * (K2 * q ^ 2) :=
          mul_le_mul hr1 hr2 (norm_nonneg r2) (by positivity)
      _ = (K1 * K2) * (q ^ 2 * q ^ 2) := by ring
      _ ≤ K1 * K2 * q ^ 2 := mul_le_mul_of_nonneg_left hq4 (mul_nonneg hK1 hK2)
  have hs1 := norm_add_le (g1 * g2 * c1 * c2 * (q : ℂ) ^ 2 + g1 * (1 + c1 * (q : ℂ)) * r2 +
      g2 * (1 + c2 * (q : ℂ)) * r1) (r1 * r2)
  have hs2 := norm_add_le (g1 * g2 * c1 * c2 * (q : ℂ) ^ 2 + g1 * (1 + c1 * (q : ℂ)) * r2)
    (g2 * (1 + c2 * (q : ℂ)) * r1)
  have hs3 := norm_add_le (g1 * g2 * c1 * c2 * (q : ℂ) ^ 2) (g1 * (1 + c1 * (q : ℂ)) * r2); linarith

open Complex in
open Real (pi) in
/-- Property (3): small-`q` expansion of `fClosedForm q x y z` as `q -> 0^+` to order `O(q^2)`
whenever `exp x`, `exp y`, `exp z` are pairwise distinct. -/
theorem fClosedForm_small_q_expansion (x y z : ℂ)
    (hxy : Complex.exp x ≠ Complex.exp y) (hyz : Complex.exp y ≠ Complex.exp z)
    (hzx : Complex.exp z ≠ Complex.exp x) :
    ∃ C δ : ℝ, 0 < δ ∧ ∀ q : ℝ, 0 < q → q < δ →
      ‖fClosedForm q x y z - (smallQLeading x y z + (q : ℂ) * smallQFirstCoeff x y z)‖ ≤
        C * q ^ 2 := by
  set X : ℂ := exp x; set Y : ℂ := exp y; set Z : ℂ := exp z; have hX : X ≠ 0 := exp_ne_zero x
  have hY : Y ≠ 0 := exp_ne_zero y; have hZ : Z ≠ 0 := exp_ne_zero z
  have hw_ne1 : ∀ {a b : ℂ}, exp a ≠ exp b → exp (a - b) ≠ 1 := by
    intro a b hab h1; exact hab ((div_eq_one_iff_eq (exp_ne_zero b)).mp (exp_sub a b ▸ h1))
  set g0 : ℂ → ℂ := fun w => (1 - t6 * w) / (1 - w)
  set c1 : ℂ → ℂ := fun w => (1 - t6) * w + (1 - t6 ^ 2) * w⁻¹
  have hterm : ∀ a b c : ℂ, exp b ≠ exp a → exp c ≠ exp a →
      ∃ K δ : ℝ, 0 < δ ∧ ∀ q : ℝ, 0 < q → q < δ → ‖exp a *
            (thetaQ ↑q (exp (2 * ↑pi * I / 3 + b - a)) *
              thetaQ ↑q (exp (2 * ↑pi * I / 3 + c - a))) /
            (thetaQ ↑q (exp (b - a)) * thetaQ ↑q (exp (c - a))) -
          (exp a * (g0 (exp (b - a)) * g0 (exp (c - a))) +
            (q : ℂ) * (exp a * (g0 (exp (b - a)) * g0 (exp (c - a)) *
              (c1 (exp (b - a)) + c1 (exp (c - a))))))‖ ≤ K * q ^ 2 := by
    intro a b c hba hca; set w1 : ℂ := exp (b - a); set w2 : ℂ := exp (c - a)
    obtain ⟨K1, δ1, hδ1, h1⟩ := v5 w1 (exp_ne_zero (b - a)) (hw_ne1 hba)
    obtain ⟨K2, δ2, hδ2, h2⟩ := v5 w2 (exp_ne_zero (c - a)) (hw_ne1 hca); set K1' : ℝ := max K1 0
    set K2' : ℝ := max K2 0; set δ : ℝ := min 1 (min δ1 δ2)
    have hδ : 0 < δ := lt_min zero_lt_one (lt_min hδ1 hδ2)
    set M : ℝ := ‖g0 w1 * g0 w2 * c1 w1 * c1 w2‖ +
      ‖g0 w1‖ * (1 + ‖c1 w1‖) * K2' + ‖g0 w2‖ * (1 + ‖c1 w2‖) * K1' + K1' * K2'
    refine ⟨‖exp a‖ * M, δ, hδ, fun q hq0 hqd => ?_⟩
    have hq1 : q ≤ 1 := (hqd.trans_le (min_le_left _ _)).le
    have f0 : q < δ1 := hqd.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have f1 : q < δ2 := hqd.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    set R1 : ℂ := thetaQ ↑q (t6 * w1) / thetaQ ↑q w1
    set R2 : ℂ := thetaQ ↑q (t6 * w2) / thetaQ ↑q w2
    set r1 : ℂ := R1 - g0 w1 * (1 + c1 w1 * (q : ℂ))
    set r2 : ℂ := R2 - g0 w2 * (1 + c1 w2 * (q : ℂ))
    have hr1 : ‖r1‖ ≤ K1' * q ^ 2 :=
      (h1 q hq0 f0).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg q))
    have hr2 : ‖r2‖ ≤ K2' * q ^ 2 :=
      (h2 q hq0 f1).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg q))
    have f2 : exp a * (thetaQ ↑q (exp (2 * ↑pi * I / 3 + b - a)) *
          thetaQ ↑q (exp (2 * ↑pi * I / 3 + c - a))) /
        (thetaQ ↑q (exp (b - a)) * thetaQ ↑q (exp (c - a))) =
        exp a * ((g0 w1 * (1 + c1 w1 * (q : ℂ)) + r1) * (g0 w2 * (1 + c1 w2 * (q : ℂ)) + r2)) := by
      rw [v3 b a, v3 c a]; have hR1 : g0 w1 * (1 + c1 w1 * (q : ℂ)) + r1 = R1 := by simp [r1]
      have hR2 : g0 w2 * (1 + c1 w2 * (q : ℂ)) + r2 = R2 := by simp [r2]
      rw [hR1, hR2]; simp only [R1, R2, w1, w2]; ring
    rw [f2]
    have f3 : exp a *
          ((g0 w1 * (1 + c1 w1 * (q : ℂ)) + r1) * (g0 w2 * (1 + c1 w2 * (q : ℂ)) + r2)) -
        (exp a * (g0 w1 * g0 w2) + (q : ℂ) * (exp a * (g0 w1 * g0 w2 * (c1 w1 + c1 w2)))) =
        exp a * ((g0 w1 * (1 + c1 w1 * (q : ℂ)) + r1) * (g0 w2 * (1 + c1 w2 * (q : ℂ)) + r2) -
            (g0 w1 * g0 w2 + g0 w1 * g0 w2 * (c1 w1 + c1 w2) * (q : ℂ))) := by ring
    rw [f3, norm_mul]
    exact (mul_le_mul_of_nonneg_left (v6 (g1 := g0 w1) (g2 := g0 w2) (c1 := c1 w1) (c2 := c1 w2)
        hq0.le hq1 (le_max_right K1 0) (le_max_right K2 0) hr1 hr2)
      (norm_nonneg (exp a))).trans_eq (by ring)
  obtain ⟨Kx, δx, hδx, hx⟩ := hterm x y z hxy.symm hzx
  obtain ⟨Ky, δy, hδy, hy⟩ := hterm y z x hyz.symm hxy
  obtain ⟨Kz, δz, hδz, hz⟩ := hterm z x y hzx.symm hyz; have f4 : X - Y ≠ 0 := sub_ne_zero.mpr hxy
  have f5 : Y - Z ≠ 0 := sub_ne_zero.mpr hyz; have f6 : Z - X ≠ 0 := sub_ne_zero.mpr hzx
  have hYX : Y - X ≠ 0 := sub_ne_zero.mpr hxy.symm; have hZY : Z - Y ≠ 0 := sub_ne_zero.mpr hyz.symm
  have hXZ : X - Z ≠ 0 := sub_ne_zero.mpr hzx.symm; have f7 : exp x = X := rfl
  have f8 : exp y = Y := rfl; have f9 : exp z = Z := rfl; have j0 : t6 ^ 2 = -1 - t6 := by
    linear_combination t9
  have j1 : I * ((Real.sqrt 3 : ℂ) / 2) = t6 + 1 / 2 := by rw [t7]; ring
  have j2 : (X - Y) * (Y - Z) * (Z - X) ≠ 0 := mul_ne_zero (mul_ne_zero f4 f5) f6
  have j3 : ∀ {A B C : ℂ}, A ≠ 0 → A - B ≠ 0 → C - A ≠ 0 → A * (g0 (B / A) * g0 (C / A)) =
        -(A * (A - t6 * B) * (A - t6 * C)) / ((A - B) * (C - A)) := by
    intro A B C hA hAB hCA; have hAC : A - C ≠ 0 := fun h => hCA (by linear_combination -h)
    simp only [g0]
    have h1 : 1 - B / A ≠ 0 := by intro h; apply hAB; field_simp [hA] at h; simpa using h
    have h2 : 1 - C / A ≠ 0 := by intro h; apply hAC; field_simp [hA] at h; simpa using h
    field_simp [hA, hAB, hCA, h1, h2]; ring
  have j4 : X * (g0 (exp (y - x)) * g0 (exp (z - x))) + Y * (g0 (exp (z - y)) * g0 (exp (x - y))) +
      Z * (g0 (exp (x - z)) * g0 (exp (y - z))) = smallQLeading x y z := by
    simp only [smallQLeading, exp_sub, f7, f8, f9]; rw [j3 hX f4 f6, j3 hY f5 f4, j3 hZ f6 f5]
    apply mul_right_cancel₀ j2
    field_simp [f4, f5, f6]; ring
  have j5 : ∀ (A B C : ℂ), (A - t6 * B) * (A - t6 * C) * ((1 - t6) * B * C + (1 - t6 ^ 2) * A ^ 2) =
      (A ^ 2 - B * C) * (2 * A ^ 2 + B * C + (A * B + A * C + B * C)) +
        ((A ^ 2 - B * C) ^ 2 - (A * B + A * C + B * C) * (A ^ 2 + 2 * B * C)) * t6 := by
    intro A B C
    have h1 : (A - t6 * B) * (A - t6 * C) = (A ^ 2 - B * C) - (A * B + A * C + B * C) * t6 := by
      linear_combination B * C * j0
    have h2 : (1 - t6) * B * C + (1 - t6 ^ 2) * A ^ 2 =
        (2 * A ^ 2 + B * C) + (A ^ 2 - B * C) * t6 := by
      linear_combination -A ^ 2 * j0
    rw [h1, h2]; linear_combination -(A * B + A * C + B * C) * (A ^ 2 - B * C) * j0
  have j6 : ∀ {A B C : ℂ}, A ≠ 0 → B ≠ 0 → C ≠ 0 → A - B ≠ 0 → C - A ≠ 0 →
      A * (g0 (B / A) * g0 (C / A) * (c1 (B / A) + c1 (C / A))) *
          (A * B * C * ((A - B) * (B - C) * (C - A))) =
        -A * (B - C) * (B + C) * ((A ^ 2 - B * C) * (2 * A ^ 2 + B * C + (A * B + A * C + B * C)) +
            ((A ^ 2 - B * C) ^ 2 - (A * B + A * C + B * C) * (A ^ 2 + 2 * B * C)) * t6) := by
    intro A B C hA hB hC hAB hCA
    have hc : (c1 (B / A) + c1 (C / A)) * (A * B * C) =
        (B + C) * ((1 - t6) * B * C + (1 - t6 ^ 2) * A ^ 2) := by
      simp only [c1, inv_div]; field_simp [hA, hB, hC]; ring
    have hg0 : A * (g0 (B / A) * g0 (C / A)) * ((A - B) * (B - C) * (C - A)) =
        -A * (B - C) * ((A - t6 * B) * (A - t6 * C)) := by
      rw [j3 hA hAB hCA]; field_simp [hAB, hCA]
    calc A * (g0 (B / A) * g0 (C / A) * (c1 (B / A) + c1 (C / A))) *
            (A * B * C * ((A - B) * (B - C) * (C - A)))
        = (A * (g0 (B / A) * g0 (C / A)) * ((A - B) * (B - C) * (C - A))) *
            ((c1 (B / A) + c1 (C / A)) * (A * B * C)) := by ring
      _ = -A * (B - C) * (B + C) * ((A - t6 * B) * (A - t6 * C) *
              ((1 - t6) * B * C + (1 - t6 ^ 2) * A ^ 2)) := by
          rw [hg0, hc]; ring
      _ = _ := by rw [j5]
  have j7 : X * (g0 (exp (y - x)) * g0 (exp (z - x)) * (c1 (exp (y - x)) + c1 (exp (z - x)))) +
      Y * (g0 (exp (z - y)) * g0 (exp (x - y)) * (c1 (exp (z - y)) + c1 (exp (x - y)))) +
      Z * (g0 (exp (x - z)) * g0 (exp (y - z)) *
        (c1 (exp (x - z)) + c1 (exp (y - z)))) = smallQFirstCoeff x y z := by
    have h2 : ∀ a : ℂ, exp (2 * a) = exp a ^ 2 := fun a => by
      rw [← exp_nat_mul]; push_cast; rfl
    have j8 : X * Y * Z * ((X - Y) * (Y - Z) * (Z - X)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero hX hY) hZ) j2
    apply mul_right_cancel₀ j8
    simp only [exp_sub, f7, f8, f9, add_mul]; have ht1 := j6 hX hY hZ f4 f6
    have j9 := j6 hY hZ hX f5 f4; have l0 := j6 hZ hX hY f6 f5
    rw [show Y * Z * X * ((Y - Z) * (Z - X) * (X - Y)) =
      X * Y * Z * ((X - Y) * (Y - Z) * (Z - X)) by ring] at j9
    rw [show Z * X * Y * ((Z - X) * (X - Y) * (Y - Z)) =
      X * Y * Z * ((X - Y) * (Y - Z) * (Z - X)) by ring] at l0
    have l1 : smallQFirstCoeff x y z * (X * Y * Z * ((X - Y) * (Y - Z) * (Z - X))) =
        ((X - Y) * (Y - Z) * (Z - X)) * ((3 / 2 : ℂ) * (X + Y + Z) *
              (X * Y * Z + X ^ 2 * Z + Y ^ 2 * Z + Y ^ 2 * X + Z ^ 2 * X + Z ^ 2 * Y + X ^ 2 * Y) +
            (t6 + 1 / 2) * (Y * Z + Z * X + X * Y) * (X ^ 2 + Y ^ 2 + Z ^ 2)) := by
      simp only [smallQFirstCoeff, exp_sub, exp_neg, h2, f7, f8, f9, j1]; field_simp [hX, hY, hZ]
    rw [ht1, j9, l0, l1]; ring
  refine ⟨Kx + Ky + Kz, min δx (min δy δz), lt_min hδx (lt_min hδy hδz), fun q hq0 hqd => ?_⟩
  have hbx := hx q hq0 (hqd.trans_le (min_le_left _ _))
  have hby := hy q hq0 (hqd.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have hbz := hz q hq0 (hqd.trans_le ((min_le_right _ _).trans (min_le_right _ _))); rw [← j4, ← j7]
  unfold fClosedForm
  have l2 : ∀ (tx ty tz ax ay az bx by_ bz : ℂ),
      (tx + ty + tz) - ((ax + ay + az) + (q : ℂ) * (bx + by_ + bz)) =
        (tx - (ax + (q : ℂ) * bx)) + (ty - (ay + (q : ℂ) * by_)) +
          (tz - (az + (q : ℂ) * bz)) := by intros; ring
  rw [l2]
  calc _ ≤ ‖_‖ + ‖_‖ + ‖_‖ := by
        refine (norm_add_le _ _).trans ?_
        linarith [norm_add_le (exp x * (thetaQ ↑q (exp (2 * ↑pi * I / 3 + y - x)) *
              thetaQ ↑q (exp (2 * ↑pi * I / 3 + z - x))) /
            (thetaQ ↑q (exp (y - x)) * thetaQ ↑q (exp (z - x))) -
            (X * (g0 (exp (y - x)) * g0 (exp (z - x))) +
              (q : ℂ) * (X * (g0 (exp (y - x)) * g0 (exp (z - x)) *
                (c1 (exp (y - x)) + c1 (exp (z - x)))))))
          (exp y * (thetaQ ↑q (exp (2 * ↑pi * I / 3 + z - y)) *
              thetaQ ↑q (exp (2 * ↑pi * I / 3 + x - y))) /
            (thetaQ ↑q (exp (z - y)) * thetaQ ↑q (exp (x - y))) -
            (Y * (g0 (exp (z - y)) * g0 (exp (x - y))) +
              (q : ℂ) * (Y * (g0 (exp (z - y)) * g0 (exp (x - y)) *
                (c1 (exp (z - y)) + c1 (exp (x - y)))))))]
    _ ≤ Kx * q ^ 2 + Ky * q ^ 2 + Kz * q ^ 2 := add_le_add (add_le_add hbx hby) hbz
    _ = (Kx + Ky + Kz) * q ^ 2 := by ring

open Complex in
open Real (pi) in
/-- Exact all-order Jacobi modular duality for `fClosedForm`: for every `q in (0, 1)` and
`x, y, z in C` off the pairwise theta divisor, `fClosedForm q x y z` equals
`fDualModularForm (dualBase q) x y z`. -/
theorem fClosedForm_modular_duality {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (x y z : ℂ)
    (hyx : thetaQ (q : ℂ) (Complex.exp (y - x)) ≠ 0)
    (hzx : thetaQ (q : ℂ) (Complex.exp (z - x)) ≠ 0)
    (hzy : thetaQ (q : ℂ) (Complex.exp (z - y)) ≠ 0) :
    fClosedForm q x y z = fDualModularForm (dualBase q) x y z := by
  set q1 : ℝ := dualBase q; have f0 : 0 < q1 := g8 q; have f1 : q1 < 1 := g9 hq0 hq1
  have f2 : dualBase q1 = q := k0 hq0 hq1; have hqc := q7 hq0 hq1
  have f3 : ∀ {a b : ℂ}, thetaQ ↑q (exp (a - b)) ≠ 0 → thetaQ ↑q (exp (b - a)) ≠ 0 := by
    intro a b h; have he : exp (b - a) = (exp (a - b))⁻¹ := by rw [← exp_neg]; congr 1; ring
    rw [he, p5 hqc (exp_ne_zero _)]
    exact mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero (exp_ne_zero _))) h
  have f4 : ∀ (a b c : ℂ), thetaQ ↑q (exp (b - a)) ≠ 0 → thetaQ ↑q (exp (c - a)) ≠ 0 → exp a *
          (thetaQ ↑q (exp (2 * ↑pi * I / 3 + b - a)) * thetaQ ↑q (exp (2 * ↑pi * I / 3 + c - a))) /
          (thetaQ ↑q (exp (b - a)) * thetaQ ↑q (exp (c - a))) =
        exp (2 * ↑pi * I / 3) * (q1 : ℂ) ^ (-2 / 9 : ℂ) *
          (exp a * (q1 : ℂ) ^ ((b + c - 2 * a) / (6 * ↑pi * I)) * (thetaQ ↑q1
                ((q1 : ℂ) ^ ((1 / 3 : ℂ) + (b - a) / (2 * ↑pi * I))) *
              thetaQ ↑q1 ((q1 : ℂ) ^ ((1 / 3 : ℂ) + (c - a) / (2 * ↑pi * I)))) /
            (thetaQ ↑q1 ((q1 : ℂ) ^ ((b - a) / (2 * ↑pi * I))) *
              thetaQ ↑q1 ((q1 : ℂ) ^ ((c - a) / (2 * ↑pi * I))))) := by
    intro a b c hba hca; have f5 := thetaQ_modular_cube_ratio f0 f1 (b - a) (by rwa [f2])
    have f6 := thetaQ_modular_cube_ratio f0 f1 (c - a) (by rwa [f2])
    rw [f2, ← add_sub_assoc] at f5 f6
    have f7 : exp a * (thetaQ ↑q (exp (2 * ↑pi * I / 3 + b - a)) *
          thetaQ ↑q (exp (2 * ↑pi * I / 3 + c - a))) /
        (thetaQ ↑q (exp (b - a)) * thetaQ ↑q (exp (c - a))) =
        exp a * (thetaQ ↑q (exp (2 * ↑pi * I / 3 + b - a)) / thetaQ ↑q (exp (b - a))) *
          (thetaQ ↑q (exp (2 * ↑pi * I / 3 + c - a)) / thetaQ ↑q (exp (c - a))) := by ring
    rw [f7, f5, f6]; have he : exp (↑pi * I / 3) * exp (↑pi * I / 3) = exp (2 * ↑pi * I / 3) := by
      rw [← exp_add]; congr 1; ring
    have f8 : (q1 : ℂ) ^ ((-1 / 9 : ℂ) + (b - a) / (6 * ↑pi * I)) *
        (q1 : ℂ) ^ ((-1 / 9 : ℂ) + (c - a) / (6 * ↑pi * I)) =
        (q1 : ℂ) ^ (-2 / 9 : ℂ) * (q1 : ℂ) ^ ((b + c - 2 * a) / (6 * ↑pi * I)) := by
      rw [← k4 f0, ← k4 f0]; congr 1; ring
    calc _ = exp a * (exp (↑pi * I / 3) * exp (↑pi * I / 3)) *
          ((q1 : ℂ) ^ ((-1 / 9 : ℂ) + (b - a) / (6 * ↑pi * I)) *
            (q1 : ℂ) ^ ((-1 / 9 : ℂ) + (c - a) / (6 * ↑pi * I))) *
          (thetaQ ↑q1 ((q1 : ℂ) ^ ((1 / 3 : ℂ) + (b - a) / (2 * ↑pi * I))) * thetaQ ↑q1
              ((q1 : ℂ) ^ ((1 / 3 : ℂ) + (c - a) / (2 * ↑pi * I)))) /
          (thetaQ ↑q1 ((q1 : ℂ) ^ ((b - a) / (2 * ↑pi * I))) *
            thetaQ ↑q1 ((q1 : ℂ) ^ ((c - a) / (2 * ↑pi * I)))) := by ring
      _ = _ := by rw [he, f8]; ring
  unfold fClosedForm fDualModularForm
  rw [f4 x y z hyx hzx, f4 y z x hzy (f3 hyx), f4 z x y (f3 hzx) (f3 hzy)]; simp only [q1]; ring

open Complex in
open Real (rpow_add rpow_one) in
private theorem v7 {q1 η : ℝ} (hq0 : 0 < q1) (hq1 : q1 < 1)
    (_ : 0 ≤ η) (_ : η < 1 / 3) (hsmall : q1 ^ (1 / 3 - η) ≤ 1 / 64)
    {u v : ℂ} (hu0 : u ≠ 0) (hv0 : v ≠ 0) (hu1 : u ≠ 1) (hv1 : v ≠ 1)
    (hu : ‖u‖ ≤ q1 ^ (-η)) (hui : ‖u⁻¹‖ ≤ q1 ^ (-η))
    (hv : ‖v‖ ≤ q1 ^ (-η)) (hvi : ‖v⁻¹‖ ≤ q1 ^ (-η)) :
    ‖((1 - u) * (thetaQ ↑q1 ((q1 : ℂ) ^ (1 / 3 : ℂ) * u) / thetaQ ↑q1 u)) *
        ((1 - v) * (thetaQ ↑q1 ((q1 : ℂ) ^ (1 / 3 : ℂ) * v) / thetaQ ↑q1 v)) - 1‖ ≤
      128 * q1 ^ (1 / 3 - η) := by
  set e : ℝ := q1 ^ (1 / 3 - η); have hε0 : 0 < e := Real.rpow_pos_of_pos hq0 _
  have f0 : ∀ {a b : ℝ}, a ≤ b → q1 ^ b ≤ q1 ^ a := fun hab =>
    Real.rpow_le_rpow_of_exponent_ge hq0 hq1.le hab
  have hq_le_ε : q1 ≤ e := by simpa only [rpow_one] using f0 (show 1 / 3 - η ≤ 1 by linarith)
  have f1 : q1 ≤ 1 / 2 := hq_le_ε.trans (by linarith); have f2 : ‖(q1 : ℂ)‖ < 1 := q7 hq0 hq1
  have f3 : ‖(q1 : ℂ)‖ = q1 := by rw [norm_real, Real.norm_of_nonneg hq0.le]
  have hpoch : ∀ {a : ℂ}, ‖a‖ ≤ e → ‖qPochhammer a (q1 : ℂ) - 1‖ ≤ 4 * e ∧
      (3 / 4 : ℝ) ≤ ‖qPochhammer a (q1 : ℂ)‖ := by
    intro a ha; have hdiv : ‖a‖ / (1 - ‖(q1 : ℂ)‖) ≤ 2 * e := by
      rw [f3, div_le_iff₀ (by linarith)]
      calc ‖a‖ ≤ e := ha
        _ = 2 * e * (1 / 2) := by ring
        _ ≤ 2 * e * (1 - q1) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have f4 : ‖a‖ ≤ 1 - ‖(q1 : ℂ)‖ := by rw [f3]; linarith
    have hb : ‖qPochhammer a (q1 : ℂ) - 1‖ ≤ 4 * e := by
      calc ‖qPochhammer a (q1 : ℂ) - 1‖
          ≤ 2 * ‖a‖ / (1 - ‖(q1 : ℂ)‖) := n0 f2 f4
        _ = 2 * (‖a‖ / (1 - ‖(q1 : ℂ)‖)) := by ring
        _ ≤ 2 * (2 * e) := by gcongr
        _ = 4 * e := by ring
    refine ⟨hb, ?_⟩
    have h1 := norm_sub_norm_le (1 : ℂ) (1 - qPochhammer a (q1 : ℂ))
    rw [norm_one, sub_sub_cancel, norm_sub_rev] at h1; linarith
  have f5 : ∀ {w : ℂ}, w ≠ 0 → w ≠ 1 → ‖w‖ ≤ q1 ^ (-η) → ‖w⁻¹‖ ≤ q1 ^ (-η) →
      ‖(1 - w) * (thetaQ ↑q1 ((q1 : ℂ) ^ (1 / 3 : ℂ) * w) / thetaQ ↑q1 w) - 1‖ ≤ 40 * e := by
    intro w _hw0 hw1 hw hwi; have f6 : (1 / 3 : ℂ).re = 1 / 3 := by norm_num
    have hn1 : ‖(q1 : ℂ) ^ (1 / 3 : ℂ) * w‖ ≤ e := by
      rw [norm_mul, k3 hq0, f6]
      calc q1 ^ (1 / 3 : ℝ) * ‖w‖ ≤ q1 ^ (1 / 3 : ℝ) * q1 ^ (-η) := by gcongr
        _ = e := by rw [← rpow_add hq0]; simp only [e]; ring_nf
    have hn2 : ‖(q1 : ℂ) / ((q1 : ℂ) ^ (1 / 3 : ℂ) * w)‖ ≤ e := by
      rw [div_mul_eq_div_div, div_eq_mul_inv _ w, norm_mul, norm_div, f3, k3 hq0, f6]
      have h23 : q1 / q1 ^ (1 / 3 : ℝ) = q1 ^ (2 / 3 : ℝ) := by
        rw [div_eq_iff (Real.rpow_pos_of_pos hq0 _).ne', ← rpow_add hq0]; norm_num
      rw [h23]
      calc q1 ^ (2 / 3 : ℝ) * ‖w⁻¹‖ ≤ q1 ^ (2 / 3 : ℝ) * q1 ^ (-η) := by gcongr
        _ = q1 ^ (2 / 3 - η) := by rw [← rpow_add hq0]; ring_nf
        _ ≤ e := f0 (by linarith)
    have hn3 : ‖w * (q1 : ℂ)‖ ≤ e := by
      rw [norm_mul, f3, mul_comm]
      calc q1 * ‖w‖ ≤ q1 ^ (1 : ℝ) * q1 ^ (-η) := by rw [rpow_one]; gcongr
        _ = q1 ^ (1 - η) := by rw [← rpow_add hq0]; ring_nf
        _ ≤ e := f0 (by linarith)
    have hn4 : ‖(q1 : ℂ) / w‖ ≤ e := by
      rw [div_eq_mul_inv, norm_mul, f3]
      calc q1 * ‖w⁻¹‖ ≤ q1 ^ (1 : ℝ) * q1 ^ (-η) := by rw [rpow_one]; gcongr
        _ = q1 ^ (1 - η) := by rw [← rpow_add hq0]; ring_nf
        _ ≤ e := f0 (by linarith)
    set p1 := qPochhammer ((q1 : ℂ) ^ (1 / 3 : ℂ) * w) ↑q1
    set p2 := qPochhammer ((q1 : ℂ) / ((q1 : ℂ) ^ (1 / 3 : ℂ) * w)) ↑q1
    set p3 := qPochhammer (w * (q1 : ℂ)) ↑q1; set p4 := qPochhammer ((q1 : ℂ) / w) ↑q1
    obtain ⟨hb1, _⟩ := hpoch hn1; obtain ⟨hb2, _⟩ := hpoch hn2; obtain ⟨hb3, hl3⟩ := hpoch hn3
    obtain ⟨hb4, hl4⟩ := hpoch hn4; have f7 : ‖p2‖ ≤ 5 / 4 := by
      calc ‖p2‖ = ‖(p2 - 1) + 1‖ := by ring_nf
        _ ≤ ‖p2 - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
        _ ≤ 5 / 4 := by rw [norm_one]; linarith
    have f8 : ‖p4‖ ≤ 5 / 4 := by
      calc ‖p4‖ = ‖(p4 - 1) + 1‖ := by ring_nf
        _ ≤ ‖p4 - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
        _ ≤ 5 / 4 := by rw [norm_one]; linarith
    have h1w : 1 - w ≠ 0 := sub_ne_zero.mpr hw1.symm; have hqp : qPochhammer ↑q1 ↑q1 ≠ 0 := m8 f2
    have f9 : p3 ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) hl3)
    have j0 : p4 ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) hl4)
    have j1 : (1 - w) * (thetaQ ↑q1 ((q1 : ℂ) ^ (1 / 3 : ℂ) * w) / thetaQ ↑q1 w) - 1 =
        ((p1 - 1) * p2 + (p2 - 1) - ((p3 - 1) * p4 + (p4 - 1))) / (p3 * p4) := by
      unfold thetaQ; rw [m7 w f2]
      change (1 - w) * ((qPochhammer ↑q1 ↑q1 * p1 * p2) /
          (qPochhammer ↑q1 ↑q1 * ((1 - w) * p3) * p4)) - 1 = _
      field_simp; ring
    rw [j1, norm_div]; have j2 : (1 / 2 : ℝ) ≤ ‖p3 * p4‖ := by
      rw [norm_mul]
      calc (1 / 2 : ℝ) ≤ (3 / 4) * (3 / 4) := by norm_num
        _ ≤ ‖p3‖ * ‖p4‖ := mul_le_mul hl3 hl4 (by norm_num) (norm_nonneg p3)
    have j3 : ‖(p1 - 1) * p2 + (p2 - 1) - ((p3 - 1) * p4 + (p4 - 1))‖ ≤ 20 * e := by
      have ha : ‖(p1 - 1) * p2‖ ≤ 5 * e := by
        rw [norm_mul]
        calc ‖p1 - 1‖ * ‖p2‖ ≤ (4 * e) * (5 / 4) :=
              mul_le_mul hb1 f7 (norm_nonneg _) (by positivity)
          _ = 5 * e := by ring
      have hb : ‖(p3 - 1) * p4‖ ≤ 5 * e := by
        rw [norm_mul]
        calc ‖p3 - 1‖ * ‖p4‖ ≤ (4 * e) * (5 / 4) :=
              mul_le_mul hb3 f8 (norm_nonneg _) (by positivity)
          _ = 5 * e := by ring
      have hs1 := norm_sub_le ((p1 - 1) * p2 + (p2 - 1)) ((p3 - 1) * p4 + (p4 - 1))
      have hs2 := norm_add_le ((p1 - 1) * p2) (p2 - 1)
      have hs3 := norm_add_le ((p3 - 1) * p4) (p4 - 1); linarith
    calc _ ≤ (20 * e) / (1 / 2) := div_le_div₀ (by positivity) j3 (by norm_num) j2
      _ = 40 * e := by ring
  set A := (1 - u) * (thetaQ ↑q1 ((q1 : ℂ) ^ (1 / 3 : ℂ) * u) / thetaQ ↑q1 u)
  set B := (1 - v) * (thetaQ ↑q1 ((q1 : ℂ) ^ (1 / 3 : ℂ) * v) / thetaQ ↑q1 v)
  have hA : ‖A - 1‖ ≤ 40 * e := f5 hu0 hu1 hu hui; have hB : ‖B - 1‖ ≤ 40 * e := f5 hv0 hv1 hv hvi
  have hBu : ‖B‖ ≤ 2 := by
    calc ‖B‖ = ‖(B - 1) + 1‖ := by ring_nf
      _ ≤ ‖B - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
      _ ≤ 2 := by rw [norm_one]; linarith
  have hid : A * B - 1 = (A - 1) * B + (B - 1) := by ring
  rw [hid]; have hp : ‖(A - 1) * B‖ ≤ 80 * e := by
    rw [norm_mul]
    calc ‖A - 1‖ * ‖B‖ ≤ (40 * e) * 2 := mul_le_mul hA hBu (norm_nonneg _) (by positivity)
      _ = 80 * e := by ring
  linarith [norm_add_le ((A - 1) * B) (B - 1)]

open Complex in
open Real (log_rpow pi two_pi_pos) in
private theorem v8 {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {e : ℝ} (hη0 : 0 ≤ e) (hη1 : e < 1 / 3)
    (hsmall : (dualBase q) ^ (1 / 3 - e) ≤ 1 / 64)
    (x y z : ℂ) (hden : dualAsympDen (dualBase q) x y z ≠ 0)
    (hxy : |x.im - y.im| ≤ 2 * pi * e)
    (hyz : |y.im - z.im| ≤ 2 * pi * e)
    (hzx : |z.im - x.im| ≤ 2 * pi * e) :
    ‖(dualBase q : ℂ) ^ (2 / 9 : ℂ) * dualAsympDen (dualBase q) x y z * fClosedForm q x y z -
        exp (-(↑pi * I) / 3) * dualAsympNum (dualBase q) x y z‖ ≤
      128 * (‖exp x‖ * ((dualBase q) ^ ((x.im - 2 * y.im + z.im) / (6 * pi)) +
              (dualBase q) ^ ((x.im + y.im - 2 * z.im) / (6 * pi))) +
          ‖exp y‖ * ((dualBase q) ^ ((y.im - 2 * z.im + x.im) / (6 * pi)) +
              (dualBase q) ^ ((y.im + z.im - 2 * x.im) / (6 * pi))) +
          ‖exp z‖ * ((dualBase q) ^ ((z.im - 2 * x.im + y.im) / (6 * pi)) +
              (dualBase q) ^ ((z.im + x.im - 2 * y.im) / (6 * pi)))) *
        (dualBase q) ^ (1 / 3 - e) := by
  set q1 : ℝ := dualBase q; have hq1_0 : 0 < q1 := g8 q; have hq1_1 : q1 < 1 := g9 hq0 hq1
  have f0 : dualBase q1 = q := k0 hq0 hq1
  have f1 : ∀ w : ℂ, ‖(q1 : ℂ) ^ (w / (2 * ↑pi * I))‖ = q1 ^ (w.im / (2 * pi)) := by
    intro w; rw [k3 hq1_0]; congr 1
    have f2 : w / (2 * ↑pi * I) = -(w * I) * ((1 / (2 * pi) : ℝ) : ℂ) := by
      have hpi : (pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero; have hI : I ≠ 0 := I_ne_zero
      push_cast; field_simp; ring_nf; simp only [I_sq]; ring
    rw [f2]; simp [div_eq_mul_inv]
  have f3 : ∀ w : ℂ, ‖(q1 : ℂ) ^ (w / (6 * ↑pi * I))‖ = q1 ^ (w.im / (6 * pi)) := by
    intro w; rw [show w / (6 * ↑pi * I) = (w / 3) / (2 * ↑pi * I) by ring, f1]; congr 1
    have him : (w / 3).im = w.im / 3 := by
      rw [show w / 3 = ((1 / 3 : ℝ) : ℂ) * w by push_cast; ring]; simp; ring
    rw [him]; ring
  have hcpow_inv : ∀ a b : ℂ, ((q1 : ℂ) ^ ((a - b) / (2 * ↑pi * I)))⁻¹ =
        (q1 : ℂ) ^ ((b - a) / (2 * ↑pi * I)) := by
    intro a b; rw [k2 hq1_0, k2 hq1_0, ← exp_neg]; congr 1; ring
  have f4 : ∀ {a b : ℂ}, |a.im - b.im| ≤ 2 * pi * e →
      ‖(q1 : ℂ) ^ ((a - b) / (2 * ↑pi * I))‖ ≤ q1 ^ (-e) := by
    intro a b hab; rw [f1, sub_im]; refine Real.rpow_le_rpow_of_exponent_ge hq1_0 hq1_1.le ?_
    rw [le_div_iff₀ two_pi_pos]; linarith [(abs_le.mp hab).1]
  unfold dualAsympDen at hden; have f5 := left_ne_zero_of_mul (left_ne_zero_of_mul hden)
  have f6 := right_ne_zero_of_mul (left_ne_zero_of_mul hden); have f7 := right_ne_zero_of_mul hden
  have f8 : ∀ {a b : ℂ}, 1 - (q1 : ℂ) ^ ((a - b) / (2 * ↑pi * I)) ≠ 0 →
      (q1 : ℂ) ^ ((a - b) / (2 * ↑pi * I)) ≠ 1 ∧ (q1 : ℂ) ^ ((b - a) / (2 * ↑pi * I)) ≠ 1 := by
    intro a b h
    have h1 : (q1 : ℂ) ^ ((a - b) / (2 * ↑pi * I)) ≠ 1 := fun he => h (sub_eq_zero.mpr he.symm)
    exact ⟨h1, fun he => h1 (by rw [← hcpow_inv b a, he, inv_one])⟩
  have f9 : ∀ {a b : ℂ}, |a.im - b.im| ≤ 2 * pi * e → (q1 : ℂ) ^ ((a - b) / (2 * ↑pi * I)) ≠ 1 →
      thetaQ ↑q (exp (a - b)) ≠ 0 := by
    intro a b hab hne1 h0; rw [← f0] at h0; obtain ⟨m, n, hmn⟩ := (q8 hq1_0 hq1_1 (a - b)).mp h0
    have j0 : (q1 : ℂ) ^ ((a - b) / (2 * ↑pi * I)) = (q1 : ℂ) ^ n := by
      rw [hmn]
      have hsp : ((m : ℂ) * (g3 q1 : ℂ) + (n : ℂ) * (2 * ↑pi * I)) / (2 * ↑pi * I) =
          (m : ℂ) * ((g3 q1 : ℂ) / (2 * ↑pi * I)) + (n : ℂ) := by
        have hpi : (pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero; have hI : I ≠ 0 := I_ne_zero
        field_simp
      rw [hsp, k4 hq1_0]; have hm1 : (q1 : ℂ) ^ ((m : ℂ) * ((g3 q1 : ℂ) / (2 * ↑pi * I))) = 1 := by
        have h1 := k5 hq1_0 hq1_1 0; simp only [zero_add, zero_div, cpow_zero] at h1
        rw [k2 hq1_0, mul_assoc, exp_int_mul, ← k2 hq1_0, h1, one_zpow]
      rw [hm1, one_mul, cpow_intCast]
    by_cases hn0 : n = 0
    · rw [hn0, zpow_zero] at j0; exact hne1 j0
    · have j1 := congr_arg norm j0
      rw [f1, sub_im, norm_zpow, norm_real, Real.norm_of_nonneg hq1_0.le, ← Real.rpow_intCast] at j1
      have j2 : (a.im - b.im) / (2 * pi) = (n : ℝ) := by
        have hl := congr_arg Real.log j1; rw [log_rpow hq1_0, log_rpow hq1_0] at hl
        exact mul_right_cancel₀ (Real.log_neg hq1_0 hq1_1).ne hl
      have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn0
      have h2 : |(a.im - b.im) / (2 * pi)| ≤ e := by
        rw [abs_div, abs_of_pos two_pi_pos, div_le_iff₀ two_pi_pos]; linarith [hab]
      rw [j2] at h2; linarith
  have j3 := f9 (by rwa [abs_sub_comm]) (f8 f5).2; have j4 := f9 hzx (f8 f6).1
  have j5 := f9 (by rwa [abs_sub_comm]) (f8 f7).2
  rw [fClosedForm_modular_duality hq0 hq1 x y z j3 j4 j5]; unfold fDualModularForm
  have j6 : (q1 : ℂ) ^ (2 / 9 : ℂ) * (q1 : ℂ) ^ (-2 / 9 : ℂ) = 1 := by rw [← k4 hq1_0]; norm_num
  have j7 : ∀ {a b c : ℂ}, |b.im - a.im| ≤ 2 * pi * e → |c.im - a.im| ≤ 2 * pi * e →
      (q1 : ℂ) ^ ((b - a) / (2 * ↑pi * I)) ≠ 1 →
      (q1 : ℂ) ^ ((c - a) / (2 * ↑pi * I)) ≠ 1 →
      ‖(1 - (q1 : ℂ) ^ ((b - a) / (2 * ↑pi * I))) * (1 - (q1 : ℂ) ^ ((c - a) / (2 * ↑pi * I))) *
          ((thetaQ ↑q1 ((q1 : ℂ) ^ ((1 / 3 : ℂ) + (b - a) / (2 * ↑pi * I))) * thetaQ ↑q1
              ((q1 : ℂ) ^ ((1 / 3 : ℂ) + (c - a) / (2 * ↑pi * I)))) /
          (thetaQ ↑q1 ((q1 : ℂ) ^ ((b - a) / (2 * ↑pi * I))) *
            thetaQ ↑q1 ((q1 : ℂ) ^ ((c - a) / (2 * ↑pi * I))))) - 1‖ ≤
        128 * q1 ^ (1 / 3 - e) := by
    intro a b c hba hca hne1 hne2
    rw [k4 hq1_0 (1 / 3 : ℂ) ((b - a) / (2 * ↑pi * I)),
      k4 hq1_0 (1 / 3 : ℂ) ((c - a) / (2 * ↑pi * I))]
    have h := v7 hq1_0 hq1_1 hη0 hη1 hsmall (by rw [k2 hq1_0]; exact exp_ne_zero _)
      (by rw [k2 hq1_0]; exact exp_ne_zero _) hne1 hne2
      (f4 hba) (by rw [hcpow_inv]; exact f4 (by rwa [abs_sub_comm]))
      (f4 hca) (by rw [hcpow_inv]; exact f4 (by rwa [abs_sub_comm]))
    exact (le_of_eq (by congr 1; ring)).trans h
  have j8 : ∀ (a b c : ℂ), (1 - (q1 : ℂ) ^ ((a - b) / (2 * ↑pi * I))) *
          (1 - (q1 : ℂ) ^ ((c - a) / (2 * ↑pi * I))) *
          (1 - (q1 : ℂ) ^ ((b - c) / (2 * ↑pi * I))) *
          ((q1 : ℂ) ^ ((b + c - 2 * a) / (6 * ↑pi * I))) =
        (1 - (q1 : ℂ) ^ ((b - a) / (2 * ↑pi * I))) * (1 - (q1 : ℂ) ^ ((c - a) / (2 * ↑pi * I))) *
          ((q1 : ℂ) ^ ((a + b - 2 * c) / (6 * ↑pi * I)) -
            (q1 : ℂ) ^ ((a - 2 * b + c) / (6 * ↑pi * I))) := by
    intro a b c
    have j9 : 1 - (q1 : ℂ) ^ ((a - b) / (2 * ↑pi * I)) = -(q1 : ℂ) ^ ((a - b) / (2 * ↑pi * I)) *
          (1 - (q1 : ℂ) ^ ((b - a) / (2 * ↑pi * I))) := by
      rw [neg_mul, mul_sub, mul_one, ← k4 hq1_0, show (a - b) / (2 * ↑pi * I) +
          (b - a) / (2 * ↑pi * I) = 0 by ring, cpow_zero]; ring
    have hp1 : (q1 : ℂ) ^ ((a - b) / (2 * ↑pi * I)) * (q1 : ℂ) ^ ((b + c - 2 * a) / (6 * ↑pi * I)) =
        (q1 : ℂ) ^ ((a - 2 * b + c) / (6 * ↑pi * I)) := by
      rw [← k4 hq1_0]; congr 1; ring
    have hp2 : (q1 : ℂ) ^ ((b - c) / (2 * ↑pi * I)) * (q1 : ℂ) ^ ((a - 2 * b + c) / (6 * ↑pi * I)) =
        (q1 : ℂ) ^ ((a + b - 2 * c) / (6 * ↑pi * I)) := by
      rw [← k4 hq1_0]; congr 1; ring
    rw [j9]
    calc _ = (1 - (q1 : ℂ) ^ ((b - a) / (2 * ↑pi * I))) *
          (1 - (q1 : ℂ) ^ ((c - a) / (2 * ↑pi * I))) *
          ((q1 : ℂ) ^ ((b - c) / (2 * ↑pi * I)) * ((q1 : ℂ) ^ ((a - b) / (2 * ↑pi * I)) *
                (q1 : ℂ) ^ ((b + c - 2 * a) / (6 * ↑pi * I))) -
            (q1 : ℂ) ^ ((a - b) / (2 * ↑pi * I)) *
              (q1 : ℂ) ^ ((b + c - 2 * a) / (6 * ↑pi * I))) := by ring
      _ = _ := by rw [hp1, hp2]
  set Px : ℂ := (1 - (q1 : ℂ) ^ ((y - x) / (2 * ↑pi * I))) *
    (1 - (q1 : ℂ) ^ ((z - x) / (2 * ↑pi * I))) *
    ((thetaQ ↑q1 ((q1 : ℂ) ^ ((1 / 3 : ℂ) + (y - x) / (2 * ↑pi * I))) *
      thetaQ ↑q1 ((q1 : ℂ) ^ ((1 / 3 : ℂ) + (z - x) / (2 * ↑pi * I)))) /
    (thetaQ ↑q1 ((q1 : ℂ) ^ ((y - x) / (2 * ↑pi * I))) *
      thetaQ ↑q1 ((q1 : ℂ) ^ ((z - x) / (2 * ↑pi * I)))))
  set Py : ℂ := (1 - (q1 : ℂ) ^ ((z - y) / (2 * ↑pi * I))) *
    (1 - (q1 : ℂ) ^ ((x - y) / (2 * ↑pi * I))) *
    ((thetaQ ↑q1 ((q1 : ℂ) ^ ((1 / 3 : ℂ) + (z - y) / (2 * ↑pi * I))) *
      thetaQ ↑q1 ((q1 : ℂ) ^ ((1 / 3 : ℂ) + (x - y) / (2 * ↑pi * I)))) /
    (thetaQ ↑q1 ((q1 : ℂ) ^ ((z - y) / (2 * ↑pi * I))) *
      thetaQ ↑q1 ((q1 : ℂ) ^ ((x - y) / (2 * ↑pi * I)))))
  set Pz : ℂ := (1 - (q1 : ℂ) ^ ((x - z) / (2 * ↑pi * I))) *
    (1 - (q1 : ℂ) ^ ((y - z) / (2 * ↑pi * I))) *
    ((thetaQ ↑q1 ((q1 : ℂ) ^ ((1 / 3 : ℂ) + (x - z) / (2 * ↑pi * I))) *
      thetaQ ↑q1 ((q1 : ℂ) ^ ((1 / 3 : ℂ) + (y - z) / (2 * ↑pi * I)))) /
    (thetaQ ↑q1 ((q1 : ℂ) ^ ((x - z) / (2 * ↑pi * I))) *
      thetaQ ↑q1 ((q1 : ℂ) ^ ((y - z) / (2 * ↑pi * I)))))
  set Wx : ℂ := (q1 : ℂ) ^ ((x + y - 2 * z) / (6 * ↑pi * I)) -
    (q1 : ℂ) ^ ((x - 2 * y + z) / (6 * ↑pi * I))
  set Wy : ℂ := (q1 : ℂ) ^ ((y + z - 2 * x) / (6 * ↑pi * I)) -
    (q1 : ℂ) ^ ((y - 2 * z + x) / (6 * ↑pi * I))
  set Wz : ℂ := (q1 : ℂ) ^ ((z + x - 2 * y) / (6 * ↑pi * I)) -
    (q1 : ℂ) ^ ((z - 2 * x + y) / (6 * ↑pi * I))
  have l0 : exp (2 * ↑pi * I / 3) = -exp (-(↑pi * I) / 3) := by
    rw [show 2 * ↑pi * I / 3 = -(↑pi * I) / 3 + ↑pi * I by ring,
      exp_add, Complex.exp_pi_mul_I]; ring
  have ht1 : dualAsympDen q1 x y z * (q1 : ℂ) ^ ((y + z - 2 * x) / (6 * ↑pi * I)) =
      (1 - (q1 : ℂ) ^ ((y - x) / (2 * ↑pi * I))) *
        (1 - (q1 : ℂ) ^ ((z - x) / (2 * ↑pi * I))) * Wx := j8 x y z
  have ht2 : dualAsympDen q1 x y z * (q1 : ℂ) ^ ((z + x - 2 * y) / (6 * ↑pi * I)) =
      (1 - (q1 : ℂ) ^ ((z - y) / (2 * ↑pi * I))) *
        (1 - (q1 : ℂ) ^ ((x - y) / (2 * ↑pi * I))) * Wy := by
    rw [show dualAsympDen q1 x y z = (1 - (q1 : ℂ) ^ ((y - z) / (2 * ↑pi * I))) *
        (1 - (q1 : ℂ) ^ ((x - y) / (2 * ↑pi * I))) *
        (1 - (q1 : ℂ) ^ ((z - x) / (2 * ↑pi * I))) by
      unfold dualAsympDen; ring]
    exact j8 y z x
  have ht3 : dualAsympDen q1 x y z * (q1 : ℂ) ^ ((x + y - 2 * z) / (6 * ↑pi * I)) =
      (1 - (q1 : ℂ) ^ ((x - z) / (2 * ↑pi * I))) *
        (1 - (q1 : ℂ) ^ ((y - z) / (2 * ↑pi * I))) * Wz := by
    rw [show dualAsympDen q1 x y z = (1 - (q1 : ℂ) ^ ((z - x) / (2 * ↑pi * I))) *
        (1 - (q1 : ℂ) ^ ((y - z) / (2 * ↑pi * I))) *
        (1 - (q1 : ℂ) ^ ((x - y) / (2 * ↑pi * I))) by
      unfold dualAsympDen; ring]
    exact j8 z x y
  have l1 : -(exp x * Wx + exp y * Wy + exp z * Wz) = dualAsympNum q1 x y z := by
    simp only [Wx, Wy, Wz, dualAsympNum]
    rw [show (y + z - 2 * x) / (6 * ↑pi * I) = (-2 * x + y + z) / (6 * ↑pi * I) by ring,
      show (z - 2 * x + y) / (6 * ↑pi * I) = (-2 * x + y + z) / (6 * ↑pi * I) by ring,
      show (z + x - 2 * y) / (6 * ↑pi * I) = (x - 2 * y + z) / (6 * ↑pi * I) by ring,
      show (y - 2 * z + x) / (6 * ↑pi * I) = (x + y - 2 * z) / (6 * ↑pi * I) by ring]
    ring
  have l2 : ∀ (d p29 p29' ph ex qx n1 d1 ey qy n2 d2 ez qz n3 d3 : ℂ),
      p29 * d * (ph * p29' * (ex * qx * n1 / d1 + ey * qy * n2 / d2 + ez * qz * n3 / d3)) =
        (p29 * p29') * ph * (ex * (d * qx) * (n1 / d1) + ey * (d * qy) * (n2 / d2) +
            ez * (d * qz) * (n3 / d3)) := by intros; ring
  rw [l2, j6, one_mul, l0, ← l1, ht1, ht2, ht3, show -exp (-(↑pi * I) / 3) *
        (exp x * ((1 - (q1 : ℂ) ^ ((y - x) / (2 * ↑pi * I))) *
            (1 - (q1 : ℂ) ^ ((z - x) / (2 * ↑pi * I))) * Wx) *
          (thetaQ ↑q1 ((q1 : ℂ) ^ ((1 / 3 : ℂ) + (y - x) / (2 * ↑pi * I))) *
            thetaQ ↑q1 ((q1 : ℂ) ^ ((1 / 3 : ℂ) + (z - x) / (2 * ↑pi * I))) /
            (thetaQ ↑q1 ((q1 : ℂ) ^ ((y - x) / (2 * ↑pi * I))) *
              thetaQ ↑q1 ((q1 : ℂ) ^ ((z - x) / (2 * ↑pi * I))))) +
        exp y * ((1 - (q1 : ℂ) ^ ((z - y) / (2 * ↑pi * I))) *
            (1 - (q1 : ℂ) ^ ((x - y) / (2 * ↑pi * I))) * Wy) *
          (thetaQ ↑q1 ((q1 : ℂ) ^ ((1 / 3 : ℂ) + (z - y) / (2 * ↑pi * I))) *
            thetaQ ↑q1 ((q1 : ℂ) ^ ((1 / 3 : ℂ) + (x - y) / (2 * ↑pi * I))) /
            (thetaQ ↑q1 ((q1 : ℂ) ^ ((z - y) / (2 * ↑pi * I))) *
              thetaQ ↑q1 ((q1 : ℂ) ^ ((x - y) / (2 * ↑pi * I))))) +
        exp z * ((1 - (q1 : ℂ) ^ ((x - z) / (2 * ↑pi * I))) *
            (1 - (q1 : ℂ) ^ ((y - z) / (2 * ↑pi * I))) * Wz) *
          (thetaQ ↑q1 ((q1 : ℂ) ^ ((1 / 3 : ℂ) + (x - z) / (2 * ↑pi * I))) *
            thetaQ ↑q1 ((q1 : ℂ) ^ ((1 / 3 : ℂ) + (y - z) / (2 * ↑pi * I))) /
            (thetaQ ↑q1 ((q1 : ℂ) ^ ((x - z) / (2 * ↑pi * I))) *
              thetaQ ↑q1 ((q1 : ℂ) ^ ((y - z) / (2 * ↑pi * I)))))) -
      exp (-(↑pi * I) / 3) * -(exp x * Wx + exp y * Wy + exp z * Wz) =
      -exp (-(↑pi * I) / 3) * (exp x * Wx * (Px - 1) + exp y * Wy * (Py - 1) +
          exp z * Wz * (Pz - 1)) by simp only [Px, Py, Pz]; ring,
    norm_mul, norm_neg,
    show ‖exp (-(↑pi * I) / 3)‖ = 1 by
      rw [show -(↑pi * I) / 3 =
        ((-pi / 3 : ℝ) : ℂ) * I by push_cast; ring, Complex.norm_exp_ofReal_mul_I],
    one_mul]
  have hPx := j7 (by rwa [abs_sub_comm]) hzx (f8 f5).2 (f8 f6).1
  have hPy := j7 (by rwa [abs_sub_comm]) hxy (f8 f7).2 (f8 f5).1
  have hPz := j7 (by rwa [abs_sub_comm]) hyz (f8 f6).2 (f8 f7).1
  have hW : ∀ (a b c : ℂ), ‖(q1 : ℂ) ^ ((a + b - 2 * c) / (6 * ↑pi * I)) -
          (q1 : ℂ) ^ ((a - 2 * b + c) / (6 * ↑pi * I))‖ ≤
        q1 ^ ((a.im - 2 * b.im + c.im) / (6 * pi)) +
          q1 ^ ((a.im + b.im - 2 * c.im) / (6 * pi)) := fun a b c => by
    refine (norm_sub_le _ _).trans_eq ?_
    rw [f3, f3, add_comm]; simp only [add_im, sub_im, mul_im, re_ofNat, im_ofNat]; ring_nf
  have htx : ‖exp x * Wx * (Px - 1)‖ ≤ ‖exp x‖ * (q1 ^ ((x.im - 2 * y.im + z.im) / (6 * pi)) +
        q1 ^ ((x.im + y.im - 2 * z.im) / (6 * pi))) * (128 * q1 ^ (1 / 3 - e)) := by
    rw [norm_mul, norm_mul]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hW x y z) (norm_nonneg _)) hPx
      (norm_nonneg _) (by positivity)
  have hty : ‖exp y * Wy * (Py - 1)‖ ≤ ‖exp y‖ * (q1 ^ ((y.im - 2 * z.im + x.im) / (6 * pi)) +
        q1 ^ ((y.im + z.im - 2 * x.im) / (6 * pi))) * (128 * q1 ^ (1 / 3 - e)) := by
    rw [norm_mul, norm_mul]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hW y z x) (norm_nonneg _)) hPy
      (norm_nonneg _) (by positivity)
  have htz : ‖exp z * Wz * (Pz - 1)‖ ≤ ‖exp z‖ * (q1 ^ ((z.im - 2 * x.im + y.im) / (6 * pi)) +
        q1 ^ ((z.im + x.im - 2 * y.im) / (6 * pi))) * (128 * q1 ^ (1 / 3 - e)) := by
    rw [norm_mul, norm_mul]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hW z x y) (norm_nonneg _)) hPz
      (norm_nonneg _) (by positivity)
  have l3 : 128 * (‖exp x‖ * (q1 ^ ((x.im - 2 * y.im + z.im) / (6 * pi))
    + q1 ^ ((x.im + y.im - 2 * z.im) / (6 * pi)))
      + ‖exp y‖ * (q1 ^ ((y.im - 2 * z.im + x.im) / (6 * pi)) + q1 ^ ((y.im
        + z.im - 2 * x.im) / (6 * pi))) + ‖exp z‖ * (q1 ^ ((z.im - 2 * x.im
          + y.im) / (6 * pi)) + q1 ^ ((z.im
            + x.im - 2 * y.im) / (6 * pi)))) * q1 ^ (1 / 3 - e) = ‖exp x‖ * (q1 ^
              ((x.im - 2 * y.im + z.im) / (6 * pi)) + q1 ^ ((x.im
                + y.im - 2 * z.im) / (6 * pi))) * (128 * q1 ^ (1 / 3 - e))
                  + ‖exp y‖ * (q1 ^ ((y.im - 2 * z.im + x.im) / (6 * pi)) + q1 ^ ((y.im
                      + z.im - 2 * x.im) / (6 * pi))) * (128 * q1 ^ (1 / 3 - e))
                        + ‖exp z‖ * (q1 ^ ((z.im - 2 * x.im + y.im) / (6 * pi)) + q1 ^ ((z.im
                            + x.im - 2 * y.im) / (6 * pi))) * (128 * q1 ^ (1 / 3 - e)) := by ring
  rw [l3]
  linarith [norm_add_le (exp x * Wx * (Px - 1) + exp y * Wy * (Py - 1)) (exp z * Wz * (Pz - 1)),
    norm_add_le (exp x * Wx * (Px - 1)) (exp y * Wy * (Py - 1))]

open Complex Filter in
/-- Property (4a): uniform cleared-denominator `q -> 1^-` (`q_1 = dualBase q -> 0^+`) asymptotic
for arbitrary real arguments `x, y, z in R`, with sharp relative error `O(q_1 ^ (1 / 3))`. -/
theorem fClosedForm_dual_asymptotic_real (x y z : ℝ) :
    ∃ C δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ q : ℝ, δ < q → q < 1 →
      dualAsympDen (dualBase q) (x : ℂ) (y : ℂ) (z : ℂ) ≠ 0 →
      ‖(dualBase q : ℂ) ^ (2 / 9 : ℂ) *
            dualAsympDen (dualBase q) (x : ℂ) (y : ℂ) (z : ℂ) *
            fClosedForm q (x : ℂ) (y : ℂ) (z : ℂ) -
          Complex.exp (-((Real.pi : ℂ) * Complex.I) / 3) *
            dualAsympNum (dualBase q) (x : ℂ) (y : ℂ) (z : ℂ)‖ ≤
        C * (dualBase q) ^ (1 / 3 : ℝ) := by
  have f0 : Tendsto (fun q : ℝ => (dualBase q) ^ (1 / 3 : ℝ))
      (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
    simpa using k1.rpow_const (Or.inr (by norm_num : (0 : ℝ) ≤ 1 / 3))
  have hev : ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1), (dualBase q) ^ (1 / 3 : ℝ) < 1 / 64 :=
    f0.eventually (gt_mem_nhds (by norm_num))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.mp hev; set δ : ℝ := max (1 / 2) (1 - r / 2)
  refine ⟨256 * (‖exp (x : ℂ)‖ + ‖exp (y : ℂ)‖ + ‖exp (z : ℂ)‖),
    δ, lt_of_lt_of_le (by norm_num) (le_max_left _ _),
    max_lt (by norm_num) (by linarith), fun q hδq hq1 hden => ?_⟩
  have hq0 : 0 < q := lt_of_lt_of_le (by norm_num) ((le_max_left _ _).trans hδq.le)
  have f1 : dist q 1 < r := by
    rw [Real.dist_eq, abs_of_neg (by linarith)]
    linarith [(le_max_right (1 / 2) (1 - r / 2)).trans_lt hδq]
  have hsm : (dualBase q) ^ (1 / 3 - (0 : ℝ)) ≤ 1 / 64 := by
    rw [sub_zero]; exact (hball ⟨f1, hq1⟩).le
  have hb := v8 hq0 hq1 le_rfl (by norm_num) hsm (x : ℂ) (y : ℂ) (z : ℂ)
    hden (by simp) (by simp) (by simp)
  simp only [ofReal_im, mul_zero, sub_zero, add_zero, zero_div, Real.rpow_zero] at hb; linarith

open Complex in
open Real (pi) in
private theorem v9 {q1 : ℝ} (hq : 0 < q1) (x y z : ℂ) :
    dualAsympLeading q1 y x z = dualAsympLeading q1 x y z ∧
      dualAsympLeading q1 x z y = dualAsympLeading q1 x y z := by
  have f0 : dualAsympNum q1 y x z = -dualAsympNum q1 x y z := by
    unfold dualAsympNum
    rw [show (-2 * y + x + z) / (6 * ↑pi * I) = (x - 2 * y + z) / (6 * ↑pi * I) by ring,
      show (y - 2 * x + z) / (6 * ↑pi * I) = (-2 * x + y + z) / (6 * ↑pi * I) by ring,
      show (y + x - 2 * z) / (6 * ↑pi * I) = (x + y - 2 * z) / (6 * ↑pi * I) by ring]; ring
  have f1 : dualAsympNum q1 x z y = -dualAsympNum q1 x y z := by
    unfold dualAsympNum
    rw [show (-2 * x + z + y) / (6 * ↑pi * I) = (-2 * x + y + z) / (6 * ↑pi * I) by ring,
      show (x - 2 * z + y) / (6 * ↑pi * I) = (x + y - 2 * z) / (6 * ↑pi * I) by ring,
      show (x + z - 2 * y) / (6 * ↑pi * I) = (x - 2 * y + z) / (6 * ↑pi * I) by ring]; ring
  have f2 : ∀ a b : ℂ, 1 - (q1 : ℂ) ^ ((b - a) / (2 * ↑pi * I)) =
        -(q1 : ℂ) ^ ((b - a) / (2 * ↑pi * I)) *
          (1 - (q1 : ℂ) ^ ((a - b) / (2 * ↑pi * I))) := fun a b => by
    rw [neg_mul, mul_sub, mul_one, ← k4 hq, show (b - a) / (2 * ↑pi * I) +
        (a - b) / (2 * ↑pi * I) = 0 by ring, cpow_zero]; ring
  have f3 : ∀ a b c : ℂ, (q1 : ℂ) ^ ((a - b) / (2 * ↑pi * I)) *
        (q1 : ℂ) ^ ((b - c) / (2 * ↑pi * I)) *
        (q1 : ℂ) ^ ((c - a) / (2 * ↑pi * I)) = 1 := fun a b c => by
    rw [← k4 hq, ← k4 hq, show (a - b) / (2 * ↑pi * I) + (b - c) / (2 * ↑pi * I) +
        (c - a) / (2 * ↑pi * I) = 0 by ring, cpow_zero]
  have f4 : dualAsympDen q1 y x z = -dualAsympDen q1 x y z := by
    unfold dualAsympDen; rw [f2 x y, f2 y z, f2 z x]
    linear_combination -((1 - (q1 : ℂ) ^ ((x - y) / (2 * ↑pi * I))) *
      (1 - (q1 : ℂ) ^ ((z - x) / (2 * ↑pi * I))) *
      (1 - (q1 : ℂ) ^ ((y - z) / (2 * ↑pi * I)))) * f3 y x z
  have f5 : dualAsympDen q1 x z y = -dualAsympDen q1 x y z := by
    unfold dualAsympDen; rw [f2 z x, f2 x y, f2 y z]
    linear_combination -((1 - (q1 : ℂ) ^ ((x - y) / (2 * ↑pi * I))) *
      (1 - (q1 : ℂ) ^ ((z - x) / (2 * ↑pi * I))) *
      (1 - (q1 : ℂ) ^ ((y - z) / (2 * ↑pi * I)))) * f3 x z y
  exact ⟨by unfold dualAsympLeading; rw [f0, f4, neg_div_neg_eq],
    by unfold dualAsympLeading; rw [f1, f5, neg_div_neg_eq]⟩

open Complex Filter in
open Real (rpow_add two_pi_pos) in
private theorem w0 {x y z : ℂ}
    (hzy : z.im < y.im) (hyx : y.im < x.im) (hxz : x.im - z.im < 2 * Real.pi / 3) :
    ∃ C d : ℝ, 0 < d ∧ d < 1 ∧ ∀ q : ℝ, d < q → q < 1 → dualAsympDen (dualBase q) x y z ≠ 0 ∧
      dualAsympLeading (dualBase q) x y z ≠ 0 ∧
      ‖fClosedForm q x y z - dualAsympLeading (dualBase q) x y z‖ ≤
        C * ‖dualAsympLeading (dualBase q) x y z‖ *
          (dualBase q) ^ (1 / 3 - (x.im - z.im) / (2 * Real.pi)) := by
  set M : ℝ := x.im - z.im; set e : ℝ := M / (2 * Real.pi)
  have hM0 : 0 < M := by simp only [M]; linarith
  have hη0 : 0 < e := div_pos hM0 two_pi_pos; have hη1 : e < 1 / 3 := by
    rw [show e = M / (2 * Real.pi) from rfl, div_lt_iff₀ two_pi_pos]; linarith
  have f0 : exp z - exp y ≠ 0 := by
    intro h0; obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.mp (sub_eq_zero.mp h0)
    have f1 := congr_arg Complex.im hn
    simp only [add_im, mul_im, intCast_im, intCast_re,
      ofReal_re, ofReal_im, I_im, I_re, mul_one, mul_zero,
      add_zero, zero_add] at f1
    have hdiff : y.im - z.im = -(n : ℝ) * (2 * Real.pi) := by simp at f1; linarith
    have f2 : 0 < y.im - z.im := by linarith
    have hlt : y.im - z.im < 2 * Real.pi := by linarith [Real.pi_pos]
    have f3 : n ≠ 0 := fun h => by simp [h] at hdiff; linarith
    have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs f3
    have h2 : 2 * Real.pi ≤ |y.im - z.im| := by
      rw [hdiff, abs_mul, abs_neg, abs_of_pos two_pi_pos]
      calc 2 * Real.pi = 1 * (2 * Real.pi) := (one_mul _).symm
        _ ≤ |(n : ℝ)| * (2 * Real.pi) := mul_le_mul_of_nonneg_right h1 two_pi_pos.le
    rw [abs_of_pos f2] at h2; linarith
  set d0 : ℝ := ‖exp z - exp y‖; have hd0 : 0 < d0 := norm_pos_iff.mpr f0
  set α1 : ℝ := (x.im - y.im) / (2 * Real.pi); set α2 : ℝ := (x.im - z.im) / (2 * Real.pi)
  have hα1 : 0 < α1 := div_pos (by linarith) two_pi_pos
  have hα2 : 0 < α2 := div_pos (by linarith) two_pi_pos
  have f4 : Tendsto (fun q : ℝ => (dualBase q) ^ (1 / 3 - e))
      (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
    rw [← Real.zero_rpow (by linarith : (1 / 3 - e : ℝ) ≠ 0)]
    exact k1.rpow_const (Or.inr (by linarith))
  have f5 : Tendsto (fun q : ℝ => (dualBase q) ^ α1) (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
    rw [← Real.zero_rpow hα1.ne']; exact k1.rpow_const (Or.inr hα1.le)
  have f6 : Tendsto (fun q : ℝ => (dualBase q) ^ α2) (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
    rw [← Real.zero_rpow hα2.ne']; exact k1.rpow_const (Or.inr hα2.le)
  set B1 : ℝ := ‖exp x - exp z‖ + 1; set B2 : ℝ := ‖exp y - exp x‖ + 1
  have hev : ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1), (dualBase q) ^ (1 / 3 - e) < 1 / 64 ∧
      (dualBase q) ^ α1 < d0 / (4 * B1) ∧
      (dualBase q) ^ α2 < d0 / (4 * B2) :=
    (f4.eventually (gt_mem_nhds (by norm_num))).and
      ((f5.eventually (gt_mem_nhds (by positivity))).and
        (f6.eventually (gt_mem_nhds (by positivity))))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.mp hev; set d : ℝ := max (1 / 2) (1 - r / 2)
  set C : ℝ := 512 * (‖exp x‖ + ‖exp y‖ + ‖exp z‖) / d0
  refine ⟨C, d, lt_of_lt_of_le (by norm_num) (le_max_left _ _),
    max_lt (by norm_num) (by linarith), fun q hδq hq1 => ?_⟩
  have f7 : 0 < q := lt_of_lt_of_le (by norm_num) ((le_max_left _ _).trans hδq.le)
  have hdist : dist q 1 < r := by
    rw [Real.dist_eq, abs_of_neg (by linarith)]
    linarith [(le_max_right (1 / 2) (1 - r / 2)).trans_lt hδq]
  obtain ⟨hsm, hb1, hb2⟩ := hball ⟨hdist, hq1⟩; set q1 : ℝ := dualBase q; have f8 : 0 < q1 := g8 q
  have f9 : q1 < 1 := g9 f7 hq1
  have j0 : ∀ (w : ℂ) (k : ℝ), 0 < k → ‖(q1 : ℂ) ^ (w / ((k : ℂ) * ↑Real.pi * I))‖ =
        q1 ^ (w.im / (k * Real.pi)) := by
    intro w k hk; rw [k3 f8]; congr 1
    have j1 : w / ((k : ℂ) * ↑Real.pi * I) = -(w * I) * ((1 / (k * Real.pi) : ℝ) : ℂ) := by
      have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
      have hk0 : (k : ℂ) ≠ 0 := ofReal_ne_zero.mpr hk.ne'; have hI : I ≠ 0 := I_ne_zero
      push_cast; field_simp; ring_nf; simp only [I_sq]; ring
    rw [j1]; simp only [ofReal_re, ofReal_im, neg_re, mul_re, I_re, I_im]; ring
  have j2 : ∀ {a b : ℂ}, a.im ≠ b.im → 1 - (q1 : ℂ) ^ ((a - b) / (2 * ↑Real.pi * I)) ≠ 0 := by
    intro a b hab h0; have h1 : ‖(q1 : ℂ) ^ ((a - b) / (((2 : ℝ) : ℂ) * ↑Real.pi * I))‖ = 1 := by
      simpa using congr_arg norm ((sub_eq_zero.mp h0).symm)
    rw [j0 (a - b) 2 two_pos, sub_im] at h1; have h0' : (a.im - b.im) / (2 * Real.pi) = 0 := by
        have hl := congr_arg Real.log h1; rw [Real.log_rpow f8, Real.log_one] at hl
        exact (mul_eq_zero.mp (by linarith [hl])).resolve_right (Real.log_neg f8 f9).ne
    exact hab (sub_eq_zero.mp ((div_eq_zero_iff.mp h0').resolve_right two_pi_pos.ne'))
  have j3 : dualAsympDen q1 x y z ≠ 0 :=
    mul_ne_zero (mul_ne_zero (j2 hyx.ne') (j2 (hzy.trans hyx).ne)) (j2 hzy.ne')
  set e1 : ℝ := (-2 * x.im + y.im + z.im) / (6 * Real.pi)
  set e2 : ℝ := (x.im - 2 * y.im + z.im) / (6 * Real.pi)
  set e3 : ℝ := (x.im + y.im - 2 * z.im) / (6 * Real.pi)
  have j4 : e2 = e1 + α1 := by simp only [e1, e2, α1]; field_simp; ring
  have j5 : e3 = e1 + α2 := by simp only [e1, e3, α2]; field_simp; ring
  have j6 : d0 / 2 * q1 ^ e1 ≤ ‖dualAsympNum q1 x y z‖ := by
    unfold dualAsympNum
    set t1 := (exp z - exp y) * (q1 : ℂ) ^ ((-2 * x + y + z) / (6 * ↑Real.pi * I))
    set t2 := (exp x - exp z) * (q1 : ℂ) ^ ((x - 2 * y + z) / (6 * ↑Real.pi * I))
    set t3 := (exp y - exp x) * (q1 : ℂ) ^ ((x + y - 2 * z) / (6 * ↑Real.pi * I))
    have ht1 : ‖t1‖ = d0 * q1 ^ e1 := by
      simp only [t1, norm_mul, d0]; have h := j0 (-2 * x + y + z) 6 (by norm_num)
      push_cast at h; rw [h]; congr 2; simp [e1]
    have ht2 : ‖t2‖ ≤ d0 / 4 * q1 ^ e1 := by
      simp only [t2, norm_mul]; have h := j0 (x - 2 * y + z) 6 (by norm_num)
      push_cast at h; rw [h, show (x - 2 * y + z).im / (6 * Real.pi) = e2 by simp [e2],
        j4, rpow_add f8]
      have hle : ‖exp x - exp z‖ * q1 ^ α1 ≤ d0 / 4 := by
        calc ‖exp x - exp z‖ * q1 ^ α1
            ≤ B1 * (d0 / (4 * B1)) :=
              mul_le_mul (by simp only [B1]; linarith) hb1.le (by positivity) (by positivity)
          _ = d0 / 4 := by
              have h1 : 0 < B1 := by positivity
              have h2 : 0 < B2 := by positivity
              field_simp
      calc ‖exp x - exp z‖ * (q1 ^ e1 * q1 ^ α1)
          = (‖exp x - exp z‖ * q1 ^ α1) * q1 ^ e1 := by ring
        _ ≤ d0 / 4 * q1 ^ e1 := mul_le_mul_of_nonneg_right hle (by positivity)
    have ht3 : ‖t3‖ ≤ d0 / 4 * q1 ^ e1 := by
      simp only [t3, norm_mul]; have h := j0 (x + y - 2 * z) 6 (by norm_num)
      push_cast at h; rw [h, show (x + y - 2 * z).im / (6 * Real.pi) = e3 by simp [e3],
        j5, rpow_add f8]
      have hle : ‖exp y - exp x‖ * q1 ^ α2 ≤ d0 / 4 := by
        calc ‖exp y - exp x‖ * q1 ^ α2
            ≤ B2 * (d0 / (4 * B2)) :=
              mul_le_mul (by simp only [B2]; linarith) hb2.le (by positivity) (by positivity)
          _ = d0 / 4 := by
              have h1 : 0 < B1 := by positivity
              have h2 : 0 < B2 := by positivity
              field_simp
      calc ‖exp y - exp x‖ * (q1 ^ e1 * q1 ^ α2)
          = (‖exp y - exp x‖ * q1 ^ α2) * q1 ^ e1 := by ring
        _ ≤ d0 / 4 * q1 ^ e1 := mul_le_mul_of_nonneg_right hle (by positivity)
    have h1 := norm_sub_norm_le t1 (-(t2 + t3)); simp only [sub_neg_eq_add, norm_neg] at h1
    rw [add_assoc]; linarith [norm_add_le t2 t3]
  have j7 : dualAsympNum q1 x y z ≠ 0 := norm_pos_iff.mp
    (lt_of_lt_of_le (mul_pos (half_pos hd0) (Real.rpow_pos_of_pos f8 e1)) j6)
  have j8 : (q1 : ℂ) ^ (2 / 9 : ℂ) ≠ 0 := by rw [k2 f8]; exact exp_ne_zero _
  have j9 : (q1 : ℂ) ^ (-2 / 9 : ℂ) ≠ 0 := by rw [k2 f8]; exact exp_ne_zero _
  have l0 : dualAsympLeading q1 x y z ≠ 0 :=
    mul_ne_zero (mul_ne_zero (exp_ne_zero _) j9) (div_ne_zero j7 j3)
  refine ⟨j3, l0, ?_⟩
  have h2πe : 2 * Real.pi * e = x.im - z.im := by simp only [e, M]; field_simp
  have hcl := v8 f7 hq1 hη0.le hη1 hsm.le x y z j3
    (by rw [h2πe, abs_of_pos (by linarith)]; linarith)
    (by rw [h2πe, abs_of_pos (by linarith)]; linarith)
    (by rw [h2πe, abs_of_neg (by linarith)]; linarith)
  have l1 : q1 ^ e2 ≤ q1 ^ e1 := Real.rpow_le_rpow_of_exponent_ge f8 f9.le (by linarith)
  have l2 : q1 ^ e3 ≤ q1 ^ e1 := Real.rpow_le_rpow_of_exponent_ge f8 f9.le (by linarith)
  have l3 : ‖(q1 : ℂ) ^ (2 / 9 : ℂ) * dualAsympDen q1 x y z * fClosedForm q x y z -
      exp (-(↑Real.pi * I) / 3) * dualAsympNum q1 x y z‖ ≤
      256 * (‖exp x‖ + ‖exp y‖ + ‖exp z‖) * q1 ^ e1 * q1 ^ (1 / 3 - e) := by
    refine hcl.trans ?_
    rw [show (x.im - 2 * y.im + z.im) / (6 * Real.pi) = e2 from rfl,
      show (x.im + y.im - 2 * z.im) / (6 * Real.pi) = e3 from rfl,
      show (y.im - 2 * z.im + x.im) / (6 * Real.pi) = e3 by simp only [e3]; ring,
      show (y.im + z.im - 2 * x.im) / (6 * Real.pi) = e1 by simp only [e1]; ring,
      show (z.im - 2 * x.im + y.im) / (6 * Real.pi) = e1 by simp only [e1]; ring,
      show (z.im + x.im - 2 * y.im) / (6 * Real.pi) = e2 by simp only [e2]; ring]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    linarith [mul_le_mul_of_nonneg_left (show q1 ^ e2 + q1 ^ e3 ≤ 2 * q1 ^ e1 by linarith)
        (norm_nonneg (exp x)),
      mul_le_mul_of_nonneg_left (show q1 ^ e3 + q1 ^ e1 ≤ 2 * q1 ^ e1 by linarith)
        (norm_nonneg (exp y)),
      mul_le_mul_of_nonneg_left (show q1 ^ e1 + q1 ^ e2 ≤ 2 * q1 ^ e1 by linarith)
        (norm_nonneg (exp z))]
  have l4 : (q1 : ℂ) ^ (2 / 9 : ℂ) * dualAsympDen q1 x y z * dualAsympLeading q1 x y z =
      exp (-(↑Real.pi * I) / 3) * dualAsympNum q1 x y z := by
    unfold dualAsympLeading; have h29 : (q1 : ℂ) ^ (2 / 9 : ℂ) * (q1 : ℂ) ^ (-2 / 9 : ℂ) = 1 := by
      rw [← k4 f8]; norm_num
    have hdd : dualAsympDen q1 x y z * (dualAsympNum q1 x y z / dualAsympDen q1 x y z) =
        dualAsympNum q1 x y z := mul_div_cancel₀ _ j3
    calc _ = exp (-(↑Real.pi * I) / 3) * ((q1 : ℂ) ^ (2 / 9 : ℂ) * (q1 : ℂ) ^ (-2 / 9 : ℂ)) *
          (dualAsympDen q1 x y z * (dualAsympNum q1 x y z / dualAsympDen q1 x y z)) := by ring
      _ = _ := by rw [h29, hdd]; ring
  have l5 : ‖(q1 : ℂ) ^ (2 / 9 : ℂ) * dualAsympDen q1 x y z‖ *
      ‖dualAsympLeading q1 x y z‖ = ‖dualAsympNum q1 x y z‖ := by
    rw [← norm_mul, l4, norm_mul, show ‖exp (-(↑Real.pi * I) / 3)‖ = 1 by
        rw [show -(↑Real.pi * I) / 3 = ((-Real.pi / 3 : ℝ) : ℂ) * I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I], one_mul]
  refine le_of_mul_le_mul_left ?_ (norm_pos_iff.mpr (mul_ne_zero j8 j3))
  rw [← norm_mul, mul_sub, l4]
  calc _ ≤ 256 * (‖exp x‖ + ‖exp y‖ + ‖exp z‖) * q1 ^ e1 * q1 ^ (1 / 3 - e) := l3
    _ = C * (d0 / 2 * q1 ^ e1) * q1 ^ (1 / 3 - e) := by simp only [C]; field_simp; ring
    _ ≤ C * ‖dualAsympNum q1 x y z‖ * q1 ^ (1 / 3 - e) := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left j6 (by positivity)) (by positivity)
    _ = ‖(q1 : ℂ) ^ (2 / 9 : ℂ) * dualAsympDen q1 x y z‖ *
          (C * ‖dualAsympLeading q1 x y z‖ * q1 ^ (1 / 3 - e)) := by
        rw [← l5]; ring

open Complex in
open Real (pi) in
/-- Property (4b): exact multiplicative `q -> 1^-` (`q_1 = dualBase q -> 0^+`) asymptotic for
complex arguments `x, y, z in C` with pairwise distinct imaginary parts in the strip
`M = max |x.im - y.im| (max |y.im - z.im| |z.im - x.im|) < 2 * pi / 3`, with sharp relative
error `O(q_1 ^ (1 / 3 - M / (2 * pi)))`. -/
theorem fClosedForm_dual_asymptotic_strip (x y z : ℂ)
    (hxy : x.im ≠ y.im) (hyz : y.im ≠ z.im) (hzx : z.im ≠ x.im)
    (hM : max |x.im - y.im| (max |y.im - z.im| |z.im - x.im|) < 2 * Real.pi / 3) :
    ∃ C δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ q : ℝ, δ < q → q < 1 →
      dualAsympDen (dualBase q) x y z ≠ 0 ∧
      dualAsympLeading (dualBase q) x y z ≠ 0 ∧
      ‖fClosedForm q x y z - dualAsympLeading (dualBase q) x y z‖ ≤
        C * ‖dualAsympLeading (dualBase q) x y z‖ *
          (dualBase q) ^
            (1 / 3 -
              max |x.im - y.im| (max |y.im - z.im| |z.im - x.im|) / (2 * Real.pi)) := by
  set M : ℝ := max |x.im - y.im| (max |y.im - z.im| |z.im - x.im|)
  have f0 : ∀ {a b c : ℂ}, c.im < b.im → b.im < a.im →
      max |a.im - b.im| (max |b.im - c.im| |c.im - a.im|) = a.im - c.im := by
    intro a b c hcb hba
    rw [abs_of_pos (by linarith), abs_of_pos (by linarith), abs_of_neg (by linarith), neg_sub]
    rw [max_eq_right (le_max_of_le_right (by linarith)), max_eq_right (by linarith)]
  have f1 : ∀ {q : ℝ}, 0 < q → q < 1 → dualAsympDen (dualBase q) x y z ≠ 0 := by
    intro q hq0 hq1; set q1 := dualBase q; have f2 : 0 < q1 := g8 q; have f3 : q1 < 1 := g9 hq0 hq1
    have hf : ∀ {a b : ℂ}, a.im ≠ b.im → 1 - (q1 : ℂ) ^ ((a - b) / (2 * ↑pi * I)) ≠ 0 := by
      intro a b hab h0; have hn := congr_arg norm ((sub_eq_zero.mp h0).symm)
      rw [norm_one, k3 f2] at hn
      have hre : ((a - b) / (2 * ↑pi * I)).re = (a.im - b.im) / (2 * pi) := by
        have f4 : (a - b) / (2 * ↑pi * I) = -((a - b) * I) * ((1 / (2 * pi) : ℝ) : ℂ) := by
          have hpi : (pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
          have hI : I ≠ 0 := I_ne_zero; push_cast; field_simp; ring_nf; simp only [I_sq]; ring
        rw [f4]; simp only [ofReal_re, ofReal_im, neg_re, mul_re,
      I_re, I_im, sub_im]; ring
      rw [hre] at hn; have h0' : (a.im - b.im) / (2 * pi) = 0 := by
        have hl := congr_arg Real.log hn.symm; rw [Real.log_rpow f2, Real.log_one] at hl
        exact (mul_eq_zero.mp (by linarith [hl])).resolve_right (Real.log_neg f2 f3).ne
      exact hab (sub_eq_zero.mp ((div_eq_zero_iff.mp h0').resolve_right Real.two_pi_pos.ne'))
    exact mul_ne_zero (mul_ne_zero (hf hxy) (hf hzx)) (hf hyz)
  have f5 : ∀ (a b c : ℂ), c.im < b.im → b.im < a.im →
      (∀ q : ℝ, 0 < q → q < 1 → fClosedForm q a b c = fClosedForm q x y z ∧
        dualAsympLeading (dualBase q) a b c = dualAsympLeading (dualBase q) x y z) →
      max |a.im - b.im| (max |b.im - c.im| |c.im - a.im|) = M →
      ∃ C δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ q : ℝ, δ < q → q < 1 → dualAsympDen (dualBase q) x y z ≠ 0 ∧
        dualAsympLeading (dualBase q) x y z ≠ 0 ∧
        ‖fClosedForm q x y z - dualAsympLeading (dualBase q) x y z‖ ≤
          C * ‖dualAsympLeading (dualBase q) x y z‖ * (dualBase q) ^ (1 / 3 - M / (2 * pi)) := by
    intro a b c hcb hba hsym hMeq; have hac : a.im - c.im = M := (f0 hcb hba).symm.trans hMeq
    obtain ⟨C, δ, hδ0, hδ1, h⟩ := w0 hcb hba (by linarith)
    refine ⟨C, δ, hδ0, hδ1, fun q hδq hq1 => ?_⟩
    have hq0 : 0 < q := lt_trans hδ0 hδq; obtain ⟨_, hl, hb⟩ := h q hδq hq1
    obtain ⟨hf, hle⟩ := hsym q hq0 hq1; rw [hf, hle, hac] at hb; rw [hle] at hl
    exact ⟨f1 hq0 hq1, hl, hb⟩
  have hm12 : ∀ a b c : ℂ, max |b.im - a.im| (max |a.im - c.im| |c.im - b.im|) =
      max |a.im - b.im| (max |b.im - c.im| |c.im - a.im|) := fun a b c => by
    rw [abs_sub_comm b.im a.im, abs_sub_comm c.im a.im, abs_sub_comm c.im b.im,
      max_comm |a.im - c.im| |b.im - c.im|]
  have hm23 : ∀ a b c : ℂ, max |a.im - c.im| (max |c.im - b.im| |b.im - a.im|) =
      max |a.im - b.im| (max |b.im - c.im| |c.im - a.im|) := fun a b c => by
    rw [abs_sub_comm c.im b.im, abs_sub_comm b.im a.im, abs_sub_comm c.im a.im,
      max_comm |b.im - c.im| |a.im - b.im|, max_left_comm, max_comm |a.im - c.im| |b.im - c.im|]
  have f6 : ∀ q a b c, fClosedForm q b a c = fClosedForm q a b c :=
    fun q a b c => (fClosedForm_symmetric_and_shift q a b c 0).1
  have f7 : ∀ q a b c, fClosedForm q a c b = fClosedForm q a b c :=
    fun q a b c => (fClosedForm_symmetric_and_shift q a b c 0).2.1
  rcases lt_or_gt_of_ne hxy with hxy' | hyx'
  · rcases lt_or_gt_of_ne hyz with hyz' | hzy'
    · refine f5 z y x hxy' hyz' (fun q hq0 hq1 => ?_)
        (by rw [hm12 y z x, hm23 y x z, hm12 x y z])
      have hp := g8 q
      exact ⟨by rw [f6, f7, f6], by
        rw [(v9 hp y z x).1, (v9 hp y x z).2, (v9 hp x y z).1]⟩
    · rcases lt_or_gt_of_ne hzx with hzx' | hxz'
      · exact f5 y x z hzx' hxy' (fun q hq0 hq1 =>
          ⟨f6 q x y z, (v9 (g8 q) x y z).1⟩) (hm12 x y z)
      · refine f5 y z x hxz' hzy' (fun q hq0 hq1 => ?_) (by rw [hm23 y x z, hm12 x y z])
        have hp := g8 q
        exact ⟨by rw [f7, f6],
          by rw [(v9 hp y x z).2, (v9 hp x y z).1]⟩
  · rcases lt_or_gt_of_ne hyz with hyz' | hzy'
    · rcases lt_or_gt_of_ne hzx with hzx' | hxz'
      · exact f5 x z y hyz' hzx' (fun q hq0 hq1 =>
          ⟨f7 q x y z, (v9 (g8 q) x y z).2⟩) (hm23 x y z)
      · refine f5 z x y hyx' hxz' (fun q hq0 hq1 => ?_) (by rw [hm12 x z y, hm23 x y z])
        have hp := g8 q
        exact ⟨by rw [f6, f7],
          by rw [(v9 hp x z y).1, (v9 hp x y z).2]⟩
    · exact f5 x y z hzy' hyx' (fun _ _ _ => ⟨rfl, rfl⟩) rfl

/-- The master unit-circle `q`-contour integral (`q = p ^ 3`, `p in (0, 1)`) arising from modular
folding and partial-fraction decomposition of the `q`-Smirnov integral:
`(2 * pi * I)^(-1) * oint_{|z|=1} Phi(z) * (x + u_2^(-1) + u_3^(-1) - (p^(-1) + 1 + p) / z)
  * (zeta_{p^3}(p^2 z / u_3) - zeta_{p^3}(p^2 z / u_2)) * dz / z`. -/
noncomputable def monomialContourIntegral (p : ℝ) (x u₂ u₃ : ℂ) : ℂ :=
  (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
    ∮ z in C((0 : ℂ), 1),
      (qPochhammer ((p : ℂ) ^ 2 * z * x) ((p : ℂ) ^ 3) /
          qPochhammer ((p : ℂ) * z * x) ((p : ℂ) ^ 3)) *
        (qPochhammer ((p : ℂ) ^ 2 * z / u₂) ((p : ℂ) ^ 3) /
          qPochhammer ((p : ℂ) * z / u₂) ((p : ℂ) ^ 3)) *
        (qPochhammer ((p : ℂ) ^ 2 * z / u₃) ((p : ℂ) ^ 3) /
          qPochhammer ((p : ℂ) * z / u₃) ((p : ℂ) ^ 3)) *
        (x + u₂⁻¹ + u₃⁻¹ - ((p : ℂ)⁻¹ + 1 + (p : ℂ)) / z) *
        (zetaQ ((p : ℂ) ^ 3) ((p : ℂ) ^ 2 * z / u₃) -
          zetaQ ((p : ℂ) ^ 3) ((p : ℂ) ^ 2 * z / u₂)) / z

/-- The completely factored infinite `q`-Pochhammer evaluation of `monomialContourIntegral`. -/
noncomputable def monomialContourRHS (p : ℝ) (x u₂ u₃ : ℂ) : ℂ :=
  ((p : ℂ) * qPochhammer ((p : ℂ) ^ 3) ((p : ℂ) ^ 3) *
      qPochhammer ((p : ℂ) ^ 4) ((p : ℂ) ^ 3) /
      qPochhammer ((p : ℂ) ^ 2) ((p : ℂ) ^ 3) ^ 2) *
    (qPochhammer (u₂ / u₃) ((p : ℂ) ^ 3) *
      qPochhammer ((p : ℂ) ^ 3 * u₃ / u₂) ((p : ℂ) ^ 3) / u₂) *
    (qPochhammer ((p : ℂ) * u₂ * x) ((p : ℂ) ^ 3) *
      qPochhammer ((p : ℂ) * u₃ * x) ((p : ℂ) ^ 3) /
      (qPochhammer ((p : ℂ) ^ 2 * u₂ * x) ((p : ℂ) ^ 3) *
        qPochhammer ((p : ℂ) ^ 2 * u₃ * x) ((p : ℂ) ^ 3) *
        qPochhammer ((p : ℂ) ^ 2 * u₂ / u₃) ((p : ℂ) ^ 3) *
        qPochhammer ((p : ℂ) ^ 2 * u₃ / u₂) ((p : ℂ) ^ 3)))

open Complex in
private theorem w3 : (2 * ↑Real.pi * I) ≠ 0 :=
  mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero

private theorem w5 {a b : ℝ} (hb : 0 < b) : a < b⁻¹ ↔ a * b < 1 := by
  rw [inv_eq_one_div, lt_div_iff₀ hb]

private theorem w5' {a b : ℝ} (hb : 0 < b) : a < b⁻¹ ↔ b * a < 1 := by
  rw [mul_comm, w5 hb]

open Complex in
private theorem w6 {r : ℝ} (hr : 0 < r) (g : ℂ → ℂ) : (∮ z in C(0, r), g z / z) =
      I * ∫ t in (0 : ℝ)..2 * Real.pi, g (circleMap 0 r t) := by
  unfold circleIntegral; rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ => ?_
  rw [deriv_circleMap, smul_eq_mul]; have hrc : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr.ne'
  have hec : exp ((t : ℂ) * I) ≠ 0 := exp_ne_zero _; simp only [circleMap_zero]
  field_simp [hrc, hec]

open Complex in
private theorem w7 {r : ℝ} (hr : 0 < r) {u : ℂ} (hu : u ≠ 0) (g : ℂ → ℂ) :
    (∮ z in C(0, r), g (u * z) / z) = ∮ w in C((0 : ℂ), ‖u‖ * r), g w / w := by
  have hur : 0 < ‖u‖ * r := mul_pos (norm_pos_iff.mpr hu) hr; rw [w6 hr, w6 hur]; congr 1
  set φ : ℝ := Complex.arg u
  have f0 : u = (‖u‖ : ℂ) * exp ((φ : ℂ) * I) := (Complex.norm_mul_exp_arg_mul_I u).symm
  have hfn : ∀ t : ℝ, g (u * circleMap 0 r t) = g (circleMap 0 (‖u‖ * r) (t + φ)) := fun t => by
    congr 1; simp only [circleMap, zero_add]
    conv_lhs => rw [f0]
    push_cast
    rw [show (‖u‖ : ℂ) * exp ((φ : ℂ) * I) * ((r : ℂ) * exp ((t : ℂ) * I)) = (‖u‖ : ℂ) * (r : ℂ) *
          (exp ((φ : ℂ) * I) * exp ((t : ℂ) * I)) by ring,
      ← exp_add]
    congr 2; ring
  simp_rw [hfn]
  have f1 : Function.Periodic (fun t : ℝ => g (circleMap 0 (‖u‖ * r) t)) (2 * Real.pi) :=
    fun t => by simp [circleMap, exp_add, add_mul, exp_two_pi_mul_I]
  have h1 := intervalIntegral.integral_comp_add_right
    (fun t : ℝ => g (circleMap 0 (‖u‖ * r) t)) φ (a := 0) (b := 2 * Real.pi)
  rw [h1, zero_add]; simpa [add_comm] using f1.intervalIntegral_add_eq φ 0

open Complex Metric circleIntegral in
open Real (pi pi_pos) in
private theorem w8 {g : ℂ → ℂ} {s : Set ℂ} (hs : IsOpen s) (hg : DifferentiableOn ℂ g s) :
    ContinuousOn (deriv g) s := by
  intro z0 hz₀; obtain ⟨R, hR, hball⟩ := isOpen_iff.mp hs z0 hz₀; set r : ℝ := R / 2
  have hr : 0 < r := half_pos hR
  have hcb : closedBall z0 r ⊆ s := (Metric.closedBall_subset_ball (half_lt_self hR)).trans hball
  have hsp : sphere z0 r ⊆ s := sphere_subset_closedBall.trans hcb
  have hg_sp : ContinuousOn g (sphere z0 r) := hg.continuousOn.mono hsp
  have f0 : ∀ z ∈ ball z0 (r / 2), deriv g z = (2 * ↑pi * I)⁻¹ *
        ∮ w in C(z0, r), ((w - z) ^ 2)⁻¹ * g w := by
    intro z hz; have f1 : z ∈ ball z0 r := ball_subset_ball (by linarith) hz
    have hds : DifferentiableOn ℂ (dslope g z) s :=
      (Complex.differentiableOn_dslope (hs.mem_nhds (hcb (ball_subset_closedBall f1)))).mpr hg
    have f2 := Complex.circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
      (c := z0) (w := z) Set.countable_empty f1 (hds.continuousOn.mono hcb)
      (fun w hw => hds.differentiableAt (hs.mem_nhds (hcb (ball_subset_closedBall hw.1))))
    rw [dslope_same] at f2; have hwz : ∀ w ∈ sphere z0 r, w - z ≠ 0 := fun w hw h0 => by
      rw [sub_eq_zero.mp h0] at hw; have := mem_ball.mp f1; rw [mem_sphere.mp hw] at this; linarith
    have f3 : CircleIntegrable (fun w : ℂ => ((w - z) ^ 2)⁻¹ * g w) z0 r :=
      ((ContinuousOn.inv₀ ((continuousOn_id.sub continuousOn_const).pow 2)
        fun w hw => pow_ne_zero 2 (hwz w hw)).fun_mul hg_sp).circleIntegrable hr.le
    have f4 : CircleIntegrable (fun w : ℂ => ((w - z) ^ 2)⁻¹ * g z) z0 r :=
      ((ContinuousOn.inv₀ ((continuousOn_id.sub continuousOn_const).pow 2)
        fun w hw => pow_ne_zero 2 (hwz w hw)).fun_mul continuousOn_const).circleIntegrable hr.le
    have f5 : (∮ w in C(z0, r), ((w - z) ^ 2)⁻¹ * g z) = 0 := by
      refine integral_eq_zero_of_hasDerivWithinAt'
        (f := fun w : ℂ => -(g z * (w - z)⁻¹)) fun w hw => ?_
      have hne := hwz w (by rwa [abs_of_pos hr] at hw)
      refine (((((hasDerivAt_id w).sub_const z).inv hne).const_mul (g z)).neg.congr_deriv
        ?_).hasDerivWithinAt
      change -(g z * (-(1 : ℂ) / (w - z) ^ 2)) = ((w - z) ^ 2)⁻¹ * g z; ring
    have f6 : (∮ w in C(z0, r), (w - z)⁻¹ • dslope g z w) =
        (∮ w in C(z0, r), ((w - z) ^ 2)⁻¹ * g w) - (∮ w in C(z0, r), ((w - z) ^ 2)⁻¹ * g z) := by
      rw [← integral_sub f3 f4]; refine integral_congr hr.le fun w hw => ?_
      have hne := hwz w hw
      rw [dslope_of_ne g (fun h => hne (sub_eq_zero.mpr h)), slope_def_field, smul_eq_mul]
      field_simp
    rw [f5, sub_zero] at f6; rw [f6, smul_eq_mul] at f2; rw [f2, inv_mul_cancel_left₀ w3]
  refine ContinuousAt.continuousWithinAt ?_
  rw [Metric.continuousAt_iff]; intro e hε
  obtain ⟨M, hM⟩ := (isCompact_sphere z0 r).exists_bound_of_continuousOn hg_sp
  set M' : ℝ := max M 1; have hM' : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  set d : ℝ := min (r / 2) (e * r ^ 2 / (16 * M'))
  have hδ : 0 < d := lt_min (half_pos hr) (by positivity); refine ⟨d, hδ, fun z hz => ?_⟩
  have f7 : z ∈ ball z0 (r / 2) := mem_ball.mpr (hz.trans_le (min_le_left _ _))
  rw [dist_eq_norm, f0 z f7, f0 z0 (mem_ball_self (half_pos hr)), ← mul_sub, norm_mul]
  have f8 : ∀ w ∈ sphere z0 r, r / 2 ≤ ‖w - z‖ := fun w hw => by
    have h1 := norm_add_le (w - z) (z - z0)
    rw [show (w - z) + (z - z0) = w - z0 by ring,
      show ‖w - z0‖ = r by simpa [mem_sphere, dist_eq_norm] using hw] at h1
    have h2 : ‖z - z0‖ < r / 2 := by simpa [mem_ball, dist_eq_norm] using f7
    linarith
  have f9 : CircleIntegrable (fun w : ℂ => ((w - z) ^ 2)⁻¹ * g w) z0 r :=
    ((ContinuousOn.inv₀ ((continuousOn_id.sub continuousOn_const).pow 2) fun w hw =>
      pow_ne_zero 2 fun h0 => by
        have h1 := f8 w hw; have h2 : w - z = 0 := h0
        rw [h2, norm_zero] at h1; linarith).fun_mul
      hg_sp).circleIntegrable hr.le
  have j0 : CircleIntegrable (fun w : ℂ => ((w - z0) ^ 2)⁻¹ * g w) z0 r :=
    ((ContinuousOn.inv₀ ((continuousOn_id.sub continuousOn_const).pow 2) fun w hw =>
      pow_ne_zero 2 fun h0 => by
        have he : w = z0 := sub_eq_zero.mp h0
        rw [mem_sphere, he, dist_self] at hw; linarith).fun_mul
      hg_sp).circleIntegrable hr.le
  rw [← integral_sub f9 j0]
  have hb : ‖∮ w in C(z0, r), (((w - z) ^ 2)⁻¹ * g w - ((w - z0) ^ 2)⁻¹ * g w)‖ ≤
      2 * pi * r * (10 * M' * ‖z - z0‖ / r ^ 3) := by
    refine norm_integral_le_of_norm_le_const hr.le fun w hw => ?_
    have hw0 : ‖w - z0‖ = r := by simpa [mem_sphere, dist_eq_norm] using hw
    have j1 : w - z0 ≠ 0 := fun h0 => by rw [h0, norm_zero] at hw0; linarith
    have hwz_l := f8 w hw; have j2 : w - z ≠ 0 := fun h0 => by rw [h0, norm_zero] at hwz_l; linarith
    have j3 : ((w - z) ^ 2)⁻¹ * g w - ((w - z0) ^ 2)⁻¹ * g w =
        (z - z0) * ((w - z) + (w - z0)) * g w / ((w - z) ^ 2 * (w - z0) ^ 2) := by
      field_simp; ring
    rw [j3, norm_div, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, hw0]
    have j4 : ‖w - z‖ ≤ 3 * r / 2 := by
      have h1 := norm_sub_le (w - z0) (z - z0)
      rw [show (w - z0) - (z - z0) = w - z by ring, hw0] at h1
      have h2 : ‖z - z0‖ < r / 2 := by simpa [mem_ball, dist_eq_norm] using f7
      linarith
    have j5 : ‖(w - z) + (w - z0)‖ ≤ 5 * r / 2 := by linarith [norm_add_le (w - z) (w - z0)]
    have hgw : ‖g w‖ ≤ M' := (hM w hw).trans (le_max_left _ _)
    have j6 : r ^ 4 / 4 ≤ ‖w - z‖ ^ 2 * r ^ 2 := by
      have hsq : r ^ 2 / 4 ≤ ‖w - z‖ ^ 2 := by
        calc r ^ 2 / 4 = (r / 2) * (r / 2) := by ring
          _ ≤ ‖w - z‖ * ‖w - z‖ := mul_le_mul hwz_l hwz_l (by positivity) (norm_nonneg _)
          _ = ‖w - z‖ ^ 2 := (sq _).symm
      calc r ^ 4 / 4 = (r ^ 2 / 4) * r ^ 2 := by ring
        _ ≤ ‖w - z‖ ^ 2 * r ^ 2 := mul_le_mul_of_nonneg_right hsq (sq_nonneg r)
    calc ‖z - z0‖ * ‖(w - z) + (w - z0)‖ * ‖g w‖ / (‖w - z‖ ^ 2 * r ^ 2)
        ≤ ‖z - z0‖ * (5 * r / 2) * M' / (r ^ 4 / 4) := div_le_div₀ (by positivity)
            (mul_le_mul (mul_le_mul_of_nonneg_left j5 (norm_nonneg _)) hgw
              (norm_nonneg _) (by positivity))
            (by positivity) j6
      _ = 10 * M' * ‖z - z0‖ / r ^ 3 := by field_simp; ring
  have j7 : ‖(2 * ↑pi * I)⁻¹‖ = (2 * pi)⁻¹ := by
    rw [norm_inv, norm_mul, norm_mul, norm_I, mul_one, norm_ofNat,
      norm_real, Real.norm_of_nonneg pi_pos.le]
  rw [j7]; have hpi : 0 < pi := pi_pos
  have hze : ‖z - z0‖ < e * r ^ 2 / (16 * M') :=
    (by simpa [dist_eq_norm] using hz : ‖z - z0‖ < d).trans_le (min_le_right _ _)
  calc (2 * pi)⁻¹ * ‖∮ w in C(z0, r), (((w - z) ^ 2)⁻¹ * g w - ((w - z0) ^ 2)⁻¹ * g w)‖
      ≤ (2 * pi)⁻¹ * (2 * pi * r * (10 * M' * ‖z - z0‖ / r ^ 3)) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
    _ = 10 * M' * ‖z - z0‖ / r ^ 2 := by field_simp
    _ ≤ 10 * M' * (e * r ^ 2 / (16 * M')) / r ^ 2 := by gcongr
    _ = (5 / 8) * e := by field_simp; ring
    _ < e := by linarith

private theorem w9 (a b : ℝ) : IsOpen {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b} :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

open Complex Filter MeasureTheory Metric in
private theorem p10 {a b r₁ r₂ : ℝ} {g : ℂ → ℂ}
    (ha : 0 ≤ a) (har : a < r₁) (hr : r₁ ≤ r₂) (hrb : r₂ < b)
    (hg : DifferentiableOn ℂ g {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b}) :
    (∮ z in C(0, r₁), g z / z) = ∮ z in C(0, r₂), g z / z := by
  have f0 : 0 < r₁ := lt_of_le_of_lt ha har; have hr2 : 0 < r₂ := lt_of_lt_of_le f0 hr
  rw [w6 f0, w6 hr2]; congr 1; set U : Set ℂ := {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b}
  have hU : IsOpen U := w9 a b; set d : ℝ := min ((r₁ - a) / 2) ((b - r₂) / 2)
  have hδ : 0 < d := lt_min (by linarith) (by linarith)
  set K : Set ℂ := closedBall 0 (r₂ + d) ∩ {z : ℂ | r₁ - d ≤ ‖z‖}
  have hK_comp : IsCompact K :=
    (isCompact_closedBall 0 (r₂ + d)).inter_right (isClosed_le continuous_const continuous_norm)
  have hK_sub : K ⊆ U := fun z ⟨hz1, hz2⟩ => by
    rw [mem_closedBall, dist_zero_right] at hz1; have h1 : d ≤ (r₁ - a) / 2 := min_le_left _ _
    have h2 : d ≤ (b - r₂) / 2 := min_le_right _ _; have hz2' : r₁ - d ≤ ‖z‖ := hz2
    exact ⟨by linarith, by linarith⟩
  have hd_cont : ContinuousOn (deriv g) U := w8 hU hg
  obtain ⟨B, hB⟩ := hK_comp.exists_bound_of_continuousOn (hd_cont.mono hK_sub)
  have f1 : ∀ {s : ℝ}, r₁ - d ≤ s → s ≤ r₂ + d → ∀ t : ℝ, circleMap 0 s t ∈ K := by
    intro s hs1 hs2 t; have hs0 : 0 ≤ s := by linarith [min_le_left ((r₁ - a) / 2) ((b - r₂) / 2)]
    have hn : ‖circleMap (0 : ℂ) s t‖ = s := by simp [circleMap, abs_of_nonneg hs0]
    refine ⟨?_, ?_⟩
    · rw [mem_closedBall, dist_zero_right, hn]; exact hs2
    · change r₁ - d ≤ ‖circleMap (0 : ℂ) s t‖; rw [hn]; exact hs1
  set Φ : ℝ → ℂ := fun r => ∫ t in (0 : ℝ)..2 * Real.pi, g (circleMap 0 r t)
  have hΦ_deriv : ∀ r ∈ Set.Icc r₁ r₂, HasDerivAt Φ 0 r := by
    intro r ⟨hrr1, hrr2⟩; have f2 : 0 < r := lt_of_lt_of_le f0 hrr1
    set F' : ℝ → ℝ → ℂ := fun s t => deriv g (circleMap 0 s t) * exp ((t : ℂ) * I)
    have f3 : HasDerivAt Φ (∫ t in (0 : ℝ)..2 * Real.pi, F' r t) r := by
      rw [intervalIntegral.integral_of_le Real.two_pi_pos.le]
      have f4 : ∀ᶠ s : ℝ in nhds r, AEStronglyMeasurable (fun t : ℝ => g (circleMap 0 s t))
            (volume.restrict (Set.Ioc 0 (2 * Real.pi))) := by
        filter_upwards [ball_mem_nhds r hδ] with s hs
        rw [mem_ball, Real.dist_eq] at hs
        have hsc : Continuous fun t : ℝ => g (circleMap 0 s t) :=
          hg.continuousOn.comp_continuous (continuous_circleMap 0 s) fun t =>
            hK_sub (f1 (by linarith [(abs_lt.mp hs).1])
              (by linarith [(abs_lt.mp hs).2]) t)
        exact hsc.aestronglyMeasurable
      have f5 : Integrable (fun t : ℝ => g (circleMap 0 r t))
          (volume.restrict (Set.Ioc 0 (2 * Real.pi))) := by
        have hrc : Continuous fun t : ℝ => g (circleMap 0 r t) :=
          hg.continuousOn.comp_continuous (continuous_circleMap 0 r) fun t =>
            hK_sub (f1 (by linarith) (by linarith) t)
        exact hrc.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
      have f6 : AEStronglyMeasurable (F' r) (volume.restrict (Set.Ioc 0 (2 * Real.pi))) := by
        have hc : Continuous (F' r) := (hd_cont.comp_continuous (continuous_circleMap 0 r) fun t =>
            hK_sub (f1 (by linarith) (by linarith) t)).mul
            (continuous_exp.comp (continuous_ofReal.mul continuous_const))
        exact hc.aestronglyMeasurable
      have f7 : ∀ᵐ t : ℝ ∂volume.restrict (Set.Ioc 0 (2 * Real.pi)), ∀ s ∈ ball r d, ‖F' s t‖ ≤ B :=
        Eventually.of_forall fun t s hs => by
          rw [mem_ball, Real.dist_eq] at hs
          simp only [F', norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
          exact hB _ (f1 (by linarith [(abs_lt.mp hs).1])
            (by linarith [(abs_lt.mp hs).2]) t)
      have f8 : IntegrableOn (fun _ : ℝ => B) (Set.Ioc 0 (2 * Real.pi)) volume :=
        integrableOn_const (hs := measure_Ioc_lt_top.ne)
      have f9 : ∀ᵐ t : ℝ ∂volume.restrict (Set.Ioc 0 (2 * Real.pi)), ∀ s ∈ ball r d,
            HasDerivAt (fun u : ℝ => g (circleMap 0 u t)) (F' s t) s :=
        Eventually.of_forall fun t s hs => by
          rw [mem_ball, Real.dist_eq] at hs
          have hmem : circleMap 0 s t ∈ U := hK_sub (f1 (by linarith [(abs_lt.mp hs).1])
              (by linarith [(abs_lt.mp hs).2]) t)
          have hgd : HasDerivAt g (deriv g (circleMap 0 s t)) (circleMap 0 s t) :=
            (hg.differentiableAt (hU.mem_nhds hmem)).hasDerivAt
          have hcd : HasDerivAt (fun u : ℝ => circleMap (0 : ℂ) u t) (exp ((t : ℂ) * I)) s := by
            have h1 : HasDerivAt (fun u : ℝ => (u : ℂ) * exp ((t : ℂ) * I))
                ((1 : ℂ) * exp ((t : ℂ) * I)) s :=
              ofRealCLM.hasDerivAt.mul_const _
            simpa [circleMap] using h1
          exact HasDerivAt.scomp s hgd hcd |>.congr_deriv (by simp [F', mul_comm])
      have j0 := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (ball_mem_nhds r hδ) f4 f5 f6 f7 f8 f9).2
      simpa [Φ, intervalIntegral.integral_of_le Real.two_pi_pos.le] using j0
    have j1 : (∫ t in (0 : ℝ)..2 * Real.pi, F' r t) = 0 := by
      set j2 : ℝ → ℂ := fun t => (-I / (r : ℂ)) * g (circleMap 0 r t)
      have j3 : ∀ t ∈ Set.uIcc (0 : ℝ) (2 * Real.pi), HasDerivAt j2 (F' r t) t := by
        intro t _; have hmem : circleMap 0 r t ∈ U := hK_sub (f1 (by linarith) (by linarith) t)
        have hgd : HasDerivAt g (deriv g (circleMap 0 r t)) (circleMap 0 r t) :=
          (hg.differentiableAt (hU.mem_nhds hmem)).hasDerivAt
        have hcd : HasDerivAt (circleMap (0 : ℂ) r)
            (circleMap 0 r t * I) t := hasDerivAt_circleMap 0 r t
        have j4 := (HasDerivAt.scomp t hgd hcd).const_mul (-I / (r : ℂ)); refine j4.congr_deriv ?_
        have hrc : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr f2.ne'
        simp only [F', circleMap, zero_add, smul_eq_mul]
        field_simp; ring_nf; simp only [I_sq]; ring
      have hint_F' : IntervalIntegrable (F' r) volume 0 (2 * Real.pi) := by
        have hc : Continuous (F' r) := (hd_cont.comp_continuous (continuous_circleMap 0 r) fun t =>
            hK_sub (f1 (by linarith) (by linarith) t)).mul
            (continuous_exp.comp (continuous_ofReal.mul continuous_const))
        exact hc.intervalIntegrable _ _
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt j3 hint_F']
      simp [j2, circleMap, exp_two_pi_mul_I]
    rwa [j1] at f3
  have j5 := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := Φ) (f' := fun _ => (0 : ℂ)) (a := r₁) (b := r₂)
    (by rwa [Set.uIcc_of_le hr]) intervalIntegrable_const
  simp only [intervalIntegral.integral_zero] at j5; exact (sub_eq_zero.mp j5.symm).symm

open Complex Metric circleIntegral in
private theorem p11 {a b r₁ r₂ : ℝ} {w c : ℂ} {h : ℂ → ℂ}
    (ha : 0 ≤ a) (har : a < r₁) (hr1w : r₁ < ‖w‖) (hwr2 : ‖w‖ < r₂) (hrb : r₂ < b)
    (hh : DifferentiableOn ℂ h {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b}) :
    (∮ z in C(0, r₂), (h z + c / (z - w)) / z) - (∮ z in C(0, r₁), (h z + c / (z - w)) / z) =
      2 * ↑Real.pi * I * (c / w) := by
  have f0 : 0 < r₁ := lt_of_le_of_lt ha har
  have f1 : 0 < r₂ := lt_of_lt_of_le f0 (hr1w.trans hwr2).le
  have hw0 : w ≠ 0 := norm_pos_iff.mp (lt_trans f0 hr1w)
  have f2 : ∀ {r : ℝ}, 0 < r → a < r → r < b →
      CircleIntegrable (fun z : ℂ => h z / z) 0 r := fun {r} hr0 h1 h2 =>
    ((hh.continuousOn.mono fun z hz => by
        rw [mem_sphere, dist_zero_right] at hz; exact ⟨hz ▸ h1, hz ▸ h2⟩).div
      continuousOn_id fun z hz => by
        rw [mem_sphere, dist_zero_right] at hz
        exact norm_pos_iff.mp (hz ▸ hr0)).circleIntegrable hr0.le
  have f3 : ∀ {r : ℝ}, 0 < r → r ≠ ‖w‖ →
      CircleIntegrable (fun z : ℂ => c / (z - w) / z) 0 r := fun {r} hr0 hrw =>
    ((continuousOn_const.div (continuousOn_id.sub continuousOn_const) fun z hz h0 => by
        have he : z = w := sub_eq_zero.mp h0; rw [mem_sphere, he, dist_zero_right] at hz
        exact hrw hz.symm).div continuousOn_id fun z hz => by
        rw [mem_sphere, dist_zero_right] at hz
        exact norm_pos_iff.mp (hz ▸ hr0)).circleIntegrable hr0.le
  have f4 : ∀ {r : ℝ}, 0 < r → a < r → r < b → r ≠ ‖w‖ → (∮ z in C(0, r), (h z + c / (z - w)) / z) =
        (∮ z in C(0, r), h z / z) + ∮ z in C(0, r), c / (z - w) / z := by
    intro r hr0 h1 h2 hrw; simp_rw [add_div]; exact integral_add (f2 hr0 h1 h2) (f3 hr0 hrw)
  rw [f4 f1 (har.trans (hr1w.trans hwr2)) hrb hwr2.ne',
    f4 f0 har ((hr1w.trans hwr2).trans hrb) hr1w.ne,
    p10 ha har (hr1w.trans hwr2).le hrb hh]
  have f5 : ∀ {r : ℝ}, 0 < r → r ≠ ‖w‖ → (∮ z in C(0, r), c / (z - w) / z) =
        (c / w) * ((∮ z in C(0, r), (z - w)⁻¹) - ∮ z in C(0, r), z⁻¹) := by
    intro r hr0 hrw
    have hi1 : CircleIntegrable (fun z : ℂ => (z - w)⁻¹) 0 r :=
      (ContinuousOn.inv₀ (continuousOn_id.sub continuousOn_const) fun z hz h0 => by
        have he : z = w := sub_eq_zero.mp h0; rw [mem_sphere, he, dist_zero_right] at hz
        exact hrw hz.symm).circleIntegrable hr0.le
    have hi2 : CircleIntegrable (fun z : ℂ => z⁻¹) 0 r :=
      (ContinuousOn.inv₀ continuousOn_id fun z hz h0 => by
        change z = 0 at h0
        rw [mem_sphere, h0, dist_self] at hz; exact hr0.ne hz).circleIntegrable hr0.le
    rw [← integral_sub hi1 hi2, ← integral_const_mul]; refine integral_congr hr0.le fun z hz => ?_
    have hz0 : z ≠ 0 := fun h0 => by
      rw [mem_sphere, h0, dist_self] at hz; linarith
    have hzw : z - w ≠ 0 := fun h0 => by
      rw [mem_sphere, sub_eq_zero.mp h0, dist_zero_right] at hz; exact hrw hz.symm
    field_simp [hz0, hzw, hw0]; ring
  have f6 : ∀ {r : ℝ}, 0 < r → (∮ z in C(0, r), z⁻¹) = 2 * ↑Real.pi * I := fun {r} hr0 => by
    simpa using integral_sub_inv_of_mem_ball (mem_ball_self (x := (0 : ℂ)) hr0)
  have f7 : (∮ z in C(0, r₂), (z - w)⁻¹) = 2 * ↑Real.pi * I :=
    integral_sub_inv_of_mem_ball (by rwa [mem_ball, dist_zero_right])
  have f8 : (∮ z in C(0, r₁), (z - w)⁻¹) = 0 := by
    have f9 : ∀ z ∈ closedBall (0 : ℂ) r₁, z - w ≠ 0 := fun z hz h0 => by
      rw [sub_eq_zero.mp h0, mem_closedBall, dist_zero_right] at hz; linarith
    have hdiff : DifferentiableOn ℂ (fun z : ℂ => (z - w)⁻¹) (closedBall 0 r₁) :=
      (differentiableOn_id.sub (differentiableOn_const w)).inv f9
    exact Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable f0.le
      Set.countable_empty hdiff.continuousOn
      fun z hz => hdiff.differentiableAt (Metric.closedBall_mem_nhds_of_mem hz.1)
  rw [f5 f1 hwr2.ne', f5 f0 hr1w.ne, f7, f8, f6 f1, f6 f0]; ring

open Complex Filter Finset Metric in
private theorem p12 {q : ℂ} (hq : ‖q‖ < 1) : DifferentiableOn ℂ
      (fun w : ℂ => ∑' n : ℕ, (w * q ^ (n + 1)) / (1 - w * q ^ (n + 1)))
      {w : ℂ | ‖w‖ * ‖q‖ < 1} := by
  have hopen : IsOpen {w : ℂ | ‖w‖ * ‖q‖ < 1} :=
    isOpen_lt (continuous_norm.mul continuous_const) continuous_const
  intro w0 hw₀; obtain ⟨r, hr, hball⟩ := isOpen_iff.mp hopen w0 hw₀; set ρ : ℝ := r / 2
  have hρ : 0 < ρ := half_pos hr
  have f0 : closedBall w0 ρ ⊆ {w : ℂ | ‖w‖ * ‖q‖ < 1} :=
    (Metric.closedBall_subset_ball (half_lt_self hr)).trans hball
  set R : ℝ := ‖w0‖ + ρ; have hRq : R * ‖q‖ < 1 := by
    by_cases hq0 : ‖q‖ = 0
    · simp [hq0]
    · have hqp : 0 < ‖q‖ := lt_of_le_of_ne (norm_nonneg q) (Ne.symm hq0)
      by_cases hw0 : w0 = 0
      · have f1 : (ρ : ℂ) ∈ closedBall w0 ρ := by
          simp [hw0, mem_closedBall, abs_of_pos hρ]
        have := f0 f1; simpa [R, hw0, abs_of_pos hρ] using this
      · set u : ℂ := w0 + (ρ / ‖w0‖ : ℝ) * w0
        have f2 : u ∈ closedBall w0 ρ := by
          rw [mem_closedBall, dist_eq_norm]
          simp only [u, add_sub_cancel_left, norm_mul, norm_real,
            Real.norm_of_nonneg (div_nonneg hρ.le (norm_nonneg w0))]
          rw [div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hw0)]
        have f3 : ‖u‖ = R := by
          have : u = ((1 + ρ / ‖w0‖ : ℝ) : ℂ) * w0 := by simp only [u]; push_cast; ring
          rw [this, norm_mul, norm_real, Real.norm_of_nonneg (by positivity)]
          simp only [R]; field_simp
        have := f0 f2; change ‖u‖ * ‖q‖ < 1 at this; rwa [f3] at this
  have f4 : 0 < 1 - R * ‖q‖ := sub_pos.mpr hRq
  have f5 : ∀ M : ℕ, DifferentiableOn ℂ
      (fun w : ℂ => ∑ n ∈ range M, (w * q ^ (n + 1)) / (1 - w * q ^ (n + 1)))
      (closedBall w0 ρ) := fun M => by
    induction M with
    | zero => simp [differentiableOn_const]
    | succ m ih =>
      have hfn : (fun w : ℂ => ∑ n ∈ range (m + 1), (w * q ^ (n + 1)) / (1 - w * q ^ (n + 1))) =
          fun w : ℂ => (∑ n ∈ range m, (w * q ^ (n + 1)) / (1 - w * q ^ (n + 1))) +
            (w * q ^ (m + 1)) / (1 - w * q ^ (m + 1)) := by
        ext w; exact sum_range_succ _ m
      rw [hfn]
      refine ih.add ((differentiableOn_id.mul_const _).div
        ((differentiableOn_const 1).sub (differentiableOn_id.mul_const _)) fun w hw h0 => ?_)
      have h1 : ‖w * q ^ (m + 1)‖ = 1 := by rw [(sub_eq_zero.mp h0).symm, norm_one]
      have hwR : ‖w‖ ≤ R := by
        have h2 : ‖w - w0‖ ≤ ρ := by simpa [mem_closedBall, dist_eq_norm] using hw
        linarith [norm_sub_norm_le w w0]
      have hlt : ‖w * q ^ (m + 1)‖ < 1 := by
        rw [norm_mul, norm_pow, pow_succ]
        calc ‖w‖ * (‖q‖ ^ m * ‖q‖) = (‖w‖ * ‖q‖) * ‖q‖ ^ m := by ring
          _ ≤ (R * ‖q‖) * 1 := mul_le_mul (mul_le_mul_of_nonneg_right hwR (norm_nonneg q))
              (pow_le_one₀ (norm_nonneg q) hq.le) (by positivity) (by positivity)
          _ < 1 := by linarith
      linarith
  have f6 : TendstoUniformlyOn (fun M : ℕ => fun w : ℂ =>
        ∑ n ∈ range M, (w * q ^ (n + 1)) / (1 - w * q ^ (n + 1)))
      (fun w : ℂ => ∑' n : ℕ, (w * q ^ (n + 1)) / (1 - w * q ^ (n + 1)))
      atTop (closedBall w0 ρ) :=
    tendstoUniformlyOn_tsum_nat ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left
        (R * ‖q‖ / (1 - R * ‖q‖))) fun n w hw => by
      have hwR : ‖w‖ ≤ R := by
        have h2 : ‖w - w0‖ ≤ ρ := by simpa [mem_closedBall, dist_eq_norm] using hw
        linarith [norm_sub_norm_le w w0]
      have f7 : ‖w * q ^ (n + 1)‖ ≤ R * ‖q‖ * ‖q‖ ^ n := by
        rw [norm_mul, norm_pow, pow_succ]
        calc ‖w‖ * (‖q‖ ^ n * ‖q‖) ≤ R * (‖q‖ ^ n * ‖q‖) :=
              mul_le_mul_of_nonneg_right hwR (by positivity)
          _ = R * ‖q‖ * ‖q‖ ^ n := by ring
      have f8 : 1 - R * ‖q‖ ≤ ‖1 - w * q ^ (n + 1)‖ := by
        have h1 := norm_sub_norm_le (1 : ℂ) (w * q ^ (n + 1))
        have h2 : R * ‖q‖ * ‖q‖ ^ n ≤ R * ‖q‖ :=
          (mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg q) hq.le)
            (by positivity)).trans_eq (mul_one _)
        rw [norm_one] at h1; linarith
      rw [norm_div]
      calc ‖w * q ^ (n + 1)‖ / ‖1 - w * q ^ (n + 1)‖
          ≤ (R * ‖q‖ * ‖q‖ ^ n) / (1 - R * ‖q‖) := div_le_div₀ (by positivity) f7 f4 f8
        _ = R * ‖q‖ / (1 - R * ‖q‖) * ‖q‖ ^ n := by ring
  exact (n4 hρ f5 f6).differentiableAt |>.differentiableWithinAt

private noncomputable def p13 (q w : ℂ) : ℂ :=
  -1 + (∑' n : ℕ, (w * q ^ (n + 1)) / (1 - w * q ^ (n + 1))) -
    ∑' n : ℕ, (w⁻¹ * q ^ (n + 1)) / (1 - w⁻¹ * q ^ (n + 1))

open Complex in
private theorem p14 {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    DifferentiableOn ℂ (p13 (q : ℂ)) {w : ℂ | q < ‖w‖ ∧ ‖w‖ < q⁻¹} := by
  have f0 : ‖(q : ℂ)‖ < 1 := q7 hq0 hq1
  have f1 : ‖(q : ℂ)‖ = q := by rw [norm_real, Real.norm_of_nonneg hq0.le]
  have h1 : DifferentiableOn ℂ
      (fun w : ℂ => ∑' n : ℕ, (w * (q : ℂ) ^ (n + 1)) / (1 - w * (q : ℂ) ^ (n + 1)))
      {w : ℂ | q < ‖w‖ ∧ ‖w‖ < q⁻¹} :=
    (p12 f0).mono fun w hw => by
      change ‖w‖ * ‖(q : ℂ)‖ < 1; rw [f1]; exact (w5 hq0).mp hw.2
  have h2 : DifferentiableOn ℂ
      (fun w : ℂ => ∑' n : ℕ, (w⁻¹ * (q : ℂ) ^ (n + 1)) / (1 - w⁻¹ * (q : ℂ) ^ (n + 1)))
      {w : ℂ | q < ‖w‖ ∧ ‖w‖ < q⁻¹} :=
    (p12 f0).comp (differentiableOn_inv.mono fun w hw => norm_pos_iff.mp (lt_trans hq0 hw.1))
      fun w hw => by
        change ‖w⁻¹‖ * ‖(q : ℂ)‖ < 1
        rw [norm_inv, f1, inv_mul_lt_iff₀ (lt_trans hq0 hw.1), mul_one]; exact hw.1
  exact ((differentiableOn_const (-1 : ℂ)).add h1).sub h2

open Complex in
private theorem p15 {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {w : ℂ} (_hw1 : q < ‖w‖) (hw2 : ‖w‖ < q⁻¹) (hne : w ≠ 1) :
    zetaQ ↑q w = (1 - w)⁻¹ + p13 (q : ℂ) w := by
  have f0 : ‖(q : ℂ)‖ < 1 := q7 hq0 hq1
  have hqn : ‖(q : ℂ)‖ = q := by rw [norm_real, Real.norm_of_nonneg hq0.le]
  have hs : Summable fun n : ℕ => w * (q : ℂ) ^ n / (1 - w * (q : ℂ) ^ n) := by
    rw [← summable_nat_add_iff 1]; have hwq : ‖w‖ * q < 1 := (w5 hq0).mp hw2
    refine Summable.of_norm_bounded
      ((summable_geometric_of_lt_one (norm_nonneg (q : ℂ)) f0).mul_left
        (‖w‖ * q / (1 - ‖w‖ * q))) fun n => ?_
    have hn : ‖w * (q : ℂ) ^ (n + 1)‖ = ‖w‖ * q * ‖(q : ℂ)‖ ^ n := by
      rw [norm_mul, norm_pow, pow_succ, hqn]; ring
    have hd : 1 - ‖w‖ * q ≤ ‖1 - w * (q : ℂ) ^ (n + 1)‖ := by
      have h1 := norm_sub_norm_le (1 : ℂ) (w * (q : ℂ) ^ (n + 1))
      have h2 : ‖w‖ * q * ‖(q : ℂ)‖ ^ n ≤ ‖w‖ * q :=
        (mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) f0.le)
          (by positivity)).trans_eq (mul_one _)
      rw [norm_one, hn] at h1; linarith
    rw [norm_div, hn]
    calc ‖w‖ * q * ‖(q : ℂ)‖ ^ n / ‖1 - w * (q : ℂ) ^ (n + 1)‖
        ≤ ‖w‖ * q * ‖(q : ℂ)‖ ^ n / (1 - ‖w‖ * q) :=
          div_le_div₀ (by positivity) le_rfl (sub_pos.mpr hwq) hd
      _ = ‖w‖ * q / (1 - ‖w‖ * q) * ‖(q : ℂ)‖ ^ n := by ring
  unfold zetaQ p13; have f1 := (hs.sum_add_tsum_nat_add 1).symm
  simp only [Finset.sum_range_one, pow_zero, mul_one] at f1
  have f2 : (∑' n : ℕ, ((q : ℂ) ^ (n + 1) / w) / (1 - (q : ℂ) ^ (n + 1) / w)) =
      ∑' n : ℕ, (w⁻¹ * (q : ℂ) ^ (n + 1)) / (1 - w⁻¹ * (q : ℂ) ^ (n + 1)) := by
    congr 1; ext n; simp [div_eq_mul_inv, mul_comm]
  rw [f1, f2]; have h1w : 1 - w ≠ 0 := sub_ne_zero.mpr hne.symm
  have f3 : w / (1 - w) = (1 - w)⁻¹ - 1 := by field_simp; ring
  linear_combination f3

private theorem p16 {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    DifferentiableOn ℂ (zetaQ ↑q) {w : ℂ | q < ‖w‖ ∧ ‖w‖ < 1} := by
  have f0 : DifferentiableOn ℂ (fun w : ℂ => (1 - w)⁻¹ + p13 (q : ℂ) w)
      {w : ℂ | q < ‖w‖ ∧ ‖w‖ < 1} :=
    ((differentiableOn_const (1 : ℂ) |>.sub differentiableOn_id).inv fun w hw h0 => by
      have : w = 1 := (sub_eq_zero.mp h0).symm
      have h2 : ‖w‖ < 1 := hw.2; rw [this, norm_one] at h2; exact lt_irrefl 1 h2).add
      ((p14 hq0 hq1).mono fun w hw => ⟨hw.1, hw.2.trans (one_lt_inv₀ hq0 |>.mpr hq1)⟩)
  refine f0.congr fun w hw => ?_
  exact p15 hq0 hq1 hw.1 (hw.2.trans ((one_lt_inv₀ hq0).mpr hq1)) fun h1 => by
      have h2 : ‖w‖ < 1 := hw.2; rw [h1, norm_one] at h2; exact lt_irrefl 1 h2

private noncomputable def p17 (q w : ℂ) : ℂ := 1 + (1 - w) * (1 + p13 q w)

private theorem p18 {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    DifferentiableOn ℂ (p17 (q : ℂ)) {w : ℂ | q < ‖w‖ ∧ ‖w‖ < q⁻¹} :=
  (differentiableOn_const (1 : ℂ)).add
    (((differentiableOn_const (1 : ℂ)).sub differentiableOn_id).mul
      ((differentiableOn_const (1 : ℂ)).add (p14 hq0 hq1)))

open Complex in
private theorem p19 {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {w : ℂ} (hw1 : q < ‖w‖) (hw2 : ‖w‖ < q⁻¹) (hne : w ≠ 1) :
    (1 - w) * zetaQ ↑q (↑q * w) = p17 (q : ℂ) w := by
  have hw0 : w ≠ 0 := norm_pos_iff.mp (lt_trans hq0 hw1); have hqc := q7 hq0 hq1
  have hq0c : (q : ℂ) ≠ 0 := ofReal_ne_zero.mpr hq0.ne'; have hth : thetaQ ↑q w ≠ 0 := by
    intro h0; obtain ⟨n, hn⟩ := (n9 hq0c hqc hw0).mp h0; by_cases hn0 : n = 0
    · subst hn0; rw [zpow_zero] at hn; exact hne hn
    · have hnm := congr_arg norm hn
      rw [norm_zpow, norm_real, Real.norm_of_nonneg hq0.le] at hnm
      rcases lt_or_gt_of_ne hn0 with hneg | hpos
      · have hle : q⁻¹ ≤ q ^ n := by
          have : -(1 : ℤ) ≥ n := by omega
          simpa using zpow_le_zpow_right_of_le_one₀ hq0 hq1.le this
        linarith
      · have hle : q ^ n ≤ q := by
          have : (1 : ℤ) ≤ n := by omega
          simpa using zpow_le_zpow_right_of_le_one₀ hq0 hq1.le this
        linarith
  rw [q4 hq0c hqc hw0 hth, p15 hq0 hq1 hw1 hw2 hne]; unfold p17
  have h1w : 1 - w ≠ 0 := sub_ne_zero.mpr hne.symm; field_simp; ring

private noncomputable def p20 (p : ℝ) (w : ℂ) : ℂ := qPochhammer (↑p ^ 2 * w) (↑p ^ 3) /
    qPochhammer (↑p * w) (↑p ^ 3)

private theorem p21 {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : 0 < p ^ 3 ∧ p ^ 3 < 1 :=
  ⟨pow_pos hp0 3, pow_lt_one₀ hp0.le hp1 (by norm_num)⟩

open Complex in
private theorem p22 {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    DifferentiableOn ℂ (p20 p) {w : ℂ | ‖w‖ < p⁻¹} := by
  have f0 : ‖((p : ℂ) ^ 3)‖ < 1 := by rw [← ofReal_pow]; exact q7 (p21 hp0 hp1).1 (p21 hp0 hp1).2
  refine (((n5 f0).comp (differentiable_id.const_mul ((p : ℂ) ^ 2))).differentiableOn).div
    (((n5 f0).comp (differentiable_id.const_mul (p : ℂ))).differentiableOn) fun w hw => ?_
  refine m4 ?_ f0
  change ‖w‖ < p⁻¹ at hw; rw [norm_mul, norm_real, Real.norm_of_nonneg hp0.le]
  exact (w5' hp0).mp hw

private theorem p23 (p : ℝ) : p20 p 0 = 1 := by
  simp [p20, m5]

open Complex in
private theorem p24 {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {w : ℂ}
    (h1 : 1 - ↑p * w ≠ 0) (h2 : 1 - ↑p ^ 2 * w ≠ 0) :
    p20 p (↑p ^ 3 * w) = ((1 - ↑p * w) / (1 - ↑p ^ 2 * w)) * p20 p w := by
  have f0 : ‖((p : ℂ) ^ 3)‖ < 1 := by rw [← ofReal_pow]; exact q7 (p21 hp0 hp1).1 (p21 hp0 hp1).2
  unfold p20
  rw [m7 (↑p ^ 2 * w) f0, m7 (↑p * w) f0,
    show ↑p ^ 2 * w * (p : ℂ) ^ 3 = (p : ℂ) ^ 2 * (↑p ^ 3 * w) by ring,
    show ↑p * w * (p : ℂ) ^ 3 = (p : ℂ) * (↑p ^ 3 * w) by ring]
  field_simp

open Complex in
private theorem p25 {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    HasDerivAt (p20 p) (((p : ℂ)⁻¹ + 1 + (p : ℂ))⁻¹) 0 := by
  have hq := p21 hp0 hp1; have f0 : ‖((p : ℂ) ^ 3)‖ < 1 := by rw [← ofReal_pow]; exact q7 hq.1 hq.2
  have f1 : ∀ α : ℂ, HasDerivAt (fun w : ℂ => qPochhammer (α * w) (↑p ^ 3))
      (-α * (1 - (p : ℂ) ^ 3)⁻¹) 0 := fun α => by
    have h0 : HasDerivAt (fun u : ℂ => qPochhammer u ((p : ℂ) ^ 3)) (-qPochhammer 0 ((p : ℂ) ^ 3) *
          ∑' n : ℕ, ((p : ℂ) ^ 3) ^ n / (1 - 0 * ((p : ℂ) ^ 3) ^ n)) 0 :=
      n8 f0 (by rw [m5]; exact one_ne_zero)
    simp only [m5, zero_mul, sub_zero, div_one, neg_one_mul, tsum_geometric_of_norm_lt_one f0] at h0
    have f2 : HasDerivAt (fun w : ℂ => α * w) α 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).const_mul α
    have hc := HasDerivAt.comp (0 : ℂ) (by simpa using h0) f2; exact hc.congr_deriv (by ring)
  have hd := (f1 ((p : ℂ) ^ 2)).div (f1 (p : ℂ)) (by simp [m5]); refine hd.congr_deriv ?_
  simp only [mul_zero, m5]; have f3 : (p : ℂ) ≠ 0 := ofReal_ne_zero.mpr hp0.ne'
  have h1p3 : 1 - (p : ℂ) ^ 3 ≠ 0 := sub_ne_zero.mpr fun h => by
    have := congr_arg norm h.symm; rw [norm_one] at this; linarith
  have hcp : (p : ℂ)⁻¹ + 1 + (p : ℂ) ≠ 0 := by
    have f4 : (p⁻¹ + 1 + p : ℝ) ≠ 0 := (by positivity : 0 < p⁻¹ + 1 + p).ne'
    rw [show ((p : ℂ)⁻¹ + 1 + (p : ℂ)) = ((p⁻¹ + 1 + p : ℝ) : ℂ) by push_cast; rfl]
    exact ofReal_ne_zero.mpr f4
  have hsum : ((p : ℂ) - (p : ℂ) ^ 2) * ((p : ℂ)⁻¹ + 1 + (p : ℂ)) = 1 - (p : ℂ) ^ 3 := by
    field_simp [f3]; ring
  rw [eq_comm, inv_eq_iff_eq_inv]
  have h1 : ((-((p : ℂ) ^ 2) * (1 - (p : ℂ) ^ 3)⁻¹ * 1 -
      1 * (-(p : ℂ) * (1 - (p : ℂ) ^ 3)⁻¹)) / 1 ^ 2) =
      ((p : ℂ) - (p : ℂ) ^ 2) / (1 - (p : ℂ) ^ 3) := by ring
  rw [h1, inv_div, eq_div_iff (fun h => h1p3 (by rw [← hsum, h, zero_mul])), mul_comm]; exact hsum

open Complex Metric circleIntegral in
private theorem p26 {p r : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hr : 0 < r) {a₁ a₂ a₃ : ℂ}
    (h1 : p * r * ‖a₁‖ < 1) (h2 : p * r * ‖a₂‖ < 1) (h3 : p * r * ‖a₃‖ < 1) :
    (∮ z in C(0, r), p20 p (a₁ * z) * p20 p (a₂ * z) * p20 p (a₃ * z) *
        (a₁ + a₂ + a₃ - ((p : ℂ)⁻¹ + 1 + (p : ℂ)) / z) / z) = 0 := by
  set Φ : ℂ → ℂ := fun z => p20 p (a₁ * z) * p20 p (a₂ * z) * p20 p (a₃ * z)
  set c : ℂ := (p : ℂ)⁻¹ + 1 + (p : ℂ); have hΦ_cb : DifferentiableOn ℂ Φ (closedBall 0 r) := by
    have hf : ∀ {a : ℂ}, p * r * ‖a‖ < 1 →
        DifferentiableOn ℂ (fun z : ℂ => p20 p (a * z)) (closedBall 0 r) :=
      fun {a} ha => (p22 hp0 hp1).comp (differentiableOn_id.const_mul a) fun z hz => by
          change ‖a * z‖ < p⁻¹; rw [mem_closedBall, dist_zero_right] at hz; rw [norm_mul, w5' hp0]
          calc p * (‖a‖ * ‖z‖) ≤ p * (‖a‖ * r) := mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hz (norm_nonneg a)) hp0.le
            _ = p * r * ‖a‖ := by ring
            _ < 1 := ha
    exact ((hf h1).mul (hf h2)).mul (hf h3)
  have hΦ0 : Φ 0 = 1 := by simp [Φ, p23]
  have hΦ'_0 : HasDerivAt Φ (c⁻¹ * (a₁ + a₂ + a₃)) 0 := by
    have hs : ∀ a : ℂ, HasDerivAt (fun z : ℂ => p20 p (a * z)) (c⁻¹ * a) 0 := fun a => by
      have hl : HasDerivAt (fun z : ℂ => a * z) a 0 := by
        simpa using (hasDerivAt_id (0 : ℂ)).const_mul a
      exact (HasDerivAt.comp (0 : ℂ) (by simpa using p25 hp0 hp1)
        hl).congr_deriv rfl
    refine (((hs a₁).mul (hs a₂)).mul (hs a₃)).congr_deriv ?_
    simp only [Pi.mul_apply, mul_zero, p23]; ring
  have hΦ_sp : ContinuousOn Φ (sphere (0 : ℂ) r) := hΦ_cb.continuousOn.mono sphere_subset_closedBall
  have hz_ne : ∀ z ∈ sphere (0 : ℂ) r, z ≠ 0 := fun z hz h0 => by
    change z = 0 at h0; rw [mem_sphere, h0, dist_self] at hz; linarith
  have hi1 : CircleIntegrable (fun z : ℂ => (a₁ + a₂ + a₃) * (z⁻¹ * Φ z)) 0 r :=
    (continuousOn_const.fun_mul
      ((ContinuousOn.inv₀ continuousOn_id hz_ne).fun_mul hΦ_sp)).circleIntegrable hr.le
  have hi2 : CircleIntegrable (fun z : ℂ => c * ((z ^ 2)⁻¹ * Φ z)) 0 r :=
    (continuousOn_const.fun_mul
      ((ContinuousOn.inv₀ (continuousOn_id.pow 2) fun z hz => pow_ne_zero 2 (hz_ne z hz)).fun_mul
        hΦ_sp)).circleIntegrable hr.le
  have f0 : (∮ z in C(0, r), Φ z * (a₁ + a₂ + a₃ - c / z) / z) =
      (a₁ + a₂ + a₃) * (∮ z in C(0, r), z⁻¹ * Φ z) - c * (∮ z in C(0, r), (z ^ 2)⁻¹ * Φ z) := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_sub hi1 hi2]
    refine integral_congr hr.le fun z hz => ?_
    have h0 := hz_ne z hz; field_simp
  have f1 : (∮ z in C(0, r), z⁻¹ * Φ z) = 2 * ↑Real.pi * I := by
    have h := Complex.circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
      (c := (0 : ℂ)) (w := (0 : ℂ)) Set.countable_empty (mem_ball_self hr)
      hΦ_cb.continuousOn
      (fun z hz => hΦ_cb.differentiableAt (Metric.closedBall_mem_nhds_of_mem hz.1))
    simpa [hΦ0, smul_eq_mul] using h
  have f2 : (∮ z in C(0, r), (z ^ 2)⁻¹ * Φ z) = 2 * ↑Real.pi * I * (c⁻¹ * (a₁ + a₂ + a₃)) := by
    have hds : DifferentiableOn ℂ (dslope Φ 0) (closedBall 0 r) := (Complex.differentiableOn_dslope
        (Metric.closedBall_mem_nhds_of_mem (mem_ball_self hr))).mpr hΦ_cb
    have h := Complex.circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
      (c := (0 : ℂ)) (w := (0 : ℂ)) Set.countable_empty (mem_ball_self hr)
      hds.continuousOn
      (fun z hz => hds.differentiableAt (Metric.closedBall_mem_nhds_of_mem hz.1))
    rw [dslope_same, hΦ'_0.deriv, smul_eq_mul] at h
    have f3 : CircleIntegrable (fun z : ℂ => (z ^ 2)⁻¹ * Φ z) 0 r :=
      ((ContinuousOn.inv₀ (continuousOn_id.pow 2) fun z hz => pow_ne_zero 2 (hz_ne z hz)).fun_mul
        hΦ_sp).circleIntegrable hr.le
    have f4 : CircleIntegrable (fun z : ℂ => (z ^ 2)⁻¹) 0 r :=
      (ContinuousOn.inv₀ (continuousOn_id.pow 2) fun z hz =>
        pow_ne_zero 2 (hz_ne z hz)).circleIntegrable hr.le
    have f5 : (∮ z in C(0, r), (z ^ 2)⁻¹) = 0 := by
      refine integral_eq_zero_of_hasDerivWithinAt' (f := fun z : ℂ => -z⁻¹) fun z hz => ?_
      have h0 := hz_ne z (by rwa [abs_of_pos hr] at hz)
      exact (((hasDerivAt_id z).inv h0).neg.congr_deriv
        (by change -(-(1 : ℂ) / z ^ 2) = (z ^ 2)⁻¹; ring)).hasDerivWithinAt
    have hc : (∮ z in C(0, r), (z - 0)⁻¹ • dslope Φ 0 z) =
        (∮ z in C(0, r), (z ^ 2)⁻¹ * Φ z) - ∮ z in C(0, r), (z ^ 2)⁻¹ := by
      rw [← integral_sub f3 f4]; refine integral_congr hr.le fun z hz => ?_
      have h0 := hz_ne z hz; rw [dslope_of_ne Φ h0, slope_def_field, hΦ0, smul_eq_mul, sub_zero]
      field_simp
    rw [f5, sub_zero] at hc; rwa [← hc]
  have f6 : c ≠ 0 := by
    have f7 : (p⁻¹ + 1 + p : ℝ) ≠ 0 := (by positivity : 0 < p⁻¹ + 1 + p).ne'
    rw [show c = ((p⁻¹ + 1 + p : ℝ) : ℂ) by simp only [c]; push_cast; rfl]
    exact ofReal_ne_zero.mpr f7
  change (∮ z in C(0, r), Φ z * (a₁ + a₂ + a₃ - c / z) / z) = 0; rw [f0, f1, f2]; field_simp; ring

private theorem p27 {p x u₂ u₃ z : ℂ} (hp : p ≠ 0) (hu₂ : u₂ ≠ 0) (hu₃ : u₃ ≠ 0) :
    let q := p ^ 3; let c := p⁻¹ + 1 + p; let s := u₂⁻¹ + u₃⁻¹
    let A := p ^ 3 * ((u₂ + u₃) * x - p * (1 + p) * u₂ * u₃ * x ^ 2)
    (1 - p * u₂ * x) * (1 - p * u₃ * x) * (1 - p * z * x) * ((q * x + s) * z - c) -
      (1 - p ^ 2 * u₂ * x) * (1 - p ^ 2 * u₃ * x) * (1 - p ^ 2 * z * x) * ((x + s) * z - c) =
      A * (q⁻¹ * (1 - p * z * x) * (1 - p * z / u₂) * (1 - p * z / u₃) -
        (1 - p ^ 2 * z * x) * (1 - p⁻¹ * z / u₂) * (1 - p⁻¹ * z / u₃)) := by
  intro q c s A; simp only [q, c, s, A]; field_simp; ring

open Complex Metric circleIntegral in
open Real (norm_of_nonneg pi) in
private theorem p28a {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {x u₂ u₃ : ℂ} (hx : ‖x‖ < p⁻¹) (hu₂ : ‖u₂‖ = 1) (hu₃ : ‖u₃‖ = 1) :
    let E : ℂ → ℂ := fun z => zetaQ (↑p ^ 3) (↑p ^ 2 * z / u₃) -
      zetaQ (↑p ^ 3) (↑p ^ 2 * z / u₂)
    let h1 : ℂ → ℂ := fun z => p20 p (x * z) * p20 p (u₂⁻¹ * z) * p20 p (u₃⁻¹ * z) *
      ((1 - (↑p)⁻¹ * z / u₂) * (1 - (↑p)⁻¹ * z / u₃) * E z) / z
    (∮ z in C(0, 1), (h1 (↑p ^ 3 * z) - h1 z) / z) = 0 := by
  intro E h1
  have hq := p21 hp0 hp1; have f0 : ‖((p : ℂ) ^ 3)‖ < 1 := by rw [← ofReal_pow]; exact q7 hq.1 hq.2
  have f1 : (p : ℂ) ≠ 0 := ofReal_ne_zero.mpr hp0.ne'; have f2 : (p : ℂ) ^ 3 ≠ 0 := pow_ne_zero 3 f1
  have f3 : u₂ ≠ 0 := fun h => by rw [h, norm_zero] at hu₂; norm_num at hu₂
  have f4 : u₃ ≠ 0 := fun h => by rw [h, norm_zero] at hu₃; norm_num at hu₃
  set c : ℂ := (p : ℂ)⁻¹ + 1 + (p : ℂ)
  set R : ℝ := min p⁻¹ (if x = 0 then p⁻¹ else (p * ‖x‖)⁻¹); have f5 : 1 < R := by
    refine lt_min ((one_lt_inv₀ hp0).mpr hp1) ?_
    split_ifs with hx0
    · exact (one_lt_inv₀ hp0).mpr hp1
    · rw [one_lt_inv₀ (mul_pos hp0 (norm_pos_iff.mpr hx0))]
      exact (w5' hp0).mp hx
  set h1Reg : ℂ → ℂ := fun z => p20 p (x * z) * p20 p (u₂⁻¹ * z) * p20 p (u₃⁻¹ * z) *
      ((1 - (↑p)⁻¹ * z / u₂) * p17 ((p : ℂ) ^ 3) ((↑p)⁻¹ * z / u₃) -
        (1 - (↑p)⁻¹ * z / u₃) * p17 ((p : ℂ) ^ 3) ((↑p)⁻¹ * z / u₂)) / z
  have f6 : DifferentiableOn ℂ h1Reg {z : ℂ | p ^ 4 < ‖z‖ ∧ ‖z‖ < R} := by
    have hfx : DifferentiableOn ℂ (fun z : ℂ => p20 p (x * z)) {z : ℂ | p ^ 4 < ‖z‖ ∧ ‖z‖ < R} :=
      (p22 hp0 hp1).comp (differentiableOn_id.const_mul x) fun z hz => by
        change ‖x * z‖ < p⁻¹; by_cases hx0 : x = 0
        · simp [hx0, hp0]
        · have f7 : ‖z‖ < (p * ‖x‖)⁻¹ :=
            hz.2.trans_le ((min_le_right _ _).trans (by simp [hx0]))
          rw [norm_mul, w5' hp0]; have := (w5' (mul_pos hp0 (norm_pos_iff.mpr hx0))).mp f7; linarith
    have f8 : ∀ {u : ℂ}, ‖u‖ = 1 → DifferentiableOn ℂ (fun z : ℂ => p20 p (u⁻¹ * z))
        {z : ℂ | p ^ 4 < ‖z‖ ∧ ‖z‖ < R} := fun {u} hu =>
      (p22 hp0 hp1).comp (differentiableOn_id.const_mul u⁻¹) fun z hz => by
        change ‖u⁻¹ * z‖ < p⁻¹; rw [norm_mul, norm_inv, hu, inv_one, one_mul]
        exact hz.2.trans_le (min_le_left _ _)
    have f9 : ∀ {u : ℂ}, ‖u‖ = 1 → DifferentiableOn ℂ
        (fun z : ℂ => p17 ((p : ℂ) ^ 3) ((↑p)⁻¹ * z / u))
        {z : ℂ | p ^ 4 < ‖z‖ ∧ ‖z‖ < R} := fun {u} hu => by
      have hd : DifferentiableOn ℂ (p17 ((p ^ 3 : ℝ) : ℂ))
          {w : ℂ | p ^ 3 < ‖w‖ ∧ ‖w‖ < (p ^ 3)⁻¹} := p18 hq.1 hq.2
      rw [ofReal_pow] at hd
      refine hd.comp ((differentiableOn_id.const_mul (p : ℂ)⁻¹).div_const u) fun z hz => ?_
      change p ^ 3 < ‖(↑p)⁻¹ * z / u‖ ∧ ‖(↑p)⁻¹ * z / u‖ < (p ^ 3)⁻¹
      rw [norm_div, norm_mul, hu, div_one, norm_inv, norm_real, norm_of_nonneg hp0.le]
      refine ⟨?_, ?_⟩
      · rw [lt_inv_mul_iff₀ hp0, show p * p ^ 3 = p ^ 4 by ring]; exact hz.1
      · have hz1 : ‖z‖ < p⁻¹ := hz.2.trans_le (min_le_left _ _)
        rw [inv_mul_lt_iff₀ hp0]
        calc ‖z‖ < p⁻¹ := hz1
          _ ≤ p * (p ^ 3)⁻¹ := by
              rw [show p * (p ^ 3)⁻¹ = (p ^ 2)⁻¹ by field_simp]
              exact inv_anti₀ (pow_pos hp0 2) (pow_le_of_le_one hp0.le hp1.le (by norm_num))
    have hlin : ∀ u : ℂ, DifferentiableOn ℂ (fun z : ℂ => 1 - (↑p)⁻¹ * z / u)
        {z : ℂ | p ^ 4 < ‖z‖ ∧ ‖z‖ < R} := fun u =>
      (differentiableOn_const 1).sub ((differentiableOn_id.const_mul _).div_const u)
    exact ((((hfx.mul (f8 hu₂)).mul (f8 hu₃)).mul
      (((hlin u₂).mul (f9 hu₃)).sub ((hlin u₃).mul (f9 hu₂)))).div differentiableOn_id
      fun z hz => norm_pos_iff.mp (lt_trans (pow_pos hp0 4) hz.1))
  have j0 : ∀ {z : ℂ}, p ^ 4 < ‖z‖ → ‖z‖ < R → z ≠ ↑p * u₂ → z ≠ ↑p * u₃ → h1 z = h1Reg z := by
    intro z hz1 hz2 hne2 hne3
    have hsub : ∀ {u : ℂ}, ‖u‖ = 1 → z ≠ (p : ℂ) * u →
        (1 - (↑p)⁻¹ * z / u) * zetaQ (↑p ^ 3) (↑p ^ 2 * z / u) =
          p17 ((p : ℂ) ^ 3) ((↑p)⁻¹ * z / u) := by
      intro u hu hne; have hu0 : u ≠ 0 := fun h => by rw [h, norm_zero] at hu; norm_num at hu
      have j1 : ↑p ^ 2 * z / u = (p : ℂ) ^ 3 * ((↑p)⁻¹ * z / u) := by field_simp
      have hn : ‖(↑p)⁻¹ * z / u‖ = p⁻¹ * ‖z‖ := by
        rw [norm_div, norm_mul, hu, div_one, norm_inv, norm_real, norm_of_nonneg hp0.le]
      have h1 : p ^ 3 < ‖(↑p)⁻¹ * z / u‖ := by
        rw [hn, lt_inv_mul_iff₀ hp0, show p * p ^ 3 = p ^ 4 by ring]; exact hz1
      have h2 : ‖(↑p)⁻¹ * z / u‖ < (p ^ 3)⁻¹ := by
        rw [hn, inv_mul_lt_iff₀ hp0]
        exact (hz2.trans_le (min_le_left _ _)).trans
          (by rw [show p * (p ^ 3)⁻¹ = (p ^ 2)⁻¹ by field_simp]
              exact inv_strictAnti₀ (pow_pos hp0 2) (pow_lt_self_of_lt_one₀ hp0 hp1 (by norm_num)))
      have j2 : (↑p)⁻¹ * z / u ≠ 1 := fun he => hne (by
        have := (div_eq_one_iff_eq hu0).mp he
        calc z = (p : ℂ) * ((↑p)⁻¹ * z) := by field_simp
          _ = (p : ℂ) * u := by rw [this])
      have h := p19 hq.1 hq.2 h1 h2 j2; simp only [ofReal_pow] at h; rwa [j1]
    have j3 : ((1 - (↑p)⁻¹ * z / u₂) * (1 - (↑p)⁻¹ * z / u₃)) * E z =
        (1 - (↑p)⁻¹ * z / u₂) * p17 ((p : ℂ) ^ 3) ((↑p)⁻¹ * z / u₃) -
          (1 - (↑p)⁻¹ * z / u₃) * p17 ((p : ℂ) ^ 3) ((↑p)⁻¹ * z / u₂) := by
      calc ((1 - (↑p)⁻¹ * z / u₂) * (1 - (↑p)⁻¹ * z / u₃)) * E z
          = (1 - (↑p)⁻¹ * z / u₂) * ((1 - (↑p)⁻¹ * z / u₃) * zetaQ (↑p ^ 3) (↑p ^ 2 * z / u₃)) -
            (1 - (↑p)⁻¹ * z / u₃) * ((1 - (↑p)⁻¹ * z / u₂) * zetaQ (↑p ^ 3) (↑p ^ 2 * z / u₂)) := by
            simp only [E]; ring
        _ = _ := by rw [hsub hu₃ hne3, hsub hu₂ hne2]
    simp only [h1, h1Reg, ← j3]
  have s0 : (∮ z in C(0, 1), (h1 (↑p ^ 3 * z) - h1 z) / z) = 0 := by
    have s1 : p ^ 4 < p ^ 3 := pow_lt_pow_right_of_lt_one₀ hp0 hp1 (by norm_num)
    have s2 : ∀ z ∈ sphere (0 : ℂ) 1, h1 z = h1Reg z := fun z hz => by
      have hn : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp hz
      refine j0 (by rw [hn]; exact pow_lt_one₀ hp0.le hp1 (by norm_num)) (by rwa [hn]) (fun h => by
          rw [h, norm_mul, hu₂, mul_one, norm_real, norm_of_nonneg hp0.le] at hn
          exact hp1.ne hn)
        (fun h => by
          rw [h, norm_mul, hu₃, mul_one, norm_real, norm_of_nonneg hp0.le] at hn
          exact hp1.ne hn)
    have s3 : ∀ z ∈ sphere (0 : ℂ) 1, h1 (↑p ^ 3 * z) = h1Reg (↑p ^ 3 * z) := fun z hz => by
      have hn : ‖↑p ^ 3 * z‖ = p ^ 3 := by
        rw [norm_mul, mem_sphere_zero_iff_norm.mp hz,
          mul_one, norm_pow, norm_real, norm_of_nonneg hp0.le]
      have s4 : p ^ 3 < p := pow_lt_self_of_lt_one₀ hp0 hp1 (by norm_num)
      refine j0 (by rwa [hn]) (by rw [hn]; exact hq.2.trans f5) (fun h => by
          rw [h, norm_mul, hu₂, mul_one, norm_real, norm_of_nonneg hp0.le] at hn
          exact s4.ne hn.symm)
        (fun h => by
          rw [h, norm_mul, hu₃, mul_one, norm_real, norm_of_nonneg hp0.le] at hn
          exact s4.ne hn.symm)
    have hci1 : CircleIntegrable (fun z : ℂ => h1Reg (↑p ^ 3 * z) / z) 0 1 := by
      have hc : ContinuousOn (fun z : ℂ => h1Reg (↑p ^ 3 * z)) (sphere (0 : ℂ) 1) :=
        f6.continuousOn.comp (continuousOn_id.const_mul _) fun z hz => by
          change p ^ 4 < ‖↑p ^ 3 * z‖ ∧ ‖↑p ^ 3 * z‖ < R
          rw [norm_mul, mem_sphere_zero_iff_norm.mp hz,
            mul_one, norm_pow, norm_real, norm_of_nonneg hp0.le]
          exact ⟨s1, hq.2.trans f5⟩
      exact (hc.div continuousOn_id fun z hz h0 => by
        change z = 0 at h0
        rw [mem_sphere, h0, dist_self] at hz; norm_num at hz).circleIntegrable zero_le_one
    have hci2 : CircleIntegrable (fun z : ℂ => h1Reg z / z) 0 1 := by
      have hc : ContinuousOn h1Reg (sphere (0 : ℂ) 1) := f6.continuousOn.mono fun z hz => by
          rw [mem_sphere, dist_zero_right] at hz
          exact ⟨hz ▸ pow_lt_one₀ hp0.le hp1 (by norm_num), hz ▸ f5⟩
      exact (hc.div continuousOn_id fun z hz h0 => by
        change z = 0 at h0
        rw [mem_sphere, h0, dist_self] at hz; norm_num at hz).circleIntegrable zero_le_one
    have s5 : (∮ z in C(0, 1), (h1 (↑p ^ 3 * z) - h1 z) / z) =
        (∮ z in C(0, 1), h1Reg (↑p ^ 3 * z) / z) - (∮ z in C(0, 1), h1Reg z / z) := by
      rw [← integral_sub hci1 hci2]; refine integral_congr zero_le_one fun z hz => ?_
      rw [s3 z hz, s2 z hz, sub_div]
    rw [s5, w7 zero_lt_one f2 h1Reg]; have hqn : ‖(p : ℂ) ^ 3‖ * 1 = p ^ 3 := by
      rw [mul_one, norm_pow, norm_real, norm_of_nonneg hp0.le]
    rw [hqn, p10 (pow_pos hp0 4).le s1 hq.2.le f5 f6, sub_self]
  exact s0

open Complex Metric circleIntegral in
open Real (norm_of_nonneg pi) in
private theorem p28 {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {x u₂ u₃ : ℂ} (hx : ‖x‖ < p⁻¹) (hu₂ : ‖u₂‖ = 1) (hu₃ : ‖u₃‖ = 1) :
    (1 - ↑p * u₂ * x) * (1 - ↑p * u₃ * x) * monomialContourIntegral p ((p : ℂ) ^ 3 * x) u₂ u₃ =
      (1 - ↑p ^ 2 * u₂ * x) * (1 - ↑p ^ 2 * u₃ * x) * monomialContourIntegral p x u₂ u₃ := by
  have hq := p21 hp0 hp1; have f0 : ‖((p : ℂ) ^ 3)‖ < 1 := by rw [← ofReal_pow]; exact q7 hq.1 hq.2
  have f1 : (p : ℂ) ≠ 0 := ofReal_ne_zero.mpr hp0.ne'; have f2 : (p : ℂ) ^ 3 ≠ 0 := pow_ne_zero 3 f1
  have f3 : u₂ ≠ 0 := fun h => by rw [h, norm_zero] at hu₂; norm_num at hu₂
  have f4 : u₃ ≠ 0 := fun h => by rw [h, norm_zero] at hu₃; norm_num at hu₃
  set c : ℂ := (p : ℂ)⁻¹ + 1 + (p : ℂ)
  set A : ℂ := (p : ℂ) ^ 3 * ((u₂ + u₃) * x - (p : ℂ) * (1 + (p : ℂ)) * u₂ * u₃ * x ^ 2)
  set E : ℂ → ℂ := fun z => zetaQ ((p : ℂ) ^ 3) ((p : ℂ) ^ 2 * z / u₃) -
    zetaQ ((p : ℂ) ^ 3) ((p : ℂ) ^ 2 * z / u₂)
  set h1 : ℂ → ℂ := fun z => p20 p (x * z) * p20 p (u₂⁻¹ * z) * p20 p (u₃⁻¹ * z) *
      ((1 - (↑p)⁻¹ * z / u₂) * (1 - (↑p)⁻¹ * z / u₃) * E z) / z
  have j4 : ∀ z : ℂ, ‖z‖ = 1 → E (↑p ^ 3 * z) = E z := by
    intro z hz
    have hs : ∀ {u : ℂ}, ‖u‖ = 1 → zetaQ ((p : ℂ) ^ 3) ((p : ℂ) ^ 2 * (↑p ^ 3 * z) / u) =
          zetaQ ((p : ℂ) ^ 3) (↑p ^ 2 * z / u) + 1 := fun {u} hu => by
      have hu0 : u ≠ 0 := fun h => by rw [h, norm_zero] at hu; norm_num at hu
      have hw0 : ↑p ^ 2 * z / u ≠ 0 :=
        div_ne_zero (mul_ne_zero (pow_ne_zero 2 f1) (fun h => by simp [h] at hz)) hu0
      have j5 : ‖↑p ^ 2 * z / u‖ = p ^ 2 := by
        rw [norm_div, norm_mul, norm_pow, hz, hu, mul_one, div_one, norm_real,
          norm_of_nonneg hp0.le]
      have hth : thetaQ ((p : ℂ) ^ 3) (↑p ^ 2 * z / u) ≠ 0 := by
        refine mul_ne_zero (mul_ne_zero (m8 f0) (m4 ?_ f0)) (m4 ?_ f0)
        · rw [j5]; exact pow_lt_one₀ hp0.le hp1 (by norm_num)
        · rw [norm_div, j5, norm_pow, norm_real, norm_of_nonneg hp0.le,
            show p ^ 3 / p ^ 2 = p by field_simp]; exact hp1
      rw [show (p : ℂ) ^ 2 * (↑p ^ 3 * z) / u =
        (p : ℂ) ^ 3 * (↑p ^ 2 * z / u) by ring, q4 f2 f0 hw0 hth]
    simp only [E, hs hu₃, hs hu₂]; ring
  have j6 : ∀ z ∈ sphere (0 : ℂ) 1, (1 - ↑p * u₂ * x) * (1 - ↑p * u₃ * x) *
          (p20 p (↑p ^ 3 * x * z) * p20 p (u₂⁻¹ * z) * p20 p (u₃⁻¹ * z) *
            (↑p ^ 3 * x + u₂⁻¹ + u₃⁻¹ - c / z) * E z) -
        (1 - ↑p ^ 2 * u₂ * x) * (1 - ↑p ^ 2 * u₃ * x) *
          (p20 p (x * z) * p20 p (u₂⁻¹ * z) * p20 p (u₃⁻¹ * z) * (x + u₂⁻¹ + u₃⁻¹ - c / z) * E z) =
        A * (h1 (↑p ^ 3 * z) - h1 z) := by
    intro z hz; have hzn : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp hz
    have j7 : z ≠ 0 := fun h => by simp [h] at hzn
    have j8 : 1 - ↑p * (x * z) ≠ 0 := sub_ne_zero.mpr fun h => by
      have := congr_arg norm h.symm
      rw [norm_one, norm_mul, norm_mul, hzn, mul_one, norm_real, norm_of_nonneg hp0.le] at this
      exact ((w5' hp0).mp hx).ne this
    have j9 : 1 - ↑p ^ 2 * (x * z) ≠ 0 := sub_ne_zero.mpr fun h => by
      have := congr_arg norm h.symm
      rw [norm_one, norm_mul, norm_mul, hzn, mul_one, norm_pow, norm_real,
        norm_of_nonneg hp0.le] at this
      have hlt : p ^ 2 * ‖x‖ < 1 := by
        calc p ^ 2 * ‖x‖ = p * (p * ‖x‖) := by ring
          _ < 1 * 1 := mul_lt_mul' hp1.le ((w5' hp0).mp hx) (by positivity) zero_lt_one
          _ = 1 := one_mul 1
      exact hlt.ne this
    have l0 : 1 - ↑p * (u₂⁻¹ * z) ≠ 0 := sub_ne_zero.mpr fun h => by
      have := congr_arg norm h.symm
      rw [norm_one, norm_mul, norm_mul, norm_inv, hu₂, inv_one, one_mul, hzn, mul_one,
        norm_real, norm_of_nonneg hp0.le] at this
      exact hp1.ne this
    have l1 : 1 - ↑p * (u₃⁻¹ * z) ≠ 0 := sub_ne_zero.mpr fun h => by
      have := congr_arg norm h.symm
      rw [norm_one, norm_mul, norm_mul, norm_inv, hu₃, inv_one, one_mul, hzn, mul_one,
        norm_real, norm_of_nonneg hp0.le] at this
      exact hp1.ne this
    have l2 : 1 - ↑p ^ 2 * (u₂⁻¹ * z) ≠ 0 := sub_ne_zero.mpr fun h => by
      have := congr_arg norm h.symm
      rw [norm_one, norm_mul, norm_mul, norm_inv, hu₂, inv_one, one_mul, hzn, mul_one,
        norm_pow, norm_real, norm_of_nonneg hp0.le] at this
      exact (pow_lt_one₀ hp0.le hp1 (by norm_num)).ne this
    have l3 : 1 - ↑p ^ 2 * (u₃⁻¹ * z) ≠ 0 := sub_ne_zero.mpr fun h => by
      have := congr_arg norm h.symm
      rw [norm_one, norm_mul, norm_mul, norm_inv, hu₃, inv_one, one_mul, hzn, mul_one,
        norm_pow, norm_real, norm_of_nonneg hp0.le] at this
      exact (pow_lt_one₀ hp0.le hp1 (by norm_num)).ne this
    have l4 : p20 p (↑p ^ 3 * x * z) =
        ((1 - ↑p * z * x) / (1 - ↑p ^ 2 * z * x)) * p20 p (x * z) := by
      simpa [mul_assoc, mul_comm, mul_left_comm] using p24 hp0 hp1 j8 j9
    have l5 : h1 (↑p ^ 3 * z) = p20 p (x * z) * p20 p (u₂⁻¹ * z) * p20 p (u₃⁻¹ * z) * E z *
          ((p : ℂ) ^ 3)⁻¹ * (1 - ↑p * z * x) * (1 - ↑p * z / u₂) *
          (1 - ↑p * z / u₃) / ((1 - ↑p ^ 2 * z * x) * z) := by
      simp only [h1, j4 z hzn]
      rw [show x * (↑p ^ 3 * z) = (p : ℂ) ^ 3 * (x * z) by ring,
        show u₂⁻¹ * (↑p ^ 3 * z) = (p : ℂ) ^ 3 * (u₂⁻¹ * z) by ring,
        show u₃⁻¹ * (↑p ^ 3 * z) = (p : ℂ) ^ 3 * (u₃⁻¹ * z) by ring,
        p24 hp0 hp1 j8 j9, p24 hp0 hp1 l0 l2,
        p24 hp0 hp1 l1 l3]
      have hp13 : (↑p)⁻¹ * (↑p ^ 3 * z) = ↑p ^ 2 * z := by
        rw [show (p : ℂ) ^ 3 * z = ↑p * (↑p ^ 2 * z) by ring, inv_mul_cancel_left₀ f1]
      have h12 : (1 - (↑p)⁻¹ * (↑p ^ 3 * z) / u₂) = 1 - ↑p ^ 2 * (u₂⁻¹ * z) := by
        rw [hp13, div_eq_mul_inv]; ring
      have h13 : (1 - (↑p)⁻¹ * (↑p ^ 3 * z) / u₃) = 1 - ↑p ^ 2 * (u₃⁻¹ * z) := by
        rw [hp13, div_eq_mul_inv]; ring
      rw [h12, h13]; have hd1 : 1 - ↑p ^ 2 * z * x ≠ 0 := by
        rwa [show ↑p ^ 2 * z * x = ↑p ^ 2 * (x * z) by ring]
      have h2u : 1 - ↑p * (u₂⁻¹ * z) = 1 - ↑p * z / u₂ := by rw [div_eq_mul_inv]; ring
      have h3u : 1 - ↑p * (u₃⁻¹ * z) = 1 - ↑p * z / u₃ := by rw [div_eq_mul_inv]; ring
      rw [h2u, h3u, show 1 - ↑p * (x * z) = 1 - ↑p * z * x by ring,
        show 1 - ↑p ^ 2 * (x * z) = 1 - ↑p ^ 2 * z * x by ring]
      generalize 1 - ↑p ^ 2 * (u₂⁻¹ * z) = B2 at l2 ⊢
      generalize 1 - ↑p ^ 2 * (u₃⁻¹ * z) = C2 at l3 ⊢; generalize 1 - ↑p ^ 2 * z * x = A2 at hd1 ⊢
      generalize 1 - ↑p * z * x = A1; generalize 1 - ↑p * z / u₂ = B1
      generalize 1 - ↑p * z / u₃ = C1; field_simp [l2, l3, hd1, j7, f1]
    have hwz := p27 (x := x) (z := z) f1 f3 f4; simp only [h1]
    have hd1 : 1 - ↑p ^ 2 * z * x ≠ 0 := by rwa [show ↑p ^ 2 * z * x = ↑p ^ 2 * (x * z) by ring]
    set F0 : ℂ := p20 p (x * z) * p20 p (u₂⁻¹ * z) * p20 p (u₃⁻¹ * z) * E z
    have hsub : ∀ (a b : ℂ), a - b / z = (a * z - b) / z := fun a b => by
      rw [eq_div_iff j7, sub_mul, div_mul_cancel₀ _ j7]
    have l6 := hsub (↑p ^ 3 * x + u₂⁻¹ + u₃⁻¹) c; have l7 := hsub (x + u₂⁻¹ + u₃⁻¹) c
    have ha1 : (1 - ↑p * u₂ * x) * (1 - ↑p * u₃ * x) *
        (p20 p (↑p ^ 3 * x * z) * p20 p (u₂⁻¹ * z) * p20 p (u₃⁻¹ * z) *
          (↑p ^ 3 * x + u₂⁻¹ + u₃⁻¹ - c / z) * E z) =
        F0 / ((1 - ↑p ^ 2 * z * x) * z) *
          ((1 - ↑p * u₂ * x) * (1 - ↑p * u₃ * x) * (1 - ↑p * z * x) *
            ((↑p ^ 3 * x + (u₂⁻¹ + u₃⁻¹)) * z - c)) := by
      rw [l4, l6]; dsimp only [F0]; simp only [div_eq_mul_inv, mul_inv_rev]; ring
    have ha2 : (1 - ↑p ^ 2 * u₂ * x) * (1 - ↑p ^ 2 * u₃ * x) *
        (p20 p (x * z) * p20 p (u₂⁻¹ * z) * p20 p (u₃⁻¹ * z) * (x + u₂⁻¹ + u₃⁻¹ - c / z) * E z) =
        F0 / ((1 - ↑p ^ 2 * z * x) * z) * ((1 - ↑p ^ 2 * u₂ * x) * (1 - ↑p ^ 2 * u₃ * x) *
            (1 - ↑p ^ 2 * z * x) * ((x + (u₂⁻¹ + u₃⁻¹)) * z - c)) := by
      rw [l7]
      have hff : p20 p (x * z) * p20 p (u₂⁻¹ * z) * p20 p (u₃⁻¹ * z) *
          (((x + u₂⁻¹ + u₃⁻¹) * z - c) / z) * E z =
          F0 * ((x + (u₂⁻¹ + u₃⁻¹)) * z - c) / z := by
        dsimp only [F0]; simp only [div_eq_mul_inv]; ring
      rw [hff]; generalize (1 - ↑p ^ 2 * u₂ * x) * (1 - ↑p ^ 2 * u₃ * x) = M2
      generalize 1 - ↑p ^ 2 * z * x = D2 at hd1 ⊢; field_simp [hd1, j7]
    have ha3 : F0 / ((1 - ↑p ^ 2 * z * x) * z) *
        (A * (((p : ℂ) ^ 3)⁻¹ * (1 - ↑p * z * x) * (1 - ↑p * z / u₂) * (1 - ↑p * z / u₃) -
          (1 - ↑p ^ 2 * z * x) * (1 - (↑p)⁻¹ * z / u₂) *
            (1 - (↑p)⁻¹ * z / u₃))) = A * (h1 (↑p ^ 3 * z) - h1 z) := by
      rw [l5]; have l8 : h1 z = F0 * ((1 - (↑p)⁻¹ * z / u₂) * (1 - (↑p)⁻¹ * z / u₃)) / z := by
        dsimp only [F0, h1]; simp only [div_eq_mul_inv]; ring
      rw [l8]
      have hfp : F0 * ((p : ℂ) ^ 3)⁻¹ * (1 - ↑p * z * x) * (1 - ↑p * z / u₂) *
          (1 - ↑p * z / u₃) = F0 * (((p : ℂ) ^ 3)⁻¹ * (1 - ↑p * z * x) *
          (1 - ↑p * z / u₂) * (1 - ↑p * z / u₃)) := by ring
      rw [hfp]
      generalize ((p : ℂ) ^ 3)⁻¹ * (1 - ↑p * z * x) * (1 - ↑p * z / u₂) * (1 - ↑p * z / u₃) = P1
      generalize 1 - ↑p ^ 2 * z * x = D2 at hd1 ⊢; rw [mul_assoc D2]
      generalize (1 - (↑p)⁻¹ * z / u₂) * (1 - (↑p)⁻¹ * z / u₃) = P2; generalize (F0 : ℂ) = FF
      have l9 : FF * P1 / (D2 * z) - FF * P2 / z = FF / (D2 * z) * (P1 - D2 * P2) := by
        field_simp [hd1, j7]
      rw [l9]; simp only [div_eq_mul_inv, mul_inv_rev]; ring
    rw [ha1, ha2, ← mul_sub, hwz, ha3]
  have s0 : (∮ z in C(0, 1), (h1 ((p : ℂ) ^ 3 * z) - h1 z) / z) = 0 := p28a hp0 hp1 hx hu₂ hu₃
  have s6 : ContinuousOn E (sphere (0 : ℂ) 1) := by
    have hs : ∀ {u : ℂ}, ‖u‖ = 1 → ContinuousOn (fun z : ℂ => zetaQ ((p : ℂ) ^ 3) ((p : ℂ) ^ 2 *
      z / u))
          (sphere (0 : ℂ) 1) := fun {u} hu => by
      have hd := (p16 hq.1 hq.2).continuousOn; rw [ofReal_pow] at hd
      refine hd.comp ((continuousOn_id.const_mul _).div_const u) fun z hz => ?_
      change p ^ 3 < ‖↑p ^ 2 * z / u‖ ∧ ‖↑p ^ 2 * z / u‖ < 1
      rw [norm_div, norm_mul, norm_pow, hu, div_one, mem_sphere_zero_iff_norm.mp hz, mul_one,
        norm_real, norm_of_nonneg hp0.le]
      exact ⟨pow_lt_pow_right_of_lt_one₀ hp0 hp1 (by norm_num),
        pow_lt_one₀ hp0.le hp1 (by norm_num)⟩
    exact (hs hu₃).sub (hs hu₂)
  have s7 : ∀ a : ℂ, ‖a‖ < p⁻¹ → CircleIntegrable
      (fun z : ℂ => p20 p (a * z) * p20 p (u₂⁻¹ * z) * p20 p (u₃⁻¹ * z) *
        (a + u₂⁻¹ + u₃⁻¹ - c / z) * E z / z) 0 1 := by
    intro a ha
    have hf : ∀ b : ℂ, ‖b‖ < p⁻¹ →
        ContinuousOn (fun z : ℂ => p20 p (b * z)) (sphere (0 : ℂ) 1) := fun b hb =>
      (p22 hp0 hp1).continuousOn.comp (continuousOn_id.const_mul b) fun z hz => by
          change ‖b * z‖ < p⁻¹; simpa [norm_mul, mem_sphere_zero_iff_norm.mp hz] using hb
    have s8 : ‖u₂⁻¹‖ < p⁻¹ := by rw [norm_inv, hu₂, inv_one]; exact (one_lt_inv₀ hp0).mpr hp1
    have s9 : ‖u₃⁻¹‖ < p⁻¹ := by rw [norm_inv, hu₃, inv_one]; exact (one_lt_inv₀ hp0).mpr hp1
    have u0 : ∀ z ∈ sphere (0 : ℂ) 1, z ≠ 0 := fun z hz h0 => by
      change z = 0 at h0; rw [mem_sphere, h0, dist_self] at hz; norm_num at hz
    exact ((((((hf a ha).mul (hf u₂⁻¹ s8)).mul (hf u₃⁻¹ s9)).mul
      (continuousOn_const.sub (continuousOn_const.div continuousOn_id u0))).mul s6).div
      continuousOn_id u0).circleIntegrable zero_le_one
  have u1 : ‖(p : ℂ) ^ 3 * x‖ < p⁻¹ := by
    rw [norm_mul, norm_pow, norm_real, norm_of_nonneg hp0.le]
    calc p ^ 3 * ‖x‖ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right hq.2.le (norm_nonneg x)
      _ = ‖x‖ := one_mul _
      _ < p⁻¹ := hx
  have u2 : ∀ a : ℂ, monomialContourIntegral p a u₂ u₃ = (2 * ↑pi * I)⁻¹ * ∮ z in C(0, 1),
          p20 p (a * z) * p20 p (u₂⁻¹ * z) * p20 p (u₃⁻¹ * z) *
            (a + u₂⁻¹ + u₃⁻¹ - c / z) * E z / z := fun a => by
    unfold monomialContourIntegral p20; congr 1; refine integral_congr zero_le_one fun z _ => ?_
    dsimp only [c, E]
    rw [show a * z = z * a by ring, show u₂⁻¹ * z = z / u₂ by rw [div_eq_mul_inv]; ring,
      show u₃⁻¹ * z = z / u₃ by rw [div_eq_mul_inv]; ring]
    simp only [← mul_assoc, ← mul_div_assoc]
  rw [u2 ((p : ℂ) ^ 3 * x), u2 x]
  suffices h0 : (1 - ↑p * u₂ * x) * (1 - ↑p * u₃ * x) * (∮ z in C(0, 1),
          p20 p ((p : ℂ) ^ 3 * x * z) * p20 p (u₂⁻¹ * z) * p20 p (u₃⁻¹ * z) *
            ((p : ℂ) ^ 3 * x + u₂⁻¹ + u₃⁻¹ - c / z) * E z / z) -
      (1 - ↑p ^ 2 * u₂ * x) * (1 - ↑p ^ 2 * u₃ * x) * (∮ z in C(0, 1),
          p20 p (x * z) * p20 p (u₂⁻¹ * z) * p20 p (u₃⁻¹ * z) *
            (x + u₂⁻¹ + u₃⁻¹ - c / z) * E z / z) = 0 by
    exact eq_of_sub_eq_zero (by
      have hlin : ∀ (k b1 b2 i1 i2 : ℂ), b1 * (k * i1) - b2 * (k * i2) = k * (b1 * i1 - b2 * i2) :=
        fun _ _ _ _ _ => by ring
      rw [hlin, h0, mul_zero])
  have hci1 : CircleIntegrable (fun z : ℂ => (1 - ↑p * u₂ * x) * (1 - ↑p * u₃ * x) *
        (p20 p ((p : ℂ) ^ 3 * x * z) * p20 p (u₂⁻¹ * z) * p20 p (u₃⁻¹ * z) *
          ((p : ℂ) ^ 3 * x + u₂⁻¹ + u₃⁻¹ - c / z) * E z / z)) 0 1 :=
    (s7 ((p : ℂ) ^ 3 * x) u1).const_mul _
  have hci2 : CircleIntegrable (fun z : ℂ => (1 - ↑p ^ 2 * u₂ * x) * (1 - ↑p ^ 2 * u₃ * x) *
        (p20 p (x * z) * p20 p (u₂⁻¹ * z) * p20 p (u₃⁻¹ * z) *
          (x + u₂⁻¹ + u₃⁻¹ - c / z) * E z / z)) 0 1 :=
    (s7 x hx).const_mul _
  rw [← integral_const_mul, ← integral_const_mul, ← integral_sub hci1 hci2]
  have hc2 : (∮ z in C(0, 1), ((1 - ↑p * u₂ * x) * (1 - ↑p * u₃ * x) *
          (p20 p ((p : ℂ) ^ 3 * x * z) * p20 p (u₂⁻¹ * z) * p20 p (u₃⁻¹ * z) *
            ((p : ℂ) ^ 3 * x + u₂⁻¹ + u₃⁻¹ - c / z) * E z / z) -
        (1 - ↑p ^ 2 * u₂ * x) * (1 - ↑p ^ 2 * u₃ * x) *
          (p20 p (x * z) * p20 p (u₂⁻¹ * z) * p20 p (u₃⁻¹ * z) *
            (x + u₂⁻¹ + u₃⁻¹ - c / z) * E z / z))) =
      A * ∮ z in C(0, 1), (h1 ((p : ℂ) ^ 3 * z) - h1 z) / z := by
    rw [← integral_const_mul]; refine integral_congr zero_le_one fun z hz => ?_
    have hp := j6 z hz
    calc _ = ((1 - ↑p * u₂ * x) * (1 - ↑p * u₃ * x) *
            (p20 p ((p : ℂ) ^ 3 * x * z) * p20 p (u₂⁻¹ * z) * p20 p (u₃⁻¹ * z) *
              ((p : ℂ) ^ 3 * x + u₂⁻¹ + u₃⁻¹ - c / z) * E z) -
          (1 - ↑p ^ 2 * u₂ * x) * (1 - ↑p ^ 2 * u₃ * x) *
            (p20 p (x * z) * p20 p (u₂⁻¹ * z) * p20 p (u₃⁻¹ * z) *
              (x + u₂⁻¹ + u₃⁻¹ - c / z) * E z)) / z := by ring
      _ = A * ((h1 ((p : ℂ) ^ 3 * z) - h1 z) / z) := by rw [hp, mul_div_assoc]
  rw [hc2, s0, mul_zero]

open Complex Filter Finset Metric circleIntegral in
private theorem p30a {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {x u₂ u₃ : ℂ} (hu₂ : ‖u₂‖ = 1) (hu₃ : ‖u₃‖ = 1) :
    Tendsto (fun N : ℕ => monomialContourIntegral p (((p : ℂ) ^ 3) ^ N * x) u₂ u₃)
      atTop (nhds (monomialContourIntegral p 0 u₂ u₃)) := by
  have hq := p21 hp0 hp1
  have f0 : ‖((p : ℂ) ^ 3)‖ < 1 := by rw [← ofReal_pow]; exact q7 hq.1 hq.2
  have f1 : Tendsto (fun N : ℕ => monomialContourIntegral p (((p : ℂ) ^ 3) ^ N * x) u₂ u₃)
      atTop (nhds (monomialContourIntegral p 0 u₂ u₃)) := by
    set K : ℂ → ℂ := fun z => p20 p (u₂⁻¹ * z) * p20 p (u₃⁻¹ * z) *
        (zetaQ (↑p ^ 3) (↑p ^ 2 * z / u₃) - zetaQ (↑p ^ 3) (↑p ^ 2 * z / u₂))
    have hK_cont : ContinuousOn K (sphere (0 : ℂ) 1) := by
      have hf : ∀ {u : ℂ}, ‖u‖ = 1 →
          ContinuousOn (fun z : ℂ => p20 p (u⁻¹ * z)) (sphere (0 : ℂ) 1) := fun {u} hu =>
        (p22 hp0 hp1).continuousOn.comp (continuousOn_id.const_mul u⁻¹) fun z hz => by
            change ‖u⁻¹ * z‖ < p⁻¹
            rw [norm_mul, norm_inv, hu, inv_one, mem_sphere_zero_iff_norm.mp hz, mul_one]
            exact (one_lt_inv₀ hp0).mpr hp1
      have f2 : ∀ {u : ℂ}, ‖u‖ = 1 → ContinuousOn (fun z : ℂ => zetaQ (↑p ^ 3) (↑p ^ 2 * z / u))
            (sphere (0 : ℂ) 1) := fun {u} hu => by
        have hd := (p16 hq.1 hq.2).continuousOn; rw [ofReal_pow] at hd
        refine hd.comp ((continuousOn_id.const_mul _).div_const u) fun z hz => ?_
        change p ^ 3 < ‖↑p ^ 2 * z / u‖ ∧ ‖↑p ^ 2 * z / u‖ < 1
        rw [norm_div, norm_mul, norm_pow, hu, div_one, mem_sphere_zero_iff_norm.mp hz, mul_one,
          norm_real, Real.norm_of_nonneg hp0.le]
        exact ⟨pow_lt_pow_right_of_lt_one₀ hp0 hp1 (by norm_num),
          pow_lt_one₀ hp0.le hp1 (by norm_num)⟩
      exact ((hf hu₂).mul (hf hu₃)).mul ((f2 hu₃).sub (f2 hu₂))
    obtain ⟨B, hB⟩ := (isCompact_sphere (0 : ℂ) 1).exists_bound_of_continuousOn hK_cont
    set B' : ℝ := max B 1; have hB' : 0 < B' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hf2_cont : ContinuousAt (p20 p) 0 := (p22 hp0 hp1).continuousOn.continuousAt
        ((isOpen_lt continuous_norm continuous_const).mem_nhds (by simp [hp0]))
    set c0 : ℝ := 2 + (p⁻¹ + 1 + p); have hc0 : 0 < c0 := by positivity
    refine Tendsto.const_mul _ ?_
    rw [Metric.tendsto_nhds]; intro e₀ hε₀; set e : ℝ := e₀ / (2 * Real.pi)
    have hε : 0 < e := div_pos hε₀ Real.two_pi_pos
    obtain ⟨η, hη, hf2_ball⟩ := Metric.continuousAt_iff.mp hf2_cont
      (min 1 (e / (4 * B' * c0))) (lt_min zero_lt_one (by positivity))
    have ha_lim : Tendsto (fun N : ℕ => ‖((p : ℂ) ^ 3) ^ N * x‖) atTop (nhds 0) := by
      have : (fun N : ℕ => ‖((p : ℂ) ^ 3) ^ N * x‖) =
          fun N : ℕ => ‖(p : ℂ) ^ 3‖ ^ N * ‖x‖ := by ext N; rw [norm_mul, norm_pow]
      rw [this]
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) f0).mul_const ‖x‖
    set d : ℝ := min (min η (p⁻¹ / 2)) (e / (8 * B'))
    have hδ : 0 < d := lt_min (lt_min hη (by positivity)) (by positivity)
    filter_upwards [ha_lim.eventually (gt_mem_nhds hδ)] with N hN
    set a : ℂ := ((p : ℂ) ^ 3) ^ N * x; have haδ : ‖a‖ < d := hN
    have f3 : ‖a‖ < p⁻¹ := (haδ.trans_le ((min_le_left _ _).trans (min_le_right _ _))).trans
      (half_lt_self (inv_pos.mpr hp0))
    have f4 : ∀ z ∈ sphere (0 : ℂ) 1, z ≠ 0 := fun z hz h0 => by
      change z = 0 at h0; rw [mem_sphere, h0, dist_self] at hz; norm_num at hz
    have f5 : ∀ b : ℂ, ‖b‖ < p⁻¹ → CircleIntegrable
        (fun z : ℂ => (qPochhammer (↑p ^ 2 * z * b) (↑p ^ 3) / qPochhammer (↑p * z * b) (↑p ^ 3)) *
          (qPochhammer (↑p ^ 2 * z / u₂) (↑p ^ 3) / qPochhammer (↑p * z / u₂) (↑p ^ 3)) *
          (qPochhammer (↑p ^ 2 * z / u₃) (↑p ^ 3) / qPochhammer (↑p * z / u₃) (↑p ^ 3)) *
          (b + u₂⁻¹ + u₃⁻¹ - ((p : ℂ)⁻¹ + 1 + (p : ℂ)) / z) *
          (zetaQ (↑p ^ 3) (↑p ^ 2 * z / u₃) -
            zetaQ (↑p ^ 3) (↑p ^ 2 * z / u₂)) / z) 0 1 := fun b hb => by
      have hfb : ContinuousOn (fun z : ℂ => p20 p (b * z)) (sphere (0 : ℂ) 1) :=
        (p22 hp0 hp1).continuousOn.comp (continuousOn_id.const_mul b) fun z hz => by
            change ‖b * z‖ < p⁻¹; simpa [norm_mul, mem_sphere_zero_iff_norm.mp hz] using hb
      have hcg : ContinuousOn (fun z : ℂ => p20 p (b * z) *
          (b + u₂⁻¹ + u₃⁻¹ - ((p : ℂ)⁻¹ + 1 + (p : ℂ)) / z) * K z / z) (sphere (0 : ℂ) 1) :=
        (((hfb.mul (continuousOn_const.sub (continuousOn_const.div continuousOn_id f4))).mul
          hK_cont).div continuousOn_id f4)
      refine (hcg.circleIntegrable zero_le_one).congr fun z _ => ?_
      simp only [K, p20, div_eq_mul_inv]; ring_nf
    have f6 : ‖(0 : ℂ)‖ < p⁻¹ := by rw [norm_zero (E := ℂ)]; exact inv_pos.mpr hp0
    rw [dist_eq_norm, ← integral_sub (f5 a f3) (f5 0 f6)]
    have f7 := norm_integral_le_of_norm_le_const
      (c := (0 : ℂ)) (R := 1) (C := e / 2) (f := fun z : ℂ =>
        (qPochhammer (↑p ^ 2 * z * a) (↑p ^ 3) / qPochhammer (↑p * z * a) (↑p ^ 3)) *
          (qPochhammer (↑p ^ 2 * z / u₂) (↑p ^ 3) / qPochhammer (↑p * z / u₂) (↑p ^ 3)) *
          (qPochhammer (↑p ^ 2 * z / u₃) (↑p ^ 3) / qPochhammer (↑p * z / u₃) (↑p ^ 3)) *
          (a + u₂⁻¹ + u₃⁻¹ - ((p : ℂ)⁻¹ + 1 + (p : ℂ)) / z) *
          (zetaQ (↑p ^ 3) (↑p ^ 2 * z / u₃) - zetaQ (↑p ^ 3) (↑p ^ 2 * z / u₂)) / z -
        (qPochhammer (↑p ^ 2 * z * 0) (↑p ^ 3) / qPochhammer (↑p * z * 0) (↑p ^ 3)) *
          (qPochhammer (↑p ^ 2 * z / u₂) (↑p ^ 3) / qPochhammer (↑p * z / u₂) (↑p ^ 3)) *
          (qPochhammer (↑p ^ 2 * z / u₃) (↑p ^ 3) / qPochhammer (↑p * z / u₃) (↑p ^ 3)) *
          (0 + u₂⁻¹ + u₃⁻¹ - ((p : ℂ)⁻¹ + 1 + (p : ℂ)) / z) *
          (zetaQ (↑p ^ 3) (↑p ^ 2 * z / u₃) - zetaQ (↑p ^ 3) (↑p ^ 2 * z / u₂)) / z)
      zero_le_one fun z hz => by
      have f8 : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp hz
      have f9 : (qPochhammer (↑p ^ 2 * z * a) (↑p ^ 3) / qPochhammer (↑p * z * a) (↑p ^ 3)) *
            (qPochhammer (↑p ^ 2 * z / u₂) (↑p ^ 3) / qPochhammer (↑p * z / u₂) (↑p ^ 3)) *
            (qPochhammer (↑p ^ 2 * z / u₃) (↑p ^ 3) / qPochhammer (↑p * z / u₃) (↑p ^ 3)) *
            (a + u₂⁻¹ + u₃⁻¹ - ((p : ℂ)⁻¹ + 1 + (p : ℂ)) / z) *
            (zetaQ (↑p ^ 3) (↑p ^ 2 * z / u₃) - zetaQ (↑p ^ 3) (↑p ^ 2 * z / u₂)) / z -
          (qPochhammer (↑p ^ 2 * z * 0) (↑p ^ 3) / qPochhammer (↑p * z * 0) (↑p ^ 3)) *
            (qPochhammer (↑p ^ 2 * z / u₂) (↑p ^ 3) / qPochhammer (↑p * z / u₂) (↑p ^ 3)) *
            (qPochhammer (↑p ^ 2 * z / u₃) (↑p ^ 3) / qPochhammer (↑p * z / u₃) (↑p ^ 3)) *
            (0 + u₂⁻¹ + u₃⁻¹ - ((p : ℂ)⁻¹ + 1 + (p : ℂ)) / z) *
            (zetaQ (↑p ^ 3) (↑p ^ 2 * z / u₃) - zetaQ (↑p ^ 3) (↑p ^ 2 * z / u₂)) / z =
          (p20 p (a * z) * a +
            (p20 p (a * z) - 1) * (u₂⁻¹ + u₃⁻¹ - ((p : ℂ)⁻¹ + 1 + (p : ℂ)) / z)) *
            K z / z := by
        simp only [K, p20, mul_zero, m5, zero_add, div_eq_mul_inv]; ring_nf
      rw [f9, norm_div, f8, div_one, norm_mul]; have haz_η : dist (a * z) 0 < η := by
        rw [dist_zero_right, norm_mul, f8, mul_one]
        exact haδ.trans_le ((min_le_left _ _).trans (min_le_left _ _))
      have j0 : ‖p20 p (a * z) - 1‖ < min 1 (e / (4 * B' * c0)) := by
        simpa [p23, dist_eq_norm] using hf2_ball haz_η
      have j1 : ‖p20 p (a * z)‖ ≤ 2 := by
        have := j0.le.trans (min_le_left _ _)
        calc ‖p20 p (a * z)‖ = ‖(p20 p (a * z) - 1) + 1‖ := by ring_nf
          _ ≤ ‖p20 p (a * z) - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
          _ ≤ 2 := by rw [norm_one]; linarith
      have j2 : ‖u₂⁻¹ + u₃⁻¹ - ((p : ℂ)⁻¹ + 1 + (p : ℂ)) / z‖ ≤ c0 := by
        have h1 := norm_sub_le (u₂⁻¹ + u₃⁻¹) (((p : ℂ)⁻¹ + 1 + (p : ℂ)) / z)
        have h2 := norm_add_le u₂⁻¹ u₃⁻¹
        rw [norm_inv, norm_inv, hu₂, hu₃, inv_one] at h2; rw [norm_div, f8, div_one] at h1
        have h3 : ‖(p : ℂ)⁻¹ + 1 + (p : ℂ)‖ = p⁻¹ + 1 + p := by
          have : (p : ℂ)⁻¹ + 1 + (p : ℂ) = ((p⁻¹ + 1 + p : ℝ) : ℂ) := by push_cast; rfl
          rw [this, norm_real, Real.norm_of_nonneg (by positivity)]
        rw [h3] at h1; simp only [c0]; linarith
      have ht1 : ‖p20 p (a * z) * a‖ ≤ e / (4 * B') := by
        rw [norm_mul]
        calc ‖p20 p (a * z)‖ * ‖a‖
            ≤ 2 * (e / (8 * B')) := mul_le_mul j1
              (haδ.le.trans (min_le_right _ _)) (norm_nonneg a) zero_le_two
          _ = e / (4 * B') := by ring
      have ht2 : ‖(p20 p (a * z) - 1) *
          (u₂⁻¹ + u₃⁻¹ - ((p : ℂ)⁻¹ + 1 + (p : ℂ)) / z)‖ ≤ e / (4 * B') := by
        rw [norm_mul]
        calc _ ≤ (e / (4 * B' * c0)) * c0 :=
              mul_le_mul (j0.le.trans (min_le_right _ _)) j2 (norm_nonneg _) (by positivity)
          _ = e / (4 * B') := by field_simp
      have j3 : ‖K z‖ ≤ B' := (hB z hz).trans (le_max_left _ _)
      calc _ ≤ (e / (4 * B') + e / (4 * B')) * B' :=
            mul_le_mul ((norm_add_le _ _).trans (add_le_add ht1 ht2)) j3
              (norm_nonneg _) (by positivity)
        _ = e / 2 := by field_simp; ring
    have j4 : 2 * Real.pi * 1 * (e / 2) = e₀ / 2 := by
      dsimp only [e]; field_simp [Real.pi_ne_zero]
    linarith
  exact f1

open Complex Filter Finset Metric circleIntegral in
private theorem p30 {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {x u₂ u₃ : ℂ} (hx : ‖x‖ < p⁻¹) (hu₂ : ‖u₂‖ = 1) (hu₃ : ‖u₃‖ = 1) :
    monomialContourIntegral p x u₂ u₃ = (qPochhammer ((p : ℂ) * u₂ * x) ((p : ℂ) ^ 3) *
        qPochhammer ((p : ℂ) * u₃ * x) ((p : ℂ) ^ 3) /
        (qPochhammer ((p : ℂ) ^ 2 * u₂ * x) ((p : ℂ) ^ 3) * qPochhammer ((p : ℂ) ^ 2 * u₃ *
          x) ((p : ℂ) ^ 3))) *
        monomialContourIntegral p 0 u₂ u₃ := by
  have hq := p21 hp0 hp1; have f0 : ‖((p : ℂ) ^ 3)‖ < 1 := by rw [← ofReal_pow]; exact q7 hq.1 hq.2
  have hiter : ∀ N : ℕ, (∏ n ∈ range N, (1 - ↑p ^ 2 * u₂ * x * ((p : ℂ) ^ 3) ^ n)) *
        (∏ n ∈ range N, (1 - ↑p ^ 2 * u₃ * x * ((p : ℂ) ^ 3) ^ n)) *
        monomialContourIntegral p x u₂ u₃ =
      (∏ n ∈ range N, (1 - ↑p * u₂ * x * ((p : ℂ) ^ 3) ^ n)) *
        (∏ n ∈ range N, (1 - ↑p * u₃ * x * ((p : ℂ) ^ 3) ^ n)) *
        monomialContourIntegral p (((p : ℂ) ^ 3) ^ N * x) u₂ u₃ := by
    intro N
    induction N with
    | zero => simp
    | succ m ih =>
      have hxm : ‖((p : ℂ) ^ 3) ^ m * x‖ < p⁻¹ := by
        rw [norm_mul, norm_pow, norm_pow, norm_real, Real.norm_of_nonneg hp0.le]
        calc (p ^ 3) ^ m * ‖x‖ ≤ 1 * ‖x‖ :=
              mul_le_mul_of_nonneg_right (pow_le_one₀ hq.1.le hq.2.le) (norm_nonneg x)
          _ < p⁻¹ := by rwa [one_mul]
      have hst := p28 hp0 hp1 hxm hu₂ hu₃
      rw [show (p : ℂ) ^ 3 * (((p : ℂ) ^ 3) ^ m * x) = ((p : ℂ) ^ 3) ^ (m + 1) * x by
        rw [pow_succ']; ring] at hst
      simp only [prod_range_succ]
      generalize monomialContourIntegral p x u₂ u₃ = Lx at ih ⊢
      generalize monomialContourIntegral p (((p : ℂ) ^ 3) ^ m * x) u₂ u₃ = Lm at ih hst ⊢
      generalize monomialContourIntegral p (((p : ℂ) ^ 3) ^ (m + 1) * x) u₂ u₃ = Ln at hst ⊢
      generalize ∏ n ∈ range m, (1 - ↑p ^ 2 * u₂ * x * ((p : ℂ) ^ 3) ^ n) = A2 at ih ⊢
      generalize ∏ n ∈ range m, (1 - ↑p ^ 2 * u₃ * x * ((p : ℂ) ^ 3) ^ n) = B2 at ih ⊢
      generalize ∏ n ∈ range m, (1 - ↑p * u₂ * x * ((p : ℂ) ^ 3) ^ n) = A1 at ih ⊢
      generalize ∏ n ∈ range m, (1 - ↑p * u₃ * x * ((p : ℂ) ^ 3) ^ n) = B1 at ih ⊢
      linear_combination (1 - ↑p ^ 2 * u₂ * (((p : ℂ) ^ 3) ^ m * x)) *
        (1 - ↑p ^ 2 * u₃ * (((p : ℂ) ^ 3) ^ m * x)) * ih - A1 * B1 * hst
  have f1 := p30a hp0 hp1 (x := x) hu₂ hu₃
  have j5 : ∀ α : ℂ, Tendsto (fun N : ℕ => ∏ n ∈ range N, (1 - α * ((p : ℂ) ^ 3) ^ n))
      atTop (nhds (qPochhammer α ((p : ℂ) ^ 3))) := fun α =>
    (n7 f0 (‖α‖ + 1)).tendsto_at (by simp [mem_ball])
  have hL := ((j5 ((p : ℂ) ^ 2 * u₂ * x)).mul
    (j5 ((p : ℂ) ^ 2 * u₃ * x))).mul_const (monomialContourIntegral p x u₂ u₃)
  have hR := (((j5 ((p : ℂ) * u₂ * x)).mul (j5 ((p : ℂ) * u₃ *
    x))).mul f1).congr fun N => (hiter N).symm
  have heq := tendsto_nhds_unique hL hR
  have j6 : qPochhammer ((p : ℂ) ^ 2 * u₂ * x) ((p : ℂ) ^ 3) *
      qPochhammer ((p : ℂ) ^ 2 * u₃ * x) ((p : ℂ) ^ 3) ≠ 0 := by
    have hs : ∀ {u : ℂ}, ‖u‖ = 1 → qPochhammer ((p : ℂ) ^ 2 * u *
      x) ((p : ℂ) ^ 3) ≠ 0 := fun {u} hu => m4 (by
        rw [norm_mul, norm_mul, hu, mul_one, norm_pow, norm_real, Real.norm_of_nonneg hp0.le]
        calc p ^ 2 * ‖x‖ = p * (p * ‖x‖) := by ring
          _ < 1 * 1 := mul_lt_mul' hp1.le ((w5' hp0).mp hx) (by positivity) zero_lt_one
          _ = 1 := one_mul 1) f0
    exact mul_ne_zero (hs hu₂) (hs hu₃)
  have j7 : monomialContourIntegral p x u₂ u₃ * (qPochhammer ((p : ℂ) ^ 2 * u₂ * x) ((p : ℂ) ^ 3) *
        qPochhammer ((p : ℂ) ^ 2 * u₃ * x) ((p : ℂ) ^ 3)) =
      qPochhammer ((p : ℂ) * u₂ * x) ((p : ℂ) ^ 3) * qPochhammer ((p : ℂ) * u₃ * x) ((p : ℂ) ^ 3) *
        monomialContourIntegral p 0 u₂ u₃ := by rw [mul_comm]; exact heq
  rw [(eq_div_iff j6).mpr j7, mul_div_right_comm]

private noncomputable def p31 (p : ℝ) (y : ℂ) : ℝ := (max p (p * ‖y‖) + min p⁻¹ (p⁻¹ * ‖y‖)) / 2

private noncomputable def p32 (p : ℝ) (y z : ℂ) : ℂ := p20 p (y⁻¹ * z) * p20 p z *
    (y⁻¹ + 1 - ((p : ℂ)⁻¹ + 1 + (p : ℂ)) / z) *
    (zetaQ (↑p ^ 3) (↑p ^ 2 * z) - zetaQ (↑p ^ 3) (↑p ^ 2 * z / y))

open Complex in
private noncomputable def p33 (p : ℝ) (y : ℂ) : ℂ := (2 * ↑Real.pi * I)⁻¹ *
    ∮ z in C(0, p31 p y), p32 p y z / z

private noncomputable def p34 (p : ℝ) (y : ℂ) : ℂ := ((p : ℂ) * qPochhammer (↑p ^ 3) (↑p ^ 3) *
      qPochhammer (↑p ^ 4) (↑p ^ 3) /
      qPochhammer (↑p ^ 2) (↑p ^ 3) ^ 2) *
    (qPochhammer y ((p : ℂ) ^ 3) * qPochhammer (↑p ^ 3 / y) (↑p ^ 3) /
      (y * qPochhammer (↑p ^ 2 * y) (↑p ^ 3) * qPochhammer (↑p ^ 2 / y) (↑p ^ 3)))

private theorem p35 {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {y : ℂ} (hy1 : p ^ 2 < ‖y‖) (hy2 : ‖y‖ < (p ^ 2)⁻¹) :
    max p (p * ‖y‖) < min p⁻¹ (p⁻¹ * ‖y‖) := by
  have hy0 : 0 < ‖y‖ := lt_trans (pow_pos hp0 2) hy1
  have f0 : p < p⁻¹ := lt_trans hp1 ((one_lt_inv₀ hp0).mpr hp1)
  refine max_lt (lt_min f0 ?_) (lt_min ?_ ?_)
  · rw [lt_inv_mul_iff₀ hp0, ← sq]; exact hy1
  · rw [w5' hp0, ← mul_assoc, ← sq]
    exact (w5' (pow_pos hp0 2)).mp hy2
  · exact mul_lt_mul_of_pos_right f0 hy0

private theorem p36 {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {y : ℂ} (hy1 : p ^ 2 < ‖y‖) (hy2 : ‖y‖ < (p ^ 2)⁻¹) :
    max p (p * ‖y‖) < p31 p y ∧ p31 p y < min p⁻¹ (p⁻¹ * ‖y‖) := by
  have h := p35 hp0 hp1 hy1 hy2; unfold p31; exact ⟨by linarith, by linarith⟩

open Complex in
private theorem p37 {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    DifferentiableOn ℂ (fun w : ℂ => zetaQ (↑p ^ 3) (↑p ^ 2 * w))
      {w : ℂ | p < ‖w‖ ∧ ‖w‖ < (p ^ 2)⁻¹} := by
  have hq := p21 hp0 hp1; have hd := p16 hq.1 hq.2; rw [ofReal_pow] at hd
  refine hd.comp (differentiableOn_id.const_mul _) fun w hw => ?_
  change p ^ 3 < ‖↑p ^ 2 * w‖ ∧ ‖↑p ^ 2 * w‖ < 1
  rw [norm_mul, norm_pow, norm_real, Real.norm_of_nonneg hp0.le]
  exact ⟨by calc p ^ 3 = p ^ 2 * p := by ring
            _ < p ^ 2 * ‖w‖ := mul_lt_mul_of_pos_left hw.1 (pow_pos hp0 2),
    (w5' (pow_pos hp0 2)).mp hw.2⟩

private theorem p38 {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {y : ℂ} (hy0 : y ≠ 0) :
    DifferentiableOn ℂ (p32 p y) {z : ℂ | max p (p * ‖y‖) < ‖z‖ ∧ ‖z‖ < min p⁻¹ (p⁻¹ * ‖y‖)} := by
  have f0 : 0 < ‖y‖ := norm_pos_iff.mpr hy0
  have f1 : p⁻¹ ≤ (p ^ 2)⁻¹ :=
    inv_anti₀ (pow_pos hp0 2) (pow_le_of_le_one hp0.le hp1.le (by norm_num))
  have hf1 : DifferentiableOn ℂ (fun z : ℂ => p20 p (y⁻¹ * z))
      {z : ℂ | max p (p * ‖y‖) < ‖z‖ ∧ ‖z‖ < min p⁻¹ (p⁻¹ * ‖y‖)} :=
    (p22 hp0 hp1).comp (differentiableOn_id.const_mul y⁻¹) fun z hz => by
      change ‖y⁻¹ * z‖ < p⁻¹; have h2 : ‖z‖ < p⁻¹ * ‖y‖ := hz.2.trans_le (min_le_right _ _)
      rw [norm_mul, norm_inv, inv_mul_lt_iff₀ f0, mul_comm]; exact h2
  have hf2 : DifferentiableOn ℂ (p20 p)
      {z : ℂ | max p (p * ‖y‖) < ‖z‖ ∧ ‖z‖ < min p⁻¹ (p⁻¹ * ‖y‖)} :=
    (p22 hp0 hp1).mono fun z hz => hz.2.trans_le (min_le_left _ _)
  have f2 : DifferentiableOn ℂ (fun z : ℂ => y⁻¹ + 1 - ((p : ℂ)⁻¹ + 1 + (p : ℂ)) / z)
      {z : ℂ | max p (p * ‖y‖) < ‖z‖ ∧ ‖z‖ < min p⁻¹ (p⁻¹ * ‖y‖)} :=
    (differentiableOn_const _).sub ((differentiableOn_const _).div differentiableOn_id
      fun z hz => norm_pos_iff.mp (lt_trans hp0 ((le_max_left _ _).trans_lt hz.1)))
  have hz1 : DifferentiableOn ℂ (fun z : ℂ => zetaQ (↑p ^ 3) (↑p ^ 2 * z))
      {z : ℂ | max p (p * ‖y‖) < ‖z‖ ∧ ‖z‖ < min p⁻¹ (p⁻¹ * ‖y‖)} :=
    (p37 hp0 hp1).mono fun z hz =>
      ⟨(le_max_left _ _).trans_lt hz.1, (hz.2.trans_le (min_le_left _ _)).trans_le f1⟩
  have hz2 : DifferentiableOn ℂ (fun z : ℂ => zetaQ (↑p ^ 3) (↑p ^ 2 * z / y))
      {z : ℂ | max p (p * ‖y‖) < ‖z‖ ∧ ‖z‖ < min p⁻¹ (p⁻¹ * ‖y‖)} := by
    have f3 := (p37 hp0 hp1).comp (differentiableOn_id.div_const y)
      (s := {z : ℂ | max p (p * ‖y‖) < ‖z‖ ∧ ‖z‖ < min p⁻¹ (p⁻¹ * ‖y‖)}) fun z hz => by
        change p < ‖z / y‖ ∧ ‖z / y‖ < (p ^ 2)⁻¹; rw [norm_div, lt_div_iff₀ f0, div_lt_iff₀ f0]
        exact ⟨(le_max_right _ _).trans_lt hz.1, (hz.2.trans_le (min_le_right _ _)).trans_le
            (mul_le_mul_of_nonneg_right f1 f0.le)⟩
    exact f3.congr fun z _ => by dsimp; rw [mul_div_assoc]
  exact (((hf1.mul hf2).mul f2).mul (hz1.sub hz2))

open Complex in
private theorem p39 {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {y : ℂ} (hy1 : p ^ 2 < ‖y‖) (hy2 : ‖y‖ < (p ^ 2)⁻¹)
    {r : ℝ} (hr1 : max p (p * ‖y‖) < r) (hr2 : r < min p⁻¹ (p⁻¹ * ‖y‖)) :
    p33 p y = (2 * ↑Real.pi * I)⁻¹ * ∮ z in C(0, r), p32 p y z / z := by
  have hy0 : y ≠ 0 := norm_pos_iff.mp (lt_trans (pow_pos hp0 2) hy1); have f0 := p36 hp0 hp1 hy1 hy2
  have ha : 0 ≤ max p (p * ‖y‖) := hp0.le.trans (le_max_left _ _); have hd := p38 hp0 hp1 hy0
  unfold p33; congr 1; rcases le_total (p31 p y) r with hle | hle
  · exact p10 ha f0.1 hle hr2 hd
  · exact (p10 ha hr1 hle f0.2 hd).symm

open Metric circleIntegral in
private theorem p40 {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {u₂ u₃ : ℂ} (hu₂ : ‖u₂‖ = 1) (hu₃ : ‖u₃‖ = 1) :
    monomialContourIntegral p 0 u₂ u₃ = u₃⁻¹ * p33 p (u₂ / u₃) := by
  have f0 : u₃ ≠ 0 := fun h => by rw [h, norm_zero] at hu₃; norm_num at hu₃
  have f1 : ‖u₂ / u₃‖ = 1 := by rw [norm_div, hu₂, hu₃, div_one]
  have hy1 : p ^ 2 < ‖u₂ / u₃‖ := by rw [f1]; exact pow_lt_one₀ hp0.le hp1 (by norm_num)
  have hy2 : ‖u₂ / u₃‖ < (p ^ 2)⁻¹ := by
    rw [f1, one_lt_inv₀ (pow_pos hp0 2)]; exact pow_lt_one₀ hp0.le hp1 (by norm_num)
  rw [p39 hp0 hp1 hy1 hy2 (r := 1)
    (by rw [f1]; simpa using hp1) (by rw [f1]; simpa using (one_lt_inv₀ hp0).mpr hp1)]
  have f2 := w7 zero_lt_one (inv_ne_zero f0) (p32 p (u₂ / u₃))
  rw [norm_inv, hu₃, inv_one, one_mul] at f2
  rw [← f2, ← mul_assoc, mul_comm u₃⁻¹, mul_assoc, ← integral_const_mul]
  unfold monomialContourIntegral; congr 1; refine integral_congr zero_le_one fun z hz => ?_
  have hz0 : z ≠ 0 := fun h0 => by
      rw [mem_sphere, h0, dist_self] at hz; norm_num at hz
  simp only [p32, p20, mul_zero, m5, div_one, one_mul, zero_add]
  have ha1 : (u₂ / u₃)⁻¹ * (u₃⁻¹ * z) = z / u₂ := by field_simp
  have ha2 : (p : ℂ) ^ 2 * (u₃⁻¹ * z) = ↑p ^ 2 * z / u₃ := by ring
  have ha3 : ↑p ^ 2 * z / u₃ / (u₂ / u₃) = ↑p ^ 2 * z / u₂ := by field_simp
  have ha4 : u₃⁻¹ * ((u₂ / u₃)⁻¹ + 1 - ((p : ℂ)⁻¹ + 1 + (p : ℂ)) / (u₃⁻¹ * z)) =
      u₂⁻¹ + u₃⁻¹ - ((p : ℂ)⁻¹ + 1 + (p : ℂ)) / z := by field_simp
  rw [ha1, ha2, ha3, show (p : ℂ) ^ 2 * (z / u₂) = ↑p ^ 2 * z / u₂ by ring,
    show (p : ℂ) * (z / u₂) = ↑p * z / u₂ by ring,
    show (p : ℂ) * (u₃⁻¹ * z) = ↑p * z / u₃ by ring]
  calc _ = (qPochhammer (↑p ^ 2 * z / u₂) (↑p ^ 3) / qPochhammer (↑p * z / u₂) (↑p ^ 3)) *
        (qPochhammer (↑p ^ 2 * z / u₃) (↑p ^ 3) / qPochhammer (↑p * z / u₃) (↑p ^ 3)) *
        (u₂⁻¹ + u₃⁻¹ - ((p : ℂ)⁻¹ + 1 + (p : ℂ)) / z) *
        (zetaQ (↑p ^ 3) (↑p ^ 2 * z / u₃) - zetaQ (↑p ^ 3) (↑p ^ 2 * z / u₂)) / z := by ring
    _ = _ := by rw [← ha4]; ring

private theorem p41 {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : p33 p 1 = 0 := by
  unfold p33
  have hr : 0 < p31 p 1 := lt_trans hp0 ((le_max_left _ _).trans_lt
      (p36 hp0 hp1 (by simp [pow_lt_one₀ hp0.le hp1])
        (by simp [one_lt_inv₀ (pow_pos hp0 2), pow_lt_one₀ hp0.le hp1])).1)
  have hz : (∮ z in C(0, p31 p 1), p32 p 1 z / z) = ∮ _ in C((0 : ℂ), p31 p 1), (0 : ℂ) :=
    circleIntegral.integral_congr hr.le fun z _ => by simp [p32]
  rw [hz, show (∮ _ in C((0 : ℂ), p31 p 1), (0 : ℂ)) = 0 by simp [circleIntegral], mul_zero]

open Complex Filter MeasureTheory Metric in
private theorem p42 {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    DifferentiableOn ℂ (p33 p) {y : ℂ | p ^ 2 < ‖y‖ ∧ ‖y‖ < (p ^ 2)⁻¹} := by
  set S : Set ℂ := {y : ℂ | p ^ 2 < ‖y‖ ∧ ‖y‖ < (p ^ 2)⁻¹}
  have hS : IsOpen S := w9 (p ^ 2) (p ^ 2)⁻¹; intro y0 hy₀; set r : ℝ := p31 p y0
  have f0 := p36 hp0 hp1 hy₀.1 hy₀.2
  have hr0 : 0 < r := lt_trans hp0 ((le_max_left _ _).trans_lt f0.1)
  have f1 : p < r := (le_max_left _ _).trans_lt f0.1
  have f2 : r < p⁻¹ := f0.2.trans_le (min_le_left _ _)
  set V : Set ℂ := {y : ℂ | p * r < ‖y‖ ∧ ‖y‖ < p⁻¹ * r} ∩ S
  have hV_open : IsOpen V := (w9 (p * r) (p⁻¹ * r)).inter hS; have hy0_V : y0 ∈ V := by
    refine ⟨⟨?_, ?_⟩, hy₀⟩
    · have : r < p⁻¹ * ‖y0‖ := f0.2.trans_le (min_le_right _ _)
      exact (lt_inv_mul_iff₀ hp0).mp this
    · have : p * ‖y0‖ < r := (le_max_right _ _).trans_lt f0.1
      rw [← lt_inv_mul_iff₀ hp0] at this; exact this
  obtain ⟨d, hδ, hballV⟩ := isOpen_iff.mp hV_open y0 hy0_V; set ρ : ℝ := d / 2
  have hρ : 0 < ρ := half_pos hδ
  have hcb_V : closedBall y0 ρ ⊆ V := (Metric.closedBall_subset_ball (half_lt_self hδ)).trans hballV
  have hG_loc : ∀ y ∈ ball y0 ρ, p33 p y = (2 * ↑Real.pi * I)⁻¹ *
        (I * ∫ θ in (0 : ℝ)..2 * Real.pi, p32 p y (circleMap 0 r θ)) := by
    intro y hy; obtain ⟨⟨h1, h2⟩, hyS⟩ := hcb_V (ball_subset_closedBall hy)
    rw [p39 hp0 hp1 hyS.1 hyS.2 (r := r) (max_lt f1 (by
        rw [inv_eq_one_div, one_div_mul_eq_div, lt_div_iff₀ hp0] at h2; linarith))
      (lt_min f2 (by
        rw [inv_eq_one_div, one_div_mul_eq_div, lt_div_iff₀ hp0]; linarith)),
      w6 hr0]
  have f3 : ∀ z ∈ sphere (0 : ℂ) r, DifferentiableOn ℂ (fun y : ℂ => p32 p y z) V := by
    intro z hz; have hzn : ‖z‖ = r := mem_sphere_zero_iff_norm.mp hz
    have hy_ne : ∀ y ∈ V, y ≠ 0 := fun y hy => norm_pos_iff.mp (lt_trans (mul_pos hp0 hr0) hy.1.1)
    have hf1 : DifferentiableOn ℂ (fun y : ℂ => p20 p (y⁻¹ * z)) V := (p22 hp0 hp1).comp
        ((differentiableOn_inv.mono hy_ne).mul_const z) fun y hy => by
          change ‖y⁻¹ * z‖ < p⁻¹
          rw [norm_mul, norm_inv, hzn, inv_mul_lt_iff₀ (lt_trans (mul_pos hp0 hr0) hy.1.1),
            inv_eq_one_div, mul_one_div, lt_div_iff₀ hp0, mul_comm]
          exact hy.1.1
    have hlin : DifferentiableOn ℂ (fun y : ℂ => y⁻¹ + 1 - ((p : ℂ)⁻¹ + 1 + (p : ℂ)) / z) V :=
      ((differentiableOn_inv.mono hy_ne).add (differentiableOn_const 1)).sub
        (differentiableOn_const _)
    have hz2 : DifferentiableOn ℂ (fun y : ℂ => zetaQ (↑p ^ 3) (↑p ^ 2 * z / y)) V := by
      have hc := (p37 hp0 hp1).comp
        ((differentiableOn_const z).div differentiableOn_id hy_ne) fun y hy => by
          change p < ‖z / y‖ ∧ ‖z / y‖ < (p ^ 2)⁻¹
          have hyn : 0 < ‖y‖ := lt_trans (mul_pos hp0 hr0) hy.1.1
          rw [norm_div, hzn, lt_div_iff₀ hyn, div_lt_iff₀ hyn]
          refine ⟨by
            have h2 := hy.1.2
            rw [inv_eq_one_div, one_div_mul_eq_div, lt_div_iff₀ hp0] at h2; linarith, ?_⟩
          calc r = p⁻¹ * (p * r) := by field_simp
            _ < p⁻¹ * ‖y‖ := mul_lt_mul_of_pos_left hy.1.1 (inv_pos.mpr hp0)
            _ ≤ (p ^ 2)⁻¹ * ‖y‖ := mul_le_mul_of_nonneg_right
                (inv_anti₀ (pow_pos hp0 2) (pow_le_of_le_one hp0.le hp1.le (by norm_num))) hyn.le
      exact hc.congr fun y _ => by dsimp; rw [mul_div_assoc]
    exact (((hf1.mul_const _).mul hlin).mul ((differentiableOn_const _).sub hz2))
  have f4 : ContinuousOn (fun q : ℂ × ℂ => p32 p q.1 q.2) (closedBall y0 ρ ×ˢ sphere (0 : ℂ) r) :=
    by
    have hy_ne : ∀ q ∈ closedBall y0 ρ ×ˢ sphere (0 : ℂ) r, q.1 ≠ 0 :=
      fun q hq => norm_pos_iff.mp (lt_trans (mul_pos hp0 hr0) (hcb_V hq.1).1.1)
    have f5 : ∀ q ∈ closedBall y0 ρ ×ˢ sphere (0 : ℂ) r, q.2 ≠ 0 :=
      fun q hq h0 => by have hs := hq.2; rw [mem_sphere, h0, dist_self] at hs; linarith
    have hq_norm : ∀ q ∈ closedBall y0 ρ ×ˢ sphere (0 : ℂ) r,
        ‖q.2‖ = r ∧ p * r < ‖q.1‖ ∧ ‖q.1‖ < p⁻¹ * r := fun q hq =>
      ⟨by simpa [mem_sphere, dist_zero_right] using hq.2,
        (hcb_V hq.1).1.1, (hcb_V hq.1).1.2⟩
    have hf1 : ContinuousOn (fun q : ℂ × ℂ => p20 p (q.1⁻¹ * q.2))
        (closedBall y0 ρ ×ˢ sphere (0 : ℂ) r) :=
      (p22 hp0 hp1).continuousOn.comp
        ((continuousOn_fst.inv₀ hy_ne).mul continuousOn_snd) fun q hq => by
          obtain ⟨hzn, h1, _⟩ := hq_norm q hq; change ‖q.1⁻¹ * q.2‖ < p⁻¹
          rw [norm_mul, norm_inv, hzn, inv_mul_lt_iff₀ (lt_trans (mul_pos hp0 hr0) h1),
            inv_eq_one_div, mul_one_div, lt_div_iff₀ hp0, mul_comm]; exact h1
    have hf2 : ContinuousOn (fun q : ℂ × ℂ => p20 p q.2) (closedBall y0 ρ ×ˢ sphere (0 : ℂ) r) :=
      (p22 hp0 hp1).continuousOn.comp continuousOn_snd fun q hq => by
        change ‖q.2‖ < p⁻¹; rw [(hq_norm q hq).1]; exact f2
    have hlin : ContinuousOn (fun q : ℂ × ℂ => q.1⁻¹ + 1 - ((p : ℂ)⁻¹ + 1 + (p : ℂ)) / q.2)
        (closedBall y0 ρ ×ˢ sphere (0 : ℂ) r) :=
      ((continuousOn_fst.inv₀ hy_ne).add continuousOn_const).sub
        (continuousOn_const.div continuousOn_snd f5)
    have hz1 : ContinuousOn (fun q : ℂ × ℂ => zetaQ (↑p ^ 3) ((p : ℂ) ^ 2 * q.2))
        (closedBall y0 ρ ×ˢ sphere (0 : ℂ) r) :=
      (p37 hp0 hp1).continuousOn.comp continuousOn_snd fun q hq => by
        change p < ‖q.2‖ ∧ ‖q.2‖ < (p ^ 2)⁻¹; rw [(hq_norm q hq).1]
        exact ⟨f1, f2.trans_le
          (inv_anti₀ (pow_pos hp0 2) (pow_le_of_le_one hp0.le hp1.le (by norm_num)))⟩
    have hz2 : ContinuousOn (fun q : ℂ × ℂ => zetaQ (↑p ^ 3) ((p : ℂ) ^ 2 * q.2 / q.1))
        (closedBall y0 ρ ×ˢ sphere (0 : ℂ) r) := by
      have hc := (p37 hp0 hp1).continuousOn.comp (continuousOn_snd.div continuousOn_fst hy_ne)
        (s := closedBall y0 ρ ×ˢ sphere (0 : ℂ) r) fun q hq => by
          obtain ⟨hzn, h1, h2⟩ := hq_norm q hq
          have hyn : 0 < ‖q.1‖ := lt_trans (mul_pos hp0 hr0) h1
          change p < ‖q.2 / q.1‖ ∧ ‖q.2 / q.1‖ < (p ^ 2)⁻¹
          rw [norm_div, hzn, lt_div_iff₀ hyn, div_lt_iff₀ hyn]
          refine ⟨by
            rw [inv_eq_one_div, one_div_mul_eq_div, lt_div_iff₀ hp0] at h2; linarith, ?_⟩
          calc r = p⁻¹ * (p * r) := by field_simp
            _ < p⁻¹ * ‖q.1‖ := mul_lt_mul_of_pos_left h1 (inv_pos.mpr hp0)
            _ ≤ (p ^ 2)⁻¹ * ‖q.1‖ := mul_le_mul_of_nonneg_right
                (inv_anti₀ (pow_pos hp0 2) (pow_le_of_le_one hp0.le hp1.le (by norm_num))) hyn.le
      exact hc.congr fun q _ => by dsimp; rw [mul_div_assoc]
    exact (((hf1.mul hf2).mul hlin).mul (hz1.sub hz2))
  obtain ⟨M, hM⟩ := ((isCompact_closedBall y0 ρ).prod (isCompact_sphere (0 : ℂ) r))
    |>.exists_bound_of_continuousOn f4
  set M' : ℝ := max M 1; have hM' : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hderiv_bound : ∀ z ∈ sphere (0 : ℂ) r, ∀ y ∈ ball y0 (ρ / 2),
      ‖deriv (fun u : ℂ => p32 p u z) y‖ ≤ 4 * M' / ρ := by
    intro z hz y hy; have hcb_y : closedBall y (ρ / 2) ⊆ closedBall y0 ρ := fun u hu => by
      rw [mem_closedBall] at hu ⊢; have := mem_ball.mp hy; linarith [dist_triangle u y y0]
    have f6 : DifferentiableOn ℂ (fun u : ℂ => p32 p u z)
        (closedBall y (ρ / 2)) := (f3 z hz).mono (hcb_y.trans hcb_V)
    have hdc : DiffContOnCl ℂ (fun u : ℂ => p32 p u z) (ball y (ρ / 2)) :=
      ⟨f6.mono ball_subset_closedBall, by
        rw [closure_ball y (half_pos hρ).ne']; exact f6.continuousOn⟩
    have hle := norm_deriv_le_of_forall_mem_sphere_norm_le (C := M') (half_pos hρ) hdc
      fun w hw => (hM (w, z) ⟨hcb_y (sphere_subset_closedBall hw), hz⟩).trans (le_max_left _ _)
    calc ‖deriv (fun u : ℂ => p32 p u z) y‖ ≤ M' / (ρ / 2) := hle
      _ = 2 * M' / ρ := by ring
      _ ≤ 4 * M' / ρ := by gcongr; norm_num
  have f7 : HasDerivAt (fun y : ℂ => ∫ θ in (0 : ℝ)..2 * Real.pi, p32 p y (circleMap 0 r θ))
      (∫ θ in (0 : ℝ)..2 * Real.pi, deriv (fun u : ℂ => p32 p u (circleMap 0 r θ)) y0) y0 := by
    have hcm_sp : ∀ θ : ℝ, circleMap (0 : ℂ) r θ ∈ sphere (0 : ℂ) r :=
      fun θ => circleMap_mem_sphere (0 : ℂ) hr0.le θ
    have f8 : ∀ y ∈ ball y0 (ρ / 2),
        Continuous fun θ : ℝ => p32 p y (circleMap 0 r θ) := fun y hy =>
      by
        have hy_cb : y ∈ closedBall y0 ρ :=
          ball_subset_closedBall (ball_subset_ball (half_le_self hρ.le) hy)
        refine continuous_iff_continuousAt.mpr fun θ => ?_
        have hpt : (y, circleMap (0 : ℂ) r θ) ∈ closedBall y0 ρ ×ˢ sphere (0 : ℂ) r := ⟨hy_cb,
          hcm_sp θ⟩
        have f9 : ContinuousAt (fun t : ℝ => (y, circleMap (0 : ℂ) r t)) θ :=
          (continuous_const.prodMk (continuous_circleMap 0 r)).continuousAt
        exact ContinuousWithinAt.continuousAt
          (ContinuousWithinAt.comp (f := fun t : ℝ => (y, circleMap (0 : ℂ) r t))
            (s := Set.univ) (t := closedBall y0 ρ ×ˢ sphere (0 : ℂ) r)
            (f4 _ hpt) f9.continuousWithinAt (fun t _ => ⟨hy_cb, hcm_sp t⟩))
          Filter.univ_mem
    have j0 : ∀ᶠ y : ℂ in nhds y0, AEStronglyMeasurable (fun θ : ℝ => p32 p y (circleMap 0 r θ))
          (volume.restrict (Set.Ioc 0 (2 * Real.pi))) := by
      filter_upwards [ball_mem_nhds y0 (half_pos hρ)] with y hy
      exact (f8 y hy).aestronglyMeasurable
    have j1 : Integrable (fun θ : ℝ => p32 p y0 (circleMap 0 r θ))
        (volume.restrict (Set.Ioc 0 (2 * Real.pi))) :=
      (f8 y0 (mem_ball_self (half_pos hρ))).continuousOn.integrableOn_Icc.mono_set
        Set.Ioc_subset_Icc_self
    have j2 : AEStronglyMeasurable (fun θ : ℝ => deriv (fun u : ℂ => p32 p u (circleMap 0 r θ)) y0)
        (volume.restrict (Set.Ioc 0 (2 * Real.pi))) := by
      refine aestronglyMeasurable_of_tendsto_ae atTop (f := fun (n : ℕ) (θ : ℝ) =>
          (((ρ / 4) / ((n : ℝ) + 1) : ℝ) : ℂ)⁻¹ *
            (p32 p (y0 + ((ρ / 4) / ((n : ℝ) + 1) : ℝ)) (circleMap 0 r θ) -
              p32 p y0 (circleMap 0 r θ))) (fun n => ?_) ?_
      · have j3 : y0 + (((ρ / 4) / ((n : ℝ) + 1) : ℝ) : ℂ) ∈ ball y0 (ρ / 2) := by
          rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_real,
            Real.norm_of_nonneg (by positivity)]
          have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
          calc (ρ / 4) / ((n : ℝ) + 1) ≤ (ρ / 4) / 1 := by gcongr
            _ < ρ / 2 := by linarith
        exact (((f8 _ j3).sub
          (f8 y0 (mem_ball_self (half_pos hρ)))).const_mul _).aestronglyMeasurable
      · refine Eventually.of_forall fun θ => ?_
        have hhd : HasDerivAt (fun u : ℂ => p32 p u (circleMap 0 r θ))
            (deriv (fun u : ℂ => p32 p u (circleMap 0 r θ)) y0) y0 :=
          ((f3 _ (hcm_sp θ)).differentiableAt (hV_open.mem_nhds hy0_V)).hasDerivAt
        have h0 : Tendsto (fun n : ℕ => (ρ / 4) / ((n : ℝ) + 1)) atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        have h0c : Tendsto (fun n : ℕ => (((ρ / 4) / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (nhds 0) := by
          simpa only [Function.comp_def, ofReal_zero] using
            continuous_ofReal.continuousAt.tendsto.comp h0
        have h0' : Tendsto (fun n : ℕ => (((ρ / 4) / ((n : ℝ) + 1) : ℝ) : ℂ))
            atTop (nhdsWithin 0 {0}ᶜ) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h0c
            (Eventually.of_forall fun n => by
              simp only [Set.mem_compl_iff, Set.mem_singleton_iff, ofReal_eq_zero]
              positivity)
        simpa only [Function.comp_def, smul_eq_mul] using hhd.tendsto_slope_zero.comp h0'
    have j4 : ∀ᵐ θ : ℝ ∂volume.restrict (Set.Ioc 0 (2 * Real.pi)), ∀ y ∈ ball y0 (ρ / 2),
          ‖deriv (fun u : ℂ => p32 p u (circleMap 0 r θ)) y‖ ≤ 4 * M' / ρ :=
      Eventually.of_forall fun θ y hy => hderiv_bound _ (hcm_sp θ) y hy
    have j5 : IntegrableOn (fun _ : ℝ => 4 * M' / ρ) (Set.Ioc 0 (2 * Real.pi)) volume :=
      integrableOn_const (hs := measure_Ioc_lt_top.ne)
    have j6 : ∀ᵐ θ : ℝ ∂volume.restrict (Set.Ioc 0 (2 * Real.pi)), ∀ y ∈ ball y0 (ρ / 2),
          HasDerivAt (fun u : ℂ => p32 p u (circleMap 0 r θ))
            (deriv (fun u : ℂ => p32 p u (circleMap 0 r θ)) y) y :=
      Eventually.of_forall fun θ y hy => ((f3 _ (hcm_sp θ)).differentiableAt (hV_open.mem_nhds
          (hcb_V (ball_subset_closedBall (ball_subset_ball (by linarith) hy))))).hasDerivAt
    have j7 := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (ball_mem_nhds y0 (half_pos hρ)) j0 j1 j2 j4 j5 j6).2
    simpa only [intervalIntegral.integral_of_le Real.two_pi_pos.le] using j7
  have j8 := ((f7.const_mul I).const_mul (2 * ↑Real.pi * I)⁻¹).congr_of_eventuallyEq
    (by filter_upwards [ball_mem_nhds y0 hρ] with y hy; exact hG_loc y hy)
  exact j8.differentiableAt.differentiableWithinAt

private theorem p43 {p y z : ℂ} (hp : p ≠ 0) (hy : y ≠ 0) :
    let q := p ^ 3; let c := p⁻¹ + 1 + p; let A := p ^ 2 * (1 + p - p ^ 2 * y)
    let C := -p * (1 - p * y - p ^ 2 * y)
    p ^ 2 * (1 - p * y) * (1 - p⁻¹ * z / y) * ((q⁻¹ * y⁻¹ + 1) * z - c) +
      A * (1 - p⁻¹ * z) * (1 - p⁻¹ * z / y) =
      C * (1 - p⁻¹ * z / y) * (1 - p ^ (-2 : ℤ) * z / y) := by
  intro q c A C; simp only [q, c, A, C, zpow_neg, show (2 : ℤ) = (2 : ℕ) from rfl, zpow_natCast]
  field_simp; ring

private theorem p44 {p y z : ℂ} (hp : p ≠ 0) (hy : y ≠ 0) :
    let q := p ^ 3; let c := p⁻¹ + 1 + p; let A := p ^ 2 * (1 + p - p ^ 2 * y)
    let C := -p * (1 - p * y - p ^ 2 * y)
    (1 - p ^ 2 * y) * (1 - p ^ (-2 : ℤ) * z / y) * ((y⁻¹ + 1) * z - c) +
      A * q⁻¹ * (1 - p * z) * (1 - p ^ (-2 : ℤ) * z / y) =
      C * (1 - p⁻¹ * z / y) * (1 - p ^ (-2 : ℤ) * z / y) := by
  intro q c A C; simp only [q, c, A, C, zpow_neg, show (2 : ℤ) = (2 : ℕ) from rfl, zpow_natCast]
  field_simp; ring

open Complex Metric circleIntegral in
open Real (norm_of_nonneg pi rpow_add rpow_lt_one rpow_natCast rpow_neg rpow_one rpow_pos_of_pos) in
open Real (rpow_sub) in
private theorem p45 {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {y : ℂ} (hy1 : p⁻¹ < ‖y‖) (hy2 : ‖y‖ < (p ^ 2)⁻¹) :
    (p : ℂ) ^ 2 * (1 - ↑p * y) * p33 p (↑p ^ 3 * y) = (1 - ↑p ^ 2 * y) * p33 p y := by
  have hq := p21 hp0 hp1; have f0 : ‖((p : ℂ) ^ 3)‖ < 1 := by rw [← ofReal_pow]; exact q7 hq.1 hq.2
  have f1 : (p : ℂ) ≠ 0 := ofReal_ne_zero.mpr hp0.ne'; have f2 : (p : ℂ) ^ 3 ≠ 0 := pow_ne_zero 3 f1
  have f3 : 0 < ‖y‖ := lt_trans (inv_pos.mpr hp0) hy1; have hy0 : y ≠ 0 := norm_pos_iff.mp f3
  have f4 : Real.log p < 0 := Real.log_neg hp0 hp1; set α : ℝ := Real.log ‖y‖ / (-Real.log p)
  have hα_pow : ∀ β : ℝ, p ^ β = Real.exp (β * Real.log p) := fun β => by
    rw [Real.rpow_def_of_pos hp0, mul_comm]
  have f5 : ‖y‖ = p ^ (-α) := by
    rw [hα_pow]; have : -α * Real.log p = Real.log ‖y‖ := by
      simp only [α]; have : Real.log p ≠ 0 := f4.ne; field_simp
    rw [this, Real.exp_log f3]
  have hp_strictAnti : ∀ {a b : ℝ}, a < b → p ^ b < p ^ a :=
    fun hab => Real.rpow_lt_rpow_of_exponent_gt hp0 hp1 hab
  have f6 : ∀ {a b : ℝ}, p ^ a < p ^ b → b < a := fun h => by
    by_contra hge
    exact not_le_of_gt h (Real.rpow_le_rpow_of_exponent_ge hp0 hp1.le (le_of_not_gt hge))
  have hα1 : 1 < α := by
    have : p ^ (-1 : ℝ) < p ^ (-α) := by simpa [Real.rpow_neg_one, ← f5] using hy1
    linarith [f6 this]
  have hα2 : α < 2 := by
    have : p ^ (-α) < p ^ (-2 : ℝ) := by
      rw [← f5, show (-2 : ℝ) = -(2 : ℕ) by norm_num, rpow_neg hp0.le, rpow_natCast]; exact hy2
    linarith [f6 this]
  set d : ℝ := min ((α - 1) / 4) ((2 - α) / 4)
  have hδ : 0 < d := lt_min (by linarith) (by linarith)
  have hδ1 : d ≤ (α - 1) / 4 := min_le_left _ _; have hδ2 : d ≤ (2 - α) / 4 := min_le_right _ _
  set r_sm : ℝ := p ^ (2 - α + d); set r_bg : ℝ := p ^ (1 - α - d)
  have f7 : 0 < r_sm := rpow_pos_of_pos hp0 _; have f8 : 0 < r_bg := rpow_pos_of_pos hp0 _
  have f9 : ‖↑p ^ 3 * y‖ = p ^ (3 - α) := by
    rw [norm_mul, norm_pow, norm_real, norm_of_nonneg hp0.le, f5,
      ← rpow_natCast, ← rpow_add hp0]; push_cast; ring_nf
  have j0 : ∀ (k : ℝ) (β : ℝ), p ^ k * p ^ β = p ^ (k + β) := fun k β => (rpow_add hp0 k β).symm
  have j1 : p = p ^ (1 : ℝ) := (rpow_one p).symm
  have j2 : p⁻¹ = p ^ (-1 : ℝ) := (Real.rpow_neg_one p).symm
  have j3 : p ^ 2 = p ^ (2 : ℝ) := by norm_cast
  have j4 : (p ^ 2)⁻¹ = p ^ (-2 : ℝ) := by rw [j3, ← rpow_neg hp0.le]
  have j5 : p ^ 3 = p ^ (3 : ℝ) := by norm_cast
  have j6 : p ^ 4 = p ^ (4 : ℝ) := by norm_cast
  have hpow_lt : ∀ {a b : ℝ}, b < a → p ^ a < p ^ b := fun h => hp_strictAnti h
  have j7 : ∀ {β : ℝ}, β < 1 → p < p ^ β := fun h => by
    simpa only [rpow_one] using hp_strictAnti h
  have j8 : ∀ {β : ℝ}, 1 < β → p ^ β < p := fun h => by
    simpa only [rpow_one] using hp_strictAnti h
  have j9 : ∀ β : ℝ, p * p ^ β = p ^ (1 + β) := fun β => by
    conv_lhs => arg 1; rw [j1]
    exact (rpow_add hp0 1 β).symm
  have l0 : p ^ 2 < ‖↑p ^ 3 * y‖ := by rw [f9, j3]; exact hpow_lt (by linarith)
  have l1 : ‖↑p ^ 3 * y‖ < (p ^ 2)⁻¹ := by rw [f9, j4]; exact hpow_lt (by linarith)
  have hy1' : p ^ 2 < ‖y‖ := by rw [f5, j3]; exact hpow_lt (by linarith)
  have l2 : p33 p (↑p ^ 3 * y) = (2 * ↑pi * I)⁻¹ * ∮ z in C(0, r_sm), p32 p (↑p ^ 3 * y) z / z := by
    refine p39 hp0 hp1 l0 l1 (max_lt ?_ ?_) (lt_min ?_ ?_)
    · exact j7 (by linarith)
    · rw [f9]; rw [j9]; exact hpow_lt (by linarith)
    · rw [j2]; exact hpow_lt (by linarith)
    · rw [f9, j2, j0]; exact hpow_lt (by linarith)
  have l3 : p33 p y = (2 * ↑pi * I)⁻¹ * ∮ z in C(0, r_bg), p32 p y z / z := by
    refine p39 hp0 hp1 hy1' hy2 (max_lt ?_ ?_) (lt_min ?_ ?_)
    · exact j7 (by linarith)
    · rw [f5]; rw [j9]; exact hpow_lt (by linarith)
    · rw [j2]; exact hpow_lt (by linarith)
    · rw [f5, j2, j0]; exact hpow_lt (by linarith)
  set c : ℂ := (p : ℂ)⁻¹ + 1 + (p : ℂ)
  set E : ℂ → ℂ := fun z => zetaQ (↑p ^ 3) (↑p ^ 2 * z) - zetaQ (↑p ^ 3) (↑p ^ 2 * z / y)
  have l4 : ∀ z ∈ sphere (0 : ℂ) r_sm, zetaQ (↑p ^ 3) (↑p ^ 2 * z) -
        zetaQ (↑p ^ 3) (↑p ^ 2 * z / (↑p ^ 3 * y)) = E z + 1 := by
    intro z hz; have hzn : ‖z‖ = r_sm := mem_sphere_zero_iff_norm.mp hz
    have l5 : ‖↑p ^ 2 * z / (↑p ^ 3 * y)‖ = p ^ (1 + d) := by
      rw [norm_div, norm_mul, norm_pow, hzn, f9, norm_real,
        norm_of_nonneg hp0.le, ← rpow_natCast, ← rpow_add hp0,
        ← rpow_sub hp0]; push_cast; ring_nf
    have hw0 : ↑p ^ 2 * z / (↑p ^ 3 * y) ≠ 0 := norm_pos_iff.mp (l5 ▸ rpow_pos_of_pos hp0 _)
    have hth : thetaQ (↑p ^ 3) (↑p ^ 2 * z / (↑p ^ 3 * y)) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (m8 f0) (m4 ?_ f0)) (m4 ?_ f0)
      · rw [l5]; exact rpow_lt_one hp0.le hp1 (by linarith)
      · rw [norm_div, l5, norm_pow, norm_real, norm_of_nonneg hp0.le, j5,
          ← rpow_sub hp0]; exact rpow_lt_one hp0.le hp1 (by linarith)
    have hmul : ↑p ^ 2 * z / y = (p : ℂ) ^ 3 * (↑p ^ 2 * z / (↑p ^ 3 * y)) := by field_simp
    have hsh := q4 f2 f0 hw0 hth; rw [← hmul] at hsh; simp only [E]; linear_combination hsh
  set l6 : ℂ → ℂ := fun z => p20 p ((↑p ^ 3 * y)⁻¹ * z) * p20 p z *
      ((↑p ^ 3 * y)⁻¹ + 1 - c / z) * E z
  have l7 : (∮ z in C(0, r_sm), p32 p (↑p ^ 3 * y) z / z) = ∮ z in C(0, r_sm), l6 z / z := by
    have l8 := p26 hp0 hp1 f7 (a₁ := (↑p ^ 3 * y)⁻¹) (a₂ := 1) (a₃ := 0)
      (by rw [norm_inv, f9, ← rpow_neg hp0.le, j9, j0]
          exact rpow_lt_one hp0.le hp1 (by linarith))
      (by rw [norm_one, mul_one, j9]
          exact rpow_lt_one hp0.le hp1 (by linarith))
      (by simp)
    simp only [zero_mul, p23, mul_one, add_zero, one_mul] at l8
    have l9 : ∀ z ∈ sphere (0 : ℂ) r_sm, z ≠ 0 := fun z hz h0 => by
      change z = 0 at h0; rw [mem_sphere, h0, dist_self] at hz; linarith
    have s0 : CircleIntegrable (fun z : ℂ => p32 p (↑p ^ 3 * y) z / z) 0 r_sm := by
      have hc := (p38 hp0 hp1 (mul_ne_zero f2 hy0)).continuousOn.mono
        fun z (hz : z ∈ sphere (0 : ℂ) r_sm) => by
          have hzn : ‖z‖ = r_sm := mem_sphere_zero_iff_norm.mp hz
          change max p (p * ‖↑p ^ 3 * y‖) < ‖z‖ ∧ ‖z‖ < min p⁻¹ (p⁻¹ * ‖↑p ^ 3 * y‖); rw [hzn]
          refine ⟨max_lt ?_ ?_, lt_min ?_ ?_⟩
          · exact j7 (by linarith)
          · rw [f9]; rw [j9]; exact hpow_lt (by linarith)
          · rw [j2]; exact hpow_lt (by linarith)
          · rw [f9, j2, j0]; exact hpow_lt (by linarith)
      exact (hc.div continuousOn_id l9).circleIntegrable f7.le
    have s1 : CircleIntegrable (fun z : ℂ => p20 p ((↑p ^ 3 * y)⁻¹ * z) * p20 p z *
          ((↑p ^ 3 * y)⁻¹ + 1 - c / z) / z) 0 r_sm := by
      have hf1 : ContinuousOn (fun z : ℂ => p20 p ((↑p ^ 3 * y)⁻¹ * z)) (sphere (0 : ℂ) r_sm) :=
        (p22 hp0 hp1).continuousOn.comp (continuousOn_id.const_mul _) fun z hz => by
            change ‖(↑p ^ 3 * y)⁻¹ * z‖ < p⁻¹
            have hzn : ‖z‖ = r_sm := mem_sphere_zero_iff_norm.mp hz
            rw [norm_mul, norm_inv, hzn, f9, j2, ← rpow_neg hp0.le, j0]; exact hpow_lt (by linarith)
      have hf2 : ContinuousOn (p20 p) (sphere (0 : ℂ) r_sm) :=
        (p22 hp0 hp1).continuousOn.mono fun z hz => by
          change ‖z‖ < p⁻¹; have hzn : ‖z‖ = r_sm := mem_sphere_zero_iff_norm.mp hz
          rw [hzn, j2]; exact hpow_lt (by linarith)
      exact ((((hf1.mul hf2).mul
        (continuousOn_const.sub (continuousOn_const.div continuousOn_id l9))).div
        continuousOn_id l9)).circleIntegrable f7.le
    have hsub := integral_sub s0 s1; rw [l8, sub_zero] at hsub; rw [← hsub]
    refine integral_congr f7.le fun z hz => ?_
    simp only [p32, l6, l4 z hz, c]; ring
  set A : ℂ := (p : ℂ) ^ 2 * (1 + (p : ℂ) - ↑p ^ 2 * y)
  set C2 : ℂ := -(p : ℂ) * (1 - ↑p * y - ↑p ^ 2 * y)
  set h2 : ℂ → ℂ := fun z => p20 p (y⁻¹ * z) * p20 p z * ((1 - (↑p)⁻¹ * z) * (1 - (↑p)⁻¹ * z / y) /
        ((1 - (p : ℂ) ^ (-2 : ℤ) * z / y) * z)) * E z
  set h2Reg : ℂ → ℂ := fun z => p20 p (y⁻¹ * z) * p20 p z *
      ((1 - (↑p)⁻¹ * z / y) * p17 ((p : ℂ) ^ 3) ((↑p)⁻¹ * z) -
        (1 - (↑p)⁻¹ * z) * p17 ((p : ℂ) ^ 3) ((↑p)⁻¹ * z / y)) /
      ((1 - (p : ℂ) ^ (-2 : ℤ) * z / y) * z)
  set KReg : ℂ → ℂ := fun z => C2 * p20 p (y⁻¹ * z) * p20 p z *
      ((1 - (↑p)⁻¹ * z / y) * zetaQ (↑p ^ 3) (↑p ^ 2 * z) - p17 ((p : ℂ) ^ 3) ((↑p)⁻¹ * z / y)) / z
  have s2 : ∀ {z : ℂ}, p ^ 4 < ‖z‖ → ‖z‖ < (p ^ 2)⁻¹ → z ≠ (p : ℂ) →
      (1 - (↑p)⁻¹ * z) * zetaQ (↑p ^ 3) (↑p ^ 2 * z) = p17 ((p : ℂ) ^ 3) ((↑p)⁻¹ * z) := by
    intro z h1 h2 hne
    have h := p19 hq.1 hq.2 (w := (↑p)⁻¹ * z)
      (by rw [norm_mul, norm_inv, norm_real, norm_of_nonneg hp0.le,
            lt_inv_mul_iff₀ hp0, show p * p ^ 3 = p ^ 4 by ring]; exact h1)
      (by rw [norm_mul, norm_inv, norm_real, norm_of_nonneg hp0.le,
            inv_mul_lt_iff₀ hp0, show p * (p ^ 3)⁻¹ = (p ^ 2)⁻¹ by field_simp]; exact h2)
      (fun he => hne (by calc z = (p : ℂ) * ((↑p)⁻¹ * z) := by field_simp
                           _ = (p : ℂ) := by rw [he, mul_one]))
    simp only [ofReal_pow] at h
    rwa [show (p : ℂ) ^ 3 * ((↑p)⁻¹ * z) = ↑p ^ 2 * z by field_simp] at h
  have s3 : ∀ {z : ℂ}, p ^ (4 - α) < ‖z‖ → ‖z‖ < p ^ (-2 - α) → z ≠ ↑p * y →
      (1 - (↑p)⁻¹ * z / y) * zetaQ (↑p ^ 3) (↑p ^ 2 * z / y) = p17 ((p : ℂ) ^ 3) ((↑p)⁻¹ * z /
        y) := by
    intro z h1 h2 hne; have h1' : p ^ 4 < ‖z / y‖ := by
      rw [norm_div, f5, lt_div_iff₀ (rpow_pos_of_pos hp0 _), j6, j0]
      simpa [sub_eq_add_neg] using h1
    have h2' : ‖z / y‖ < (p ^ 2)⁻¹ := by
      rw [norm_div, f5, div_lt_iff₀ (rpow_pos_of_pos hp0 _), j4, j0]
      simpa [sub_eq_add_neg] using h2
    have hne' : z / y ≠ (p : ℂ) := fun he => hne (by rw [← he, div_mul_cancel₀ _ hy0])
    have hc := s2 h1' h2' hne'; simpa [mul_div_assoc] using hc
  have s4 : DifferentiableOn ℂ (fun z : ℂ => p17 ((p : ℂ) ^ 3) ((↑p)⁻¹ * z))
      {z : ℂ | p ^ 4 < ‖z‖ ∧ ‖z‖ < (p ^ 2)⁻¹} := by
    have hd := p18 hq.1 hq.2; rw [ofReal_pow] at hd
    refine hd.comp (differentiableOn_id.const_mul _) fun z hz => ?_
    change p ^ 3 < ‖(↑p)⁻¹ * z‖ ∧ ‖(↑p)⁻¹ * z‖ < (p ^ 3)⁻¹
    rw [norm_mul, norm_inv, norm_real, norm_of_nonneg hp0.le,
      lt_inv_mul_iff₀ hp0, inv_mul_lt_iff₀ hp0, show p * p ^ 3 = p ^ 4 by ring,
      show p * (p ^ 3)⁻¹ = (p ^ 2)⁻¹ by field_simp]
    exact hz
  have s5 : DifferentiableOn ℂ (fun z : ℂ => p17 ((p : ℂ) ^ 3) ((↑p)⁻¹ * z / y))
      {z : ℂ | p ^ (4 - α) < ‖z‖ ∧ ‖z‖ < p ^ (-2 - α)} := by
    have hc := s4.comp (differentiableOn_id.div_const y) fun z hz => by
      change p ^ 4 < ‖z / y‖ ∧ ‖z / y‖ < (p ^ 2)⁻¹
      rw [norm_div, f5, lt_div_iff₀ (rpow_pos_of_pos hp0 _),
        div_lt_iff₀ (rpow_pos_of_pos hp0 _), j6, j4, j0, j0]
      have hz' : p ^ (4 - α) < ‖z‖ ∧ ‖z‖ < p ^ (-2 - α) := hz
      exact ⟨by simpa [sub_eq_add_neg] using hz'.1, by simpa [sub_eq_add_neg] using hz'.2⟩
    exact hc.congr fun z _ => by dsimp; rw [mul_div_assoc]
  set a1 : ℝ := max (p ^ 4) (p ^ (4 - α)); set b1 : ℝ := p ^ (2 - α)
  have s6 : DifferentiableOn ℂ h2Reg {z : ℂ | a1 < ‖z‖ ∧ ‖z‖ < b1} := by
    have hf1 : DifferentiableOn ℂ (fun z : ℂ => p20 p (y⁻¹ * z)) {z : ℂ | a1 < ‖z‖ ∧ ‖z‖ < b1} :=
      (p22 hp0 hp1).comp (differentiableOn_id.const_mul y⁻¹) fun z hz => by
        change ‖y⁻¹ * z‖ < p⁻¹; rw [norm_mul, norm_inv, f5, j2, ← rpow_neg hp0.le, neg_neg]
        calc p ^ α * ‖z‖ < p ^ α * p ^ (2 - α) :=
              mul_lt_mul_of_pos_left hz.2 (rpow_pos_of_pos hp0 _)
          _ = p ^ (2 : ℝ) := by rw [j0]; ring_nf
          _ < p ^ (-1 : ℝ) := hpow_lt (by norm_num)
    have hf2 : DifferentiableOn ℂ (p20 p) {z : ℂ | a1 < ‖z‖ ∧ ‖z‖ < b1} :=
      (p22 hp0 hp1).mono fun z hz => hz.2.trans (by rw [j2]; exact hpow_lt (by linarith))
    have s7 : {z : ℂ | a1 < ‖z‖ ∧ ‖z‖ < b1} ⊆ {z : ℂ | p ^ 4 < ‖z‖ ∧ ‖z‖ < (p ^ 2)⁻¹} :=
      fun z hz => ⟨(le_max_left _ _).trans_lt hz.1,
        hz.2.trans (by rw [j4]; exact hpow_lt (by linarith))⟩
    have hsub2 : {z : ℂ | a1 < ‖z‖ ∧ ‖z‖ < b1} ⊆ {z : ℂ | p ^ (4 - α) < ‖z‖ ∧ ‖z‖ < p ^ (-2 - α)} :=
      fun z hz => ⟨(le_max_right _ _).trans_lt hz.1, hz.2.trans (hpow_lt (by linarith))⟩
    have hl1 : DifferentiableOn ℂ (fun z : ℂ => 1 - (↑p)⁻¹ * z / y) {z : ℂ | a1 < ‖z‖ ∧ ‖z‖ < b1} :=
      (differentiableOn_const 1).sub ((differentiableOn_id.const_mul _).div_const y)
    have hl2 : DifferentiableOn ℂ (fun z : ℂ => 1 - (↑p)⁻¹ * z) {z : ℂ | a1 < ‖z‖ ∧ ‖z‖ < b1} :=
      (differentiableOn_const 1).sub (differentiableOn_id.const_mul _)
    have s8 : DifferentiableOn ℂ (fun z : ℂ => (1 - (p : ℂ) ^ (-2 : ℤ) * z / y) * z)
        {z : ℂ | a1 < ‖z‖ ∧ ‖z‖ < b1} :=
      ((differentiableOn_const 1).sub
        ((differentiableOn_id.const_mul _).div_const y)).mul differentiableOn_id
    refine (((hf1.mul hf2).mul ((hl1.mul (s4.mono s7)).sub (hl2.mul (s5.mono hsub2)))).div s8
      fun z hz => mul_ne_zero (sub_ne_zero.mpr fun h => ?_)
        (norm_pos_iff.mp (lt_trans (lt_of_lt_of_le (pow_pos hp0 4) (le_max_left _ _)) hz.1)))
    have hnm := congr_arg norm h.symm
    rw [norm_one, norm_div, norm_mul, norm_zpow, norm_real, norm_of_nonneg hp0.le,
      f5, show p ^ (-2 : ℤ) = p ^ (-2 : ℝ) by norm_cast] at hnm
    have hlt : p ^ (-2 : ℝ) * ‖z‖ / p ^ (-α) < 1 := by
      rw [div_lt_one (rpow_pos_of_pos hp0 _)]
      calc p ^ (-2 : ℝ) * ‖z‖ < p ^ (-2 : ℝ) * p ^ (2 - α) :=
            mul_lt_mul_of_pos_left hz.2 (rpow_pos_of_pos hp0 _)
        _ = p ^ (-α) := by rw [j0]; ring_nf
    exact hlt.ne hnm
  have s9 : p ^ 3 * r_bg = p ^ (4 - α - d) := by rw [j5]; simp only [r_bg]; rw [j0]; ring_nf
  have u0 : (∮ z in C(0, r_sm), h2Reg z / z) = ∮ z in C(0, r_bg), h2Reg (↑p ^ 3 * z) / z := by
    rw [w7 f8 f2 h2Reg, show ‖(p : ℂ) ^ 3‖ * r_bg = p ^ (4 - α - d) by
        rw [norm_pow, norm_real, norm_of_nonneg hp0.le, s9]]
    refine (p10 (le_trans (pow_pos hp0 4).le (le_max_left _ _))
      (max_lt (by rw [j6]; exact hpow_lt (by linarith)) (hpow_lt (by linarith)))
      (Real.rpow_le_rpow_of_exponent_ge hp0 hp1.le (by linarith))
      (hpow_lt (by linarith)) s6).symm
  have u1 : DifferentiableOn ℂ KReg {z : ℂ | p < ‖z‖ ∧ ‖z‖ < p⁻¹} := by
    have hf1 : DifferentiableOn ℂ (fun z : ℂ => p20 p (y⁻¹ * z)) {z : ℂ | p < ‖z‖ ∧ ‖z‖ < p⁻¹} :=
      (p22 hp0 hp1).comp (differentiableOn_id.const_mul y⁻¹) fun z hz => by
        change ‖y⁻¹ * z‖ < p⁻¹; rw [norm_mul, norm_inv, f5, j2, ← rpow_neg hp0.le, neg_neg]
        calc p ^ α * ‖z‖ < p ^ α * p ^ (-1 : ℝ) :=
              mul_lt_mul_of_pos_left (by rw [← j2]; exact hz.2) (rpow_pos_of_pos hp0 _)
          _ = p ^ (α - 1) := by rw [j0]; ring_nf
          _ < p ^ (-1 : ℝ) := hpow_lt (by linarith)
    have hf2 : DifferentiableOn ℂ (p20 p) {z : ℂ | p < ‖z‖ ∧ ‖z‖ < p⁻¹} :=
      (p22 hp0 hp1).mono fun _ hz => hz.2
    have hl1 : DifferentiableOn ℂ (fun z : ℂ => 1 - (↑p)⁻¹ * z / y) {z : ℂ | p < ‖z‖ ∧ ‖z‖ < p⁻¹} :=
      (differentiableOn_const 1).sub ((differentiableOn_id.const_mul _).div_const y)
    have hz1 : DifferentiableOn ℂ (fun z : ℂ => zetaQ (↑p ^ 3) (↑p ^ 2 * z))
        {z : ℂ | p < ‖z‖ ∧ ‖z‖ < p⁻¹} :=
      (p37 hp0 hp1).mono fun _ hz => ⟨hz.1, hz.2.trans_le
          (inv_anti₀ (pow_pos hp0 2) (pow_le_of_le_one hp0.le hp1.le (by norm_num)))⟩
    have hsub2 : {z : ℂ | p < ‖z‖ ∧ ‖z‖ < p⁻¹} ⊆
        {z : ℂ | p ^ (4 - α) < ‖z‖ ∧ ‖z‖ < p ^ (-2 - α)} := fun z hz =>
      ⟨lt_trans (by exact j8 (by linarith)) hz.1,
        lt_trans hz.2 (by rw [j2]; exact hpow_lt (by linarith))⟩
    exact (((((differentiableOn_const C2).mul hf1).mul hf2).mul
      ((hl1.mul hz1).sub (s5.mono hsub2))).div differentiableOn_id
      fun _ hz => norm_pos_iff.mp (lt_trans hp0 hz.1))
  have u2 : (∮ z in C(0, r_sm), KReg z / z) = ∮ z in C(0, r_bg), KReg z / z := p10 hp0.le
      (by exact j7 (by linarith))
      (Real.rpow_le_rpow_of_exponent_ge hp0 hp1.le (by linarith))
      (by rw [j2]; exact hpow_lt (by linarith)) u1
  have u3 : ∀ z ∈ sphere (0 : ℂ) r_sm,
      (p : ℂ) ^ 2 * (1 - ↑p * y) * (l6 z / z) + A * (h2Reg z / z) = KReg z / z := by
    intro z hz; have hzn : ‖z‖ = r_sm := mem_sphere_zero_iff_norm.mp hz
    have hz0 : z ≠ 0 := norm_pos_iff.mp (hzn ▸ f7); have hzp : z ≠ (p : ℂ) := fun h => by
      rw [h, norm_real, norm_of_nonneg hp0.le, j1] at hzn
      exact (hpow_lt (show 2 - α + d < 1 by linarith)).ne hzn
    have hzpy : z ≠ ↑p * y := fun h => by
      rw [h, norm_mul, norm_real, norm_of_nonneg hp0.le, f5] at hzn; rw [j9] at hzn
      exact (hpow_lt (show 1 - α < 2 - α + d by linarith)).ne hzn.symm
    have h1p2zy : 1 - (p : ℂ) ^ (-2 : ℤ) * z / y ≠ 0 := sub_ne_zero.mpr fun h => by
      have hnm := congr_arg norm h.symm
      rw [norm_one, norm_div, norm_mul, norm_zpow, norm_real, norm_of_nonneg hp0.le,
        hzn, f5, show p ^ (-2 : ℤ) = p ^ (-2 : ℝ) by norm_cast, j0,
        ← rpow_sub hp0, ← Real.rpow_zero p] at hnm
      exact (hpow_lt (show 0 < -2 + (2 - α + d) - -α by linarith)).ne hnm
    have u4 : 1 - (↑p)⁻¹ * z / y ≠ 0 := sub_ne_zero.mpr fun h => hzpy (by
      have := (div_eq_one_iff_eq hy0).mp h.symm
      calc z = (p : ℂ) * ((↑p)⁻¹ * z) := by field_simp
        _ = ↑p * y := by rw [this])
    have u5 : p20 p (y⁻¹ * z) = ((1 - (p : ℂ) ^ (-2 : ℤ) * z / y) / (1 - (↑p)⁻¹ * z / y)) *
          p20 p ((↑p ^ 3 * y)⁻¹ * z) := by
      have hw : y⁻¹ * z = (p : ℂ) ^ 3 * ((↑p ^ 3 * y)⁻¹ * z) := by field_simp
      have h1 : 1 - ↑p * ((↑p ^ 3 * y)⁻¹ * z) = 1 - (p : ℂ) ^ (-2 : ℤ) * z / y := by
        rw [zpow_neg, show (2 : ℤ) = (2 : ℕ) from rfl, zpow_natCast]; field_simp
      have h2 : 1 - ↑p ^ 2 * ((↑p ^ 3 * y)⁻¹ * z) = 1 - (↑p)⁻¹ * z / y := by field_simp
      have hsh := p24 hp0 hp1 (w := (↑p ^ 3 * y)⁻¹ * z) (by rwa [h1]) (by rwa [h2])
      rw [← hw, h1, h2] at hsh; exact hsh
    have hfc : p20 p ((↑p ^ 3 * y)⁻¹ * z) =
        ((1 - (↑p)⁻¹ * z / y) / (1 - (p : ℂ) ^ (-2 : ℤ) * z / y)) * p20 p (y⁻¹ * z) := by
      have hmul : (1 - (p : ℂ) ^ (-2 : ℤ) * z / y) * p20 p ((↑p ^ 3 * y)⁻¹ * z) =
          (1 - (↑p)⁻¹ * z / y) * p20 p (y⁻¹ * z) := by
        rw [u5, ← mul_assoc, mul_div_cancel₀ _ u4]
      rw [div_mul_eq_mul_div, eq_div_iff h1p2zy, mul_comm]; exact hmul
    have hcs1 := s2 (z := z) (by rw [hzn, j6]; exact hpow_lt (by linarith))
      (by rw [hzn, j4]; exact hpow_lt (by linarith)) hzp
    have hcs2 := s3 (z := z) (by rw [hzn]; exact hpow_lt (by linarith))
      (by rw [hzn]; exact hpow_lt (by linarith)) hzpy
    have u6 : h2Reg z = p20 p (y⁻¹ * z) * p20 p z * ((1 - (↑p)⁻¹ * z) * (1 - (↑p)⁻¹ * z / y)) *
      E z /
        ((1 - (p : ℂ) ^ (-2 : ℤ) * z / y) * z) := by
      simp only [h2Reg, ← hcs1, ← hcs2, E]; ring
    have hK_eq : KReg z = C2 * p20 p (y⁻¹ * z) * p20 p z * (1 - (↑p)⁻¹ * z / y) * E z / z := by
      simp only [KReg, ← hcs2, E]; ring
    have hwz := p43 (z := z) f1 hy0; simp only [l6, u6, hK_eq, hfc]
    have u7 : (↑p ^ 3 * y)⁻¹ = ((p : ℂ) ^ 3)⁻¹ * y⁻¹ := by rw [mul_inv_rev, mul_comm]
    rw [u7]; set F0 : ℂ := p20 p (y⁻¹ * z) * p20 p z * E z
    calc _ = F0 / ((1 - (p : ℂ) ^ (-2 : ℤ) * z / y) * z ^ 2) *
          ((p : ℂ) ^ 2 * (1 - ↑p * y) * (1 - (↑p)⁻¹ * z / y) * ((((p : ℂ) ^ 3)⁻¹ * y⁻¹ + 1) * z -
            c) +
            A * (1 - (↑p)⁻¹ * z) * (1 - (↑p)⁻¹ * z / y)) := by
          have hs0 : ((p : ℂ) ^ 3)⁻¹ * y⁻¹ + 1 - ((p : ℂ)⁻¹ + 1 + (p : ℂ)) / z =
              ((((p : ℂ) ^ 3)⁻¹ * y⁻¹ + 1) * z - c) / z := by
            change ((p : ℂ) ^ 3)⁻¹ * y⁻¹ + 1 - c / z = _
            rw [eq_div_iff hz0, sub_mul, div_mul_cancel₀ _ hz0]
          rw [hs0]; dsimp only [F0]; generalize p20 p (y⁻¹ * z) = F1; generalize p20 p z = F2
          generalize E z = Ez; generalize 1 - (p : ℂ) ^ (-2 : ℤ) * z / y = D2 at h1p2zy ⊢
          generalize 1 - (↑p)⁻¹ * z / y = D1; generalize 1 - (↑p)⁻¹ * z = A1
          generalize (((p : ℂ) ^ 3)⁻¹ * y⁻¹ + 1) * z - c = L1
          generalize (p : ℂ) ^ 2 * (1 - ↑p * y) = M1
          simp only [div_eq_mul_inv, mul_inv_rev, sq]; ring
      _ = F0 / ((1 - (p : ℂ) ^ (-2 : ℤ) * z / y) * z ^ 2) *
          (C2 * (1 - (↑p)⁻¹ * z / y) * (1 - (p : ℂ) ^ (-2 : ℤ) * z / y)) := by rw [hwz]
      _ = _ := by
          have hk : C2 * p20 p (y⁻¹ * z) * p20 p z * (1 - (↑p)⁻¹ * z / y) * E z / z / z =
              F0 * C2 * (1 - (↑p)⁻¹ * z / y) / z ^ 2 := by
            dsimp only [F0]; simp only [div_eq_mul_inv, sq, mul_inv_rev]; ring
          rw [hk]; generalize 1 - (p : ℂ) ^ (-2 : ℤ) * z / y = D2 at h1p2zy ⊢
          generalize 1 - (↑p)⁻¹ * z / y = D1; field_simp [h1p2zy, hz0]
  have u8 : ∀ z ∈ sphere (0 : ℂ) r_bg, (1 - ↑p ^ 2 * y) * (p32 p y z / z) +
        A * (h2Reg (↑p ^ 3 * z) / z) = KReg z / z := by
    intro z hz; have hzn : ‖z‖ = r_bg := mem_sphere_zero_iff_norm.mp hz
    have hz0 : z ≠ 0 := norm_pos_iff.mp (hzn ▸ f8); have u9 : ‖↑p ^ 3 * z‖ = p ^ (4 - α - d) := by
      rw [norm_mul, norm_pow, norm_real, norm_of_nonneg hp0.le, hzn, s9]
    have v0 : ↑p ^ 3 * z ≠ (p : ℂ) := fun h => by
      rw [h, norm_real, norm_of_nonneg hp0.le, j1] at u9
      exact (hpow_lt (show 1 < 4 - α - d by linarith)).ne (by simpa [s9] using u9.symm)
    have v1 : ↑p ^ 3 * z ≠ ↑p * y := fun h => by
      rw [h, norm_mul, norm_real, norm_of_nonneg hp0.le, f5] at u9; rw [j9] at u9
      exact (hpow_lt (show 1 - α < 4 - α - d by linarith)).ne u9.symm
    have hzpy : z ≠ ↑p * y := fun h => by
      rw [h, norm_mul, norm_real, norm_of_nonneg hp0.le, f5] at hzn; rw [j9] at hzn
      exact (hpow_lt (show 1 - α - d < 1 - α by linarith)).ne hzn
    have v2 : 1 - ↑p * z ≠ 0 := sub_ne_zero.mpr fun h => by
      have hnm := congr_arg norm h.symm
      rw [norm_one, norm_mul, norm_real, norm_of_nonneg hp0.le, hzn] at hnm; rw [j9] at hnm
      exact (rpow_lt_one hp0.le hp1 (by linarith)).ne hnm
    have v3 : 1 - ↑p ^ 2 * z ≠ 0 := sub_ne_zero.mpr fun h => by
      have hnm := congr_arg norm h.symm
      rw [norm_one, norm_mul, norm_pow, norm_real, norm_of_nonneg hp0.le, hzn, j3, j0] at hnm
      exact (rpow_lt_one hp0.le hp1 (by linarith)).ne hnm
    have v4 : 1 - ↑p * (y⁻¹ * z) ≠ 0 := sub_ne_zero.mpr fun h => by
      have hnm := congr_arg norm h.symm
      rw [norm_one, norm_mul, norm_mul, norm_inv, norm_real, norm_of_nonneg hp0.le,
        f5, hzn, ← rpow_neg hp0.le, neg_neg, j0, j9] at hnm
      exact (rpow_lt_one hp0.le hp1 (by linarith)).ne hnm
    have h1p2zy : 1 - ↑p ^ 2 * (y⁻¹ * z) ≠ 0 := sub_ne_zero.mpr fun h => by
      have hnm := congr_arg norm h.symm
      rw [norm_one, norm_mul, norm_mul, norm_inv, norm_pow, norm_real,
        norm_of_nonneg hp0.le, f5, hzn, ← rpow_neg hp0.le, neg_neg, j3,
        j0, j0] at hnm
      exact (rpow_lt_one hp0.le hp1 (by linarith)).ne hnm
    have hEq : E (↑p ^ 3 * z) = E z := by
      have hs : ∀ {w : ℂ}, p ^ 3 < ‖w‖ → ‖w‖ < 1 →
          zetaQ (↑p ^ 3) (↑p ^ 3 * w) = zetaQ (↑p ^ 3) w + 1 := fun {w} h1 h2 =>
        q4 f2 f0 (norm_pos_iff.mp (lt_trans hq.1 h1)) (mul_ne_zero (mul_ne_zero (m8 f0) (m4 h2 f0))
            (m4 (by
              rw [norm_div, norm_pow, norm_real, norm_of_nonneg hp0.le]
              exact (div_lt_one (lt_trans hq.1 h1)).mpr h1) f0))
      have hs1 := hs (w := ↑p ^ 2 * z)
        (by rw [norm_mul, norm_pow, norm_real, norm_of_nonneg hp0.le, hzn,
              j5, j3, j0]; exact hpow_lt (by linarith))
        (by rw [norm_mul, norm_pow, norm_real, norm_of_nonneg hp0.le, hzn,
              j3, j0]; exact rpow_lt_one hp0.le hp1 (by linarith))
      have hs2 := hs (w := ↑p ^ 2 * z / y)
        (by rw [norm_div, norm_mul, norm_pow, norm_real, norm_of_nonneg hp0.le,
              hzn, f5, j5, j3, j0, ← rpow_sub hp0]
            exact hpow_lt (by linarith))
        (by rw [norm_div, norm_mul, norm_pow, norm_real, norm_of_nonneg hp0.le,
              hzn, f5, j3, j0, ← rpow_sub hp0]
            exact rpow_lt_one hp0.le hp1 (by linarith))
      simp only [E]
      rw [show (p : ℂ) ^ 2 * (↑p ^ 3 * z) = (p : ℂ) ^ 3 * (↑p ^ 2 * z) by ring,
        mul_div_assoc ((p : ℂ) ^ 3), hs1, hs2]; ring
    have hcs1 := s2 (z := ↑p ^ 3 * z) (by rw [u9, j6]; exact hpow_lt (by linarith))
      (by rw [u9, j4]; exact hpow_lt (by linarith)) v0
    have hcs2 := s3 (z := ↑p ^ 3 * z) (by rw [u9]; exact hpow_lt (by linarith))
      (by rw [u9]; exact hpow_lt (by linarith)) v1
    have v5 : h2Reg (↑p ^ 3 * z) = p20 p (y⁻¹ * z) * p20 p z * E z *
          (((p : ℂ) ^ 3)⁻¹ * (1 - ↑p * z)) / z := by
      simp only [h2Reg, ← hcs1, ← hcs2]; have v6 : (p : ℂ)⁻¹ * (↑p ^ 3 * z) = ↑p ^ 2 * z := by
        rw [show ↑p ^ 3 * z = (p : ℂ) * (↑p ^ 2 * z) by ring,
          inv_mul_cancel_left₀ f1]
      have he1 : (1 - (↑p)⁻¹ * (↑p ^ 3 * z) / y) * ((1 - (↑p)⁻¹ * (↑p ^ 3 * z)) *
              zetaQ (↑p ^ 3) ((p : ℂ) ^ 2 * (↑p ^ 3 * z))) -
          (1 - (↑p)⁻¹ * (↑p ^ 3 * z)) * ((1 - (↑p)⁻¹ * (↑p ^ 3 * z) / y) *
              zetaQ (↑p ^ 3) ((p : ℂ) ^ 2 * (↑p ^ 3 * z) / y)) =
          (1 - ↑p ^ 2 * z) * (1 - ↑p ^ 2 * (y⁻¹ * z)) * E z := by
        rw [v6, show ↑p ^ 2 * z / y = (p : ℂ) ^ 2 * (y⁻¹ * z) by rw [div_eq_mul_inv]; ring,
          ← hEq]; dsimp only [E]; ring
      have hd1 : 1 - (p : ℂ) ^ (-2 : ℤ) * (↑p ^ 3 * z) / y = 1 - ↑p * (y⁻¹ * z) := by
        rw [zpow_neg, show (2 : ℤ) = (2 : ℕ) from rfl, zpow_natCast,
          show ↑p ^ 3 * z = (p : ℂ) ^ 2 * (↑p * z) by ring,
          inv_mul_cancel_left₀ (pow_ne_zero 2 f1), div_eq_mul_inv]; ring
      rw [he1, hd1, show y⁻¹ * (↑p ^ 3 * z) = (p : ℂ) ^ 3 * (y⁻¹ * z) by ring,
        p24 hp0 hp1 v4 h1p2zy, p24 hp0 hp1 v2 v3]
      generalize 1 - ↑p * (y⁻¹ * z) = B1 at v4 ⊢; generalize 1 - ↑p ^ 2 * (y⁻¹ * z) = B2 at h1p2zy ⊢
      generalize 1 - ↑p * z = A1 at v2 ⊢; generalize 1 - ↑p ^ 2 * z = A2 at v3 ⊢
      field_simp [v4, h1p2zy, v2, v3, f1, hz0]
    have v7 := s3 (z := z) (by rw [hzn]; exact hpow_lt (by linarith))
      (by rw [hzn]; exact hpow_lt (by linarith)) hzpy
    have hK_eq : KReg z = C2 * p20 p (y⁻¹ * z) * p20 p z * (1 - (↑p)⁻¹ * z / y) * E z / z := by
      simp only [KReg, ← v7, E]; ring
    have hwz := p44 (z := z) f1 hy0
    have v8 : 1 - (p : ℂ) ^ (-2 : ℤ) * z / y ≠ 0 := sub_ne_zero.mpr fun h => by
      have hnm := congr_arg norm h.symm
      rw [norm_one, norm_div, norm_mul, norm_zpow, norm_real, norm_of_nonneg hp0.le,
        hzn, f5, show p ^ (-2 : ℤ) = p ^ (-2 : ℝ) by norm_cast, j0,
        ← rpow_sub hp0] at hnm
      have hgt : 1 < p ^ (-2 + (1 - α - d) - -α) := by
        simpa only [Real.rpow_zero] using hpow_lt (show -2 + (1 - α - d) - -α < 0 by linarith)
      exact hgt.ne hnm.symm
    have hwz' : (1 - ↑p ^ 2 * y) * ((y⁻¹ + 1) * z - c) +
        A * ((p : ℂ) ^ 3)⁻¹ * (1 - ↑p * z) = C2 * (1 - (↑p)⁻¹ * z / y) :=
      mul_right_cancel₀ v8 (by linear_combination hwz)
    rw [v5, hK_eq]; dsimp only [p32]
    have hsub : y⁻¹ + 1 - ((p : ℂ)⁻¹ + 1 + (p : ℂ)) / z = ((y⁻¹ + 1) * z - c) / z := by
      change y⁻¹ + 1 - c / z = ((y⁻¹ + 1) * z - c) / z
      rw [eq_div_iff hz0, sub_mul, div_mul_cancel₀ _ hz0]
    have hez : zetaQ (↑p ^ 3) (↑p ^ 2 * z) - zetaQ (↑p ^ 3) (↑p ^ 2 * z / y) = E z := rfl
    rw [hsub, hez]; generalize p20 p (y⁻¹ * z) = F1; generalize p20 p z = F2; generalize E z = Ez
    calc (1 - ↑p ^ 2 * y) * (F1 * F2 * (((y⁻¹ + 1) * z - c) / z) * Ez / z) +
          A * (F1 * F2 * Ez * (((p : ℂ) ^ 3)⁻¹ * (1 - ↑p * z)) / z / z)
        = F1 * F2 * Ez * (z⁻¹ * z⁻¹) * ((1 - ↑p ^ 2 * y) * ((y⁻¹ + 1) * z - c) +
              A * ((p : ℂ) ^ 3)⁻¹ * (1 - ↑p * z)) := by
          simp only [div_eq_mul_inv]; ring
      _ = C2 * F1 * F2 * (1 - (↑p)⁻¹ * z / y) * Ez / z / z := by
          rw [hwz']; simp only [div_eq_mul_inv]; ring
  have v9 : ∀ {r : ℝ}, 0 < r → ∀ z ∈ sphere (0 : ℂ) r, z ≠ 0 :=
    fun hr _ hz => norm_pos_iff.mp ((mem_sphere_zero_iff_norm.mp hz) ▸ hr)
  have z0 : CircleIntegrable (fun z : ℂ => h2Reg z / z) 0 r_sm :=
    ((s6.continuousOn.mono fun z hz => by
        change a1 < ‖z‖ ∧ ‖z‖ < b1; rw [mem_sphere_zero_iff_norm.mp hz]
        exact ⟨max_lt (j6 ▸ hpow_lt (by linarith)) (hpow_lt (by linarith)),
          hpow_lt (by linarith)⟩).div continuousOn_id (v9 f7)).circleIntegrable
      f7.le
  have z1 : CircleIntegrable (fun z : ℂ => KReg z / z) 0 r_sm :=
    ((u1.continuousOn.mono fun z hz => by
        change p < ‖z‖ ∧ ‖z‖ < p⁻¹; rw [mem_sphere_zero_iff_norm.mp hz]
        exact ⟨j7 (by linarith),
          by rw [j2]; exact hpow_lt (by linarith)⟩).div continuousOn_id
      (v9 f7)).circleIntegrable f7.le
  have z2 : CircleIntegrable (fun z : ℂ => h2Reg (↑p ^ 3 * z) / z) 0 r_bg :=
    ((s6.continuousOn.comp (continuousOn_id.const_mul _) fun z hz => by
        change a1 < ‖↑p ^ 3 * z‖ ∧ ‖↑p ^ 3 * z‖ < b1
        rw [norm_mul, norm_pow, norm_real, norm_of_nonneg hp0.le,
          mem_sphere_zero_iff_norm.mp hz, s9]
        exact ⟨max_lt (j6 ▸ hpow_lt (by linarith)) (hpow_lt (by linarith)),
          hpow_lt (by linarith)⟩).div continuousOn_id (v9 f8)).circleIntegrable
      f8.le
  have z3 : CircleIntegrable (fun z : ℂ => KReg z / z) 0 r_bg :=
    ((u1.continuousOn.mono fun z hz => by
        change p < ‖z‖ ∧ ‖z‖ < p⁻¹; rw [mem_sphere_zero_iff_norm.mp hz]
        exact ⟨j7 (by linarith),
          by rw [j2]; exact hpow_lt (by linarith)⟩).div continuousOn_id
      (v9 f8)).circleIntegrable f8.le
  have z4 : (p : ℂ) ^ 2 * (1 - ↑p * y) * (∮ z in C(0, r_sm), l6 z / z) =
      (∮ z in C(0, r_sm), KReg z / z) - A * ∮ z in C(0, r_sm), h2Reg z / z := by
    have z5 : CircleIntegrable (fun z : ℂ => A * (h2Reg z / z)) 0 r_sm := z0.const_mul A
    rw [← integral_const_mul, ← integral_const_mul, ← integral_sub z1 z5]
    refine integral_congr f7.le fun z hz => ?_
    linear_combination u3 z hz
  have z6 : (1 - ↑p ^ 2 * y) * (∮ z in C(0, r_bg), p32 p y z / z) =
      (∮ z in C(0, r_bg), KReg z / z) - A * ∮ z in C(0, r_bg), h2Reg (↑p ^ 3 * z) / z := by
    have z7 : CircleIntegrable (fun z : ℂ => A * (h2Reg (↑p ^ 3 * z) / z)) 0 r_bg := z2.const_mul A
    rw [← integral_const_mul, ← integral_const_mul, ← integral_sub z3 z7]
    refine integral_congr f8.le fun z hz => ?_
    linear_combination u8 z hz
  rw [l2, l7, l3, ← mul_assoc, mul_comm ((p : ℂ) ^ 2 * (1 - ↑p * y)), mul_assoc, z4, u2, u0, ← z6]
  ring

open Complex in
private theorem p46 {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {y : ℂ} (hy1 : p⁻¹ < ‖y‖) (hy2 : ‖y‖ < (p ^ 2)⁻¹) :
    (p : ℂ) ^ 2 * (1 - ↑p * y) * p34 p (↑p ^ 3 * y) = (1 - ↑p ^ 2 * y) * p34 p y := by
  have hq := p21 hp0 hp1; have f0 : ‖((p : ℂ) ^ 3)‖ < 1 := by rw [← ofReal_pow]; exact q7 hq.1 hq.2
  have f1 : (p : ℂ) ≠ 0 := ofReal_ne_zero.mpr hp0.ne'
  have f2 : 0 < ‖y‖ := lt_trans (inv_pos.mpr hp0) hy1; have hy0 : y ≠ 0 := norm_pos_iff.mp f2
  have h1y : 1 - y ≠ 0 := sub_ne_zero.mpr fun h => by
    rw [← h, norm_one] at hy1; linarith [(one_lt_inv₀ hp0).mpr hp1]
  have f3 : 1 - ↑p ^ 2 * y ≠ 0 := sub_ne_zero.mpr fun h => by
    have := congr_arg norm h.symm
    rw [norm_one, norm_mul, norm_pow, norm_real, Real.norm_of_nonneg hp0.le] at this
    exact ((w5' (pow_pos hp0 2)).mp hy2).ne this
  have f4 : 1 - (↑p)⁻¹ / y ≠ 0 := sub_ne_zero.mpr fun h => by
    have := congr_arg norm h.symm
    rw [norm_one, norm_div, norm_inv, norm_real, Real.norm_of_nonneg hp0.le,
      div_eq_one_iff_eq f2.ne'] at this
    exact hy1.ne this
  unfold p34
  have hs1 : qPochhammer y ((p : ℂ) ^ 3) = (1 - y) * qPochhammer (↑p ^ 3 * y) (↑p ^ 3) := by
    simpa [mul_comm] using m7 y f0
  have hs2 : qPochhammer (↑p ^ 3 / (↑p ^ 3 * y)) (↑p ^ 3) =
      (1 - y⁻¹) * qPochhammer (↑p ^ 3 / y) (↑p ^ 3) := by
    have h1 : (p : ℂ) ^ 3 / (↑p ^ 3 * y) = y⁻¹ := by field_simp
    have h2 : y⁻¹ * (p : ℂ) ^ 3 = ↑p ^ 3 / y := by ring
    rw [h1, m7 y⁻¹ f0, h2]
  have hs3 : qPochhammer (↑p ^ 2 * y) (↑p ^ 3) = (1 - ↑p ^ 2 * y) *
        qPochhammer (↑p ^ 2 * (↑p ^ 3 * y)) (↑p ^ 3) := by
    rw [m7 _ f0]; congr 2; ring
  have hs4 : qPochhammer (↑p ^ 2 / (↑p ^ 3 * y)) (↑p ^ 3) =
      (1 - (↑p)⁻¹ / y) * qPochhammer (↑p ^ 2 / y) (↑p ^ 3) := by
    have h1 : (p : ℂ) ^ 2 / (↑p ^ 3 * y) = (↑p)⁻¹ / y := by field_simp
    have h2 : ((↑p)⁻¹ / y) * (p : ℂ) ^ 3 = ↑p ^ 2 / y := by field_simp
    rw [h1, m7 _ f0, h2]
  have f5 : 1 - ↑p * y = -↑p * y * (1 - (↑p)⁻¹ / y) := by field_simp; ring
  have f6 : 1 - y⁻¹ = -y⁻¹ * (1 - y) := by field_simp; ring
  have f7 : qPochhammer (↑p ^ 2 * (↑p ^ 3 * y)) (↑p ^ 3) ≠ 0 := m4 (by
      rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_real, Real.norm_of_nonneg hp0.le]
      calc p ^ 2 * (p ^ 3 * ‖y‖) = p ^ 3 * (p ^ 2 * ‖y‖) := by ring
        _ < 1 * 1 := mul_lt_mul' hq.2.le ((w5' (pow_pos hp0 2)).mp hy2)
            (by positivity) zero_lt_one
        _ = 1 := one_mul 1) f0
  have f8 : qPochhammer (↑p ^ 2 / y) (↑p ^ 3) ≠ 0 := m4 (by
      rw [norm_div, norm_pow, norm_real, Real.norm_of_nonneg hp0.le, div_lt_one f2]
      exact lt_trans (pow_lt_one₀ hp0.le hp1 (by norm_num))
        (lt_trans ((one_lt_inv₀ hp0).mpr hp1) hy1)) f0
  set C0 : ℂ := (p : ℂ) * qPochhammer (↑p ^ 3) (↑p ^ 3) * qPochhammer (↑p ^ 4) (↑p ^ 3) /
    qPochhammer (↑p ^ 2) (↑p ^ 3) ^ 2
  rw [hs1, hs2, hs3, hs4, f5, f6]; have f9 : ↑p * y - 1 ≠ 0 := fun h => by
    have := congr_arg norm (eq_of_sub_eq_zero h)
    rw [norm_one, norm_mul, norm_real, Real.norm_of_nonneg hp0.le] at this
    have hgt : 1 < p * ‖y‖ := by
      calc (1 : ℝ) = p * p⁻¹ := (mul_inv_cancel₀ hp0.ne').symm
        _ < p * ‖y‖ := mul_lt_mul_of_pos_left hy1 hp0
    linarith
  field_simp [f1, hy0, h1y, f3, f4, f9, f7, f8]

open Complex Filter Metric in
open Real (norm_of_nonneg rpow_lt_rpow_of_exponent_gt rpow_pos_of_pos) in
private theorem p47b {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    let u0 : ℝ := (p ^ 2)⁻¹
    let L0 : ℂ := -(p : ℂ) * qPochhammer ↑p (↑p ^ 3) / qPochhammer (↑p ^ 2) (↑p ^ 3)
    Tendsto (fun u : ℝ => (1 - ↑p ^ 2 * (u : ℂ)) * p34 p (u : ℂ))
      (nhdsWithin u0 (Set.Iio u0)) (nhds L0) := by
  intro u0 L0; have hq := p21 hp0 hp1
  have hqc : ‖((p : ℂ) ^ 3)‖ < 1 := by rw [← ofReal_pow]; exact q7 hq.1 hq.2
  have hp0c : (p : ℂ) ≠ 0 := ofReal_ne_zero.mpr hp0.ne'
  have v6 : 0 < u0 := inv_pos.mpr (pow_pos hp0 2); have hdp := (n5 hqc).continuous
  have hu0_gt : p ^ (-7 / 4 : ℝ) < u0 := by
    change p ^ (-7 / 4 : ℝ) < (p ^ 2)⁻¹
    rw [show (p ^ 2)⁻¹ = p ^ (-2 : ℝ) by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hp0.le, Real.rpow_natCast]]
    exact rpow_lt_rpow_of_exponent_gt hp0 hp1 (by norm_num)
  have z12 : Tendsto (fun u : ℝ => (1 - ↑p ^ 2 * (u : ℂ)) * p34 p (u : ℂ))
      (nhdsWithin u0 (Set.Iio u0)) (nhds L0) := by
    set z13 : ℝ → ℂ := fun u => ((p : ℂ) * qPochhammer (↑p ^ 3) (↑p ^ 3) *
          qPochhammer (↑p ^ 4) (↑p ^ 3) /
          qPochhammer (↑p ^ 2) (↑p ^ 3) ^ 2) *
        (qPochhammer (u : ℂ) (↑p ^ 3) * qPochhammer (↑p ^ 3 / (u : ℂ)) (↑p ^ 3) /
          ((u : ℂ) * qPochhammer (↑p ^ 5 * (u : ℂ)) (↑p ^ 3) *
            qPochhammer (↑p ^ 2 / (u : ℂ)) (↑p ^ 3)))
    have hu0c : (u0 : ℂ) ≠ 0 := ofReal_ne_zero.mpr v6.ne'
    have z14 : (u0 : ℂ) * qPochhammer (↑p ^ 5 * (u0 : ℂ)) (↑p ^ 3) *
        qPochhammer (↑p ^ 2 / (u0 : ℂ)) (↑p ^ 3) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero hu0c ?_) ?_
      · simp only [u0]; push_cast
        rw [show (p : ℂ) ^ 5 * ((p : ℂ) ^ 2)⁻¹ = (p : ℂ) ^ 3 by field_simp]; exact m8 hqc
      · simp only [u0]; push_cast
        rw [show (p : ℂ) ^ 2 / ((p : ℂ) ^ 2)⁻¹ = (p : ℂ) ^ 4 by field_simp]
        exact m4 (by
          rw [norm_pow, norm_real, norm_of_nonneg hp0.le]
          exact pow_lt_one₀ hp0.le hp1 (by norm_num)) hqc
    have z15 : ContinuousAt z13 u0 := continuousAt_const.mul
        (((hdp.comp continuous_ofReal).continuousAt.mul (hdp.continuousAt.comp
            (continuousAt_const.div continuous_ofReal.continuousAt hu0c))).div
          (((continuous_ofReal.continuousAt.mul
            (hdp.comp (continuous_const.mul continuous_ofReal)).continuousAt)).mul
            (hdp.continuousAt.comp
              (continuousAt_const.div continuous_ofReal.continuousAt hu0c))) z14)
    have z16 : z13 u0 = L0 := by
      simp only [z13, u0, L0]; push_cast
      rw [show (p : ℂ) ^ 5 * ((p : ℂ) ^ 2)⁻¹ = (p : ℂ) ^ 3 by field_simp,
        show (p : ℂ) ^ 3 / ((p : ℂ) ^ 2)⁻¹ = (p : ℂ) ^ 5 by field_simp,
        show (p : ℂ) ^ 2 / ((p : ℂ) ^ 2)⁻¹ = (p : ℂ) ^ 4 by field_simp]
      have z17 : qPochhammer (((p : ℂ) ^ 2)⁻¹) (↑p ^ 3) =
          (1 - ((p : ℂ) ^ 2)⁻¹) * qPochhammer ↑p (↑p ^ 3) := by
        rw [m7 _ hqc, show ((p : ℂ) ^ 2)⁻¹ * (p : ℂ) ^ 3 = (p : ℂ) by field_simp]
      have z18 : qPochhammer (↑p ^ 2) (↑p ^ 3) =
          (1 - (p : ℂ) ^ 2) * qPochhammer (↑p ^ 5) (↑p ^ 3) := by
        rw [m7 _ hqc, show (p : ℂ) ^ 2 * (p : ℂ) ^ 3 = (p : ℂ) ^ 5 by ring]
      have hqp3 : qPochhammer (↑p ^ 3) (↑p ^ 3) ≠ 0 := m8 hqc
      have hqp4 : qPochhammer (↑p ^ 4) (↑p ^ 3) ≠ 0 := m4 (by
          rw [norm_pow, norm_real, norm_of_nonneg hp0.le]
          exact pow_lt_one₀ hp0.le hp1 (by norm_num)) hqc
      have hqp5 : qPochhammer (↑p ^ 5) (↑p ^ 3) ≠ 0 := m4 (by
          rw [norm_pow, norm_real, norm_of_nonneg hp0.le]
          exact pow_lt_one₀ hp0.le hp1 (by norm_num)) hqc
      have h1p2 : 1 - (p : ℂ) ^ 2 ≠ 0 := sub_ne_zero.mpr fun h => by
        have := congr_arg norm h.symm
        rw [norm_one, norm_pow, norm_real, norm_of_nonneg hp0.le] at this
        exact (pow_lt_one₀ hp0.le hp1 (by norm_num)).ne this
      rw [z17]
      conv_lhs => rw [sq (qPochhammer (↑p ^ 2) (↑p ^ 3))]
      conv_lhs => enter [1, 2, 1]; rw [z18]
      field_simp; ring
    refine (z16 ▸ (z15.tendsto.mono_left nhdsWithin_le_nhds)).congr' ?_
    filter_upwards [nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hu0_gt),
      self_mem_nhdsWithin] with u hu1 hu2
    have h1p2u : 1 - ↑p ^ 2 * (u : ℂ) ≠ 0 := sub_ne_zero.mpr fun h => by
      have := congr_arg norm h.symm
      rw [norm_one, norm_mul, norm_pow, norm_real, norm_of_nonneg hp0.le,
        norm_real, norm_of_nonneg (lt_trans (rpow_pos_of_pos hp0 _) hu1).le]
        at this
      exact ((w5' (pow_pos hp0 2)).mp hu2).ne this
    simp only [z13, p34]
    have hst : qPochhammer (↑p ^ 2 * (u : ℂ)) (↑p ^ 3) =
        (1 - ↑p ^ 2 * (u : ℂ)) * qPochhammer (↑p ^ 5 * (u : ℂ)) (↑p ^ 3) := by
      rw [m7 _ hqc, show (p : ℂ) ^ 2 * (u : ℂ) * (p : ℂ) ^ 3 = (p : ℂ) ^ 5 * (u : ℂ) by ring]
    rw [hst]; field_simp
  exact z12

open Complex Filter Metric circleIntegral in
open Real (exp_lt_exp log_pow norm_of_nonneg rpow_add rpow_lt_rpow_of_exponent_gt) in
open Real (rpow_neg_one rpow_one rpow_pos_of_pos rpow_zero) in
private theorem p47a {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∃ Cp : ℂ, ∀ w ∈ {w : ℂ | p ^ 2 < ‖w‖ ∧ ‖w‖ < (p ^ 2)⁻¹}, p33 p w = Cp * p34 p w := by
  have hq := p21 hp0 hp1; have hqc : ‖((p : ℂ) ^ 3)‖ < 1 := by rw [← ofReal_pow]; exact q7 hq.1 hq.2
  have hp0c : (p : ℂ) ≠ 0 := ofReal_ne_zero.mpr hp0.ne'
  set S : Set ℂ := {w : ℂ | p ^ 2 < ‖w‖ ∧ ‖w‖ < (p ^ 2)⁻¹}
  have hS : IsOpen S := w9 (p ^ 2) (p ^ 2)⁻¹
  have f0 : (p : ℂ) * qPochhammer (↑p ^ 3) (↑p ^ 3) * qPochhammer (↑p ^ 4) (↑p ^ 3) /
      qPochhammer (↑p ^ 2) (↑p ^ 3) ^ 2 ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero hp0c (m8 hqc)) (m4 (by
          rw [norm_pow, norm_real, norm_of_nonneg hp0.le]
          exact pow_lt_one₀ hp0.le hp1 (by norm_num)) hqc))
      (pow_ne_zero 2 (m4 (by
        rw [norm_pow, norm_real, norm_of_nonneg hp0.le]
        exact pow_lt_one₀ hp0.le hp1 (by norm_num)) hqc))
  have f1 : ∀ w ∈ S, w * qPochhammer (↑p ^ 2 * w) (↑p ^ 3) *
        qPochhammer (↑p ^ 2 / w) (↑p ^ 3) ≠ 0 := fun w hw => by
    have hwn : 0 < ‖w‖ := lt_trans (pow_pos hp0 2) hw.1
    refine mul_ne_zero (mul_ne_zero (norm_pos_iff.mp hwn) (m4 ?_ hqc)) (m4 ?_ hqc)
    · rw [norm_mul, norm_pow, norm_real, norm_of_nonneg hp0.le]
      exact (w5' (pow_pos hp0 2)).mp hw.2
    · rw [norm_div, norm_pow, norm_real, norm_of_nonneg hp0.le, div_lt_one hwn]
      exact hw.1
  have f2 : DifferentiableOn ℂ (p34 p) S := by
    have hw_ne : ∀ w ∈ S, w ≠ 0 := fun w hw => norm_pos_iff.mp (lt_trans (pow_pos hp0 2) hw.1)
    have hdp := n5 hqc
    have hnum : DifferentiableOn ℂ (fun w : ℂ => qPochhammer w ((p : ℂ) ^ 3) *
          qPochhammer (↑p ^ 3 / w) (↑p ^ 3)) S :=
      hdp.differentiableOn.mul (hdp.differentiableOn.comp
        ((differentiableOn_const _).div differentiableOn_id hw_ne) (Set.mapsTo_univ _ _))
    have f3 : DifferentiableOn ℂ (fun w : ℂ => w * qPochhammer (↑p ^ 2 * w) (↑p ^ 3) *
          qPochhammer (↑p ^ 2 / w) (↑p ^ 3)) S :=
      (differentiableOn_id.mul ((hdp.comp (differentiable_id.const_mul _)).differentiableOn)).mul
        (hdp.differentiableOn.comp
          ((differentiableOn_const _).div differentiableOn_id hw_ne) (Set.mapsTo_univ _ _))
    exact (hnum.div f3 f1).const_mul _
  set auxR0Hat : ℂ → ℂ := fun w => ((p : ℂ) * qPochhammer (↑p ^ 3) (↑p ^ 3) *
        qPochhammer (↑p ^ 4) (↑p ^ 3) /
        qPochhammer (↑p ^ 2) (↑p ^ 3) ^ 2) *
      (qPochhammer (w * (p : ℂ) ^ 3) (↑p ^ 3) * qPochhammer (↑p ^ 3 / w) (↑p ^ 3) /
        (w * qPochhammer (↑p ^ 2 * w) (↑p ^ 3) * qPochhammer (↑p ^ 2 / w) (↑p ^ 3)))
  have f4 : ∀ w : ℂ, p34 p w = (1 - w) * auxR0Hat w := fun w => by
    simp only [p34, auxR0Hat]; rw [m7 w hqc]; ring
  have f5 : ∀ w ∈ S, auxR0Hat w ≠ 0 := fun w hw => by
    have hwn : 0 < ‖w‖ := lt_trans (pow_pos hp0 2) hw.1
    refine mul_ne_zero f0 (div_ne_zero (mul_ne_zero (m4 ?_ hqc) (m4 ?_ hqc)) (f1 w hw))
    · rw [norm_mul, norm_pow, norm_real, norm_of_nonneg hp0.le]
      calc ‖w‖ * p ^ 3 = p * (p ^ 2 * ‖w‖) := by ring
        _ < 1 * 1 := mul_lt_mul' hp1.le ((w5' (pow_pos hp0 2)).mp hw.2)
            (by positivity) zero_lt_one
        _ = 1 := one_mul 1
    · rw [norm_div, norm_pow, norm_real, norm_of_nonneg hp0.le, div_lt_one hwn]
      exact lt_trans (pow_lt_pow_right_of_lt_one₀ hp0 hp1 (by norm_num)) hw.1
  have f6 : DifferentiableOn ℂ auxR0Hat S := by
    have hw_ne : ∀ w ∈ S, w ≠ 0 := fun w hw => norm_pos_iff.mp (lt_trans (pow_pos hp0 2) hw.1)
    have hdp := n5 hqc
    exact (((((hdp.comp (differentiable_id.mul_const _)).differentiableOn).mul
      (hdp.differentiableOn.comp ((differentiableOn_const _).div differentiableOn_id hw_ne)
        (Set.mapsTo_univ _ _))).div
      ((differentiableOn_id.mul ((hdp.comp (differentiable_id.const_mul _)).differentiableOn)).mul
        (hdp.differentiableOn.comp ((differentiableOn_const _).div differentiableOn_id hw_ne)
          (Set.mapsTo_univ _ _))) f1).const_mul _)
  set Q : ℂ → ℂ := fun w => -dslope (p33 p) 1 w / auxR0Hat w
  have f7 : (1 : ℂ) ∈ S := ⟨by simp [pow_lt_one₀ hp0.le hp1],
      by simp [one_lt_inv₀ (pow_pos hp0 2), pow_lt_one₀ hp0.le hp1]⟩
  have f8 : DifferentiableOn ℂ Q S := (((Complex.differentiableOn_dslope (hS.mem_nhds f7)).mpr
      (p42 hp0 hp1)).neg).div f6 f5
  have f9 : ∀ w ∈ S, w ≠ 1 → Q w = p33 p w / p34 p w := fun w _ hw1 => by
    simp only [Q, dslope_of_ne _ hw1, slope_def_field, p41 hp0 hp1, sub_zero, f4 w]
    have h1w : 1 - w ≠ 0 := sub_ne_zero.mpr hw1.symm; have hw1' : w - 1 ≠ 0 := sub_ne_zero.mpr hw1
    field_simp; ring
  have j0 : ∀ {w : ℂ}, p⁻¹ < ‖w‖ → ‖w‖ < (p ^ 2)⁻¹ → Q (↑p ^ 3 * w) = Q w := by
    intro w hw1 hw2
    have j1 : w ∈ S := ⟨lt_trans (pow_lt_one₀ hp0.le hp1 (by norm_num))
        (lt_trans ((one_lt_inv₀ hp0).mpr hp1) hw1), hw2⟩
    have j2 : ↑p ^ 3 * w ∈ S := by
      refine ⟨?_, ?_⟩
      · rw [norm_mul, norm_pow, norm_real, norm_of_nonneg hp0.le]
        calc p ^ 2 = p ^ 3 * p⁻¹ := by field_simp
          _ < p ^ 3 * ‖w‖ := mul_lt_mul_of_pos_left hw1 hq.1
      · rw [norm_mul, norm_pow, norm_real, norm_of_nonneg hp0.le]
        calc p ^ 3 * ‖w‖ ≤ 1 * ‖w‖ := mul_le_mul_of_nonneg_right hq.2.le (norm_nonneg w)
          _ < (p ^ 2)⁻¹ := by rwa [one_mul]
    have j3 : w ≠ 1 := fun h => by
      rw [h, norm_one] at hw1; exact not_lt_of_ge ((one_lt_inv₀ hp0).mpr hp1).le hw1
    have j4 : ↑p ^ 3 * w ≠ 1 := fun h => by
      have := congr_arg norm h
      rw [norm_one, norm_mul, norm_pow, norm_real, norm_of_nonneg hp0.le] at this
      have hlt : p ^ 3 * ‖w‖ < p := by
        calc p ^ 3 * ‖w‖ < p ^ 3 * (p ^ 2)⁻¹ := mul_lt_mul_of_pos_left hw2 hq.1
          _ = p := by field_simp
      linarith
    have j5 : (p : ℂ) ^ 2 * (1 - ↑p * w) ≠ 0 := mul_ne_zero (pow_ne_zero 2 hp0c)
      (sub_ne_zero.mpr fun h => by
        have := congr_arg norm h.symm
        rw [norm_one, norm_mul, norm_real, norm_of_nonneg hp0.le] at this
        have hgt : 1 < p * ‖w‖ := by
          calc (1 : ℝ) = p * p⁻¹ := (mul_inv_cancel₀ hp0.ne').symm
            _ < p * ‖w‖ := mul_lt_mul_of_pos_left hw1 hp0
        exact hgt.ne this.symm)
    have j6 : 1 - ↑p ^ 2 * w ≠ 0 := sub_ne_zero.mpr fun h => by
      have := congr_arg norm h.symm
      rw [norm_one, norm_mul, norm_pow, norm_real, norm_of_nonneg hp0.le] at this
      exact ((w5' (pow_pos hp0 2)).mp hw2).ne this
    have hR_ne : p34 p w ≠ 0 := by rw [f4]; exact mul_ne_zero (sub_ne_zero.mpr j3.symm) (f5 w j1)
    have j7 : p34 p (↑p ^ 3 * w) ≠ 0 := by
      rw [f4]; exact mul_ne_zero (sub_ne_zero.mpr j4.symm) (f5 _ j2)
    rw [f9 _ j2 j4, f9 _ j1 j3, div_eq_div_iff j7 hR_ne]; have hg := p45 hp0 hp1 hw1 hw2
    have hr := p46 hp0 hp1 hw1 hw2
    exact mul_left_cancel₀ j5 (by
      calc (p : ℂ) ^ 2 * (1 - ↑p * w) * (p33 p (↑p ^ 3 * w) * p34 p w)
          = ((p : ℂ) ^ 2 * (1 - ↑p * w) * p33 p (↑p ^ 3 * w)) * p34 p w := by ring
        _ = (1 - ↑p ^ 2 * w) * p33 p w * p34 p w := by rw [hg]
        _ = p33 p w * ((1 - ↑p ^ 2 * w) * p34 p w) := by ring
        _ = p33 p w * ((p : ℂ) ^ 2 * (1 - ↑p * w) * p34 p (↑p ^ 3 * w)) := by rw [← hr]
        _ = (p : ℂ) ^ 2 * (1 - ↑p * w) * (p33 p w * p34 p (↑p ^ 3 * w)) := by ring)
  set L : ℝ := -3 * Real.log p; have j8 : Real.log p < 0 := Real.log_neg hp0 hp1
  have hL : 0 < L := by simp only [L]; linarith
  have hexp_S : ∀ {t : ℂ}, 2 * Real.log p < t.re → t.re < -2 * Real.log p →
      exp t ∈ S := fun {t} h1 h2 => by
    change p ^ 2 < ‖exp t‖ ∧ ‖exp t‖ < (p ^ 2)⁻¹; rw [norm_exp]
    have h1 : p ^ 2 = Real.exp (2 * Real.log p) := by
      rw [← Real.exp_log (pow_pos hp0 2), log_pow]; push_cast; rfl
    have h2 : (p ^ 2)⁻¹ = Real.exp (-2 * Real.log p) := by
      rw [← Real.exp_log (inv_pos.mpr (pow_pos hp0 2)), Real.log_inv, log_pow]; push_cast; ring_nf
    change p ^ 2 < Real.exp t.re ∧ Real.exp t.re < (p ^ 2)⁻¹; rw [h2, h1]
    exact ⟨exp_lt_exp.mpr (by linarith), exp_lt_exp.mpr (by linarith)⟩
  have j9 : ∀ {t : ℂ}, 2 * Real.log p < t.re → t.re < -2 * Real.log p →
      2 * Real.log p < (t - (L : ℂ)).re → (t - (L : ℂ)).re < -2 * Real.log p →
      Q (exp (t - (L : ℂ))) = Q (exp t) := by
    intro t _ ht2 h1 _; simp only [sub_re, ofReal_re, L] at h1
    have hgt : -Real.log p < t.re := by linarith
    have hw1 : p⁻¹ < ‖exp t‖ := by
      rw [norm_exp, ← Real.exp_log (inv_pos.mpr hp0), Real.log_inv]; exact exp_lt_exp.mpr hgt
    have hw2 : ‖exp t‖ < (p ^ 2)⁻¹ := (hexp_S (by linarith) ht2).2
    have l0 : exp (t - (L : ℂ)) = (p : ℂ) ^ 3 * exp t := by
      rw [sub_eq_add_neg, exp_add, mul_comm]; congr 1
      have : -(L : ℂ) = ((3 * Real.log p : ℝ) : ℂ) := by simp only [L]; push_cast; ring
      rw [this, ← ofReal_exp, show 3 * Real.log p = Real.log (p ^ 3) by
        rw [log_pow]; push_cast; rfl, Real.exp_log hq.1, ofReal_pow]
    rw [l0]; exact j0 hw1 hw2
  set idx : ℂ → ℤ := fun t => Int.floor ((t.re + L / 2) / L)
  set H : ℂ → ℂ := fun t => Q (exp (t - (idx t : ℂ) * (L : ℂ)))
  have hred_in : ∀ (t : ℂ) (k : ℤ), 2 * Real.log p < (t - (k : ℂ) * (L : ℂ)).re →
      (t - (k : ℂ) * (L : ℂ)).re < -2 * Real.log p →
      H t = Q (exp (t - (k : ℂ) * (L : ℂ))) := by
    intro t k hk1 hk2
    have l1 : 2 * Real.log p < (t - (idx t : ℂ) * (L : ℂ)).re ∧
        (t - (idx t : ℂ) * (L : ℂ)).re < -2 * Real.log p := by
      have hf1 := Int.floor_le ((t.re + L / 2) / L)
      have hf2 := Int.lt_floor_add_one ((t.re + L / 2) / L); rw [le_div_iff₀ hL] at hf1
      rw [div_lt_iff₀ hL] at hf2
      simp only [sub_re, mul_re, intCast_re, ofReal_re, intCast_im, ofReal_im, mul_zero, sub_zero]
      exact ⟨by simp only [L] at hf1 hf2 ⊢; linarith, by simp only [L] at hf1 hf2 ⊢; linarith⟩
    have hdiff_le : |(k - idx t : ℤ)| ≤ 1 := by
      simp only [sub_re, mul_re, intCast_re, ofReal_re,
        intCast_im, ofReal_im, mul_zero, sub_zero] at hk1 hk2 l1
      have h1 : ((k - idx t : ℤ) : ℝ) * L < 4 * (-Real.log p) := by push_cast; linarith
      have h2 : -4 * (-Real.log p) < ((k - idx t : ℤ) : ℝ) * L := by push_cast; linarith
      have l2 : ((k - idx t : ℤ) : ℝ) < 2 := by
        have : ((k - idx t : ℤ) : ℝ) * L < 2 * L := by simp only [L] at h1 ⊢; linarith
        exact lt_of_mul_lt_mul_right this hL.le
      have l3 : (-2 : ℝ) < ((k - idx t : ℤ) : ℝ) := by
        have : (-2 : ℝ) * L < ((k - idx t : ℤ) : ℝ) * L := by simp only [L] at h2 ⊢; linarith
        exact lt_of_mul_lt_mul_right this hL.le
      have l2' : k - idx t < 2 := by exact_mod_cast l2
      have l3' : -2 < k - idx t := by exact_mod_cast l3
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hcases : k = idx t ∨ k = idx t + 1 ∨ k = idx t - 1 := by
      obtain ⟨hd1, hd2⟩ := abs_le.mp hdiff_le; set m : ℤ := idx t; omega
    rcases hcases with rfl | hk | hk
    · rfl
    · simp only [H]
      have hsub : t - (k : ℂ) * (L : ℂ) = (t - (idx t : ℂ) * (L : ℂ)) - (L : ℂ) := by
        rw [hk]; push_cast; ring
      rw [hsub]; exact (j9 l1.1 l1.2 (hsub ▸ hk1) (hsub ▸ hk2)).symm
    · simp only [H]
      have hsub : t - (idx t : ℂ) * (L : ℂ) = (t - (k : ℂ) * (L : ℂ)) - (L : ℂ) := by
        rw [hk]; push_cast; ring
      rw [hsub]; exact j9 hk1 hk2 (hsub ▸ l1.1) (hsub ▸ l1.2)
  have hH_p1 : ∀ t : ℂ, H (t + (L : ℂ)) = H t := fun t => by
    have hf1 := (le_div_iff₀ hL).mp (Int.floor_le ((t.re + L / 2) / L))
    have hf2 := (div_lt_iff₀ hL).mp (Int.lt_floor_add_one ((t.re + L / 2) / L))
    have hsub : (t + (L : ℂ)) - ((idx t + 1 : ℤ) : ℂ) * (L : ℂ) =
        t - (idx t : ℂ) * (L : ℂ) := by push_cast; ring
    rw [hred_in (t + (L : ℂ)) (idx t + 1) (by
        rw [hsub]; simp only [sub_re, mul_re, intCast_re,
          ofReal_re, intCast_im, ofReal_im, mul_zero, sub_zero]
        simp only [L] at hf1 hf2 ⊢; linarith)
      (by
        rw [hsub]; simp only [sub_re, mul_re, intCast_re,
          ofReal_re, intCast_im, ofReal_im, mul_zero, sub_zero]
        simp only [L] at hf1 hf2 ⊢; linarith), hsub]
  have hH_p2 : ∀ t : ℂ, H (t + 2 * ↑Real.pi * I) = H t := fun t => by
    have l4 : idx (t + 2 * ↑Real.pi * I) = idx t := by simp [idx]
    simp only [H, l4, show t + 2 * ↑Real.pi * I - (idx t : ℂ) * (L : ℂ) =
        (t - (idx t : ℂ) * (L : ℂ)) + 2 * ↑Real.pi * I by ring,
      exp_add, exp_two_pi_mul_I, mul_one]
  have hH_diff : Differentiable ℂ H := by
    intro t₀; set k : ℤ := idx t₀
    have hf1 := (le_div_iff₀ hL).mp (Int.floor_le ((t₀.re + L / 2) / L))
    have hf2 := (div_lt_iff₀ hL).mp (Int.lt_floor_add_one ((t₀.re + L / 2) / L))
    set U : Set ℂ := {t : ℂ | 2 * Real.log p < (t - (k : ℂ) * (L : ℂ)).re ∧
      (t - (k : ℂ) * (L : ℂ)).re < -2 * Real.log p}
    have hU : IsOpen U := (isOpen_lt continuous_const (Complex.continuous_re.comp
        (continuous_id.sub continuous_const))).inter
        (isOpen_lt (Complex.continuous_re.comp
          (continuous_id.sub continuous_const)) continuous_const)
    have ht0_U : t₀ ∈ U := by
      refine ⟨?_, ?_⟩ <;>
      · simp only [sub_re, mul_re, intCast_re, ofReal_re,
          intCast_im, ofReal_im, mul_zero, sub_zero, k]
        simp only [L] at hf1 hf2 ⊢; linarith
    have hgd : DifferentiableOn ℂ (fun t : ℂ => Q (exp (t - (k : ℂ) * (L : ℂ)))) U :=
      f8.comp (differentiable_exp.comp
        (differentiable_id.sub (differentiable_const _))).differentiableOn
        fun _ ht => hexp_S ht.1 ht.2
    exact (hgd.differentiableAt (hU.mem_nhds ht0_U)).congr_of_eventuallyEq
      (by filter_upwards [hU.mem_nhds ht0_U] with t ht; exact hred_in t k ht.1 ht.2)
  obtain ⟨Cp, hCp⟩ := r0 hL hH_diff hH_p1 hH_p2; have l5 : ∀ w ∈ S, Q w = Cp := by
    intro w hw; have hw0 : w ≠ 0 := norm_pos_iff.mp (lt_trans (pow_pos hp0 2) hw.1)
    set t : ℂ := Complex.log w; have l6 : t.re = Real.log ‖w‖ := Complex.log_re w
    have ht1 : 2 * Real.log p < t.re := by
      rw [l6, show 2 * Real.log p = Real.log (p ^ 2) by rw [log_pow]; push_cast; rfl]
      exact Real.log_lt_log (pow_pos hp0 2) hw.1
    have ht2 : t.re < -2 * Real.log p := by
      rw [l6, show -2 * Real.log p = Real.log (p ^ 2)⁻¹ by
        rw [Real.log_inv, log_pow]; push_cast; ring]
      exact Real.log_lt_log (lt_trans (pow_pos hp0 2) hw.1) hw.2
    have h0 := hred_in t 0 (by simpa using ht1) (by simpa using ht2)
    simp only [Int.cast_zero, zero_mul, sub_zero, t, Complex.exp_log hw0] at h0; rw [← h0, hCp]
  have l7 : ∀ w ∈ S, p33 p w = Cp * p34 p w := by
    intro w hw; by_cases hw1 : w = 1
    · subst hw1; simp [p41 hp0 hp1, f4]
    · have hR_ne : p34 p w ≠ 0 := by
        rw [f4]; exact mul_ne_zero (sub_ne_zero.mpr (Ne.symm hw1)) (f5 w hw)
      have := l5 w hw; rw [f9 w hw hw1, div_eq_iff hR_ne] at this; exact this
  exact ⟨Cp, l7⟩

open Complex Filter Metric circleIntegral in
open Real (exp_lt_exp log_pow norm_of_nonneg rpow_add rpow_lt_rpow_of_exponent_gt) in
open Real (rpow_neg_one rpow_one rpow_pos_of_pos rpow_zero) in
private theorem p47c {p r₀ u : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hqc : ‖((p : ℂ) ^ 3)‖ < 1)
    (hr : r₀ = p ^ (-1 / 2 : ℝ)) (l8 : 0 < r₀) (l9 : p < r₀) (s0 : r₀ < p⁻¹)
    (hu1 : p ^ (-7 / 4 : ℝ) < u) (hu2 : u < (p ^ 2)⁻¹) :
    p33 p (u : ℂ) = (2 * ↑Real.pi * I)⁻¹ * (∮ z in C(0, r₀), p32 p (u : ℂ) z / z) +
      p20 p (p : ℂ) * p20 p ((p : ℂ) * (u : ℂ)) *
        ((u : ℂ)⁻¹ + 1 - ((p : ℂ)⁻¹ + 1 + (p : ℂ)) / ((p : ℂ) * (u : ℂ))) := by
  have hq := p21 hp0 hp1; have hp0c : (p : ℂ) ≠ 0 := ofReal_ne_zero.mpr hp0.ne'
  have s2 : 0 < u := lt_trans (rpow_pos_of_pos hp0 _) hu1
  have s3 : ‖(u : ℂ)‖ = u := by rw [norm_real, norm_of_nonneg s2.le]
  have s4 : r₀ < p * u := by
    calc r₀ = p * p ^ (-3 / 2 : ℝ) := by
          conv_rhs => arg 1; rw [← rpow_one p]
          rw [← rpow_add hp0]; rw [hr]; congr 1; norm_num
      _ < p * p ^ (-7 / 4 : ℝ) := mul_lt_mul_of_pos_left
          (rpow_lt_rpow_of_exponent_gt hp0 hp1 (by norm_num)) hp0
      _ < p * u := mul_lt_mul_of_pos_left hu1 hp0
  have s5 : p * u < p⁻¹ := by
    calc p * u < p * (p ^ 2)⁻¹ := mul_lt_mul_of_pos_left hu2 hp0
      _ = p⁻¹ := by field_simp
  have s6 : p ^ 2 < ‖(u : ℂ)‖ ∧ ‖(u : ℂ)‖ < (p ^ 2)⁻¹ := by
    refine ⟨?_, by rwa [s3]⟩
    rw [s3, show p ^ 2 = p ^ (2 : ℝ) by norm_cast]
    exact lt_trans (rpow_lt_rpow_of_exponent_gt hp0 hp1 (by norm_num)) hu1
  set r₂ : ℝ := (p * u + p⁻¹) / 2; have s7 : p * u < r₂ := by simp only [r₂]; linarith
  have s8 : r₂ < p⁻¹ := by simp only [r₂]; linarith
  have s9 : p33 p (u : ℂ) = (2 * ↑Real.pi * I)⁻¹ * ∮ z in C(0, r₂), p32 p (u : ℂ) z / z :=
    p39 hp0 hp1 s6.1 s6.2 (max_lt (lt_trans l9 (lt_trans s4 s7)) (by rwa [s3])) (lt_min s8 (by
        rw [s3]; refine s8.trans ?_
        have : 1 < u := lt_trans (by
          rw [← rpow_zero p]
          exact rpow_lt_rpow_of_exponent_gt hp0 hp1 (by norm_num)) hu1
        exact lt_mul_of_one_lt_right (inv_pos.mpr hp0) this))
  set w0 : ℂ := (p : ℂ) * (u : ℂ); have hw0_n : ‖w0‖ = p * u := by
    simp only [w0, norm_mul, s3, norm_real, norm_of_nonneg hp0.le]
  have hw0_ne : w0 ≠ 0 := norm_pos_iff.mp (hw0_n ▸ mul_pos hp0 s2)
  set φ : ℂ → ℂ := fun z => p20 p ((u : ℂ)⁻¹ * z) * p20 p z *
      ((u : ℂ)⁻¹ + 1 - ((p : ℂ)⁻¹ + 1 + (p : ℂ)) / z)
  set u1 : ℂ := w0 * φ w0; have hφ_diff : DifferentiableOn ℂ φ {z : ℂ | p < ‖z‖ ∧ ‖z‖ < p⁻¹} := by
    have hu_gt1 : 1 < u := lt_trans (by
      rw [← rpow_zero p]
      exact rpow_lt_rpow_of_exponent_gt hp0 hp1 (by norm_num)) hu1
    have hf1 : DifferentiableOn ℂ (fun z : ℂ => p20 p ((u : ℂ)⁻¹ * z))
        {z : ℂ | p < ‖z‖ ∧ ‖z‖ < p⁻¹} :=
      (p22 hp0 hp1).comp (differentiableOn_id.const_mul _) fun z hz => by
        change ‖(u : ℂ)⁻¹ * z‖ < p⁻¹; rw [norm_mul, norm_inv, s3, inv_mul_lt_iff₀ s2]
        exact hz.2.trans (lt_mul_of_one_lt_left (inv_pos.mpr hp0) hu_gt1)
    exact ((hf1.mul ((p22 hp0 hp1).mono fun _ hz => hz.2)).mul
      ((differentiableOn_const _).sub ((differentiableOn_const _).div differentiableOn_id
        fun _ hz => norm_pos_iff.mp (lt_trans hp0 hz.1))))
  have u2 : w0 ∈ {z : ℂ | p < ‖z‖ ∧ ‖z‖ < p⁻¹} :=
    ⟨by rw [hw0_n]; exact lt_trans l9 s4, by rwa [hw0_n]⟩
  set u3 : ℂ → ℂ := fun z => φ z * (zetaQ ((p : ℂ) ^ 3) (↑p ^ 2 * z) - 1 -
        p13 ((p : ℂ) ^ 3) (z / w0)) +
      w0 * dslope φ w0 z
  have u4 : DifferentiableOn ℂ u3 {z : ℂ | p < ‖z‖ ∧ ‖z‖ < p⁻¹} := by
    have hz1 : DifferentiableOn ℂ (fun z : ℂ => zetaQ ((p : ℂ) ^ 3) (↑p ^ 2 * z))
        {z : ℂ | p < ‖z‖ ∧ ‖z‖ < p⁻¹} :=
      (p37 hp0 hp1).mono fun _ hz => ⟨hz.1, hz.2.trans_le
          (inv_anti₀ (pow_pos hp0 2) (pow_le_of_le_one hp0.le hp1.le (by norm_num)))⟩
    have hzr : DifferentiableOn ℂ (fun z : ℂ => p13 ((p : ℂ) ^ 3) (z / w0))
        {z : ℂ | p < ‖z‖ ∧ ‖z‖ < p⁻¹} := by
      have hd := p14 hq.1 hq.2; rw [ofReal_pow] at hd
      refine hd.comp (differentiableOn_id.div_const w0) fun z hz => ?_
      change p ^ 3 < ‖z / w0‖ ∧ ‖z / w0‖ < (p ^ 3)⁻¹
      rw [norm_div, hw0_n, lt_div_iff₀ (mul_pos hp0 s2), div_lt_iff₀ (mul_pos hp0 s2)]
      refine ⟨lt_trans ?_ hz.1, lt_trans hz.2 ?_⟩
      · calc p ^ 3 * (p * u) < p ^ 3 * (p * (p ^ 2)⁻¹) :=
              mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hu2 hp0) hq.1
          _ = p ^ 2 := by field_simp
          _ < p := pow_lt_self_of_lt_one₀ hp0 hp1 (by norm_num)
      · have hu_gt1 : 1 < u := lt_trans (by
          rw [← rpow_zero p]
          exact rpow_lt_rpow_of_exponent_gt hp0 hp1 (by norm_num)) hu1
        calc p⁻¹ < (p ^ 2)⁻¹ := inv_strictAnti₀ (pow_pos hp0 2)
              (pow_lt_self_of_lt_one₀ hp0 hp1 (by norm_num))
          _ = (p ^ 3)⁻¹ * p := by field_simp
          _ < (p ^ 3)⁻¹ * (p * u) :=
              mul_lt_mul_of_pos_left (lt_mul_of_one_lt_right hp0 hu_gt1) (inv_pos.mpr hq.1)
    have hds : DifferentiableOn ℂ (dslope φ w0) {z : ℂ | p < ‖z‖ ∧ ‖z‖ < p⁻¹} :=
      (Complex.differentiableOn_dslope ((w9 p p⁻¹).mem_nhds u2)).mpr hφ_diff
    exact (hφ_diff.mul ((hz1.sub (differentiableOn_const 1)).sub hzr)).add (hds.const_mul w0)
  have u5 : ∀ {z : ℂ}, p < ‖z‖ → ‖z‖ < p⁻¹ → z ≠ w0 → p32 p (u : ℂ) z = u3 z + u1 / (z - w0) := by
    intro z hz1 hz2 hne; have u6 : p ^ 3 < ‖z / w0‖ ∧ ‖z / w0‖ < (p ^ 3)⁻¹ := by
      rw [norm_div, hw0_n, lt_div_iff₀ (mul_pos hp0 s2), div_lt_iff₀ (mul_pos hp0 s2)]
      refine ⟨lt_trans (by
          calc p ^ 3 * (p * u) < p ^ 3 * (p * (p ^ 2)⁻¹) :=
                mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hu2 hp0) hq.1
            _ = p ^ 2 := by field_simp
            _ < p := pow_lt_self_of_lt_one₀ hp0 hp1 (by norm_num)) hz1,
        lt_trans hz2 (by
          have hu_gt1 : 1 < u := lt_trans (by
            rw [← rpow_zero p]
            exact rpow_lt_rpow_of_exponent_gt hp0 hp1 (by norm_num)) hu1
          calc p⁻¹ < (p ^ 2)⁻¹ := inv_strictAnti₀ (pow_pos hp0 2)
                (pow_lt_self_of_lt_one₀ hp0 hp1 (by norm_num))
            _ = (p ^ 3)⁻¹ * p := by field_simp
            _ < (p ^ 3)⁻¹ * (p * u) :=
                mul_lt_mul_of_pos_left (lt_mul_of_one_lt_right hp0 hu_gt1) (inv_pos.mpr hq.1))⟩
    have u7 : z / w0 ≠ 1 := fun he => hne ((div_eq_one_iff_eq hw0_ne).mp he)
    have hu0c : (u : ℂ) ≠ 0 := ofReal_ne_zero.mpr s2.ne'
    have u8 : ↑p ^ 2 * z / (u : ℂ) = (p : ℂ) ^ 3 * (z / w0) := by simp only [w0]; field_simp
    have hth : thetaQ (↑p ^ 3) (z / w0) ≠ 0 := by
      intro h0
      obtain ⟨n, hn⟩ := (n9 (pow_ne_zero 3 hp0c) hqc
        (div_ne_zero (norm_pos_iff.mp (lt_trans hp0 hz1)) hw0_ne)).mp h0
      by_cases hn0 : n = 0
      · subst hn0; rw [zpow_zero] at hn; exact u7 hn
      · have hnm := congr_arg norm hn
        rw [norm_zpow, norm_pow, norm_real, norm_of_nonneg hp0.le] at hnm
        rcases lt_or_gt_of_ne hn0 with hneg | hpos
        · have : (p ^ 3)⁻¹ ≤ (p ^ 3) ^ n := by
            simpa using zpow_le_zpow_right_of_le_one₀ hq.1 hq.2.le (by omega : n ≤ -1)
          linarith [u6.2]
        · have : (p ^ 3) ^ n ≤ p ^ 3 := by
            simpa using zpow_le_zpow_right_of_le_one₀ hq.1 hq.2.le (by omega : (1 : ℤ) ≤ n)
          linarith [u6.1]
    have u9 := q4 (pow_ne_zero 3 hp0c) hqc
      (div_ne_zero (norm_pos_iff.mp (lt_trans hp0 hz1)) hw0_ne) hth
    have v0 := p15 hq.1 hq.2 u6.1 u6.2 u7; simp only [ofReal_pow] at v0; rw [← u8, v0] at u9
    simp only [p32, u3, u1, dslope_of_ne φ hne, slope_def_field]
    change φ z * (zetaQ ((p : ℂ) ^ 3) (↑p ^ 2 * z) - zetaQ ((p : ℂ) ^ 3) (↑p ^ 2 * z / (u : ℂ))) = _
    rw [u9]; have hzw : z - w0 ≠ 0 := sub_ne_zero.mpr hne
    have h1zw : 1 - z / w0 ≠ 0 := sub_ne_zero.mpr u7.symm
    have v1 : (1 - z / w0)⁻¹ = -w0 / (z - w0) := by field_simp; ring
    rw [v1]; field_simp; ring
  have hsp := p11 (c := u1) hp0.le l9 (by rwa [hw0_n]) (by rwa [hw0_n]) s8 u4
  have v2 : (∮ z in C(0, r₂), p32 p (u : ℂ) z / z) =
      ∮ z in C(0, r₂), (u3 z + u1 / (z - w0)) / z :=
    integral_congr (lt_trans l8 (lt_trans s4 s7)).le fun z hz => by
      have hzn : ‖z‖ = r₂ := mem_sphere_zero_iff_norm.mp hz
      rw [u5 (by rw [hzn]; exact lt_trans l9 (lt_trans s4 s7))
        (by rwa [hzn]) (fun h => by rw [h, hw0_n] at hzn; linarith)]
  have v3 : (∮ z in C(0, r₀), p32 p (u : ℂ) z / z) =
      ∮ z in C(0, r₀), (u3 z + u1 / (z - w0)) / z :=
    integral_congr l8.le fun z hz => by
      have hzn : ‖z‖ = r₀ := mem_sphere_zero_iff_norm.mp hz
      rw [u5 (by rwa [hzn]) (by rwa [hzn]) (fun h => by rw [h, hw0_n] at hzn; linarith)]
  rw [s9, v2, v3, sub_eq_iff_eq_add.mp hsp, mul_add, ← mul_assoc,
    inv_mul_cancel₀ w3, one_mul, add_comm]
  congr 1; have v4 : u1 / w0 = φ w0 := mul_div_cancel_left₀ _ hw0_ne; rw [v4]; simp only [φ, w0]
  have hu0c : (u : ℂ) ≠ 0 := ofReal_ne_zero.mpr s2.ne'
  rw [show (u : ℂ)⁻¹ * ((p : ℂ) * (u : ℂ)) = (p : ℂ) by field_simp]

open Complex Filter Metric circleIntegral in
open Real (exp_lt_exp log_pow norm_of_nonneg rpow_add rpow_lt_rpow_of_exponent_gt) in
open Real (rpow_neg_one rpow_one rpow_pos_of_pos rpow_zero) in
private theorem p47 {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {y : ℂ} (hy1 : p ^ 2 < ‖y‖) (hy2 : ‖y‖ < (p ^ 2)⁻¹) :
    p33 p y = p34 p y := by
  have hq := p21 hp0 hp1; have hqc : ‖((p : ℂ) ^ 3)‖ < 1 := by rw [← ofReal_pow]; exact q7 hq.1 hq.2
  have hp0c : (p : ℂ) ≠ 0 := ofReal_ne_zero.mpr hp0.ne'
  set S : Set ℂ := {w : ℂ | p ^ 2 < ‖w‖ ∧ ‖w‖ < (p ^ 2)⁻¹}
  have hS : IsOpen S := w9 (p ^ 2) (p ^ 2)⁻¹
  obtain ⟨Cp, l7⟩ := p47a hp0 hp1
  suffices hCp1 : Cp = 1 by rw [l7 y ⟨hy1, hy2⟩, hCp1, one_mul]
  set r₀ : ℝ := p ^ (-1 / 2 : ℝ); have l8 : 0 < r₀ := rpow_pos_of_pos hp0 _; have l9 : p < r₀ := by
    conv_lhs => rw [← rpow_one p]
    exact rpow_lt_rpow_of_exponent_gt hp0 hp1 (by norm_num)
  have s0 : r₀ < p⁻¹ := by
    rw [← rpow_neg_one p]; exact rpow_lt_rpow_of_exponent_gt hp0 hp1 (by norm_num)
  have s1 := fun (u : ℝ) (hu1 : p ^ (-7 / 4 : ℝ) < u) (hu2 : u < (p ^ 2)⁻¹) =>
    p47c hp0 hp1 hqc rfl l8 l9 s0 hu1 hu2
  set L0 : ℂ := -(p : ℂ) * qPochhammer ↑p (↑p ^ 3) / qPochhammer (↑p ^ 2) (↑p ^ 3)
  have v5 : L0 ≠ 0 := div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hp0c) (m4
      (by rw [norm_real, norm_of_nonneg hp0.le]; exact hp1) hqc))
    (m4 (by
      rw [norm_pow, norm_real, norm_of_nonneg hp0.le]
      exact pow_lt_one₀ hp0.le hp1 (by norm_num)) hqc)
  set u0 : ℝ := (p ^ 2)⁻¹; have hu0_gt : p ^ (-7 / 4 : ℝ) < u0 := by
    simp only [u0]
    rw [show (p ^ 2)⁻¹ = p ^ (-2 : ℝ) by
      rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg hp0.le, Real.rpow_natCast]]
    exact rpow_lt_rpow_of_exponent_gt hp0 hp1 (by norm_num)
  have v6 : 0 < u0 := inv_pos.mpr (pow_pos hp0 2); have hdp := (n5 hqc).continuous
  have v7 : Tendsto (fun u : ℝ => (1 - ↑p ^ 2 * (u : ℂ)) * p33 p (u : ℂ))
      (nhdsWithin u0 (Set.Iio u0)) (nhds L0) := by
    have hev_mem : ∀ᶠ u : ℝ in nhdsWithin u0 (Set.Iio u0), p ^ (-7 / 4 : ℝ) < u ∧ u < u0 :=
      Filter.inter_mem (nhdsWithin_le_nhds ((isOpen_Ioi.mem_nhds hu0_gt))) self_mem_nhdsWithin
    set v8 : Set ℝ := Set.Icc ((p ^ (-7 / 4 : ℝ) + u0) / 2) u0
    have hreg_bdd : ∃ B : ℝ, ∀ u ∈ v8, ‖(2 * ↑Real.pi * I)⁻¹ *
          ∮ z in C(0, r₀), p32 p (u : ℂ) z / z‖ ≤ B := by
      have hK_c : IsCompact (v8 ×ˢ sphere (0 : ℂ) r₀) :=
        isCompact_Icc.prod (isCompact_sphere (0 : ℂ) r₀)
      have hcont_K : ContinuousOn (fun q : ℝ × ℂ => p32 p (q.1 : ℂ) q.2 / q.2)
          (v8 ×ˢ sphere (0 : ℂ) r₀) := by
        have hq1_pos : ∀ q ∈ v8 ×ˢ sphere (0 : ℂ) r₀, 0 < q.1 := fun q hq =>
          lt_of_lt_of_le (by linarith [rpow_pos_of_pos hp0 (-7 / 4 : ℝ)]) hq.1.1
        have v9 : ∀ q ∈ v8 ×ˢ sphere (0 : ℂ) r₀, p ^ (-7 / 4 : ℝ) < q.1 :=
          fun q hq => lt_of_lt_of_le (by linarith) hq.1.1
        have z0 : ∀ q ∈ v8 ×ˢ sphere (0 : ℂ) r₀, (q.1 : ℂ) ≠ 0 :=
          fun q hq => ofReal_ne_zero.mpr (hq1_pos q hq).ne'
        have z1 : ∀ q ∈ v8 ×ˢ sphere (0 : ℂ) r₀, q.2 ≠ 0 := fun q hq h0 => by
          have hs := hq.2; rw [mem_sphere, h0, dist_self] at hs; linarith
        have hf1 : ContinuousOn (fun q : ℝ × ℂ => p20 p ((q.1 : ℂ)⁻¹ *
          q.2)) (v8 ×ˢ sphere (0 : ℂ) r₀) :=
          (p22 hp0 hp1).continuousOn.comp
            (((continuous_ofReal.comp continuous_fst).continuousOn.inv₀ z0).mul
              continuousOn_snd) fun q hq => by
              change ‖(q.1 : ℂ)⁻¹ * q.2‖ < p⁻¹
              have hzn : ‖q.2‖ = r₀ := by simpa [mem_sphere, dist_zero_right] using hq.2
              rw [norm_mul, norm_inv, hzn, norm_real,
                norm_of_nonneg (hq1_pos q hq).le, inv_mul_lt_iff₀ (hq1_pos q hq)]
              have h1 : 1 < q.1 := lt_trans (by
                rw [← rpow_zero p]
                exact rpow_lt_rpow_of_exponent_gt hp0 hp1 (by norm_num)) (v9 q hq)
              exact s0.trans (lt_mul_of_one_lt_left (inv_pos.mpr hp0) h1)
        have hf2 : ContinuousOn (fun q : ℝ × ℂ => p20 p q.2) (v8 ×ˢ sphere (0 : ℂ) r₀) :=
          (p22 hp0 hp1).continuousOn.comp continuousOn_snd fun q hq => by
            change ‖q.2‖ < p⁻¹
            rw [show ‖q.2‖ = r₀ by simpa [mem_sphere, dist_zero_right] using hq.2]; exact s0
        have z2 : ContinuousOn (fun q : ℝ × ℂ => (q.1 : ℂ)⁻¹ + 1 - ((p : ℂ)⁻¹ + 1 + (p : ℂ)) / q.2)
            (v8 ×ˢ sphere (0 : ℂ) r₀) :=
          (((continuous_ofReal.comp continuous_fst).continuousOn.inv₀ z0).add
            continuousOn_const).sub (continuousOn_const.div continuousOn_snd z1)
        have hz1 : ContinuousOn (fun q : ℝ × ℂ => zetaQ (↑p ^ 3) ((p : ℂ) ^ 2 * q.2))
            (v8 ×ˢ sphere (0 : ℂ) r₀) :=
          (p37 hp0 hp1).continuousOn.comp continuousOn_snd fun q hq => by
            change p < ‖q.2‖ ∧ ‖q.2‖ < (p ^ 2)⁻¹
            rw [show ‖q.2‖ = r₀ by simpa [mem_sphere, dist_zero_right] using hq.2]
            exact ⟨l9, s0.trans_le
              (inv_anti₀ (pow_pos hp0 2) (pow_le_of_le_one hp0.le hp1.le (by norm_num)))⟩
        have hz2 : ContinuousOn (fun q : ℝ × ℂ => zetaQ (↑p ^ 3) ((p : ℂ) ^ 2 * q.2 / (q.1 : ℂ)))
            (v8 ×ˢ sphere (0 : ℂ) r₀) := by
          have hd := (p16 hq.1 hq.2).continuousOn; rw [ofReal_pow] at hd
          have hsub : ContinuousOn
              (fun q : ℝ × ℂ => zetaQ (↑p ^ 3) ((p : ℂ)⁻¹ * q.2 / (q.1 : ℂ)) + 1)
              (v8 ×ˢ sphere (0 : ℂ) r₀) :=
            (hd.comp ((continuousOn_snd.const_mul _).div
              (continuous_ofReal.comp continuous_fst).continuousOn z0) fun q hq => by
              change p ^ 3 < ‖(p : ℂ)⁻¹ * q.2 / (q.1 : ℂ)‖ ∧ ‖(p : ℂ)⁻¹ * q.2 / (q.1 : ℂ)‖ < 1
              have hzn : ‖q.2‖ = r₀ := by simpa [mem_sphere, dist_zero_right] using hq.2
              have hnum : p⁻¹ * r₀ = p ^ (-3 / 2 : ℝ) := by
                simp only [r₀]; rw [← rpow_neg_one p, ← rpow_add hp0]; ring_nf
              rw [norm_div, norm_mul, norm_inv, hzn, norm_real, norm_of_nonneg hp0.le, norm_real,
                norm_of_nonneg (hq1_pos q hq).le, hnum,
                lt_div_iff₀ (hq1_pos q hq), div_lt_one (hq1_pos q hq)]
              refine ⟨?_, (rpow_lt_rpow_of_exponent_gt hp0 hp1 (by norm_num)).trans
                (v9 q hq)⟩
              calc p ^ 3 * q.1 ≤ p ^ 3 * (p ^ 2)⁻¹ :=
                  mul_le_mul_of_nonneg_left hq.1.2 (pow_pos hp0 3).le
                _ = p ^ (1 : ℝ) := by rw [rpow_one]; field_simp
                _ < p ^ (-3 / 2 : ℝ) := rpow_lt_rpow_of_exponent_gt hp0 hp1 (by norm_num)).add
              continuousOn_const
          refine hsub.congr fun q hq => ?_
          dsimp
          have hzn : ‖q.2‖ = r₀ := by simpa [mem_sphere, dist_zero_right] using hq.2
          have hwn : ‖(p : ℂ)⁻¹ * q.2 / (q.1 : ℂ)‖ = p ^ (-3 / 2 : ℝ) / q.1 := by
            rw [norm_div, norm_mul, norm_inv, hzn, norm_real, norm_of_nonneg hp0.le,
              norm_real, norm_of_nonneg (hq1_pos q hq).le]
            congr 1; simp only [r₀]; rw [← rpow_neg_one p, ← rpow_add hp0]; ring_nf
          have z3 : ‖(p : ℂ)⁻¹ * q.2 / (q.1 : ℂ)‖ < 1 := by
            rw [hwn, div_lt_one (hq1_pos q hq)]
            exact (rpow_lt_rpow_of_exponent_gt hp0 hp1 (by norm_num)).trans (v9 q hq)
          have z4 : p ^ 3 < ‖(p : ℂ)⁻¹ * q.2 / (q.1 : ℂ)‖ := by
            rw [hwn, lt_div_iff₀ (hq1_pos q hq)]
            calc p ^ 3 * q.1 ≤ p ^ 3 * (p ^ 2)⁻¹ :=
                  mul_le_mul_of_nonneg_left hq.1.2 (pow_pos hp0 3).le
              _ = p ^ (1 : ℝ) := by rw [rpow_one]; field_simp
              _ < p ^ (-3 / 2 : ℝ) := rpow_lt_rpow_of_exponent_gt hp0 hp1 (by norm_num)
          have hth : thetaQ (↑p ^ 3) ((p : ℂ)⁻¹ * q.2 / (q.1 : ℂ)) ≠ 0 :=
            mul_ne_zero (mul_ne_zero (m8 hqc) (m4 z3 hqc)) (m4 (by
                rw [norm_div, norm_pow, norm_real, norm_of_nonneg hp0.le,
                  div_lt_one (lt_trans (pow_pos hp0 3) z4)]; exact z4) hqc)
          rw [show (p : ℂ) ^ 2 * q.2 / (q.1 : ℂ) =
            (p : ℂ) ^ 3 * ((p : ℂ)⁻¹ * q.2 / (q.1 : ℂ)) by field_simp,
            q4 (pow_ne_zero 3 hp0c) hqc (norm_pos_iff.mp (lt_trans (pow_pos hp0 3) z4)) hth]
        exact ((((hf1.mul hf2).mul z2).mul (hz1.sub hz2)).div continuousOn_snd z1)
      obtain ⟨M, hM⟩ := hK_c.exists_bound_of_continuousOn hcont_K
      refine ⟨‖(2 * ↑Real.pi * I)⁻¹‖ * (2 * Real.pi * r₀ * max M 0), fun u hu => ?_⟩
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le_const l8.le fun z hz =>
          (hM (u, z) ⟨hu, hz⟩).trans (le_max_left _ _)) (norm_nonneg _)
    obtain ⟨B, hB⟩ := hreg_bdd
    have z5 : Tendsto (fun u : ℝ => (1 - ↑p ^ 2 * (u : ℂ)) * ((2 * ↑Real.pi * I)⁻¹ *
            ∮ z in C(0, r₀), p32 p (u : ℂ) z / z))
        (nhdsWithin u0 (Set.Iio u0)) (nhds 0) := by
      have z6 : Tendsto (fun u : ℝ => ‖1 - ↑p ^ 2 * (u : ℂ)‖ * B)
          (nhdsWithin u0 (Set.Iio u0)) (nhds 0) := by
        have hc : Continuous fun u : ℝ => ‖1 - ↑p ^ 2 * (u : ℂ)‖ * B :=
          ((continuous_const.sub (continuous_const.mul continuous_ofReal)).norm).mul
            continuous_const
        have hv : ‖1 - ↑p ^ 2 * (u0 : ℂ)‖ * B = 0 := by
          simp only [u0]; push_cast; rw [mul_inv_cancel₀ (pow_ne_zero 2 hp0c), sub_self,
            norm_zero, zero_mul]
        exact hv ▸ (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      refine squeeze_zero_norm' ?_ z6
      filter_upwards [nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds
        (show (p ^ (-7 / 4 : ℝ) + u0) / 2 < u0 by linarith)), self_mem_nhdsWithin] with u h1 h2
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hB u ⟨h1.le, le_of_lt h2⟩) (norm_nonneg _)
    set z7 : ℝ → ℂ := fun u => p20 p (p : ℂ) * (qPochhammer (↑p ^ 3 * (u : ℂ)) (↑p ^ 3) /
          qPochhammer (↑p ^ 5 * (u : ℂ)) (↑p ^ 3)) *
        ((u : ℂ)⁻¹ + 1 - ((p : ℂ)⁻¹ + 1 + (p : ℂ)) / ((p : ℂ) * (u : ℂ)))
    have z8 : ContinuousAt z7 u0 := by
      have z9 : qPochhammer (↑p ^ 5 * (u0 : ℂ)) (↑p ^ 3) ≠ 0 := by
        simp only [u0]; push_cast
        rw [show (p : ℂ) ^ 5 * ((p : ℂ) ^ 2)⁻¹ = (p : ℂ) ^ 3 by field_simp]; exact m8 hqc
      have hu0c : (u0 : ℂ) ≠ 0 := ofReal_ne_zero.mpr v6.ne'
      exact ((continuousAt_const.mul
        ((hdp.comp (continuous_const.mul continuous_ofReal)).continuousAt.div
          (hdp.comp (continuous_const.mul continuous_ofReal)).continuousAt z9)).mul
        (((continuous_ofReal.continuousAt.inv₀ hu0c).add continuousAt_const).sub
          (continuousAt_const.div (continuousAt_const.mul continuous_ofReal.continuousAt)
            (mul_ne_zero hp0c hu0c))))
    have z10 : z7 u0 = L0 := by
      simp only [z7, p20, u0, L0]; push_cast
      rw [show (p : ℂ) ^ 2 * (p : ℂ) = (p : ℂ) ^ 3 by ring,
        show (p : ℂ) * (p : ℂ) = (p : ℂ) ^ 2 by ring,
        show (p : ℂ) ^ 3 * ((p : ℂ) ^ 2)⁻¹ = (p : ℂ) by field_simp,
        show (p : ℂ) ^ 5 * ((p : ℂ) ^ 2)⁻¹ = (p : ℂ) ^ 3 by field_simp]
      have hqp : qPochhammer (↑p ^ 3) (↑p ^ 3) ≠ 0 := m8 hqc
      have hqp2 : qPochhammer (↑p ^ 2) (↑p ^ 3) ≠ 0 := m4 (by
          rw [norm_pow, norm_real, norm_of_nonneg hp0.le]
          exact pow_lt_one₀ hp0.le hp1 (by norm_num)) hqc
      field_simp; ring
    have z11 : Tendsto (fun u : ℝ => (1 - ↑p ^ 2 * (u : ℂ)) * ((2 * ↑Real.pi * I)⁻¹ *
              ∮ z in C(0, r₀), p32 p (u : ℂ) z / z) + z7 u)
        (nhdsWithin u0 (Set.Iio u0)) (nhds L0) := by
      simpa [z10] using z5.add (z8.tendsto.mono_left nhdsWithin_le_nhds)
    refine z11.congr' ?_
    filter_upwards [hev_mem] with u ⟨hu1, hu2⟩
    rw [s1 u hu1 hu2, mul_add]; congr 1
    have h1p2u : 1 - ↑p ^ 2 * (u : ℂ) ≠ 0 := sub_ne_zero.mpr fun h => by
      have := congr_arg norm h.symm
      rw [norm_one, norm_mul, norm_pow, norm_real, norm_of_nonneg hp0.le,
        norm_real, norm_of_nonneg (lt_trans (rpow_pos_of_pos hp0 _) hu1).le]
        at this
      exact ((w5' (pow_pos hp0 2)).mp hu2).ne this
    simp only [z7, p20]
    have hst : qPochhammer ((p : ℂ) * ((p : ℂ) * (u : ℂ))) (↑p ^ 3) = (1 - ↑p ^ 2 * (u : ℂ)) *
          qPochhammer (↑p ^ 5 * (u : ℂ)) (↑p ^ 3) := by
      rw [show (p : ℂ) * ((p : ℂ) * (u : ℂ)) = (p : ℂ) ^ 2 * (u : ℂ) by ring,
        m7 _ hqc,
        show (p : ℂ) ^ 2 * (u : ℂ) * (p : ℂ) ^ 3 = (p : ℂ) ^ 5 * (u : ℂ) by ring]
    rw [hst, show (p : ℂ) ^ 2 * ((p : ℂ) * (u : ℂ)) = (p : ℂ) ^ 3 * (u : ℂ) by ring]; field_simp
  have z12 := p47b hp0 hp1
  have z19 : Tendsto (fun u : ℝ => (1 - ↑p ^ 2 * (u : ℂ)) * p33 p (u : ℂ))
      (nhdsWithin u0 (Set.Iio u0)) (nhds (Cp * L0)) := by
    refine (z12.const_mul Cp).congr' ?_
    filter_upwards [nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hu0_gt),
      self_mem_nhdsWithin] with u hu1 hu2
    have hup : 0 < u := lt_trans (rpow_pos_of_pos hp0 _) hu1; have huS : (u : ℂ) ∈ S := by
      change p ^ 2 < ‖(u : ℂ)‖ ∧ ‖(u : ℂ)‖ < (p ^ 2)⁻¹; rw [norm_real, norm_of_nonneg hup.le]
      exact ⟨lt_trans (by
        rw [show p ^ 2 = p ^ (2 : ℝ) by norm_cast]
        exact rpow_lt_rpow_of_exponent_gt hp0 hp1 (by norm_num)) hu1, hu2⟩
    rw [l7 (u : ℂ) huS]; ring
  have hnb : (nhdsWithin u0 (Set.Iio u0)).NeBot := nhdsWithin_Iio_neBot le_rfl
  have heq : Cp * L0 = L0 :=
    @tendsto_nhds_unique _ _ _ _ (fun u : ℝ => (1 - ↑p ^ 2 * (u : ℂ)) * p33 p (u : ℂ))
      _ _ _ hnb z19 v7
  exact mul_right_cancel₀ v5 (heq.trans (one_mul L0).symm)

/-- Master monomial unit-circle `q`-contour integral: for every `p in (0, 1)`, `u_2, u_3` on the
unit circle, and `x in C` with `||x|| < p^(-1)`, `monomialContourIntegral p x u_2 u_3` equals the
completely factored infinite `q`-Pochhammer product `monomialContourRHS p x u_2 u_3`. -/
theorem monomial_contour_integral {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {x u₂ u₃ : ℂ} (hx : ‖x‖ < p⁻¹) (hu₂ : ‖u₂‖ = 1) (hu₃ : ‖u₃‖ = 1) :
    monomialContourIntegral p x u₂ u₃ = monomialContourRHS p x u₂ u₃ := by
  have f0 : u₂ ≠ 0 := fun h => by rw [h, norm_zero] at hu₂; norm_num at hu₂
  have f1 : u₃ ≠ 0 := fun h => by rw [h, norm_zero] at hu₃; norm_num at hu₃
  have f2 : ‖u₂ / u₃‖ = 1 := by rw [norm_div, hu₂, hu₃, div_one]
  rw [p30 hp0 hp1 hx hu₂ hu₃, p40 hp0 hp1 hu₂ hu₃, p47 hp0 hp1
      (by rw [f2]; exact pow_lt_one₀ hp0.le hp1 (by norm_num))
      (by rw [f2, one_lt_inv₀ (pow_pos hp0 2)]; exact pow_lt_one₀ hp0.le hp1 (by norm_num))]
  have _ := f0; unfold p34 monomialContourRHS
  have hd1 : u₃ * (u₂ / u₃) = u₂ := mul_div_cancel₀ u₂ f1
  have hr1 : (p : ℂ) ^ 3 / (u₂ / u₃) = ↑p ^ 3 * u₃ / u₂ := by rw [div_div_eq_mul_div]
  have hr2 : (p : ℂ) ^ 2 * (u₂ / u₃) = ↑p ^ 2 * u₂ / u₃ := by rw [mul_div_assoc]
  have hr3 : (p : ℂ) ^ 2 / (u₂ / u₃) = ↑p ^ 2 * u₃ / u₂ := by rw [div_div_eq_mul_div]
  rw [hr1, hr2, hr3]
  generalize ((p : ℂ) * qPochhammer (↑p ^ 3) (↑p ^ 3) * qPochhammer (↑p ^ 4) (↑p ^ 3) /
    qPochhammer (↑p ^ 2) (↑p ^ 3) ^ 2) = K0
  generalize qPochhammer (u₂ / u₃) (↑p ^ 3) * qPochhammer (↑p ^ 3 * u₃ / u₂) (↑p ^ 3) = K1
  generalize qPochhammer (↑p * u₂ * x) (↑p ^ 3) * qPochhammer (↑p * u₃ * x) (↑p ^ 3) = K2
  generalize qPochhammer (↑p ^ 2 * u₂ * x) (↑p ^ 3) = D1
  generalize qPochhammer (↑p ^ 2 * u₃ * x) (↑p ^ 3) = D2
  generalize qPochhammer (↑p ^ 2 * u₂ / u₃) (↑p ^ 3) = D3
  generalize qPochhammer (↑p ^ 2 * u₃ / u₂) (↑p ^ 3) = D4
  calc K2 / (D1 * D2) * (u₃⁻¹ * (K0 * (K1 / (u₂ / u₃ * D3 * D4))))
      = K0 * (K1 * (u₃ * (u₂ / u₃))⁻¹) * (K2 / (D1 * D2 * D3 * D4)) := by
        simp only [div_eq_mul_inv]; ring
    _ = K0 * (K1 / u₂) * (K2 / (D1 * D2 * D3 * D4)) := by rw [hd1, ← div_eq_mul_inv K1]

/-- The integrand of the `q`-analog of Smirnov's integral in equation (5). -/
noncomputable def qSmirnovIntegrand (q : ℝ) (β₁ β₂ β₃ x : ℂ) : ℂ :=
  (gammaQ (q : ℂ) ((1 / 3 : ℂ) + (x - β₁) / (2 * (Real.pi : ℂ) * Complex.I)) /
      gammaQ (q : ℂ) ((2 / 3 : ℂ) + (x - β₁) / (2 * (Real.pi : ℂ) * Complex.I))) *
    (gammaQ (q : ℂ) ((1 / 3 : ℂ) + (x - β₂) / (2 * (Real.pi : ℂ) * Complex.I)) /
      gammaQ (q : ℂ) ((2 / 3 : ℂ) + (x - β₂) / (2 * (Real.pi : ℂ) * Complex.I))) *
    (gammaQ (q : ℂ) ((1 / 3 : ℂ) + (x - β₃) / (2 * (Real.pi : ℂ) * Complex.I)) /
      gammaQ (q : ℂ) ((2 / 3 : ℂ) + (x - β₃) / (2 * (Real.pi : ℂ) * Complex.I))) *
    (((q : ℂ) ^ (-β₁ / (2 * (Real.pi : ℂ) * Complex.I)) +
        (q : ℂ) ^ (-β₂ / (2 * (Real.pi : ℂ) * Complex.I)) +
        (q : ℂ) ^ (-β₃ / (2 * (Real.pi : ℂ) * Complex.I)) -
        (1 + (q : ℂ) ^ (1 / 3 : ℂ) + (q : ℂ) ^ (-1 / 3 : ℂ)) *
          (q : ℂ) ^ (-x / (2 * (Real.pi : ℂ) * Complex.I))) /
      (Complex.sin ((Real.pi : ℂ) / 3 - (x - β₁) / (2 * Complex.I)) *
        Complex.sin ((Real.pi : ℂ) / 3 - (x - β₂) / (2 * Complex.I)) *
        Complex.sin ((Real.pi : ℂ) / 3 - (x - β₃) / (2 * Complex.I)))) *
    Complex.exp (-x / 2)

/-- The explicit `q`-Gamma and `q`-theta prefactor multiplying `f_{q_1}(beta_1, beta_2, beta_3)`
on the right-hand side of equation (5). -/
noncomputable def qSmirnovPrefactor (q : ℝ) (β₁ β₂ β₃ : ℂ) : ℂ :=
  (-2 * (Real.pi : ℂ) * Complex.I / qPochhammer (q : ℂ) (q : ℂ) ^ 9) *
    (gammaQ (q : ℂ) (2 / 3 : ℂ) ^ 2 / gammaQ (q : ℂ) (4 / 3 : ℂ)) *
    ((q : ℂ) ^ (5 / 9 : ℂ) / (1 - (q : ℂ)) ^ 2) *
    Complex.exp (-(β₁ + β₂ + β₃) / 2) *
    (q : ℂ) ^ (-(β₁ + β₂ + β₃) / (6 * (Real.pi : ℂ) * Complex.I)) *
    (gammaQ (q : ℂ) ((2 / 3 : ℂ) + (β₁ - β₂) / (2 * (Real.pi : ℂ) * Complex.I)) *
      gammaQ (q : ℂ) ((2 / 3 : ℂ) + (β₂ - β₁) / (2 * (Real.pi : ℂ) * Complex.I)) *
      gammaQ (q : ℂ) ((2 / 3 : ℂ) + (β₂ - β₃) / (2 * (Real.pi : ℂ) * Complex.I)) *
      gammaQ (q : ℂ) ((2 / 3 : ℂ) + (β₃ - β₂) / (2 * (Real.pi : ℂ) * Complex.I)) *
      gammaQ (q : ℂ) ((2 / 3 : ℂ) + (β₃ - β₁) / (2 * (Real.pi : ℂ) * Complex.I)) *
      gammaQ (q : ℂ) ((2 / 3 : ℂ) + (β₁ - β₃) / (2 * (Real.pi : ℂ) * Complex.I))) *
    ((thetaQ (q : ℂ) ((q : ℂ) ^ ((β₁ - β₂) / (2 * (Real.pi : ℂ) * Complex.I))) /
        Complex.sin ((β₁ - β₂) / (2 * Complex.I))) *
      (thetaQ (q : ℂ) ((q : ℂ) ^ ((β₂ - β₃) / (2 * (Real.pi : ℂ) * Complex.I))) /
        Complex.sin ((β₂ - β₃) / (2 * Complex.I))) *
      (thetaQ (q : ℂ) ((q : ℂ) ^ ((β₃ - β₁) / (2 * (Real.pi : ℂ) * Complex.I))) /
        Complex.sin ((β₃ - β₁) / (2 * Complex.I))))

private noncomputable def p48 (q : ℝ) : ℝ := q ^ (1 / 3 : ℝ)

private theorem p49 {q : ℝ} (hq0 : 0 < q) : 0 < p48 q := Real.rpow_pos_of_pos hq0 _

private theorem p50 {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) : p48 q < 1 :=
  Real.rpow_lt_one hq0.le hq1 (by norm_num)

open Complex in
private theorem p51 {q : ℝ} (hq0 : 0 < q) (k : ℕ) :
    ((p48 q : ℂ) ^ k) = (q : ℂ) ^ ((k : ℂ) / 3) := by
  have hp : 0 < p48 q := p49 hq0; have hr : p48 q ^ k = q ^ ((k : ℝ) / 3) := by
    unfold p48; rw [← Real.rpow_natCast, ← Real.rpow_mul hq0.le]; congr 1; ring
  have hc : ((q ^ ((k : ℝ) / 3) : ℝ) : ℂ) = (q : ℂ) ^ (((k : ℝ) / 3 : ℝ) : ℂ) :=
    ofReal_cpow hq0.le _
  rw [← ofReal_pow, hr, hc]; push_cast; rfl

open Complex in
private theorem p52 {q : ℝ} (hq0 : 0 < q) : (p48 q : ℂ) ^ 3 = (q : ℂ) := by
  rw [p51 hq0 3]; have : ((3 : ℕ) : ℂ) / 3 = 1 := by norm_num
  rw [this, cpow_one]

private theorem p53 {q : ℝ} (hq0 : 0 < q) : (q : ℂ) ^ (1 / 3 : ℂ) = (p48 q : ℂ) := by
  simpa using (p51 hq0 1).symm

open Complex in
private theorem p54 {q : ℝ} (hq0 : 0 < q) : (q : ℂ) ^ (-1 / 3 : ℂ) = (p48 q : ℂ)⁻¹ := by
  rw [show (-1 / 3 : ℂ) = -(1 / 3 : ℂ) by ring, cpow_neg,
    p53 hq0]

open Complex in
open Real (pi) in
private theorem p55 (w : ℂ) : (w / (2 * ↑pi * I)).re = w.im / (2 * pi) := by
  have h : w / (2 * ↑pi * I) = -(w * I) * ((1 / (2 * pi) : ℝ) : ℂ) := by
    have hpi : (pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero; have hI : I ≠ 0 := I_ne_zero
    push_cast; field_simp; ring_nf; simp only [I_sq]; ring
  rw [h]; simp only [ofReal_re, ofReal_im, neg_re, mul_re, I_re, I_im]; ring

open Complex in
private theorem p56 {r : ℝ} (hr : 0 < r) : ((r : ℂ) ^ (1 / 3 : ℂ)) ^ 3 = (r : ℂ) := by
  have h1 : (r : ℂ) ^ (1 / 3 : ℂ) = ((r ^ (1 / 3 : ℝ) : ℝ) : ℂ) :=
    (show (r : ℂ) ^ (1 / 3 : ℂ) = (r : ℂ) ^ ((1 / 3 : ℝ) : ℂ) by push_cast; rfl).trans
      (ofReal_cpow hr.le (1 / 3 : ℝ)).symm
  rw [h1, ← ofReal_pow, ← Real.rpow_natCast, ← Real.rpow_mul hr.le]; norm_num

open Complex in
private theorem p57 {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (u : ℂ) :
    gammaQ ↑q (1 / 3 + u) / gammaQ ↑q (2 / 3 + u) =
      (1 - (q : ℂ)) ^ (1 / 3 : ℂ) * p20 (p48 q) ((q : ℂ) ^ u) := by
  have hqc : ‖(q : ℂ)‖ < 1 := q7 hq0 hq1; have f0 : (1 - (q : ℂ)) ≠ 0 := by
    rw [← ofReal_one, ← ofReal_sub]; exact ofReal_ne_zero.mpr (sub_pos.mpr hq1).ne'
  have hp0 : qPochhammer ↑q ↑q ≠ 0 := m8 hqc
  have f1 : (q : ℂ) ^ ((1 / 3 : ℂ) + u) = (p48 q : ℂ) * (q : ℂ) ^ u := by rw [k4 hq0, p53 hq0]
  have f2 : (q : ℂ) ^ ((2 / 3 : ℂ) + u) = (p48 q : ℂ) ^ 2 * (q : ℂ) ^ u := by
    rw [k4 hq0, p51 hq0 2]; push_cast; rfl
  have f3 : (1 - (q : ℂ)) ^ (1 - ((1 / 3 : ℂ) + u)) =
      (1 - (q : ℂ)) ^ (1 / 3 : ℂ) * (1 - (q : ℂ)) ^ (1 - ((2 / 3 : ℂ) + u)) := by
    rw [← cpow_add _ _ f0]; congr 1; ring
  have f4 : (1 - (q : ℂ)) ^ (1 - ((2 / 3 : ℂ) + u)) ≠ 0 := by
    intro h0; rw [cpow_def_of_ne_zero f0] at h0; exact exp_ne_zero _ h0
  unfold gammaQ p20; rw [p52 hq0, f1, f2, f3]
  by_cases hd : qPochhammer ((p48 q : ℂ) ^ 2 * (q : ℂ) ^ u) ↑q = 0
  · simp [hd]
  · by_cases hn : qPochhammer ((p48 q : ℂ) * (q : ℂ) ^ u) ↑q = 0
    · simp [hn]
    · generalize (1 - (q : ℂ)) ^ (1 - ((2 / 3 : ℂ) + u)) = P at f4 ⊢
      field_simp [hp0, f4, hd, hn]

open Complex in
open Real (pi) in
private theorem p58 (t b : ℂ) : sin ((pi : ℂ) / 3 - (t - b) / (2 * I)) =
      exp (↑pi * I / 3 - (t - b) / 2) / (2 * I) * (1 - t6 ^ 2 * exp (t - b)) := by
  have hI : I ≠ 0 := I_ne_zero
  have f0 : ((pi : ℂ) / 3 - (t - b) / (2 * I)) * I = ↑pi * I / 3 - (t - b) / 2 := by field_simp [hI]
  have ha2 : -((pi : ℂ) / 3 - (t - b) / (2 * I)) * I = -(↑pi * I / 3) + (t - b) / 2 := by
    rw [neg_mul, f0]; ring
  have f1 : (↑pi * I / 3 - (t - b) / 2) + (4 * ↑pi * I / 3 + (t - b)) =
      (-(↑pi * I / 3) + (t - b) / 2) + 2 * ↑pi * I := by ring
  have f2 : exp (↑pi * I / 3 - (t - b) / 2) * (t6 ^ 2 * exp (t - b)) =
      exp (-(↑pi * I / 3) + (t - b) / 2) := by
    rw [v2, ← exp_add, ← exp_add, f1, exp_add, exp_two_pi_mul_I, mul_one]
  rw [sin, ha2, f0]
  calc (exp (-(↑pi * I / 3) + (t - b) / 2) - exp (↑pi * I / 3 - (t - b) / 2)) * I / 2
      = (exp (↑pi * I / 3 - (t - b) / 2) - exp (-(↑pi * I / 3) + (t - b) / 2)) / (2 * I) := by
        field_simp [hI]; ring_nf; simp only [I_sq]; ring
    _ = _ := by rw [← f2]; ring

open Complex in
open Real (pi) in
private theorem p59 (t b1 b2 b3 : ℂ) : exp (-t / 2) / (sin ((pi : ℂ) / 3 - (t - b1) / (2 * I)) *
          sin ((pi : ℂ) / 3 - (t - b2) / (2 * I)) *
          sin ((pi : ℂ) / 3 - (t - b3) / (2 * I))) =
      8 * I * exp (-(b1 + b2 + b3) / 2) * (exp t / ((1 - t6 ^ 2 * exp (t - b1)) *
            (1 - t6 ^ 2 * exp (t - b2)) *
            (1 - t6 ^ 2 * exp (t - b3)))) := by
  rw [p58 t b1, p58 t b2, p58 t b3]; set E₁ := exp (↑pi * I / 3 - (t - b1) / 2)
  set E₂ := exp (↑pi * I / 3 - (t - b2) / 2); set E₃ := exp (↑pi * I / 3 - (t - b3) / 2)
  set F := (1 - t6 ^ 2 * exp (t - b1)) * (1 - t6 ^ 2 * exp (t - b2)) * (1 - t6 ^ 2 * exp (t - b3))
  have hE : E₁ * E₂ * E₃ = -exp (-3 * t / 2 + (b1 + b2 + b3) / 2) := by
    simp only [E₁, E₂, E₃, ← exp_add]
    rw [show (↑pi * I / 3 - (t - b1) / 2) + (↑pi * I / 3 - (t - b2) / 2) +
        (↑pi * I / 3 - (t - b3) / 2) =
        (-3 * t / 2 + (b1 + b2 + b3) / 2) + ↑pi * I by ring,
      exp_add, Complex.exp_pi_mul_I, mul_neg, mul_one]
  have f0 : exp (-3 * t / 2 + (b1 + b2 + b3) / 2) ≠ 0 := exp_ne_zero _
  have f1 : (E₁ / (2 * I) * (1 - t6 ^ 2 * exp (t - b1))) *
      (E₂ / (2 * I) * (1 - t6 ^ 2 * exp (t - b2))) *
      (E₃ / (2 * I) * (1 - t6 ^ 2 * exp (t - b3))) =
      ((E₁ * E₂ * E₃) / (8 * I ^ 3)) * F := by simp only [F]; ring
  have hI3 : I ^ 3 = -I := by rw [pow_succ, I_sq]; ring
  have f2 : exp (-t / 2) = exp (-3 * t / 2 + (b1 + b2 + b3) / 2) *
        exp (-(b1 + b2 + b3) / 2) * exp t := by
    rw [← exp_add, ← exp_add]; congr 1; ring
  rw [f1, hE, hI3, f2]; have hI : I ≠ 0 := I_ne_zero; by_cases hF : F = 0
  · simp [hF]
  · field_simp [f0, hI, hF]

open Complex in
open Real (pi) in
private noncomputable def p60 (q : ℝ) (b1 b2 b3 x : ℂ) : ℂ :=
  let p := p48 q; let zx := (q : ℂ) ^ (x / (2 * ↑pi * I)); let a₁ := (q : ℂ) ^ (-b1 / (2 * ↑pi * I))
  let a₂ := (q : ℂ) ^ (-b2 / (2 * ↑pi * I)); let a₃ := (q : ℂ) ^ (-b3 / (2 * ↑pi * I))
  (1 - (q : ℂ)) * (p20 p (a₁ * zx) * p20 p (a₂ * zx) * p20 p (a₃ * zx)) *
    (a₁ + a₂ + a₃ - ((p : ℂ)⁻¹ + 1 + (p : ℂ)) / zx)

open Complex in
open Real (pi) in
private theorem p61 {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (b1 b2 b3 x : ℂ) (n : ℤ) :
    p60 q b1 b2 b3 (x + (n : ℂ) * (g3 q : ℂ)) = p60 q b1 b2 b3 x := by
  suffices hz : (q : ℂ) ^ ((x + (n : ℂ) * (g3 q : ℂ)) / (2 * ↑pi * I)) =
      (q : ℂ) ^ (x / (2 * ↑pi * I)) by
    simp only [p60, hz]
  have f0 : ∀ k : ℕ, ∀ w : ℂ, (q : ℂ) ^ ((w + (k : ℂ) * (g3 q : ℂ)) / (2 * ↑pi * I)) =
      (q : ℂ) ^ (w / (2 * ↑pi * I)) := by
    intro k
    induction k with
    | zero => intro w; simp
    | succ k ih =>
      intro w
      rw [show w + ((k + 1 : ℕ) : ℂ) * (g3 q : ℂ) =
        (w + (k : ℂ) * (g3 q : ℂ)) + (g3 q : ℂ) by push_cast; ring,
        k5 hq0 hq1, ih]
  cases n with
  | ofNat k => simpa using f0 k x
  | negSucc k =>
    have h := f0 (k + 1) (x + (Int.negSucc k : ℂ) * (g3 q : ℂ))
    have hc : (x + (Int.negSucc k : ℂ) * (g3 q : ℂ)) + ((k + 1 : ℕ) : ℂ) * (g3 q : ℂ) = x := by
      rw [Int.cast_negSucc]; push_cast; ring
    rw [hc] at h; exact h.symm

open Complex in
open Real (pi) in
private theorem p62 {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (b1 b2 b3 x : ℂ) :
    qSmirnovIntegrand q b1 b2 b3 x = 8 * I * exp (-(b1 + b2 + b3) / 2) * p60 q b1 b2 b3 x * (exp x /
          ((1 - t6 ^ 2 * exp (x - b1)) * (1 - t6 ^ 2 * exp (x - b2)) *
            (1 - t6 ^ 2 * exp (x - b3)))) := by
  have f0 : ∀ b : ℂ, (q : ℂ) ^ ((x - b) / (2 * ↑pi * I)) = (q : ℂ) ^ (-b / (2 * ↑pi * I)) *
        (q : ℂ) ^ (x / (2 * ↑pi * I)) := fun b => by
    rw [← k4 hq0]; congr 1; ring
  have hzx : (q : ℂ) ^ (-x / (2 * ↑pi * I)) = ((q : ℂ) ^ (x / (2 * ↑pi * I)))⁻¹ := by
    rw [neg_div, cpow_neg]
  have h1q : ((1 - (q : ℂ)) ^ (1 / 3 : ℂ)) ^ 3 = 1 - (q : ℂ) := by
    simpa only [ofReal_sub, ofReal_one] using p56 (sub_pos.mpr hq1)
  unfold qSmirnovIntegrand p60
  rw [p57 hq0 hq1, p57 hq0 hq1, p57 hq0 hq1, f0 b1, f0 b2, f0 b3, p53 hq0, p54 hq0, hzx]
  set N := (q : ℂ) ^ (-b1 / (2 * ↑pi * I)) + (q : ℂ) ^ (-b2 / (2 * ↑pi * I)) +
    (q : ℂ) ^ (-b3 / (2 * ↑pi * I)) -
    (1 + (p48 q : ℂ) + (p48 q : ℂ)⁻¹) * ((q : ℂ) ^ (x / (2 * ↑pi * I)))⁻¹
  set S := sin ((pi : ℂ) / 3 - (x - b1) / (2 * I)) * sin ((pi : ℂ) / 3 - (x - b2) / (2 * I)) *
    sin ((pi : ℂ) / 3 - (x - b3) / (2 * I))
  set c := (1 - (q : ℂ)) ^ (1 / 3 : ℂ)
  set G₁ := p20 (p48 q) ((q : ℂ) ^ (-b1 / (2 * ↑pi * I)) * (q : ℂ) ^ (x / (2 * ↑pi * I)))
  set G₂ := p20 (p48 q) ((q : ℂ) ^ (-b2 / (2 * ↑pi * I)) * (q : ℂ) ^ (x / (2 * ↑pi * I)))
  set G₃ := p20 (p48 q) ((q : ℂ) ^ (-b3 / (2 * ↑pi * I)) * (q : ℂ) ^ (x / (2 * ↑pi * I)))
  calc c * G₁ * (c * G₂) * (c * G₃) * (N / S) * exp (-x / 2)
      = c ^ 3 * (G₁ * G₂ * G₃) * N * (exp (-x / 2) / S) := by ring
    _ = _ := by rw [h1q, p59, div_eq_mul_inv]; ring

open Complex in
open Real (pi) in
private theorem p63 {M : ℝ} (hM0 : 0 ≤ M) (hM : M < 2 * pi / 3) {b : ℂ} (hb : |b.im| ≤ M) (x : ℝ) :
    Real.sin ((2 * pi / 3 - M) / 2) * (1 + Real.exp (x - b.re)) ≤
      ‖1 - t6 ^ 2 * exp ((x : ℂ) - b)‖ := by
  set d : ℝ := 2 * pi / 3 - M; have hpi : 0 < pi := Real.pi_pos
  have hδ0 : 0 < d := by simp only [d]; linarith
  have hδ_le : d ≤ 2 * pi / 3 := by simp only [d]; linarith
  set r : ℝ := Real.exp (x - b.re); have hr0 : 0 < r := Real.exp_pos _
  set t : ℝ := 4 * pi / 3 - b.im
  have hw : t6 ^ 2 * exp ((x : ℂ) - b) = (r : ℂ) * exp ((t : ℂ) * I) := by
    rw [v2, ← exp_add, ofReal_exp, ← exp_add]; congr 1
    conv_lhs => rw [show b = (b.re : ℂ) + (b.im : ℂ) * I from (re_add_im b).symm]
    simp only [t]; push_cast; ring
  have f0 : Real.cos t ≤ Real.cos d := by
    have habs := abs_le.mp hb; have hθ_lo : d ≤ t := by simp only [d, t]; linarith
    have hθ_hi : t ≤ 2 * pi - d := by simp only [d, t]; linarith
    by_cases hle : t ≤ pi
    · exact Real.cos_le_cos_of_nonneg_of_le_pi hδ0.le hle hθ_lo
    · push Not at hle
      rw [← Real.cos_two_pi_sub t]
      exact Real.cos_le_cos_of_nonneg_of_le_pi hδ0.le (by linarith) (by linarith)
  have f1 : ‖1 - (r : ℂ) * exp ((t : ℂ) * I)‖ ^ 2 = 1 - 2 * r * Real.cos t + r ^ 2 := by
    rw [Complex.sq_norm, normSq_apply, exp_mul_I]
    simp only [sub_re, sub_im, one_re, one_im, mul_re, mul_im, ofReal_re, ofReal_im,
      add_re, add_im, cos_ofReal_re, cos_ofReal_im,
      sin_ofReal_re, sin_ofReal_im, I_re, I_im]
    have hsc := Real.sin_sq_add_cos_sq t; linear_combination r ^ 2 * hsc
  have f2 : Real.cos d = Real.cos (d / 2) ^ 2 - Real.sin (d / 2) ^ 2 := by
    have := Real.cos_two_mul (d / 2); rw [show 2 * (d / 2) = d by ring] at this
    linear_combination this + Real.sin_sq_add_cos_sq (d / 2)
  have f3 : (Real.sin (d / 2) * (1 + r)) ^ 2 ≤ ‖1 - (r : ℂ) * exp ((t : ℂ) * I)‖ ^ 2 := by
    rw [f1]; have h1 : 1 - 2 * r * Real.cos d + r ^ 2 ≤ 1 - 2 * r * Real.cos t + r ^ 2 := by
      have : r * Real.cos t ≤ r * Real.cos d := mul_le_mul_of_nonneg_left f0 hr0.le; linarith
    have h2 : 1 - 2 * r * Real.cos d + r ^ 2 - (Real.sin (d / 2) * (1 + r)) ^ 2 =
        (Real.cos (d / 2) * (1 - r)) ^ 2 := by
      rw [f2]; linear_combination (1 + r ^ 2) * (Real.sin_sq_add_cos_sq (d / 2)).symm
    have h3 : 0 ≤ (Real.cos (d / 2) * (1 - r)) ^ 2 := sq_nonneg _; linarith
  have f4 : 0 < Real.sin (d / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  rw [hw]; exact le_of_sq_le_sq f3 (norm_nonneg _)

open Complex in
private theorem p64 {b : ℂ} (hb : |b.im| < 2 * Real.pi / 3) (x : ℝ) :
    1 - t6 ^ 2 * exp ((x : ℂ) - b) ≠ 0 := by
  intro h0; have hle := p63 (abs_nonneg b.im) hb le_rfl x; rw [h0, norm_zero] at hle
  have f0 : 0 < Real.sin ((2 * Real.pi / 3 - |b.im|) / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [abs_nonneg b.im, Real.pi_pos])
  have hpos : 0 < Real.sin ((2 * Real.pi / 3 - |b.im|) / 2) * (1 + Real.exp (x - b.re)) :=
    mul_pos f0 (by positivity)
  linarith

open Complex Filter Finset in
private theorem p65 {a q : ℂ} (hq : ‖q‖ < 1) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) (ha : ‖a‖ ≤ s) :
    ∏' n : ℕ, (1 - s * ‖q‖ ^ n) ≤ ‖qPochhammer a q‖ ∧ 0 < ∏' n : ℕ, (1 - s * ‖q‖ ^ n) := by
  have hpos : ∀ n : ℕ, 0 < 1 - s * ‖q‖ ^ n := fun n => sub_pos.mpr (lt_of_le_of_lt
      (mul_le_of_le_one_right hs0 (pow_le_one₀ (norm_nonneg q) hq.le)) hs1)
  have f0 : ‖(‖q‖ : ℂ)‖ < 1 := by rw [norm_real, Real.norm_of_nonneg (norm_nonneg q)]; exact hq
  have hsc : ‖(s : ℂ)‖ < 1 := by rw [norm_real, Real.norm_of_nonneg hs0]; exact hs1
  have hterm : (fun n : ℕ => ‖(1 : ℂ) - (s : ℂ) * (‖q‖ : ℂ) ^ n‖) =
      fun n : ℕ => 1 - s * ‖q‖ ^ n := by
    ext n
    have : (1 : ℂ) - (s : ℂ) * (‖q‖ : ℂ) ^ n = ((1 - s * ‖q‖ ^ n : ℝ) : ℂ) := by push_cast; rfl
    rw [this, norm_real, Real.norm_of_nonneg (hpos n).le]
  have f1 : HasProd (fun n : ℕ => 1 - s * ‖q‖ ^ n) ‖qPochhammer (s : ℂ) (‖q‖ : ℂ)‖ := by
    refine (m2 (s : ℂ) f0).norm.congr fun S => ?_
    rw [norm_prod]; exact prod_congr rfl fun n _ => congr_fun hterm n
  have f2 : 0 < ∏' n : ℕ, (1 - s * ‖q‖ ^ n) := by
    rw [f1.tprod_eq]; exact norm_pos_iff.mpr (m4 hsc f0)
  refine ⟨?_, f2⟩
  rw [f1.tprod_eq]; have hstep : ∀ n : ℕ, 1 - s * ‖q‖ ^ n ≤ ‖1 - a * q ^ n‖ := fun n => by
    have h1 : ‖a * q ^ n‖ ≤ s * ‖q‖ ^ n := by
      rw [norm_mul, norm_pow]; exact mul_le_mul_of_nonneg_right ha (pow_nonneg (norm_nonneg q) n)
    have h2 : 1 - ‖a * q ^ n‖ ≤ ‖(1 : ℂ) - a * q ^ n‖ := by
      simpa using norm_sub_norm_le (1 : ℂ) (a * q ^ n)
    linarith
  refine le_of_tendsto_of_tendsto f1.tendsto_prod_nat
    (m2 a hq).tendsto_prod_nat.norm (Eventually.of_forall fun N => ?_)
  dsimp only; rw [norm_prod]; exact prod_le_prod (fun n _ => (hpos n).le) (fun n _ => hstep n)

open Complex in
private theorem p66 {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    ∃ B : ℝ, 0 < B ∧ ∀ w : ℂ, p * ‖w‖ ≤ s → ‖p20 p w‖ ≤ B := by
  have hq : ‖((p : ℂ) ^ 3)‖ < 1 := by
    rw [norm_pow, norm_real, Real.norm_of_nonneg hp0.le]; exact pow_lt_one₀ hp0.le hp1 (by norm_num)
  obtain ⟨_, hlow_pos⟩ := p65 (a := 0) hq hs0 hs1 (by simpa)
  set U : ℝ := Real.exp (1 / (1 - ‖((p : ℂ) ^ 3)‖))
  refine ⟨U / ∏' n : ℕ, (1 - s * ‖((p : ℂ) ^ 3)‖ ^ n),
    div_pos (Real.exp_pos _) hlow_pos, fun w hw => ?_⟩
  have hpw : ‖↑p * w‖ ≤ s := by rwa [norm_mul, norm_real, Real.norm_of_nonneg hp0.le]
  have f0 : ‖↑p ^ 2 * w‖ ≤ 1 := by
    rw [norm_mul, norm_pow, norm_real, Real.norm_of_nonneg hp0.le]
    calc p ^ 2 * ‖w‖ = p * (p * ‖w‖) := by ring
      _ ≤ 1 * 1 := mul_le_mul hp1.le (hw.trans hs1.le) (by positivity) zero_le_one
      _ = 1 := one_mul 1
  have f1 : ‖qPochhammer (↑p ^ 2 * w) (↑p ^ 3)‖ ≤ U := by
    have h1 := m9 (↑p ^ 2 * w) hq
    have h2 : ‖qPochhammer (↑p ^ 2 * w) (↑p ^ 3)‖ - 1 ≤
        ‖qPochhammer (↑p ^ 2 * w) (↑p ^ 3) - 1‖ := by
      simpa using norm_sub_norm_le (qPochhammer (↑p ^ 2 * w) (↑p ^ 3)) 1
    have h3 : Real.exp (‖↑p ^ 2 * w‖ / (1 - ‖((p : ℂ) ^ 3)‖)) ≤ U :=
      Real.exp_le_exp.mpr (div_le_div_of_nonneg_right f0 (sub_nonneg.mpr hq.le))
    linarith
  have f2 := (p65 hq hs0 hs1 hpw).1; unfold p20; rw [norm_div]
  exact div_le_div₀ (Real.exp_pos _).le f1 hlow_pos f2

open Complex in
open Real (exp_le_exp exp_pos pi pi_pos) in
private theorem p67 {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {M R : ℝ} (hM0 : 0 ≤ M) (hM : M < 2 * pi / 3) (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 < C ∧ ∀ (b1 b2 b3 : ℂ), |b1.im| ≤ M → |b2.im| ≤ M → |b3.im| ≤ M →
      |b1.re| ≤ R → |b2.re| ≤ R → |b3.re| ≤ R →
      ∀ x : ℝ, ‖qSmirnovIntegrand q b1 b2 b3 (x : ℂ)‖ ≤ C * Real.exp (-|x|) := by
  set p := p48 q; have hp0 : 0 < p := p49 hq0; have hp1 : p < 1 := p50 hq0 hq1
  set s : ℝ := q ^ (1 / 3 - M / (2 * pi)); have hpi : 0 < pi := pi_pos
  have f0 : 0 < 1 / 3 - M / (2 * pi) := by
    have : M / (2 * pi) < 1 / 3 := by rw [div_lt_iff₀ (by positivity)]; linarith
    linarith
  have hs0 : 0 < s := Real.rpow_pos_of_pos hq0 _; have hs1 : s < 1 := Real.rpow_lt_one hq0.le hq1 f0
  obtain ⟨Bf, hBf0, hBf⟩ := p66 hp0 hp1 hs0.le hs1; set f1 : ℝ := q ^ (-(M / (2 * pi)))
  set e : ℝ := Real.sin ((2 * pi / 3 - M) / 2)
  have hη0 : 0 < e := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  set f2 : ℝ := (1 - q) * Bf ^ 3 * (3 * f1 + (p⁻¹ + 1 + p))
  set C : ℝ := 8 * Real.exp (3 * R / 2) * f2 * (Real.exp (3 * R) / e ^ 3) + 1
  have f3 : 0 < f2 := by positivity
  refine ⟨C, by positivity, fun b1 b2 b3 hi1 hi2 hi3 hr1 hr2 hr3 x => ?_⟩
  have f4 : ‖(q : ℂ) ^ ((x : ℂ) / (2 * ↑pi * I))‖ = 1 := by
    rw [k3 hq0, p55, ofReal_im, zero_div, Real.rpow_zero]
  have f5 : ∀ {b : ℂ}, |b.im| ≤ M → ‖(q : ℂ) ^ (-b / (2 * ↑pi * I))‖ ≤ f1 ∧
      p * ‖(q : ℂ) ^ (-b / (2 * ↑pi * I)) * (q : ℂ) ^ ((x : ℂ) / (2 * ↑pi * I))‖ ≤ s := by
    intro b hb; have hre : (-b / (2 * ↑pi * I)).re = -b.im / (2 * pi) := by rw [p55, neg_im]
    have hge : -(M / (2 * pi)) ≤ -b.im / (2 * pi) := by
      rw [neg_div]; exact neg_le_neg (div_le_div_of_nonneg_right (abs_le.mp hb).2
        (mul_pos two_pos pi_pos).le)
    have hn : ‖(q : ℂ) ^ (-b / (2 * ↑pi * I))‖ = q ^ (-b.im / (2 * pi)) := by rw [k3 hq0, hre]
    refine ⟨hn.trans_le (Real.rpow_le_rpow_of_exponent_ge hq0 hq1.le hge), ?_⟩
    rw [norm_mul, f4, mul_one, hn]; change q ^ (1 / 3 : ℝ) * q ^ (-b.im / (2 * pi)) ≤ s
    rw [← Real.rpow_add hq0]; exact Real.rpow_le_rpow_of_exponent_ge hq0 hq1.le (by linarith)
  have f6 : ‖p60 q b1 b2 b3 (x : ℂ)‖ ≤ f2 := by
    unfold p60; have h1q : ‖(1 - (q : ℂ))‖ = 1 - q := by
      rw [← ofReal_one, ← ofReal_sub, norm_real, Real.norm_of_nonneg (sub_pos.mpr hq1).le]
    have hf1 := hBf _ (f5 hi1).2; have hf2 := hBf _ (f5 hi2).2; have hf3 := hBf _ (f5 hi3).2
    have hfp : ‖p20 p ((q : ℂ) ^ (-b1 / (2 * ↑pi * I)) * (q : ℂ) ^ ((x : ℂ) / (2 * ↑pi * I))) *
        p20 p ((q : ℂ) ^ (-b2 / (2 * ↑pi * I)) * (q : ℂ) ^ ((x : ℂ) / (2 * ↑pi * I))) *
        p20 p ((q : ℂ) ^ (-b3 / (2 * ↑pi * I)) *
          (q : ℂ) ^ ((x : ℂ) / (2 * ↑pi * I)))‖ ≤ Bf ^ 3 := by
      rw [norm_mul, norm_mul, show Bf ^ 3 = Bf * Bf * Bf by ring]
      exact mul_le_mul (mul_le_mul hf1 hf2 (norm_nonneg _) hBf0.le) hf3
        (norm_nonneg _) (mul_nonneg hBf0.le hBf0.le)
    have hnp : ‖((p : ℂ)⁻¹ + 1 + (p : ℂ)) / (q : ℂ) ^ ((x : ℂ) / (2 * ↑pi * I))‖ = p⁻¹ + 1 + p := by
      rw [norm_div, f4, div_one]
      have : (p : ℂ)⁻¹ + 1 + (p : ℂ) = ((p⁻¹ + 1 + p : ℝ) : ℂ) := by push_cast; rfl
      rw [this, norm_real, Real.norm_of_nonneg (by positivity)]
    have f7 : ‖(q : ℂ) ^ (-b1 / (2 * ↑pi * I)) + (q : ℂ) ^ (-b2 / (2 * ↑pi * I)) +
        (q : ℂ) ^ (-b3 / (2 * ↑pi * I)) -
        ((p : ℂ)⁻¹ + 1 + (p : ℂ)) / (q : ℂ) ^ ((x : ℂ) / (2 * ↑pi * I))‖ ≤
        3 * f1 + (p⁻¹ + 1 + p) := by
      calc _ ≤ ‖(q : ℂ) ^ (-b1 / (2 * ↑pi * I)) + (q : ℂ) ^ (-b2 / (2 * ↑pi * I)) +
              (q : ℂ) ^ (-b3 / (2 * ↑pi * I))‖ +
            ‖((p : ℂ)⁻¹ + 1 + (p : ℂ)) / (q : ℂ) ^ ((x : ℂ) / (2 * ↑pi * I))‖ := norm_sub_le _ _
        _ ≤ (‖(q : ℂ) ^ (-b1 / (2 * ↑pi * I))‖ + ‖(q : ℂ) ^ (-b2 / (2 * ↑pi * I))‖ +
              ‖(q : ℂ) ^ (-b3 / (2 * ↑pi * I))‖) +
            (p⁻¹ + 1 + p) := by
            rw [hnp]
            linarith [norm_add_le ((q : ℂ) ^ (-b1 / (2 * ↑pi * I)) +
                (q : ℂ) ^ (-b2 / (2 * ↑pi * I)))
              ((q : ℂ) ^ (-b3 / (2 * ↑pi * I))),
              norm_add_le ((q : ℂ) ^ (-b1 / (2 * ↑pi * I))) ((q : ℂ) ^ (-b2 / (2 * ↑pi * I)))]
        _ ≤ _ := by linarith [(f5 hi1).1, (f5 hi2).1, (f5 hi3).1]
    rw [norm_mul, norm_mul, h1q]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hfp (sub_pos.mpr hq1).le) f7
      (norm_nonneg _) (by positivity)
  have f8 : ‖8 * I * exp (-(b1 + b2 + b3) / 2)‖ ≤ 8 * Real.exp (3 * R / 2) := by
    rw [norm_mul, norm_mul, norm_ofNat, norm_I, mul_one, norm_exp]
    refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by norm_num)
    simp only [div_eq_mul_inv, mul_re, neg_re, add_re, inv_re, re_ofNat, normSq_ofNat, inv_im,
      im_ofNat]
    linarith [(abs_le.mp hr1).1, (abs_le.mp hr2).1, (abs_le.mp hr3).1]
  have f9 := p63 hM0 hM hi1 x; have j0 := p63 hM0 hM hi2 x; have j1 := p63 hM0 hM hi3 x
  have j2 : ‖exp (x : ℂ) / ((1 - t6 ^ 2 * exp ((x : ℂ) - b1)) * (1 - t6 ^ 2 * exp ((x : ℂ) - b2)) *
        (1 - t6 ^ 2 * exp ((x : ℂ) - b3)))‖ ≤
      (Real.exp (3 * R) / e ^ 3) * Real.exp (-|x|) := by
    rw [norm_div, norm_exp, ofReal_re, norm_mul, norm_mul]; by_cases hx : x ≤ 0
    · have h1 : e ≤ ‖1 - t6 ^ 2 * exp ((x : ℂ) - b1)‖ :=
        (le_mul_of_one_le_right hη0.le (by linarith [exp_pos (x - b1.re)])).trans f9
      have h2 : e ≤ ‖1 - t6 ^ 2 * exp ((x : ℂ) - b2)‖ :=
        (le_mul_of_one_le_right hη0.le (by linarith [exp_pos (x - b2.re)])).trans j0
      have h3 : e ≤ ‖1 - t6 ^ 2 * exp ((x : ℂ) - b3)‖ :=
        (le_mul_of_one_le_right hη0.le (by linarith [exp_pos (x - b3.re)])).trans j1
      have hdp : e ^ 3 ≤ ‖1 - t6 ^ 2 * exp ((x : ℂ) - b1)‖ * ‖1 - t6 ^ 2 * exp ((x : ℂ) - b2)‖ *
          ‖1 - t6 ^ 2 * exp ((x : ℂ) - b3)‖ := by
        rw [show e ^ 3 = e * e * e by ring]
        exact mul_le_mul (mul_le_mul h1 h2 hη0.le (norm_nonneg _)) h3 hη0.le
          (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      rw [abs_of_nonpos hx, neg_neg]
      calc Real.exp x / _ ≤ Real.exp x / e ^ 3 :=
            div_le_div_of_nonneg_left (exp_pos x).le (by positivity) hdp
        _ = (1 / e ^ 3) * Real.exp x := by ring
        _ ≤ (Real.exp (3 * R) / e ^ 3) * Real.exp x := mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_right (Real.one_le_exp (by linarith)) (by positivity))
              (exp_pos x).le
    · push Not at hx
      have he : ∀ {b : ℂ}, |b.re| ≤ R →
          e * Real.exp (x - R) ≤ e * (1 + Real.exp (x - b.re)) := fun {b} hb =>
        mul_le_mul_of_nonneg_left (by linarith [exp_le_exp.mpr (show x - R ≤ x - b.re by
            linarith [(abs_le.mp hb).2])]) hη0.le
      have h1 := (he hr1).trans f9; have h2 := (he hr2).trans j0; have h3 := (he hr3).trans j1
      have j3 : 0 < e * Real.exp (x - R) := mul_pos hη0 (exp_pos _)
      have hdp : (e * Real.exp (x - R)) ^ 3 ≤ ‖1 - t6 ^ 2 * exp ((x : ℂ) - b1)‖ *
            ‖1 - t6 ^ 2 * exp ((x : ℂ) - b2)‖ *
            ‖1 - t6 ^ 2 * exp ((x : ℂ) - b3)‖ := by
        rw [show (e * Real.exp (x - R)) ^ 3 =
          (e * Real.exp (x - R)) * (e * Real.exp (x - R)) * (e * Real.exp (x - R)) by ring]
        exact mul_le_mul (mul_le_mul h1 h2 j3.le (norm_nonneg _)) h3
          j3.le (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      rw [abs_of_pos hx]
      calc Real.exp x / _ ≤ Real.exp x / (e * Real.exp (x - R)) ^ 3 :=
            div_le_div_of_nonneg_left (exp_pos x).le (by positivity) hdp
        _ = (Real.exp (3 * R) / e ^ 3) * Real.exp (-2 * x) := by
            rw [mul_pow, ← Real.exp_nat_mul,
              show Real.exp x / (e ^ 3 * Real.exp (↑(3 : ℕ) * (x - R))) =
                (Real.exp x / Real.exp (↑(3 : ℕ) * (x - R))) / e ^ 3 by ring,
              ← Real.exp_sub,
              show Real.exp (3 * R) / e ^ 3 * Real.exp (-2 * x) =
                (Real.exp (3 * R) * Real.exp (-2 * x)) / e ^ 3 by ring,
              ← Real.exp_add]
            congr 2; push_cast; ring
        _ ≤ (Real.exp (3 * R) / e ^ 3) * Real.exp (-x) :=
            mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (by positivity)
  rw [p62 hq0 hq1, norm_mul, norm_mul]
  calc _ ≤ (8 * Real.exp (3 * R / 2)) * f2 * ((Real.exp (3 * R) / e ^ 3) * Real.exp (-|x|)) :=
        mul_le_mul (mul_le_mul f8 f6 (norm_nonneg _) (by positivity)) j2
          (norm_nonneg _) (by positivity)
    _ ≤ C * Real.exp (-|x|) := by
        have hre : 0 < Real.exp (-|x|) := exp_pos _; simp only [C]; linarith

open Complex in
open Real (pi) in
private theorem p68 {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {b1 b2 b3 : ℂ} (h1 : |b1.im| < 2 * pi / 3) (h2 : |b2.im| < 2 * pi / 3)
    (h3 : |b3.im| < 2 * pi / 3) :
    Continuous (fun x : ℝ => qSmirnovIntegrand q b1 b2 b3 (x : ℂ)) := by
  have hp0 : 0 < p48 q := p49 hq0; have hp1 : p48 q < 1 := p50 hq0 hq1
  have f0 : ‖(q : ℂ)‖ < 1 := q7 hq0 hq1
  have f1 : Continuous (fun x : ℝ => (q : ℂ) ^ ((x : ℂ) / (2 * ↑pi * I))) := by
    have : (fun x : ℝ => (q : ℂ) ^ ((x : ℂ) / (2 * ↑pi * I))) =
        fun x : ℝ => exp (((x : ℂ) / (2 * ↑pi * I)) * (Real.log q : ℂ)) := by ext x; exact k2 hq0 _
    rw [this]; exact continuous_exp.comp ((continuous_ofReal.div_const _).mul continuous_const)
  have f2 : ∀ {b : ℂ}, |b.im| < 2 * pi / 3 → Continuous (fun x : ℝ => p20 (p48 q)
          ((q : ℂ) ^ (-b / (2 * ↑pi * I)) * (q : ℂ) ^ ((x : ℂ) / (2 * ↑pi * I)))) := by
    intro b hb; unfold p20
    have hg : Continuous (fun x : ℝ => (q : ℂ) ^ (-b / (2 * ↑pi * I)) *
          (q : ℂ) ^ ((x : ℂ) / (2 * ↑pi * I))) :=
      continuous_const.mul f1
    rw [p52 hq0]
    refine ((n5 f0).continuous.comp (continuous_const.mul hg)).div
      ((n5 f0).continuous.comp (continuous_const.mul hg)) ?_
    intro x; refine m4 ?_ f0
    rw [norm_mul, norm_mul, norm_real, Real.norm_of_nonneg hp0.le, k3 hq0, p55, neg_im,
      k3 hq0, p55, ofReal_im, zero_div,
      Real.rpow_zero, mul_one]
    change q ^ (1 / 3 : ℝ) * q ^ (-b.im / (2 * pi)) < 1; rw [← Real.rpow_add hq0]
    refine Real.rpow_lt_one hq0.le hq1 ?_
    have : b.im / (2 * pi) < (1 : ℝ) / 3 := by
      rw [div_lt_iff₀ (mul_pos two_pos Real.pi_pos)]; linarith [(abs_lt.mp hb).2]
    rw [neg_div]; linarith
  have f3 : Continuous (fun x : ℝ => p60 q b1 b2 b3 (x : ℂ)) := by
    unfold p60
    refine (continuous_const.mul (((f2 h1).mul (f2 h2)).mul (f2 h3))).mul
      (continuous_const.sub (continuous_const.div f1 fun x => ?_))
    rw [k2 hq0]; exact exp_ne_zero _
  have f4 : ∀ b : ℂ, Continuous (fun x : ℝ => 1 - t6 ^ 2 * exp ((x : ℂ) - b)) := fun b =>
    continuous_const.sub (continuous_const.mul
      (continuous_exp.comp (continuous_ofReal.sub continuous_const)))
  have heq : (fun x : ℝ => qSmirnovIntegrand q b1 b2 b3 (x : ℂ)) =
      fun x : ℝ => 8 * I * exp (-(b1 + b2 + b3) / 2) * p60 q b1 b2 b3 (x : ℂ) * (exp (x : ℂ) /
          ((1 - t6 ^ 2 * exp ((x : ℂ) - b1)) * (1 - t6 ^ 2 * exp ((x : ℂ) - b2)) *
            (1 - t6 ^ 2 * exp ((x : ℂ) - b3)))) := by
    ext x; exact p62 hq0 hq1 b1 b2 b3 (x : ℂ)
  rw [heq]
  refine (continuous_const.mul f3).mul ((continuous_exp.comp continuous_ofReal).div
      (((f4 b1).mul (f4 b2)).mul (f4 b3)) fun x => ?_)
  exact mul_ne_zero (mul_ne_zero (p64 h1 x) (p64 h2 x)) (p64 h3 x)

open Filter MeasureTheory in
private theorem p69 : Integrable (fun x : ℝ => Real.exp (-|x|)) := by
  have f0 : IntegrableOn (fun x : ℝ => Real.exp (-x)) (Set.Ioi 0) := by
    simpa only [neg_one_mul] using exp_neg_integrableOn_Ioi 0 zero_lt_one
  have f0' : IntegrableOn (fun x : ℝ => Real.exp (-|x|)) (Set.Ioi 0) :=
    f0.congr_fun (fun x hx => by rw [abs_of_pos hx]) measurableSet_Ioi
  have f1 : IntegrableOn (fun x : ℝ => Real.exp (-|x|)) (Set.Iic 0) := by
    have h1 : IntegrableOn (fun x : ℝ => Real.exp (-|-x|)) (Set.Ici 0) := by
      have : IntegrableOn (fun x : ℝ => Real.exp (-|x|)) (Set.Ici 0) :=
        (integrableOn_Ici_iff_integrableOn_Ioi).mpr f0'
      exact this.congr_fun (fun x _ => by rw [abs_neg]) measurableSet_Ici
    have h2 : Integrable (fun x : ℝ => Set.indicator (Set.Ici (0 : ℝ))
        (fun t => Real.exp (-|-t|)) (-x)) :=
      (integrable_indicator_iff measurableSet_Ici).mpr h1 |>.comp_neg
    refine (integrable_indicator_iff measurableSet_Iic).mp ?_
    refine h2.congr (Eventually.of_forall fun x => ?_)
    by_cases hx : x ≤ 0
    · have hm1 : x ∈ Set.Iic (0 : ℝ) := hx
      have hm2 : -x ∈ Set.Ici (0 : ℝ) := neg_nonneg.mpr hx
      dsimp only; rw [Set.indicator_of_mem hm2, Set.indicator_of_mem hm1, neg_neg]
    · push Not at hx
      have hm1 : x ∉ Set.Iic (0 : ℝ) := not_le.mpr hx
      have hm2 : -x ∉ Set.Ici (0 : ℝ) := Set.notMem_Ici.mpr (neg_lt_zero.mpr hx)
      dsimp only; rw [Set.indicator_of_notMem hm2, Set.indicator_of_notMem hm1]
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]; exact f1.union f0'

open Filter MeasureTheory in
private theorem p70 {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {b1 b2 b3 : ℂ} (h1 : |b1.im| < 2 * Real.pi / 3) (h2 : |b2.im| < 2 * Real.pi / 3)
    (h3 : |b3.im| < 2 * Real.pi / 3) :
    Integrable (fun x : ℝ => qSmirnovIntegrand q b1 b2 b3 (x : ℂ)) := by
  set M : ℝ := max |b1.im| (max |b2.im| |b3.im|); set R : ℝ := max |b1.re| (max |b2.re| |b3.re|)
  have hM : M < 2 * Real.pi / 3 := max_lt h1 (max_lt h2 h3)
  obtain ⟨C, _, hC⟩ := p67 hq0 hq1 (le_trans (abs_nonneg _) (le_max_left _ _)) hM
    (le_trans (abs_nonneg _) (le_max_left _ _))
  refine (p69.const_mul C).mono' (p68 hq0 hq1 h1 h2 h3).aestronglyMeasurable
    (Eventually.of_forall fun x =>
      hC b1 b2 b3 (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _))
        ((le_max_right _ _).trans (le_max_right _ _))
        (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _))
        ((le_max_right _ _).trans (le_max_right _ _)) x)

open Complex in
open Real (pi) in
private theorem p71 {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {b2 b3 : ℂ} (h2 : |b2.im| < 2 * pi / 3) (h3 : |b3.im| < 2 * pi / 3) (x : ℝ) :
    DifferentiableOn ℂ (fun w : ℂ => qSmirnovIntegrand q w b2 b3 (x : ℂ))
      {w : ℂ | |w.im| < 2 * pi / 3} := by
  have f0 : ‖(q : ℂ)‖ < 1 := q7 hq0 hq1; have hp0 : 0 < p48 q := p49 hq0
  have heq : (fun w : ℂ => qSmirnovIntegrand q w b2 b3 (x : ℂ)) =
      fun w : ℂ => 8 * I * exp (-(w + b2 + b3) / 2) * p60 q w b2 b3 (x : ℂ) * (exp (x : ℂ) /
          ((1 - t6 ^ 2 * exp ((x : ℂ) - w)) * (1 - t6 ^ 2 * exp ((x : ℂ) - b2)) *
            (1 - t6 ^ 2 * exp ((x : ℂ) - b3)))) := by
    ext w; exact p62 hq0 hq1 w b2 b3 (x : ℂ)
  rw [heq]; have f1 : Differentiable ℂ (fun w : ℂ => (q : ℂ) ^ (-w / (2 * ↑pi * I))) := by
    have : (fun w : ℂ => (q : ℂ) ^ (-w / (2 * ↑pi * I))) = fun w : ℂ => exp ((-w / (2 * ↑pi * I)) *
          (Real.log q : ℂ)) := by ext w; exact k2 hq0 _
    rw [this]
    exact differentiable_exp.comp ((differentiable_id.neg.div_const _).mul (differentiable_const _))
  have f2 : DifferentiableOn ℂ (fun w : ℂ => p20 (p48 q) ((q : ℂ) ^ (-w / (2 * ↑pi * I)) *
          (q : ℂ) ^ ((x : ℂ) / (2 * ↑pi * I))))
      {w : ℂ | |w.im| < 2 * pi / 3} := by
    unfold p20; rw [p52 hq0]
    have hg : Differentiable ℂ (fun w : ℂ => (q : ℂ) ^ (-w / (2 * ↑pi * I)) *
          (q : ℂ) ^ ((x : ℂ) / (2 * ↑pi * I))) :=
      f1.mul (differentiable_const _)
    refine ((n5 f0).comp ((differentiable_const _).mul hg)).differentiableOn.div ((n5 f0).comp
        ((differentiable_const _).mul hg)).differentiableOn fun w hw => ?_
    refine m4 ?_ f0
    rw [norm_mul, norm_mul, norm_real, Real.norm_of_nonneg hp0.le, k3 hq0, p55, neg_im,
      k3 hq0, p55, ofReal_im, zero_div,
      Real.rpow_zero, mul_one]
    change q ^ (1 / 3 : ℝ) * q ^ (-w.im / (2 * pi)) < 1; rw [← Real.rpow_add hq0]
    refine Real.rpow_lt_one hq0.le hq1 ?_
    have hw' : |w.im| < 2 * pi / 3 := hw; have : w.im / (2 * pi) < (1 : ℝ) / 3 := by
      rw [div_lt_iff₀ (mul_pos two_pos Real.pi_pos)]; linarith [(abs_lt.mp hw').2]
    rw [neg_div]; linarith
  have f3 : DifferentiableOn ℂ (fun w : ℂ => p60 q w b2 b3 (x : ℂ))
      {w : ℂ | |w.im| < 2 * pi / 3} := by
    unfold p60
    exact ((differentiableOn_const _).mul
      ((f2.mul (differentiableOn_const _)).mul (differentiableOn_const _))).mul
      (((f1.add (differentiable_const _)).add
        (differentiable_const _)).sub (differentiable_const _)).differentiableOn
  have f4 : Differentiable ℂ (fun w : ℂ => 8 * I * exp (-(w + b2 + b3) / 2)) :=
    (differentiable_const _).mul (differentiable_exp.comp
      (((differentiable_id.add (differentiable_const _)).add
        (differentiable_const _)).neg.div_const _))
  have f5 : Differentiable ℂ (fun w : ℂ => (1 - t6 ^ 2 * exp ((x : ℂ) - w)) *
        (1 - t6 ^ 2 * exp ((x : ℂ) - b2)) *
        (1 - t6 ^ 2 * exp ((x : ℂ) - b3))) :=
    (((differentiable_const _).sub ((differentiable_const _).mul
      (differentiable_exp.comp ((differentiable_const _).sub differentiable_id)))).mul
      (differentiable_const _)).mul (differentiable_const _)
  refine (f4.differentiableOn.mul f3).mul
    ((differentiableOn_const _).div f5.differentiableOn fun w hw => ?_)
  exact mul_ne_zero (mul_ne_zero (p64 hw x) (p64 h2 x)) (p64 h3 x)

open Complex Filter Metric in
private theorem p72 {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {b2 b3 : ℂ} (h2 : |b2.im| < 2 * Real.pi / 3) (h3 : |b3.im| < 2 * Real.pi / 3) :
    DifferentiableOn ℂ (fun w : ℂ => ∫ x : ℝ, qSmirnovIntegrand q w b2 b3 (x : ℂ))
      {w : ℂ | |w.im| < 2 * Real.pi / 3} := by
  have f0 : IsOpen {w : ℂ | |w.im| < 2 * Real.pi / 3} :=
    isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
  intro w0 hw₀; have hw₀' : |w0.im| < 2 * Real.pi / 3 := hw₀
  set e : ℝ := (2 * Real.pi / 3 - |w0.im|) / 4
  have hε : 0 < e := by simp only [e]; linarith
  set M : ℝ := max (|w0.im| + 2 * e) (max |b2.im| |b3.im|)
  have hM : M < 2 * Real.pi / 3 := max_lt (by simp only [e]; linarith) (max_lt h2 h3)
  set R : ℝ := max (|w0.re| + 2 * e) (max |b2.re| |b3.re|)
  obtain ⟨C, hC0, hC⟩ := p67 hq0 hq1 (M := M) (R := R)
    (le_trans (abs_nonneg w0.im) ((by linarith : |w0.im| ≤ |w0.im| + 2 * e).trans
      (le_max_left _ _))) hM
    (le_trans (abs_nonneg w0.re) ((by linarith : |w0.re| ≤ |w0.re| + 2 * e).trans
      (le_max_left _ _)))
  have hsub : ∀ {w : ℂ}, w ∈ closedBall w0 (2 * e) →
      |w.im| ≤ M ∧ |w.re| ≤ R ∧ |w.im| < 2 * Real.pi / 3 := by
    intro w hw; rw [mem_closedBall, Complex.dist_eq] at hw
    have him : |w.im - w0.im| ≤ 2 * e := (abs_im_le_norm (w - w0)).trans hw
    have hre : |w.re - w0.re| ≤ 2 * e := (abs_re_le_norm (w - w0)).trans hw
    have hi : |w.im| ≤ |w0.im| + 2 * e := by linarith [abs_sub_abs_le_abs_sub w.im w0.im]
    have hr : |w.re| ≤ |w0.re| + 2 * e := by linarith [abs_sub_abs_le_abs_sub w.re w0.re]
    exact ⟨hi.trans (le_max_left _ _), hr.trans (le_max_left _ _),
      lt_of_le_of_lt (hi.trans (le_max_left _ _)) hM⟩
  have hd_at : ∀ x : ℝ, ∀ w ∈ ball w0 e,
      HasDerivAt (fun z : ℂ => qSmirnovIntegrand q z b2 b3 (x : ℂ))
        (deriv (fun z : ℂ => qSmirnovIntegrand q z b2 b3 (x : ℂ)) w) w := by
    intro x w hw
    have f1 : w ∈ {z : ℂ | |z.im| < 2 * Real.pi / 3} :=
      (hsub (ball_subset_closedBall (ball_subset_ball (by linarith) hw))).2.2
    exact ((p71 hq0 hq1 h2 h3 x).differentiableAt (f0.mem_nhds f1)).hasDerivAt
  have hd_bound : ∀ x : ℝ, ∀ w ∈ ball w0 e,
      ‖deriv (fun z : ℂ => qSmirnovIntegrand q z b2 b3 (x : ℂ)) w‖ ≤ (C / e) * Real.exp (-|x|) := by
    intro x w hw; have hcb : closedBall w e ⊆ closedBall w0 (2 * e) := by
      intro z hz; rw [mem_closedBall] at hz ⊢; rw [mem_ball] at hw; linarith [dist_triangle z w w0]
    have f2 : DiffContOnCl ℂ (fun z : ℂ => qSmirnovIntegrand q z b2 b3 (x : ℂ)) (ball w e) := by
      have f3 := p71 hq0 hq1 h2 h3 x
      refine ⟨f3.mono fun z hz => (hsub (hcb (ball_subset_closedBall hz))).2.2,
        f3.continuousOn.mono ?_⟩
      rw [closure_ball w hε.ne']; exact fun z hz => (hsub (hcb hz)).2.2
    have hsp : ∀ z ∈ sphere w e, ‖qSmirnovIntegrand q z b2 b3 (x : ℂ)‖ ≤ C * Real.exp (-|x|) := by
      intro z hz; have f4 := hsub (hcb (sphere_subset_closedBall hz))
      exact hC z b2 b3 f4.1 ((le_max_left _ _).trans (le_max_right _ _))
        ((le_max_right _ _).trans (le_max_right _ _)) f4.2.1
        ((le_max_left _ _).trans (le_max_right _ _))
        ((le_max_right _ _).trans (le_max_right _ _)) x
    exact (norm_deriv_le_of_forall_mem_sphere_norm_le hε f2 hsp).trans_eq (by ring)
  have f5 : ∀ᶠ w in nhds w0, MeasureTheory.AEStronglyMeasurable
      (fun x : ℝ => qSmirnovIntegrand q w b2 b3 (x : ℂ)) MeasureTheory.volume := by
    filter_upwards [ball_mem_nhds w0 hε] with w hw
    have hws := (hsub (ball_subset_closedBall (ball_subset_ball (by linarith) hw))).2.2
    exact (p68 hq0 hq1 hws h2 h3).aestronglyMeasurable
  have f6 : MeasureTheory.AEStronglyMeasurable
      (fun x : ℝ => deriv (fun z : ℂ => qSmirnovIntegrand q z b2 b3 (x : ℂ)) w0)
      MeasureTheory.volume := by
    have f7 : ∀ n : ℕ, MeasureTheory.AEStronglyMeasurable
        (fun x : ℝ => (((e / ((n : ℝ) + 2) : ℝ) : ℂ))⁻¹ *
          (qSmirnovIntegrand q (w0 + ((e / ((n : ℝ) + 2) : ℝ) : ℂ)) b2 b3 (x : ℂ) -
            qSmirnovIntegrand q w0 b2 b3 (x : ℂ))) MeasureTheory.volume := by
      intro n
      have hlt : e / ((n : ℝ) + 2) < e := div_lt_self hε (by linarith [Nat.cast_nonneg (α := ℝ) n])
      have f8 : 0 < e / ((n : ℝ) + 2) := div_pos hε (by linarith [Nat.cast_nonneg (α := ℝ) n])
      have f9 : w0 + ((e / ((n : ℝ) + 2) : ℝ) : ℂ) ∈ closedBall w0 (2 * e) := by
        rw [mem_closedBall, dist_self_add_left, norm_real, Real.norm_of_nonneg f8.le]; linarith
      exact (continuous_const.mul ((p68 hq0 hq1 (hsub f9).2.2 h2 h3).sub
          (p68 hq0 hq1 hw₀' h2 h3))).aestronglyMeasurable
    refine aestronglyMeasurable_of_tendsto_ae atTop f7 (Eventually.of_forall fun x => ?_)
    have hda := hd_at x w0 (mem_ball_self hε)
    have ht0 : Tendsto (fun n : ℕ => ((e / ((n : ℝ) + 2) : ℝ) : ℂ)) atTop (nhdsWithin 0 {0}ᶜ) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Eventually.of_forall fun n => ofReal_ne_zero.mpr (div_pos hε (by positivity)).ne'⟩
      simpa only [Function.comp_def, ofReal_zero] using continuous_ofReal.continuousAt.tendsto.comp
          (tendsto_const_nhds.div_atTop
            (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop))
    simpa only [Function.comp_def, smul_eq_mul] using hda.tendsto_slope_zero.comp ht0
  have j0 := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds w0 hε) f5
    (p70 hq0 hq1 hw₀' h2 h3) f6
    (Eventually.of_forall fun x w hw => hd_bound x w hw)
    (p69.const_mul (C / e))
    (Eventually.of_forall fun x w hw => hd_at x w hw)).2
  exact j0.differentiableAt.differentiableWithinAt

open Filter Finset Metric in
private theorem p73 {f : ℝ → ℂ} {C T : ℝ} (hf : Continuous f)
    (hC : 0 < C) (hT : 0 < T) (hb : ∀ x : ℝ, ‖f x‖ ≤ C * Real.exp (-|x|)) :
    (∫ x : ℝ, f x) = ∫ x in (0 : ℝ)..T, ∑' n : ℤ, f (x + (n : ℝ) * T) := by
  have f0 : MeasureTheory.Integrable f := (p69.const_mul C).mono' hf.aestronglyMeasurable
      (Eventually.of_forall hb)
  have f1 : Summable (fun k : ℕ => C * Real.exp (-(k : ℝ) * T)) := by
    have hr : Real.exp (-T) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have h1 := (summable_geometric_of_lt_one (Real.exp_pos _).le hr).mul_left C
    refine h1.congr fun k => ?_
    rw [← Real.exp_nat_mul]; congr 2; ring
  have hbound_n : ∀ x ∈ Set.Icc (0 : ℝ) T, ∀ n : ℤ, ‖f (x + (n : ℝ) * T)‖ ≤
        (C * Real.exp T) * Real.exp (-(n.natAbs : ℝ) * T) := by
    intro x hx n; have habs : (n.natAbs : ℝ) * T - T ≤ |x + (n : ℝ) * T| := by
      have hn : |(n : ℝ)| = (n.natAbs : ℝ) := by
        rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      by_cases hnn : 0 ≤ n
      · have f2 : 0 ≤ (n : ℝ) := by exact_mod_cast hnn
        rw [abs_of_nonneg (add_nonneg hx.1 (mul_nonneg f2 hT.le))]
        have f3 : (n.natAbs : ℝ) = (n : ℝ) := by rw [← hn, abs_of_nonneg f2]
        rw [f3]; linarith [hx.1, hT]
      · push Not at hnn
        have hn1 : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hnn
        have hneg : x + (n : ℝ) * T ≤ 0 := by
          have : (n : ℝ) * T ≤ -T := by
            have := mul_le_mul_of_nonneg_right hn1 hT.le; linarith
          linarith [hx.2]
        rw [abs_of_nonpos hneg]; have : (n.natAbs : ℝ) = -(n : ℝ) := by
          rw [← hn, abs_of_neg (by linarith)]
        rw [this]; linarith [hx.2]
    calc ‖f (x + (n : ℝ) * T)‖ ≤ C * Real.exp (-|x + (n : ℝ) * T|) := hb _
      _ ≤ C * Real.exp (-((n.natAbs : ℝ) * T - T)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hC.le
      _ = (C * Real.exp T) * Real.exp (-(n.natAbs : ℝ) * T) := by
          rw [show -((n.natAbs : ℝ) * T - T) = T + (-(n.natAbs : ℝ) * T) by ring,
            Real.exp_add]; ring
  set g : ℤ → ℝ := fun n => (C * Real.exp T) * Real.exp (-(n.natAbs : ℝ) * T)
  have hg_sum : Summable g := by
    have hnat : Summable (fun k : ℕ => (C * Real.exp T) * Real.exp (-(k : ℝ) * T)) :=
      (f1.mul_left (Real.exp T)).congr fun k => by ring
    have f4 : Summable (fun k : ℕ => g (k : ℤ)) := hnat.congr fun k => by simp [g]
    have hneg : Summable (fun k : ℕ => g (-(k : ℤ))) := hnat.congr fun k => by simp [g]
    exact Summable.of_nat_of_neg f4 hneg
  have hpart : ∀ N : ℕ, (∫ x in (-(N : ℝ) * T)..(((N : ℝ) + 1) * T), f x) =
        ∫ x in (0 : ℝ)..T, ∑ n ∈ Icc (-(N : ℤ)) (N : ℤ), f (x + (n : ℝ) * T) := by
    intro N
    have f5 : ∀ (a b : ℤ), a ≤ b + 1 → (∫ x in ((a : ℝ) * T)..((b + 1 : ℝ) * T), f x) =
          ∑ n ∈ Icc a b, ∫ x in (0 : ℝ)..T, f (x + (n : ℝ) * T) := by
      intro a b hab; obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hab)
      have f6 : b = a - 1 + (k : ℤ) := by omega
      subst f6
      induction k with
      | zero =>
        have f7 : Icc a (a - 1 + ((0 : ℕ) : ℤ)) = ∅ := Finset.Icc_eq_empty (by omega)
        rw [f7, sum_empty]
        have heq : (((a - 1 + ((0 : ℕ) : ℤ) : ℤ) : ℝ) + 1) * T = (a : ℝ) * T := by push_cast; ring
        rw [heq, intervalIntegral.integral_same]
      | succ k ih =>
        have hih := ih (by omega) (by omega)
        have f8 : Icc a (a - 1 + ((k + 1 : ℕ) : ℤ)) =
            insert (a + (k : ℤ)) (Icc a (a - 1 + (k : ℤ))) := by
          ext m; simp only [mem_Icc, mem_insert]; omega
        have f9 : a + (k : ℤ) ∉ Icc a (a - 1 + (k : ℤ)) := by simp only [mem_Icc]; omega
        rw [f8, sum_insert f9, ← hih, add_comm]
        have h1 : (((a - 1 + (k : ℤ) : ℤ) : ℝ) + 1) * T = ((a + (k : ℤ) : ℤ) : ℝ) * T := by
          push_cast; ring
        have h2 : (1 + ((a - 1 + ((k + 1 : ℕ) : ℤ) : ℤ) : ℝ)) * T =
            T + ((a + (k : ℤ) : ℤ) : ℝ) * T := by push_cast; ring
        have hsh : (∫ x in (0 : ℝ)..T, f (x + ((a + (k : ℤ) : ℤ) : ℝ) * T)) =
            ∫ x in (((a + (k : ℤ) : ℤ) : ℝ) * T)..(T + ((a + (k : ℤ) : ℤ) : ℝ) * T), f x := by
          have := intervalIntegral.integral_comp_add_right f
            (((a + (k : ℤ) : ℤ) : ℝ) * T) (a := (0 : ℝ)) (b := T)
          rwa [zero_add] at this
        have j0 : (1 + ((a - 1 + ((k + 1 : ℕ) : ℤ) : ℤ) : ℝ)) * T =
            T + ((a + (k : ℤ) : ℤ) : ℝ) * T := h2
        have j0' : (((a - 1 + ((k + 1 : ℕ) : ℤ) : ℤ) : ℝ) + 1) * T =
            T + ((a + (k : ℤ) : ℤ) : ℝ) * T := by linear_combination j0
        have j1 := (intervalIntegral.integral_add_adjacent_intervals
          (hf.intervalIntegrable (μ := MeasureTheory.volume)
            ((a : ℝ) * T) (((a + (k : ℤ) : ℤ) : ℝ) * T))
          (hf.intervalIntegrable (μ := MeasureTheory.volume)
            (((a + (k : ℤ) : ℤ) : ℝ) * T) (T + ((a + (k : ℤ) : ℤ) : ℝ) * T))).symm
        rw [hsh, h1, j0]; exact j1.trans (add_comm _ _)
    have h0 := f5 (-(N : ℤ)) (N : ℤ) (by omega); simp only [Int.cast_neg, Int.cast_natCast] at h0
    have j2 : ∀ n ∈ Icc (-(N : ℤ)) (N : ℤ),
        IntervalIntegrable (fun x : ℝ => f (x + (n : ℝ) * T)) MeasureTheory.volume 0 T :=
      fun n _ => (hf.comp (continuous_id.add continuous_const)).intervalIntegrable _ _
    rw [h0, ← intervalIntegral.integral_finsetSum j2]
  have j3 : Tendsto (fun N : ℕ => ∫ x in (-(N : ℝ) * T)..(((N : ℝ) + 1) * T), f x)
      atTop (nhds (∫ x : ℝ, f x)) := by
    refine MeasureTheory.intervalIntegral_tendsto_integral f0 ?_ ?_
    · have : Tendsto (fun N : ℕ => (N : ℝ) * T) atTop atTop :=
        Tendsto.atTop_mul_const hT tendsto_natCast_atTop_atTop
      simpa only [Function.comp_def, neg_mul] using tendsto_neg_atTop_atBot.comp this
    · exact Tendsto.atTop_mul_const hT
        (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have j4 : TendstoUniformlyOn
      (fun N : ℕ => fun x : ℝ => ∑ n ∈ Icc (-(N : ℤ)) (N : ℤ), f (x + (n : ℝ) * T))
      (fun x : ℝ => ∑' n : ℤ, f (x + (n : ℝ) * T)) atTop (Set.uIcc 0 T) := by
    rw [Set.uIcc_of_le hT.le, tendstoUniformlyOn_iff]; intro e hε
    have htail : Tendsto (fun s : Finset ℤ => ∑ n ∈ s, g n) atTop
        (nhds (∑' n : ℤ, g n)) := hg_sum.hasSum
    rw [Metric.tendsto_atTop] at htail; obtain ⟨S0, hS₀⟩ := htail (e / 2) (half_pos hε)
    obtain ⟨N0, hN₀⟩ := Finset.exists_le (S0.image Int.natAbs)
    refine eventually_atTop.mpr ⟨N0, fun N hN x hx => ?_⟩
    have j5 : S0 ⊆ Icc (-(N : ℤ)) (N : ℤ) := by
      intro m hm; have hma : m.natAbs ≤ N := (hN₀ m.natAbs (mem_image_of_mem _ hm)).trans hN
      rw [mem_Icc]; omega
    have j6 : Summable (fun n : ℤ => f (x + (n : ℝ) * T)) :=
      Summable.of_norm_bounded hg_sum (hbound_n x hx)
    let Sc : Set ℤ := (↑(Icc (-(N : ℤ)) (N : ℤ)) : Set ℤ)ᶜ
    have j7 : (∑' n : ℤ, f (x + (n : ℝ) * T)) -
        (∑ n ∈ Icc (-(N : ℤ)) (N : ℤ), f (x + (n : ℝ) * T)) =
        ∑' n : Sc, f (x + (n.1 : ℝ) * T) :=
      (eq_sub_of_add_eq' (Summable.sum_add_tsum_compl (s := Icc (-(N : ℤ)) (N : ℤ)) j6)).symm
    rw [dist_eq_norm, j7]; have j8 : Summable (fun n : Sc => g n.1) := hg_sum.subtype Sc
    have hle1 : ‖∑' n : Sc, f (x + (n.1 : ℝ) * T)‖ ≤ ∑' n : Sc, g n.1 :=
      (norm_tsum_le_tsum_norm (j6.subtype Sc).norm).trans
        (Summable.tsum_le_tsum (fun n => hbound_n x hx n.1) (j6.subtype Sc).norm j8)
    have j9 : (∑' n : Sc, g n.1) = (∑' n : ℤ, g n) - ∑ n ∈ Icc (-(N : ℤ)) (N : ℤ), g n :=
      eq_sub_of_add_eq' (Summable.sum_add_tsum_compl (s := Icc (-(N : ℤ)) (N : ℤ)) hg_sum)
    have hd := hS₀ (Icc (-(N : ℤ)) (N : ℤ)) j5; rw [Real.dist_eq, abs_sub_comm] at hd
    have hnn : 0 ≤ (∑' n : ℤ, g n) - ∑ n ∈ Icc (-(N : ℤ)) (N : ℤ), g n := by
      rw [← j9]; exact tsum_nonneg fun n => by simp only [g]; positivity
    rw [abs_of_nonneg hnn] at hd; linarith
  have l0 : Tendsto (fun N : ℕ => ∫ x in (0 : ℝ)..T,
        ∑ n ∈ Icc (-(N : ℤ)) (N : ℤ), f (x + (n : ℝ) * T))
      atTop (nhds (∫ x in (0 : ℝ)..T, ∑' n : ℤ, f (x + (n : ℝ) * T))) :=
    intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => ∑' n : ℤ, g n)
      (Eventually.of_forall fun N => ContinuousOn.aestronglyMeasurable
        (continuous_finsetSum _ fun n _ =>
          hf.comp (continuous_id.add continuous_const)).continuousOn
        measurableSet_uIoc)
      (Eventually.of_forall fun N => Eventually.of_forall fun x hx => by
        rw [Set.uIoc_of_le hT.le] at hx; have hx' : x ∈ Set.Icc (0 : ℝ) T := ⟨hx.1.le, hx.2⟩
        exact (norm_sum_le _ _).trans ((sum_le_sum fun n _ => hbound_n x hx' n).trans
            (hg_sum.sum_le_tsum _ fun n _ => mul_nonneg (mul_nonneg hC.le (Real.exp_pos T).le)
              (Real.exp_pos _).le)))
      intervalIntegrable_const
      (Eventually.of_forall fun x hx => j4.tendsto_at (Set.uIoc_subset_uIcc hx))
  exact tendsto_nhds_unique j3 (l0.congr fun N => (hpart N).symm)

private theorem p74 {B1 B2 B3 w X : ℂ} (hB1 : B1 ≠ 0) (hB2 : B2 ≠ 0) (hB3 : B3 ≠ 0) (hw : w ≠ 0)
    (h12 : B1 ≠ B2) (h23 : B2 ≠ B3) (h31 : B3 ≠ B1)
    (hd1 : 1 - w * (X / B1) ≠ 0) (hd2 : 1 - w * (X / B2) ≠ 0)
    (hd3 : 1 - w * (X / B3) ≠ 0) :
    let c1 := w⁻¹ * B1 * B2 * B3 / ((B1 - B2) * (B1 - B3))
    let c2 := w⁻¹ * B1 * B2 * B3 / ((B2 - B3) * (B2 - B1))
    let c3 := w⁻¹ * B1 * B2 * B3 / ((B3 - B1) * (B3 - B2))
    c1 + c2 + c3 = 0 ∧ X / ((1 - w * (X / B1)) * (1 - w * (X / B2)) * (1 - w * (X / B3))) =
        c1 * ((w * (X / B1)) / (1 - w * (X / B1))) + c2 * ((w * (X / B2)) / (1 - w * (X / B2))) +
          c3 * ((w * (X / B3)) / (1 - w * (X / B3))) := by
  have f0 : B1 - B2 ≠ 0 := sub_ne_zero.mpr h12; have f4 : B2 - B1 ≠ 0 := sub_ne_zero.mpr h12.symm
  have f5 : B2 - B3 ≠ 0 := sub_ne_zero.mpr h23; have f6 : B3 - B2 ≠ 0 := sub_ne_zero.mpr h23.symm
  have f7 : B3 - B1 ≠ 0 := sub_ne_zero.mpr h31; have f8 : B1 - B3 ≠ 0 := sub_ne_zero.mpr h31.symm
  refine ⟨?_, ?_⟩
  · rw [show B1 - B3 = -(B3 - B1) by ring, show B2 - B1 = -(B1 - B2) by ring,
      show B3 - B2 = -(B2 - B3) by ring]
    field_simp [f0, f5, f7]; ring
  · have hrw : ∀ (B : ℂ), B ≠ 0 → 1 - w * (X / B) ≠ 0 →
        w * (X / B) / (1 - w * (X / B)) = w * X / (B - w * X) ∧
        1 - w * (X / B) = (B - w * X) / B ∧ B - w * X ≠ 0 := fun B hB hd => by
      have f9 : B - w * X ≠ 0 := fun h => hd (by
        have hBX : w * X = B := (sub_eq_zero.mp h).symm
        rw [← mul_div_assoc, hBX, div_self hB, sub_self])
      refine ⟨?_, ?_, f9⟩
      · rw [div_eq_div_iff hd f9]; field_simp [hB]
      · field_simp [hB]
    obtain ⟨e1, f1, n1⟩ := hrw B1 hB1 hd1; obtain ⟨e2, f2, n2⟩ := hrw B2 hB2 hd2
    obtain ⟨e3, f3, n3⟩ := hrw B3 hB3 hd3; rw [e1, e2, e3, f1, f2, f3]
    have hl : X / ((B1 - w * X) / B1 * ((B2 - w * X) / B2) * ((B3 - w * X) / B3)) =
        X * B1 * B2 * B3 / ((B1 - w * X) * (B2 - w * X) * (B3 - w * X)) := by
      field_simp [hB1, hB2, hB3, n1, n2, n3]
    have j0 : w⁻¹ * w = 1 := inv_mul_cancel₀ hw
    have hr1 : w⁻¹ * B1 * B2 * B3 / ((B1 - B2) * (B1 - B3)) * (w * X / (B1 - w * X)) =
        X * B1 * B2 * B3 / ((B1 - B2) * (B1 - B3) * (B1 - w * X)) := by
      rw [div_mul_div_comm]; congr 1; linear_combination B1 * B2 * B3 * X * j0
    have hr2 : w⁻¹ * B1 * B2 * B3 / ((B2 - B3) * (B2 - B1)) * (w * X / (B2 - w * X)) =
        X * B1 * B2 * B3 / ((B2 - B3) * (B2 - B1) * (B2 - w * X)) := by
      rw [div_mul_div_comm]; congr 1; linear_combination B1 * B2 * B3 * X * j0
    have hr3 : w⁻¹ * B1 * B2 * B3 / ((B3 - B1) * (B3 - B2)) * (w * X / (B3 - w * X)) =
        X * B1 * B2 * B3 / ((B3 - B1) * (B3 - B2) * (B3 - w * X)) := by
      rw [div_mul_div_comm]; congr 1; linear_combination B1 * B2 * B3 * X * j0
    rw [hl, hr1, hr2, hr3, div_add_div _ _ (mul_ne_zero (mul_ne_zero f0 f8) n1)
        (mul_ne_zero (mul_ne_zero f5 f4) n2),
      div_add_div _ _ (mul_ne_zero (mul_ne_zero (mul_ne_zero f0 f8) n1)
        (mul_ne_zero (mul_ne_zero f5 f4) n2))
        (mul_ne_zero (mul_ne_zero f7 f6) n3),
      div_eq_div_iff (mul_ne_zero (mul_ne_zero n1 n2) n3)
        (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero f0 f8) n1)
          (mul_ne_zero (mul_ne_zero f5 f4) n2))
          (mul_ne_zero (mul_ne_zero f7 f6) n3))]
    ring

open Complex in
open Real (pi) in
private theorem p75 {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {b1 b2 b3 : ℂ} (h1 : |b1.im| < 2 * pi / 3) (h2 : |b2.im| < 2 * pi / 3)
    (h3 : |b3.im| < 2 * pi / 3)
    (h12 : exp b1 ≠ exp b2) (h23 : exp b2 ≠ exp b3)
    (h31 : exp b3 ≠ exp b1) (x : ℝ) :
    let B1 := exp b1; let B2 := exp b2; let B3 := exp b3
    let c1 := t6 * B1 * B2 * B3 / ((B1 - B2) * (B1 - B3))
    let c2 := t6 * B1 * B2 * B3 / ((B2 - B3) * (B2 - B1))
    let c3 := t6 * B1 * B2 * B3 / ((B3 - B1) * (B3 - B2))
    (∑' n : ℤ, exp ((x : ℂ) + (n : ℂ) * (g3 q : ℂ)) / ((1 - t6 ^ 2 *
            exp ((x : ℂ) + (n : ℂ) * (g3 q : ℂ) - b1)) *
          (1 - t6 ^ 2 * exp ((x : ℂ) + (n : ℂ) * (g3 q : ℂ) - b2)) *
          (1 - t6 ^ 2 * exp ((x : ℂ) + (n : ℂ) * (g3 q : ℂ) - b3)))) =
      c1 * zetaQ ↑(dualBase q) (exp (4 * ↑pi * I / 3 + (x : ℂ) - b1)) + c2 * zetaQ ↑(dualBase q)
          (exp (4 * ↑pi * I / 3 + (x : ℂ) - b2)) +
        c3 * zetaQ ↑(dualBase q) (exp (4 * ↑pi * I / 3 + (x : ℂ) - b3)) := by
  dsimp only; set q1 : ℝ := dualBase q; have f0 : 0 < q1 := g8 q; have f1 : q1 < 1 := g9 hq0 hq1
  have hq1_c : ‖(q1 : ℂ)‖ < 1 := q7 f0 f1; set B1 := exp b1; set B2 := exp b2; set B3 := exp b3
  set c1 := t6 * B1 * B2 * B3 / ((B1 - B2) * (B1 - B3))
  set c2 := t6 * B1 * B2 * B3 / ((B2 - B3) * (B2 - B1))
  set c3 := t6 * B1 * B2 * B3 / ((B3 - B1) * (B3 - B2))
  set U1 := exp (4 * ↑pi * I / 3 + (x : ℂ) - b1); set U2 := exp (4 * ↑pi * I / 3 + (x : ℂ) - b2)
  set U3 := exp (4 * ↑pi * I / 3 + (x : ℂ) - b3); have f2 : (t6 ^ 2)⁻¹ = t6 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 v0)
    rw [mul_inv_cancel₀ (pow_ne_zero 2 v0), ← pow_succ, t8]
  have f3 : ∀ (b : ℂ) (t : ℝ), t6 ^ 2 * exp ((t : ℂ) - b) =
        exp (4 * ↑pi * I / 3 + (t : ℂ) - b) := fun b t => by
    rw [v2, ← exp_add]; congr 1; ring
  have f4 : ∀ (b : ℂ) (k : ℕ), t6 ^ 2 * exp ((x : ℂ) - (k : ℂ) * (g3 q : ℂ) - b) =
        exp (4 * ↑pi * I / 3 + (x : ℂ) - b) * (q1 : ℂ) ^ k := fun b k => by
    have hq1k : (q1 : ℂ) ^ k = exp (-(k : ℂ) * (g3 q : ℂ)) := by
      simp only [q1, g7, ofReal_exp, ← exp_nat_mul]; congr 1; push_cast; ring
    rw [v2, hq1k, ← exp_add, ← exp_add]; congr 1; ring
  have hU_pos : ∀ (b : ℂ) (k : ℕ), t6 ^ 2 * exp ((x : ℂ) + ((k + 1 : ℕ) : ℂ) * (g3 q : ℂ) - b) =
        ((q1 : ℂ) ^ (k + 1) / exp (4 * ↑pi * I / 3 + (x : ℂ) - b))⁻¹ := fun b k => by
    have hq1k : (q1 : ℂ) ^ (k + 1) = exp (-((k + 1 : ℕ) : ℂ) * (g3 q : ℂ)) := by
      simp only [q1, g7, ofReal_exp, ← exp_nat_mul]; congr 1; push_cast; ring
    rw [v2, hq1k, inv_div, div_eq_mul_inv (exp _), ← exp_neg, ← exp_add, ← exp_add]
    congr 1; push_cast; ring
  have f5 : ∀ t : ℝ, exp (t : ℂ) / ((1 - t6 ^ 2 * exp ((t : ℂ) - b1)) *
            (1 - t6 ^ 2 * exp ((t : ℂ) - b2)) *
            (1 - t6 ^ 2 * exp ((t : ℂ) - b3))) =
        c1 * ((t6 ^ 2 * exp ((t : ℂ) - b1)) / (1 - t6 ^ 2 * exp ((t : ℂ) - b1))) +
          c2 * ((t6 ^ 2 * exp ((t : ℂ) - b2)) / (1 - t6 ^ 2 * exp ((t : ℂ) - b2))) +
          c3 * ((t6 ^ 2 * exp ((t : ℂ) - b3)) / (1 - t6 ^ 2 * exp ((t : ℂ) - b3))) := by
    intro t
    have h := (p74 (exp_ne_zero b1) (exp_ne_zero b2) (exp_ne_zero b3) (pow_ne_zero 2 v0) h12 h23 h31
      (by rw [← exp_sub]; exact p64 h1 t)
      (by rw [← exp_sub]; exact p64 h2 t)
      (by rw [← exp_sub]; exact p64 h3 t)).2
    simp only [← exp_sub, f2] at h; exact h
  have f6 : c1 + c2 + c3 = 0 := by
    have h := (p74 (exp_ne_zero b1) (exp_ne_zero b2) (exp_ne_zero b3) (pow_ne_zero 2 v0) h12 h23 h31
      (by rw [← exp_sub]; exact p64 h1 x)
      (by rw [← exp_sub]; exact p64 h2 x)
      (by rw [← exp_sub]; exact p64 h3 x)).1
    simpa only [f2] using h
  have hno_pos : ∀ {b : ℂ}, |b.im| < 2 * pi / 3 → ∀ k : ℕ, 1 - exp (4 * ↑pi * I / 3 + (x : ℂ) - b) *
        (q1 : ℂ) ^ k ≠ 0 := by
    intro b hb k; rw [← f4 b k]; simpa [sub_eq_add_neg, add_assoc] using p64 hb (x - (k : ℝ) * g3 q)
  have f7 : ∀ {b : ℂ}, |b.im| < 2 * pi / 3 → ∀ k : ℕ, 1 - (q1 : ℂ) ^ (k + 1) /
        exp (4 * ↑pi * I / 3 + (x : ℂ) - b) ≠ 0 := by
    intro b hb k h0
    have h1 : (q1 : ℂ) ^ (k + 1) / exp (4 * ↑pi * I / 3 + (x : ℂ) - b) = 1 :=
      (sub_eq_zero.mp h0).symm
    have h2 : 1 - t6 ^ 2 * exp ((x : ℂ) + ((k + 1 : ℕ) : ℂ) * (g3 q : ℂ) - b) = 0 := by
      rw [hU_pos b k, h1, inv_one, sub_self]
    exact p64 hb (x + ((k + 1 : ℕ) : ℝ) * g3 q) (by simpa using h2)
  have f8 : ∀ {r : ℂ}, r ≠ 0 → 1 - r ≠ 0 →
      r⁻¹ / (1 - r⁻¹) = -1 - r / (1 - r) := fun {r} hr h1r => by
    have f9 : 1 - r⁻¹ ≠ 0 := fun h => h1r (by
      have := congr_arg (r * ·) h; rw [mul_sub, mul_one, mul_inv_cancel₀ hr, mul_zero] at this
      linear_combination -this)
    have h1' : r⁻¹ / (1 - r⁻¹) * (1 - r⁻¹) = r⁻¹ := div_mul_cancel₀ _ f9
    have h2' : r / (1 - r) * (1 - r) = r := div_mul_cancel₀ _ h1r
    have hrr : r * r⁻¹ = 1 := mul_inv_cancel₀ hr
    exact mul_right_cancel₀ f9 (mul_right_cancel₀ h1r (mul_right_cancel₀ hr (by
      linear_combination (1 - r) * r * h1' + (1 - r⁻¹) * r * h2' - r * hrr)))
  set F : ℤ → ℂ := fun n => exp ((x : ℂ) + (n : ℂ) * (g3 q : ℂ)) / ((1 - t6 ^ 2 *
          exp ((x : ℂ) + (n : ℂ) * (g3 q : ℂ) - b1)) *
        (1 - t6 ^ 2 * exp ((x : ℂ) + (n : ℂ) * (g3 q : ℂ) - b2)) *
        (1 - t6 ^ 2 * exp ((x : ℂ) + (n : ℂ) * (g3 q : ℂ) - b3)))
  have hF_neg : ∀ k : ℕ, F (-(k : ℤ)) = c1 * (U1 * (q1 : ℂ) ^ k / (1 - U1 * (q1 : ℂ) ^ k)) +
        c2 * (U2 * (q1 : ℂ) ^ k / (1 - U2 * (q1 : ℂ) ^ k)) +
        c3 * (U3 * (q1 : ℂ) ^ k / (1 - U3 * (q1 : ℂ) ^ k)) := by
    intro k; have ht := f5 (x - (k : ℝ) * g3 q)
    simp only [F, Int.cast_neg, Int.cast_natCast, neg_mul, ← sub_eq_add_neg]; push_cast at ht
    rw [ht, f4 b1 k, f4 b2 k, f4 b3 k]
  have hF_pos : ∀ k : ℕ, F ((k + 1 : ℕ) : ℤ) =
      -(c1 * ((q1 : ℂ) ^ (k + 1) / (U1 * (1 - (q1 : ℂ) ^ (k + 1) / U1))) +
        c2 * ((q1 : ℂ) ^ (k + 1) / (U2 * (1 - (q1 : ℂ) ^ (k + 1) / U2))) +
        c3 * ((q1 : ℂ) ^ (k + 1) / (U3 * (1 - (q1 : ℂ) ^ (k + 1) / U3)))) := by
    intro k; have ht := f5 (x + ((k + 1 : ℕ) : ℝ) * g3 q)
    have j0 : ∀ b : ℂ, t6 ^ 2 * exp ((x : ℂ) + ((k : ℂ) + 1) * (g3 q : ℂ) - b) =
        ((q1 : ℂ) ^ (k + 1) / exp (4 * ↑pi * I / 3 + (x : ℂ) - b))⁻¹ := by
      intro b; simpa only [Nat.cast_add, Nat.cast_one] using hU_pos b k
    simp only [F, Int.cast_natCast]; push_cast at ht ⊢
    have j1 : ∀ U : ℂ, U ≠ 0 → (q1 : ℂ) ^ (k + 1) / U ≠ 0 := fun U hU =>
      div_ne_zero (pow_ne_zero _ (ofReal_ne_zero.mpr f0.ne')) hU
    have j2 : ∀ U : ℂ, ((q1 : ℂ) ^ (k + 1) / U) / (1 - (q1 : ℂ) ^ (k + 1) / U) =
        (q1 : ℂ) ^ (k + 1) / (U * (1 - (q1 : ℂ) ^ (k + 1) / U)) := fun U => by
      rw [div_div]
    rw [ht, j0 b1, j0 b2, j0 b3, f8 (j1 U1 (exp_ne_zero _)) (f7 h1 k),
      f8 (j1 U2 (exp_ne_zero _)) (f7 h2 k),
      f8 (j1 U3 (exp_ne_zero _)) (f7 h3 k),
      j2 U1, j2 U2, j2 U3]
    linear_combination -f6
  have j3 : ∀ {b : ℂ}, |b.im| < 2 * pi / 3 → Summable (fun k : ℕ =>
        exp (4 * ↑pi * I / 3 + (x : ℂ) - b) * (q1 : ℂ) ^ k /
          (1 - exp (4 * ↑pi * I / 3 + (x : ℂ) - b) *
            (q1 : ℂ) ^ k)) := fun hb => q2 hq1_c (hno_pos hb)
  have j4 : ∀ {b : ℂ}, |b.im| < 2 * pi / 3 → Summable (fun k : ℕ => (q1 : ℂ) ^ (k + 1) /
          (exp (4 * ↑pi * I / 3 + (x : ℂ) - b) * (1 - (q1 : ℂ) ^ (k + 1) /
              exp (4 * ↑pi * I / 3 + (x : ℂ) - b)))) := by
    intro b hb; set U := exp (4 * ↑pi * I / 3 + (x : ℂ) - b)
    have h0 := q2 hq1_c (w := (q1 : ℂ) / U) fun k => by
      rw [div_mul_eq_mul_div, mul_comm (q1 : ℂ), ← pow_succ]; exact f7 hb k
    exact h0.congr fun k => by
      rw [div_mul_eq_mul_div, mul_comm (q1 : ℂ), ← pow_succ, div_div]
  have hsF_neg : Summable (fun k : ℕ => F (-(k : ℤ))) :=
    (((j3 h1).mul_left c1).add ((j3 h2).mul_left c2)).add
      ((j3 h3).mul_left c3) |>.congr fun k => (hF_neg k).symm
  have hsF_pos : Summable (fun k : ℕ => F ((k + 1 : ℕ) : ℤ)) :=
    ((((j4 h1).mul_left c1).add ((j4 h2).mul_left c2)).add
      ((j4 h3).mul_left c3)).neg.congr fun k => (hF_pos k).symm
  have j5 : (∑' n : ℤ, F n) = ∑' k : ℕ, (F (-(k : ℤ)) + F ((k + 1 : ℕ) : ℤ)) := by
    let e : ℕ ⊕ ℕ ≃ ℤ :=
      { toFun := Sum.elim (fun k : ℕ => -(k : ℤ)) (fun k : ℕ => ((k + 1 : ℕ) : ℤ))
        invFun := fun n : ℤ => if n ≤ 0 then Sum.inl (-n).toNat else Sum.inr (n - 1).toNat
        left_inv := fun s => by
          cases s with
          | inl k => dsimp; rw [if_pos (by omega)]; congr 1; omega
          | inr k => dsimp; rw [if_neg (by omega)]; congr 1; omega
        right_inv := fun n => by
          dsimp; split_ifs with h
          · have h0 : ((-n).toNat : ℤ) = -n := Int.toNat_of_nonneg (by omega)
            simp only [Sum.elim_inl, h0, neg_neg]
          · have h1' : ((n - 1).toNat : ℤ) = n - 1 := Int.toNat_of_nonneg (by omega)
            simp only [Sum.elim_inr, h1']; ring }
    have he1 : Summable (fun k : ℕ => (F ∘ e) (Sum.inl k)) := hsF_neg
    have he2 : Summable (fun k : ℕ => (F ∘ e) (Sum.inr k)) := hsF_pos
    calc (∑' n : ℤ, F n) = ∑' s : ℕ ⊕ ℕ, (F ∘ e) s := (e.tsum_eq F).symm
      _ = (∑' k : ℕ, F (-(k : ℤ))) + ∑' k : ℕ, F ((k + 1 : ℕ) : ℤ) := he1.tsum_sum (f := F ∘ e) he2
      _ = ∑' k : ℕ, (F (-(k : ℤ)) + F ((k + 1 : ℕ) : ℤ)) := (Summable.tsum_add hsF_neg hsF_pos).symm
  have j6 : ∀ {b : ℂ}, |b.im| < 2 * pi / 3 →
      let U := exp (4 * ↑pi * I / 3 + (x : ℂ) - b)
      zetaQ ↑q1 U = (∑' k : ℕ, U * (q1 : ℂ) ^ k / (1 - U * (q1 : ℂ) ^ k)) -
          ∑' k : ℕ, (q1 : ℂ) ^ (k + 1) / (U * (1 - (q1 : ℂ) ^ (k + 1) / U)) := by
    intro b hb; dsimp only; unfold zetaQ; simp_rw [div_div]
  rw [j5, Summable.tsum_add hsF_neg hsF_pos]; simp only [hF_neg, hF_pos, tsum_neg]
  rw [Summable.tsum_add (((j3 h1).mul_left c1).add ((j3 h2).mul_left c2)) ((j3 h3).mul_left c3),
    Summable.tsum_add ((j3 h1).mul_left c1) ((j3 h2).mul_left c2),
    Summable.tsum_add (((j4 h1).mul_left c1).add ((j4 h2).mul_left c2)) ((j4 h3).mul_left c3),
    Summable.tsum_add ((j4 h1).mul_left c1) ((j4 h2).mul_left c2),
    tsum_mul_left, tsum_mul_left, tsum_mul_left,
    tsum_mul_left, tsum_mul_left, tsum_mul_left,
    j6 h1, j6 h2, j6 h3]
  ring

open Complex in
open Real (pi) in
private theorem p76 {T : ℝ} (hT : 0 < T) (g : ℂ → ℂ) : (∫ x in (0 : ℝ)..T,
      g (exp (2 * ↑pi * I * ((x : ℂ) / (T : ℂ))))) =
      ((T : ℂ) / (2 * ↑pi * I)) * ∮ z in C(0, 1), g z / z := by
  have hpi : 0 < pi := Real.pi_pos; have hc : (2 * pi / T) ≠ 0 := (div_pos (by positivity) hT).ne'
  have f0 := intervalIntegral.integral_comp_mul_left
    (fun t : ℝ => g (exp ((t : ℂ) * I))) hc (a := (0 : ℝ)) (b := T)
  simp only [mul_zero, div_mul_cancel₀ _ hT.ne', inv_div] at f0
  have f1 : (∫ x in (0 : ℝ)..T, g (exp (2 * ↑pi * I * ((x : ℂ) / (T : ℂ))))) =
      ((T / (2 * pi) : ℝ) : ℂ) * ∫ t in (0 : ℝ)..(2 * pi), g (exp ((t : ℂ) * I)) := by
    rw [← real_smul, ← f0]; refine intervalIntegral.integral_congr fun x _ => ?_
    congr 2; push_cast; ring
  rw [f1, circleIntegral]
  have f2 : (∫ t in (0 : ℝ)..(2 * pi),
      deriv (circleMap 0 1) t • (g (circleMap 0 1 t) / circleMap 0 1 t)) =
      I * ∫ t in (0 : ℝ)..(2 * pi), g (exp ((t : ℂ) * I)) := by
    rw [← intervalIntegral.integral_const_mul]; refine intervalIntegral.integral_congr fun t _ => ?_
    rw [deriv_circleMap]; simp only [circleMap, zero_add, ofReal_one, one_mul, smul_eq_mul]
    have he : exp ((t : ℂ) * I) ≠ 0 := exp_ne_zero _; field_simp [he]
  rw [f2, ← mul_assoc]; congr 1; have hI : I ≠ 0 := I_ne_zero
  have hpc : (pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr hpi.ne'; push_cast; field_simp [hI, hpc]

open Complex in
private theorem p77 (a b : ℂ) : sin ((a - b) / (2 * I)) = (exp a - exp b) /
        (2 * I * exp ((a + b) / 2)) := by
  have hI : I ≠ 0 := I_ne_zero
  have h1 : ((a - b) / (2 * I)) * I = (a - b) / 2 := by field_simp [hI]
  have h2 : -((a - b) / (2 * I)) * I = (b - a) / 2 := by rw [neg_mul, h1]; ring
  have he1 : exp ((a - b) / 2) * exp ((a + b) / 2) = exp a := by rw [← exp_add]; congr 1; ring
  have he2 : exp ((b - a) / 2) * exp ((a + b) / 2) = exp b := by rw [← exp_add]; congr 1; ring
  have he0 : exp ((a + b) / 2) ≠ 0 := exp_ne_zero _; rw [sin, h1, h2]; field_simp [hI, he0]
  rw [← he1, ← he2]; ring_nf; simp only [I_sq]; ring

open Complex in
private theorem p78 (b1 b2 b3 : ℂ) (h12 : exp b1 ≠ exp b2) (h23 : exp b2 ≠ exp b3)
    (h31 : exp b3 ≠ exp b1) :
    8 * I * (-(exp b1 * exp b2 * exp b3)) / ((exp b1 - exp b2) * (exp b2 - exp b3) *
          (exp b3 - exp b1)) =
      (sin ((b1 - b2) / (2 * I)) * sin ((b2 - b3) / (2 * I)) * sin ((b3 - b1) / (2 * I)))⁻¹ := by
  rw [p77 b1 b2, p77 b2 b3, p77 b3 b1]
  have f0 : exp ((b1 + b2) / 2) * exp ((b2 + b3) / 2) * exp ((b3 + b1) / 2) =
      exp b1 * exp b2 * exp b3 := by
    simp only [← exp_add]; congr 1; ring
  have hs12 : exp b1 - exp b2 ≠ 0 := sub_ne_zero.mpr h12
  have hs23 : exp b2 - exp b3 ≠ 0 := sub_ne_zero.mpr h23
  have hs31 : exp b3 - exp b1 ≠ 0 := sub_ne_zero.mpr h31
  have he12 : exp ((b1 + b2) / 2) ≠ 0 := exp_ne_zero _
  have he23 : exp ((b2 + b3) / 2) ≠ 0 := exp_ne_zero _
  have he31 : exp ((b3 + b1) / 2) ≠ 0 := exp_ne_zero _; have hI : I ≠ 0 := I_ne_zero
  have f1 : ((exp b1 - exp b2) / (2 * I * exp ((b1 + b2) / 2))) * ((exp b2 - exp b3) /
        (2 * I * exp ((b2 + b3) / 2))) *
      ((exp b3 - exp b1) / (2 * I * exp ((b3 + b1) / 2))) =
      ((exp b1 - exp b2) * (exp b2 - exp b3) * (exp b3 - exp b1)) / ((-8 * I) *
          (exp b1 * exp b2 * exp b3)) := by
    rw [div_mul_div_comm, div_mul_div_comm, ← f0]; congr 1
    calc (2 * I * exp ((b1 + b2) / 2)) * (2 * I * exp ((b2 + b3) / 2)) *
            (2 * I * exp ((b3 + b1) / 2))
        = 8 * I ^ 2 * I * (exp ((b1 + b2) / 2) * exp ((b2 + b3) / 2) *
              exp ((b3 + b1) / 2)) := by ring
      _ = -8 * I * (exp ((b1 + b2) / 2) * exp ((b2 + b3) / 2) *
              exp ((b3 + b1) / 2)) := by rw [I_sq]; ring
  rw [f1, inv_div]; congr 1; ring

open Complex in
open Real (pi) in
private theorem p79 {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {b1 b2 b3 : ℂ} (h1 : |b1.im| < 2 * pi / 3) (h2 : |b2.im| < 2 * pi / 3)
    (h3 : |b3.im| < 2 * pi / 3)
    (ht12 : thetaQ ↑(dualBase q) (exp (b1 - b2)) ≠ 0)
    (ht23 : thetaQ ↑(dualBase q) (exp (b2 - b3)) ≠ 0)
    (ht31 : thetaQ ↑(dualBase q) (exp (b3 - b1)) ≠ 0) :
    let p := p48 q; let B1 := exp b1; let B2 := exp b2; let B3 := exp b3
    let u1 := (q : ℂ) ^ (b1 / (2 * ↑pi * I)); let u₂ := (q : ℂ) ^ (b2 / (2 * ↑pi * I))
    let u₃ := (q : ℂ) ^ (b3 / (2 * ↑pi * I))
    (8 * I * exp (-(b1 + b2 + b3) / 2)) * (1 - (q : ℂ)) * (2 * ↑pi * I) *
      (-t6 * B1 * B2 * B3 / ((B1 - B2) * (B2 - B3) * (B3 - B1))) *
      (B1 * monomialContourRHS p u1⁻¹ u₂ u₃) =
      qSmirnovPrefactor q b1 b2 b3 * (B1 * (thetaQ ↑(dualBase q) (exp (2 * ↑pi * I / 3 + b2 - b1)) *
          thetaQ ↑(dualBase q) (exp (2 * ↑pi * I / 3 + b3 - b1))) /
          (thetaQ ↑(dualBase q) (exp (b2 - b1)) * thetaQ ↑(dualBase q) (exp (b3 - b1)))) := by
  dsimp only; set p := p48 q; have f0 : 0 < p := p49 hq0; have f1 : p < 1 := p50 hq0 hq1
  have f2 : ‖(q : ℂ)‖ < 1 := q7 hq0 hq1; have hq0c : (q : ℂ) ≠ 0 := ofReal_ne_zero.mpr hq0.ne'
  have f3 : (1 - (q : ℂ)) ≠ 0 := by
    rw [← ofReal_one, ← ofReal_sub]; exact ofReal_ne_zero.mpr (sub_pos.mpr hq1).ne'
  have f4 : qPochhammer ↑q ↑q ≠ 0 := m8 f2; have f5 : (p : ℂ) ^ 3 = (q : ℂ) := p52 hq0
  have f6 : ∀ {a b : ℂ}, thetaQ ↑(dualBase q) (exp (a - b)) ≠ 0 → exp a ≠ exp b := by
    intro a b ht he; apply ht
    have h1 : exp (a - b) = 1 := by rw [exp_sub, he, div_self (exp_ne_zero b)]
    rw [h1]; exact p0 (q7 (g8 q) (g9 hq0 hq1))
  have f7 : thetaQ ↑(dualBase q) (exp (b2 - b1)) ≠ 0 := by
    intro h0; apply ht12
    rw [show b1 - b2 = -(b2 - b1) by ring, exp_neg,
      p5 (q7 (g8 q) (g9 hq0 hq1)) (exp_ne_zero _), h0, mul_zero]
  have f8 := p78 b1 b2 b3 (f6 ht12) (f6 ht23) (f6 ht31)
  have f9 : ∀ b : ℂ, (q : ℂ) ^ (b / (2 * ↑pi * I)) ≠ 0 := fun b => by
    rw [k2 hq0]; exact exp_ne_zero _
  set u1 := (q : ℂ) ^ (b1 / (2 * ↑pi * I)); set u₂ := (q : ℂ) ^ (b2 / (2 * ↑pi * I))
  set u₃ := (q : ℂ) ^ (b3 / (2 * ↑pi * I))
  have j0 : ∀ a b : ℂ, (q : ℂ) ^ ((a - b) / (2 * ↑pi * I)) = (q : ℂ) ^ (a / (2 * ↑pi * I)) /
          (q : ℂ) ^ (b / (2 * ↑pi * I)) := fun a b => by
    rw [sub_div, sub_eq_add_neg, k4 hq0, cpow_neg, ← div_eq_mul_inv]
  have j1 : ∀ {a b : ℂ}, |a.im| < 2 * pi / 3 → |b.im| < 2 * pi / 3 → qPochhammer (↑p ^ 2 *
        ((q : ℂ) ^ (a / (2 * ↑pi * I)) / (q : ℂ) ^ (b / (2 * ↑pi * I)))) ↑q ≠ 0 := by
    intro a b ha hb; refine m4 ?_ f2
    have heq : (p : ℂ) ^ 2 * ((q : ℂ) ^ (a / (2 * ↑pi * I)) / (q : ℂ) ^ (b / (2 * ↑pi * I))) =
        (q : ℂ) ^ ((2 / 3 : ℂ) + (a - b) / (2 * ↑pi * I)) := by
      rw [k4 hq0, j0, p51 hq0 2]; push_cast; rfl
    rw [heq, k3 hq0]; refine Real.rpow_lt_one hq0.le hq1 ?_
    simp only [add_re, p55, sub_im]; have j2 : ((2 / 3 : ℂ)).re = 2 / 3 := by norm_num
    rw [j2]; have : -(2 / 3 : ℝ) < (a.im - b.im) / (2 * pi) := by
      rw [lt_div_iff₀ (mul_pos two_pos Real.pi_pos)]; linarith [(abs_lt.mp ha).1, (abs_lt.mp hb).2]
    linarith
  have j3 : (1 - (q : ℂ)) * ((p : ℂ) * qPochhammer ↑q ↑q * qPochhammer (↑p ^ 4) ↑q /
        qPochhammer (↑p ^ 2) ↑q ^ 2) =
      (q : ℂ) ^ (1 / 3 : ℂ) * (gammaQ ↑q (2 / 3) ^ 2 / gammaQ ↑q (4 / 3)) := by
    have h2 : (q : ℂ) ^ (2 / 3 : ℂ) = (p : ℂ) ^ 2 := by simpa using (p51 hq0 2).symm
    have h4 : (q : ℂ) ^ (4 / 3 : ℂ) = (p : ℂ) ^ 4 := by simpa using (p51 hq0 4).symm
    have j4 : (1 - (q : ℂ)) ^ (1 - (2 / 3 : ℂ)) * (1 - (q : ℂ)) ^ (1 - (2 / 3 : ℂ)) =
        (1 - (q : ℂ)) * (1 - (q : ℂ)) ^ (1 - (4 / 3 : ℂ)) := by
      calc (1 - (q : ℂ)) ^ (1 - (2 / 3 : ℂ)) * (1 - (q : ℂ)) ^ (1 - (2 / 3 : ℂ))
          = (1 - (q : ℂ)) ^ ((1 : ℂ) + (1 - (4 / 3 : ℂ))) := by
              rw [← cpow_add _ _ f3]; congr 1; ring
        _ = (1 - (q : ℂ)) * (1 - (q : ℂ)) ^ (1 - (4 / 3 : ℂ)) := by rw [cpow_add _ _ f3, cpow_one]
    have j5 : (1 - (q : ℂ)) ^ (1 - (4 / 3 : ℂ)) ≠ 0 := by
      rw [cpow_def_of_ne_zero f3]; exact exp_ne_zero _
    have j6 : qPochhammer (↑p ^ 2) ↑q ≠ 0 := by
      refine m4 ?_ f2
      rw [norm_pow, norm_real, Real.norm_of_nonneg f0.le]; exact pow_lt_one₀ f0.le f1 (by norm_num)
    have j7 : qPochhammer (↑p ^ 4) ↑q ≠ 0 := by
      refine m4 ?_ f2
      rw [norm_pow, norm_real, Real.norm_of_nonneg f0.le]; exact pow_lt_one₀ f0.le f1 (by norm_num)
    unfold gammaQ; rw [h2, h4, p53 hq0]; generalize (1 - (q : ℂ)) ^ (1 - (2 / 3 : ℂ)) = P2 at j4 ⊢
    generalize (1 - (q : ℂ)) ^ (1 - (4 / 3 : ℂ)) = P4 at j4 j5 ⊢; field_simp [f4, j6, j7, j5]
    linear_combination -(p : ℂ) * j4
  have j8 : ∀ {a b : ℂ}, |a.im| < 2 * pi / 3 → |b.im| < 2 * pi / 3 →
      gammaQ ↑q (2 / 3 + (a - b) / (2 * ↑pi * I)) * gammaQ ↑q (2 / 3 + (b - a) / (2 * ↑pi * I)) =
        qPochhammer ↑q ↑q ^ 2 * (1 - (q : ℂ)) ^ (2 / 3 : ℂ) / (qPochhammer (↑p ^ 2 *
              ((q : ℂ) ^ (a / (2 * ↑pi * I)) / (q : ℂ) ^ (b / (2 * ↑pi * I)))) ↑q *
            qPochhammer (↑p ^ 2 * ((q : ℂ) ^ (b / (2 * ↑pi * I)) /
                (q : ℂ) ^ (a / (2 * ↑pi * I)))) ↑q) := by
    intro a b ha hb
    have j9 : ∀ c d : ℂ, (q : ℂ) ^ ((2 / 3 : ℂ) + (c - d) / (2 * ↑pi * I)) =
          (p : ℂ) ^ 2 * ((q : ℂ) ^ (c / (2 * ↑pi * I)) /
            (q : ℂ) ^ (d / (2 * ↑pi * I))) := fun c d => by
      rw [k4 hq0, j0, p51 hq0 2]; push_cast; rfl
    have l0 : (1 - (q : ℂ)) ^ (1 - ((2 / 3 : ℂ) + (a - b) / (2 * ↑pi * I))) *
        (1 - (q : ℂ)) ^ (1 - ((2 / 3 : ℂ) + (b - a) / (2 * ↑pi * I))) =
        (1 - (q : ℂ)) ^ (2 / 3 : ℂ) := by
      rw [← cpow_add _ _ f3]; congr 1; ring
    unfold gammaQ; rw [j9 a b, j9 b a]; have hd1 := j1 ha hb; have hd2 := j1 hb ha
    calc _ = (qPochhammer ↑q ↑q ^ 2 / (qPochhammer (↑p ^ 2 * ((q : ℂ) ^ (a / (2 * ↑pi * I)) /
                  (q : ℂ) ^ (b / (2 * ↑pi * I)))) ↑q *
              qPochhammer (↑p ^ 2 * ((q : ℂ) ^ (b / (2 * ↑pi * I)) /
                  (q : ℂ) ^ (a / (2 * ↑pi * I)))) ↑q)) *
          ((1 - (q : ℂ)) ^ (1 - ((2 / 3 : ℂ) + (a - b) / (2 * ↑pi * I))) *
            (1 - (q : ℂ)) ^ (1 - ((2 / 3 : ℂ) + (b - a) / (2 * ↑pi * I)))) := by
          field_simp [hd1, hd2]
      _ = _ := by rw [l0, mul_div_right_comm]
  have l1 : (gammaQ ↑q (2 / 3 + (b1 - b2) / (2 * ↑pi * I)) *
      gammaQ ↑q (2 / 3 + (b2 - b1) / (2 * ↑pi * I)) *
      gammaQ ↑q (2 / 3 + (b2 - b3) / (2 * ↑pi * I)) *
      gammaQ ↑q (2 / 3 + (b3 - b2) / (2 * ↑pi * I)) *
      gammaQ ↑q (2 / 3 + (b3 - b1) / (2 * ↑pi * I)) *
      gammaQ ↑q (2 / 3 + (b1 - b3) / (2 * ↑pi * I))) =
      qPochhammer ↑q ↑q ^ 6 * (1 - (q : ℂ)) ^ 2 / (qPochhammer (↑p ^ 2 * (u1 / u₂)) ↑q *
          qPochhammer (↑p ^ 2 * (u₂ / u1)) ↑q *
          qPochhammer (↑p ^ 2 * (u₂ / u₃)) ↑q *
          qPochhammer (↑p ^ 2 * (u₃ / u₂)) ↑q *
          qPochhammer (↑p ^ 2 * (u₃ / u1)) ↑q *
          qPochhammer (↑p ^ 2 * (u1 / u₃)) ↑q) := by
    have l2 : ((1 - (q : ℂ)) ^ (2 / 3 : ℂ)) ^ 3 = (1 - (q : ℂ)) ^ 2 := by
      have : (1 - (q : ℂ)) ^ (2 / 3 : ℂ) =
          (1 - (q : ℂ)) ^ (1 / 3 : ℂ) * (1 - (q : ℂ)) ^ (1 / 3 : ℂ) := by
        rw [← cpow_add _ _ f3]; congr 1; ring
      have hc : ((1 - (q : ℂ)) ^ (1 / 3 : ℂ)) ^ 3 = 1 - (q : ℂ) := by
        simpa only [ofReal_sub, ofReal_one] using p56 (sub_pos.mpr hq1)
      rw [this, mul_pow, hc]; ring
    calc _ = (gammaQ ↑q (2 / 3 + (b1 - b2) / (2 * ↑pi * I)) *
            gammaQ ↑q (2 / 3 + (b2 - b1) / (2 * ↑pi * I))) *
          (gammaQ ↑q (2 / 3 + (b2 - b3) / (2 * ↑pi * I)) *
            gammaQ ↑q (2 / 3 + (b3 - b2) / (2 * ↑pi * I))) *
          (gammaQ ↑q (2 / 3 + (b3 - b1) / (2 * ↑pi * I)) *
            gammaQ ↑q (2 / 3 + (b1 - b3) / (2 * ↑pi * I))) := by
          ring
      _ = _ := by
          rw [j8 h1 h2, j8 h2 h3, j8 h3 h1]; rw [div_mul_div_comm, div_mul_div_comm]; congr 1
          · linear_combination qPochhammer ↑q ↑q ^ 6 * l2
          · ring
  have l3 : ∀ (a b : ℂ), a ≠ 0 → b ≠ 0 → qPochhammer ((p : ℂ) * (a / b)) ↑q *
        qPochhammer (↑p ^ 2 * (b / a)) ↑q =
      thetaQ ↑q ((p : ℂ) * (a / b)) / qPochhammer ↑q ↑q := by
    intro a b ha hb; unfold thetaQ
    have : (q : ℂ) / ((p : ℂ) * (a / b)) = (p : ℂ) ^ 2 * (b / a) := by
      rw [← f5]; have hpc : (p : ℂ) ≠ 0 := ofReal_ne_zero.mpr f0.ne'; field_simp [hpc, ha, hb]
    rw [this]; field_simp [f4]
  have l4 : qPochhammer (u₂ / u₃) ↑q * qPochhammer (↑q * u₃ / u₂) ↑q =
      thetaQ ↑q (u₂ / u₃) / qPochhammer ↑q ↑q := by
    unfold thetaQ; have : (q : ℂ) / (u₂ / u₃) = ↑q * u₃ / u₂ := by field_simp [f9 b2, f9 b3]
    rw [this]; field_simp [f4]
  have l5 : ∀ {b : ℂ}, thetaQ ↑(dualBase q) (exp (b - b1)) ≠ 0 → thetaQ ↑(dualBase q)
          (exp (2 * ↑pi * I / 3 + b - b1)) /
        thetaQ ↑(dualBase q) (exp (b - b1)) =
      exp (↑pi * I / 3) * (q : ℂ) ^ ((-1 / 9 : ℂ) + (b - b1) / (6 * ↑pi * I)) *
        (thetaQ ↑q ((p : ℂ) * ((q : ℂ) ^ (b / (2 * ↑pi * I)) / u1)) / thetaQ ↑q
            ((q : ℂ) ^ (b / (2 * ↑pi * I)) / u1)) := by
    intro b htb; have hm := thetaQ_modular_cube_ratio hq0 hq1 (b - b1) htb
    rw [show 2 * ↑pi * I / 3 + b - b1 = 2 * ↑pi * I / 3 + (b - b1) by ring, hm,
      k4 hq0 (1 / 3 : ℂ), p53 hq0, j0 b b1,
      mul_div_assoc]
  have l6 : thetaQ ↑q (u₂ / u1) ≠ 0 := by
    rw [← j0]; intro h0; exact f7 ((q8 hq0 hq1 _).mpr ((q9 hq0 hq1 _).mp h0))
  have l7 : thetaQ ↑q (u₃ / u1) ≠ 0 := by
    rw [← j0]; intro h0; exact ht31 ((q8 hq0 hq1 _).mpr ((q9 hq0 hq1 _).mp h0))
  have l8 : thetaQ ↑q (u1 / u₂) = -(u1 / u₂) * thetaQ ↑q (u₂ / u1) := by
    simpa [inv_div] using p5 f2 (div_ne_zero (f9 b2) (f9 b1))
  have l9 : exp (↑pi * I / 3) * exp (↑pi * I / 3) = t6 := by
    rw [← exp_add]; unfold t6; congr 1; ring
  have s0 : (q : ℂ) ^ (5 / 9 : ℂ) * (q : ℂ) ^ (-(b1 + b2 + b3) / (6 * ↑pi * I)) *
      ((q : ℂ) ^ ((-1 / 9 : ℂ) + (b2 - b1) / (6 * ↑pi * I)) *
        (q : ℂ) ^ ((-1 / 9 : ℂ) + (b3 - b1) / (6 * ↑pi * I))) *
      (u1 / u₂) =
      (q : ℂ) ^ (1 / 3 : ℂ) / u₂ := by
    have s4 : (q : ℂ) ^ (5 / 9 : ℂ) * (q : ℂ) ^ (-(b1 + b2 + b3) / (6 * ↑pi * I)) *
        ((q : ℂ) ^ ((-1 / 9 : ℂ) + (b2 - b1) / (6 * ↑pi * I)) *
          (q : ℂ) ^ ((-1 / 9 : ℂ) + (b3 - b1) / (6 * ↑pi * I))) * u1 =
        (q : ℂ) ^ (1 / 3 : ℂ) := by
      simp only [u1, ← k4 hq0]; congr 1
      have hpi : (pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero; have hI : I ≠ 0 := I_ne_zero
      field_simp [hpi, hI]; ring
    rw [mul_div_assoc', s4]
  have s5 : exp b1 * (thetaQ ↑(dualBase q) (exp (2 * ↑pi * I / 3 + b2 - b1)) *
        thetaQ ↑(dualBase q) (exp (2 * ↑pi * I / 3 + b3 - b1))) /
      (thetaQ ↑(dualBase q) (exp (b2 - b1)) * thetaQ ↑(dualBase q) (exp (b3 - b1))) =
      exp b1 * t6 * ((q : ℂ) ^ ((-1 / 9 : ℂ) + (b2 - b1) / (6 * ↑pi * I)) *
          (q : ℂ) ^ ((-1 / 9 : ℂ) + (b3 - b1) / (6 * ↑pi * I))) *
        ((thetaQ ↑q ((p : ℂ) * (u₂ / u1)) * thetaQ ↑q ((p : ℂ) * (u₃ / u1))) /
          (thetaQ ↑q (u₂ / u1) * thetaQ ↑q (u₃ / u1))) := by
    calc _ = exp b1 * (thetaQ ↑(dualBase q) (exp (2 * ↑pi * I / 3 + b2 - b1)) /
            thetaQ ↑(dualBase q) (exp (b2 - b1))) *
          (thetaQ ↑(dualBase q) (exp (2 * ↑pi * I / 3 + b3 - b1)) /
            thetaQ ↑(dualBase q) (exp (b3 - b1))) := by ring
      _ = _ := by rw [l5 f7, l5 ht31, ← l9]; ring
  have s6 : (1 - (q : ℂ)) * monomialContourRHS p u1⁻¹ u₂ u₃ = ((q : ℂ) ^ (1 / 3 : ℂ) / u₂) *
        (gammaQ ↑q (2 / 3) ^ 2 / gammaQ ↑q (4 / 3)) *
        (thetaQ ↑q (u₂ / u₃) * thetaQ ↑q ((p : ℂ) * (u₂ / u1)) *
          thetaQ ↑q ((p : ℂ) * (u₃ / u1)) / qPochhammer ↑q ↑q ^ 3) /
        (qPochhammer (↑p ^ 2 * (u1 / u₂)) ↑q * qPochhammer (↑p ^ 2 * (u₂ / u1)) ↑q *
          qPochhammer (↑p ^ 2 * (u₂ / u₃)) ↑q *
          qPochhammer (↑p ^ 2 * (u₃ / u₂)) ↑q *
          qPochhammer (↑p ^ 2 * (u₃ / u1)) ↑q *
          qPochhammer (↑p ^ 2 * (u1 / u₃)) ↑q) := by
    unfold monomialContourRHS; simp only [f5, ← div_eq_mul_inv, mul_div_assoc]; have s7 := j1 h1 h2
    have s8 := j1 h1 h3; have hd21 := j1 h2 h1; have hd31 := j1 h3 h1; have hd23 := j1 h2 h3
    have hd32 := j1 h3 h2; have s9 := l3 u₂ u1 (f9 b2) (f9 b1); have u0 := l3 u₃ u1 (f9 b3) (f9 b1)
    have u3 : ∀ (q1 G1 G2 G3 T1 T2 T3 N2 N3 D12 D21 D23 D32 D31 D13 : ℂ), D12 ≠ 0 → D13 ≠ 0 →
        q1 * (G1 * (G2 / G3) * (T1 * (T2 / T3)) * (N2 * (N3 / (D21 * D31 * D23 * D32)))) =
          (q1 * (G1 * G2 / G3)) * (T1 * T2 / T3) * ((N2 * D12) * (N3 * D13)) /
            (D12 * D21 * D23 * D32 * D31 * D13) := by
      intro q1 G1 G2 G3 T1 T2 T3 N2 N3 D12 D21 D23 D32 D31 D13 h12' h13'
      rw [show (q1 * (G1 * G2 / G3)) * (T1 * T2 / T3) * ((N2 * D12) * (N3 * D13)) /
          (D12 * D21 * D23 * D32 * D31 * D13) =
        (D12 / D12) * (D13 / D13) * (q1 * (G1 * (G2 / G3) * (T1 * (T2 / T3)) *
            (N2 * (N3 / (D21 * D31 * D23 * D32))))) by
          simp only [div_eq_mul_inv, mul_inv_rev]; ring,
        div_self h12', div_self h13', one_mul, one_mul]
    have u4 : (q : ℂ) * (u₃ / u₂) = ↑q * u₃ / u₂ := (mul_div_assoc _ _ _).symm
    have u5 : ∀ (k : ℕ) (a b : ℂ), (p : ℂ) ^ k * (a / b) = (p : ℂ) ^ k * a / b :=
      fun _ _ _ => (mul_div_assoc _ _ _).symm
    have u6 : ∀ (a b : ℂ), (p : ℂ) * (a / b) = ↑p * a / b := fun _ _ => (mul_div_assoc _ _ _).symm
    simp only [u4, u5, u6] at s7 s8 s9 u0 l4 ⊢
    rw [u3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ s7 s8, j3, l4, s9, u0]
    have hfin : ∀ (q3 g2 g4 t23 qp u2' n2 n3 DD : ℂ),
        q3 * (g2 / g4) * (t23 / qp / u2') * (n2 / qp * (n3 / qp)) / DD =
          q3 / u2' * (g2 / g4) * (t23 * n2 * (n3 / qp ^ 3 / DD)) :=
      fun _ _ _ _ _ _ _ _ _ => by simp only [div_eq_mul_inv, mul_inv_rev, pow_three]; ring
    dsimp only [u1, u₂, u₃] at u5 ⊢; simp only [← u5]; exact hfin _ _ _ _ _ _ _ _ _
  rw [s5]; unfold qSmirnovPrefactor; rw [l1, j0 b1 b2, j0 b2 b3, j0 b3 b1, l8]
  set D6 := qPochhammer (↑p ^ 2 * (u1 / u₂)) ↑q * qPochhammer (↑p ^ 2 * (u₂ / u1)) ↑q *
    qPochhammer (↑p ^ 2 * (u₂ / u₃)) ↑q *
    qPochhammer (↑p ^ 2 * (u₃ / u₂)) ↑q *
    qPochhammer (↑p ^ 2 * (u₃ / u1)) ↑q *
    qPochhammer (↑p ^ 2 * (u1 / u₃)) ↑q
  set S3 := sin ((b1 - b2) / (2 * I)) * sin ((b2 - b3) / (2 * I)) * sin ((b3 - b1) / (2 * I))
  have u8 : (8 * I * exp (-(b1 + b2 + b3) / 2)) * (1 - (q : ℂ)) * (2 * ↑pi * I) *
      (-t6 * exp b1 * exp b2 * exp b3 / ((exp b1 - exp b2) * (exp b2 - exp b3) *
          (exp b3 - exp b1))) *
      (exp b1 * monomialContourRHS p u1⁻¹ u₂ u₃) =
      (8 * I * (-(exp b1 * exp b2 * exp b3)) / ((exp b1 - exp b2) * (exp b2 - exp b3) *
          (exp b3 - exp b1))) *
      (2 * ↑pi * I) * exp (-(b1 + b2 + b3) / 2) *
      t6 * exp b1 * ((1 - (q : ℂ)) * monomialContourRHS p u1⁻¹ u₂ u₃) := by
    ring
  rw [u8, f8, s6]; set Gc := gammaQ ↑q (2 / 3) ^ 2 / gammaQ ↑q (4 / 3)
  set T3 := thetaQ ↑q (u₂ / u₃) * thetaQ ↑q ((p : ℂ) * (u₂ / u1)) * thetaQ ↑q ((p : ℂ) * (u₃ / u1))
  have u9 : (-2 * ↑pi * I / qPochhammer ↑q ↑q ^ 9) *
      Gc * ((q : ℂ) ^ (5 / 9 : ℂ) / (1 - (q : ℂ)) ^ 2) *
      exp (-(b1 + b2 + b3) / 2) *
      (q : ℂ) ^ (-(b1 + b2 + b3) / (6 * ↑pi * I)) *
      (qPochhammer ↑q ↑q ^ 6 * (1 - (q : ℂ)) ^ 2 / D6) *
      ((-(u1 / u₂) * thetaQ ↑q (u₂ / u1) / sin ((b1 - b2) / (2 * I))) *
        (thetaQ ↑q (u₂ / u₃) / sin ((b2 - b3) / (2 * I))) *
        (thetaQ ↑q (u₃ / u1) / sin ((b3 - b1) / (2 * I)))) *
      (exp b1 * t6 * ((q : ℂ) ^ ((-1 / 9 : ℂ) + (b2 - b1) / (6 * ↑pi * I)) *
          (q : ℂ) ^ ((-1 / 9 : ℂ) + (b3 - b1) / (6 * ↑pi * I))) *
        (thetaQ ↑q ((p : ℂ) * (u₂ / u1)) * thetaQ ↑q ((p : ℂ) * (u₃ / u1)) /
          (thetaQ ↑q (u₂ / u1) * thetaQ ↑q (u₃ / u1)))) =
      ((q : ℂ) ^ (5 / 9 : ℂ) * (q : ℂ) ^ (-(b1 + b2 + b3) / (6 * ↑pi * I)) *
        ((q : ℂ) ^ ((-1 / 9 : ℂ) + (b2 - b1) / (6 * ↑pi * I)) *
          (q : ℂ) ^ ((-1 / 9 : ℂ) + (b3 - b1) / (6 * ↑pi * I))) *
        (u1 / u₂)) *
      (S3⁻¹ * (2 * ↑pi * I) * exp (-(b1 + b2 + b3) / 2) * t6 * exp b1 * Gc *
        (T3 / qPochhammer ↑q ↑q ^ 3) / D6) := by
    have v0 : ∀ (P Q6 Q3 K5 R2 E0 Qs DD U12 A21 A23 A31 s1 s2 s3 E1 Om Qp N2 N3 G : ℂ),
        Q6 ≠ 0 → R2 ≠ 0 → A21 ≠ 0 → A31 ≠ 0 →
        (-P / (Q6 * Q3)) * G * (K5 / R2) * E0 * Qs * (Q6 * R2 / DD) *
          ((-U12 * A21 / s1) * (A23 / s2) * (A31 / s3)) *
          (E1 * Om * Qp * (N2 * N3 / (A21 * A31))) =
        (K5 * Qs * Qp * U12) * ((s1 * s2 * s3)⁻¹ * P * E0 * Om * E1 * G *
            (A23 * N2 * N3 / Q3) / DD) := by
      intro P Q6 Q3 K5 R2 E0 Qs DD U12 A21 A23 A31 s1 s2 s3 E1 Om Qp N2 N3 G hQ6 hR2 hA21 hA31
      calc (-P / (Q6 * Q3)) * G * (K5 / R2) * E0 * Qs * (Q6 * R2 / DD) *
            ((-U12 * A21 / s1) * (A23 / s2) * (A31 / s3)) *
            (E1 * Om * Qp * (N2 * N3 / (A21 * A31)))
          = (Q6 / Q6) * (R2 / R2) * (A21 / A21) * (A31 / A31) *
            ((K5 * Qs * Qp * U12) * ((s1 * s2 * s3)⁻¹ * P * E0 * Om * E1 * G *
              (A23 * N2 * N3 / Q3) / DD)) := by
            simp only [div_eq_mul_inv, mul_inv_rev]; ring
        _ = _ := by rw [div_self hQ6, div_self hR2, div_self hA21, div_self hA31]; ring
    have hq9 : qPochhammer ↑q ↑q ^ 9 = qPochhammer ↑q ↑q ^ 6 * qPochhammer ↑q ↑q ^ 3 := by ring
    have hmp : -2 * ↑pi * I = -(2 * ↑pi * I) := by ring
    dsimp only [S3, T3]; rw [hq9, hmp]
    exact v0 (2 * ↑pi * I) (qPochhammer ↑q ↑q ^ 6) (qPochhammer ↑q ↑q ^ 3)
      ((q : ℂ) ^ (5 / 9 : ℂ)) ((1 - (q : ℂ)) ^ 2) (exp (-(b1 + b2 + b3) / 2))
      ((q : ℂ) ^ (-(b1 + b2 + b3) / (6 * ↑pi * I))) D6 (u1 / u₂)
      (thetaQ ↑q (u₂ / u1)) (thetaQ ↑q (u₂ / u₃)) (thetaQ ↑q (u₃ / u1))
      (sin ((b1 - b2) / (2 * I))) (sin ((b2 - b3) / (2 * I)))
      (sin ((b3 - b1) / (2 * I))) (exp b1) t6
      ((q : ℂ) ^ ((-1 / 9 : ℂ) + (b2 - b1) / (6 * ↑pi * I)) *
        (q : ℂ) ^ ((-1 / 9 : ℂ) + (b3 - b1) / (6 * ↑pi * I)))
      (thetaQ ↑q ((p : ℂ) * (u₂ / u1))) (thetaQ ↑q ((p : ℂ) * (u₃ / u1))) Gc
      (pow_ne_zero 6 f4) (pow_ne_zero 2 f3) l6 l7
  rw [u9, s0]; ring

open Complex Metric in
open Real (pi pi_pos) in
private theorem p80 {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (r1 r2 r3 : ℝ)
    (ht12 : thetaQ ↑(dualBase q) (exp ((r1 : ℂ) - (r2 : ℂ))) ≠ 0)
    (ht23 : thetaQ ↑(dualBase q) (exp ((r2 : ℂ) - (r3 : ℂ))) ≠ 0)
    (ht31 : thetaQ ↑(dualBase q) (exp ((r3 : ℂ) - (r1 : ℂ))) ≠ 0) :
    (∫ x : ℝ, qSmirnovIntegrand q (r1 : ℂ) (r2 : ℂ) (r3 : ℂ) (x : ℂ)) =
      qSmirnovPrefactor q (r1 : ℂ) (r2 : ℂ) (r3 : ℂ) *
        fClosedForm (dualBase q) (r1 : ℂ) (r2 : ℂ) (r3 : ℂ) := by
  set b1 : ℂ := (r1 : ℂ); set b2 : ℂ := (r2 : ℂ); set b3 : ℂ := (r3 : ℂ); have f0 : 0 < pi := pi_pos
  have f1 : ∀ r : ℝ, |(r : ℂ).im| < 2 * pi / 3 := fun r => by
    rw [ofReal_im, abs_zero]; positivity
  have h1 : |b1.im| < 2 * pi / 3 := f1 r1; have h2 : |b2.im| < 2 * pi / 3 := f1 r2
  have h3 : |b3.im| < 2 * pi / 3 := f1 r3; set T : ℝ := g3 q; have hT : 0 < T := g6 hq0 hq1
  set p : ℝ := p48 q; have f2 : 0 < p := p49 hq0; have f3 : p < 1 := p50 hq0 hq1
  have hp3 : (p : ℂ) ^ 3 = (q : ℂ) := p52 hq0
  have f4 : ∀ {a b : ℂ}, thetaQ ↑(dualBase q) (exp (a - b)) ≠ 0 →
      exp a ≠ exp b := fun ht he => ht (by
    rw [exp_sub, he, div_self (exp_ne_zero _)]
    exact p0 (q7 (g8 q) (g9 hq0 hq1)))
  set R : ℝ := max |r1| (max |r2| |r3|)
  obtain ⟨C, hC0, hC⟩ := p67 hq0 hq1 (M := 0) (R := R)
    le_rfl (by positivity) (le_trans (abs_nonneg r1) (le_max_left _ _))
  have f5 := p73 (p68 hq0 hq1 h1 h2 h3)
    hC0 hT fun x => hC b1 b2 b3 (by simp [b1]) (by simp [b2]) (by simp [b3])
      (by rw [ofReal_re]; exact le_max_left |r1| (max |r2| |r3|))
      (by rw [ofReal_re]; exact (le_max_left |r2| |r3|).trans (le_max_right |r1| _))
      (by rw [ofReal_re]; exact (le_max_right |r2| |r3|).trans (le_max_right |r1| _)) x
  set B1 := exp b1; set B2 := exp b2; set B3 := exp b3
  set c1 := t6 * B1 * B2 * B3 / ((B1 - B2) * (B1 - B3))
  set c2 := t6 * B1 * B2 * B3 / ((B2 - B3) * (B2 - B1))
  set c3 := t6 * B1 * B2 * B3 / ((B3 - B1) * (B3 - B2)); have f6 : c1 + c2 + c3 = 0 := by
    have hs12 : B1 - B2 ≠ 0 := sub_ne_zero.mpr (f4 ht12)
    have hs23 : B2 - B3 ≠ 0 := sub_ne_zero.mpr (f4 ht23)
    have hs31 : B3 - B1 ≠ 0 := sub_ne_zero.mpr (f4 ht31); simp only [c1, c2, c3]
    rw [show B1 - B3 = -(B3 - B1) by ring, show B2 - B1 = -(B1 - B2) by ring,
      show B3 - B2 = -(B2 - B3) by ring]
    field_simp [hs12, hs23, hs31]; ring
  set u1 := (q : ℂ) ^ (b1 / (2 * ↑pi * I)); set u₂ := (q : ℂ) ^ (b2 / (2 * ↑pi * I))
  set u₃ := (q : ℂ) ^ (b3 / (2 * ↑pi * I))
  have f7 : ∀ r : ℝ, ‖(q : ℂ) ^ ((r : ℂ) / (2 * ↑pi * I))‖ = 1 := fun r => by
    rw [k3 hq0, p55, ofReal_im, zero_div, Real.rpow_zero]
  have f8 : ‖u1‖ = 1 := f7 r1; have f9 : ‖u₂‖ = 1 := f7 r2; have j0 : ‖u₃‖ = 1 := f7 r3
  have j1 : ∀ x : ℝ, (q : ℂ) ^ ((x : ℂ) / (2 * ↑pi * I)) =
        exp (2 * ↑pi * I * ((x : ℂ) / (T : ℂ))) := by
    intro x; rw [k2 hq0]; congr 1; simp only [T, g3]
    have j2 : (Real.log q : ℂ) = -(Real.log (1 / q) : ℂ) := by
      push_cast [one_div, Real.log_inv]; ring
    have hLc : (Real.log q⁻¹ : ℂ) ≠ 0 := by
      rw [← one_div]; exact ofReal_ne_zero.mpr (g5 hq0 hq1).ne'
    have hpc : (pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr f0.ne'; have hI : I ≠ 0 := I_ne_zero
    rw [j2]; push_cast; rw [one_div] at *
    field_simp [hLc, hpc, hI]; ring_nf; simp only [I_sq]; ring
  have j3 : ∀ (x : ℝ) {b : ℂ}, |b.im| < 2 * pi / 3 → zetaQ ↑(dualBase q)
          (exp (4 * ↑pi * I / 3 + (x : ℂ) - b)) =
        -(1 / 2 : ℂ) - (4 * ↑pi * I / 3 + (x : ℂ) - b - ↑pi * I) / (T : ℂ) +
          (2 * ↑pi * I / (T : ℂ)) * zetaQ ↑q ((p : ℂ) ^ 2 *
              exp (2 * ↑pi * I * ((x : ℂ) / (T : ℂ))) /
              (q : ℂ) ^ (b / (2 * ↑pi * I))) := by
    intro x b hb; set v := 4 * ↑pi * I / 3 + (x : ℂ) - b
    have htv : thetaQ ↑(dualBase q) (exp v) ≠ 0 := fun h0 => by
      have h1 : 1 - t6 ^ 2 * exp ((x : ℂ) - b) ≠ 0 := p64 hb x
      obtain ⟨m, n, hmn⟩ := (q8 hq0 hq1 v).mp h0
      have j4 : 4 * pi / 3 - b.im = (n : ℝ) * (2 * pi) := by
        have h0' := congr_arg Complex.im hmn; dsimp only [v] at h0'
        rw [show 4 * ↑pi * I / 3 = ((4 * pi / 3 : ℝ) : ℂ) * I by
              push_cast; ring,
          show (n : ℂ) * (2 * ↑pi * I) = (((n : ℝ) * (2 * pi) : ℝ) : ℂ) * I by push_cast; ring,
          show (m : ℂ) * (g3 q : ℂ) = (((m : ℝ) * g3 q : ℝ) : ℂ) by
              push_cast; rfl] at h0'
        simpa only [v, add_im, sub_im, mul_I_im, ofReal_re, ofReal_im, add_zero, zero_add] using h0'
      have hn1 : (n : ℝ) < 1 := lt_of_mul_lt_mul_right (show (n : ℝ) * (2 * pi) < 1 * (2 * pi) by
          linarith [(abs_lt.mp hb).1, pi_pos]) (mul_pos two_pos pi_pos).le
      have hn0 : (0 : ℝ) < (n : ℝ) := lt_of_mul_lt_mul_right
        (show 0 * (2 * pi) < (n : ℝ) * (2 * pi) by
          linarith [(abs_lt.mp hb).2, pi_pos]) (mul_pos two_pos pi_pos).le
      have hni1 : n < 1 := by exact_mod_cast hn1
      have hni0 : 0 < n := by exact_mod_cast hn0
      omega
    have hm := zetaQ_modular_transform hq0 hq1 v htv
    have hTc : (4 * (pi : ℂ) ^ 2 / (Real.log (1 / q) : ℂ)) = (T : ℂ) := by
      simp only [T, g3]; push_cast; rfl
    have hqv : (q : ℂ) ^ (v / (2 * ↑pi * I)) = (p : ℂ) ^ 2 *
          exp (2 * ↑pi * I * ((x : ℂ) / (T : ℂ))) /
          (q : ℂ) ^ (b / (2 * ↑pi * I)) := by
      have hsp : v / (2 * ↑pi * I) = (2 / 3 : ℂ) + (x : ℂ) / (2 * ↑pi * I) +
            (-(b / (2 * ↑pi * I))) := by
        simp only [v]; have hpc : (pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr f0.ne'
        have hI : I ≠ 0 := I_ne_zero; field_simp [hpc, hI]; ring
      rw [hsp, k4 hq0, k4 hq0, cpow_neg, j1 x, ← div_eq_mul_inv]
      have hp2 : (q : ℂ) ^ (2 / 3 : ℂ) = (p : ℂ) ^ 2 := by simpa using (p51 hq0 2).symm
      rw [hp2]
    rw [hTc, hqv] at hm; linear_combination -hm
  set kerZ : ℂ → ℂ := fun z => p20 p (u1⁻¹ * z) * p20 p (u₂⁻¹ * z) * p20 p (u₃⁻¹ * z) *
      (u1⁻¹ + u₂⁻¹ + u₃⁻¹ - ((p : ℂ)⁻¹ + 1 + (p : ℂ)) / z)
  have j5 : ∀ x : ℝ, p60 q b1 b2 b3 (x : ℂ) = (1 - (q : ℂ)) *
        kerZ (exp (2 * ↑pi * I * ((x : ℂ) / (T : ℂ)))) := by
    intro x; unfold p60; simp only [kerZ, p, u1, u₂, u₃, j1 x, neg_div, cpow_neg]; ring
  set pref0 : ℂ := 8 * I * exp (-(b1 + b2 + b3) / 2) * (1 - (q : ℂ))
  set j6 : ℂ → ℂ := fun z => pref0 * kerZ z * ((c1 * b1 + c2 * b2 + c3 * b3) / (T : ℂ) +
        (2 * ↑pi * I / (T : ℂ)) * (c1 * zetaQ ↑q (↑p ^ 2 * z / u1) +
            c2 * zetaQ ↑q (↑p ^ 2 * z / u₂) +
            c3 * zetaQ ↑q (↑p ^ 2 * z / u₃)))
  have htsum_pt : ∀ x : ℝ, (∑' n : ℤ, qSmirnovIntegrand q b1 b2 b3 ((x + (n : ℝ) * T : ℝ) : ℂ)) =
        j6 (exp (2 * ↑pi * I * ((x : ℂ) / (T : ℂ)))) := by
    intro x
    have j7 : (fun n : ℤ => qSmirnovIntegrand q b1 b2 b3 ((x + (n : ℝ) * T : ℝ) : ℂ)) =
        fun n : ℤ => (8 * I * exp (-(b1 + b2 + b3) / 2) * p60 q b1 b2 b3 (x : ℂ)) *
          (exp ((x : ℂ) + (n : ℂ) * (T : ℂ)) /
            ((1 - t6 ^ 2 * exp ((x : ℂ) + (n : ℂ) * (T : ℂ) - b1)) *
              (1 - t6 ^ 2 * exp ((x : ℂ) + (n : ℂ) * (T : ℂ) - b2)) *
              (1 - t6 ^ 2 * exp ((x : ℂ) + (n : ℂ) * (T : ℂ) - b3)))) := by
      ext n; push_cast; rw [p62 hq0 hq1, p61 hq0 hq1 b1 b2 b3 (x : ℂ) n]
    rw [j7, tsum_mul_left, p75 hq0 hq1 h1 h2 h3 (f4 ht12) (f4 ht23) (f4 ht31) x,
      j5 x, j3 x h1, j3 x h2, j3 x h3]
    set z := exp (2 * ↑pi * I * ((x : ℂ) / (T : ℂ)))
    have hTc : (T : ℂ) ≠ 0 := ofReal_ne_zero.mpr hT.ne'
    have j8 : c1 * (-(1 / 2 : ℂ) - (4 * ↑pi * I / 3 + (x : ℂ) - b1 - ↑pi * I) / (T : ℂ)) +
        c2 * (-(1 / 2 : ℂ) - (4 * ↑pi * I / 3 + (x : ℂ) - b2 - ↑pi * I) / (T : ℂ)) +
        c3 * (-(1 / 2 : ℂ) - (4 * ↑pi * I / 3 + (x : ℂ) - b3 - ↑pi * I) / (T : ℂ)) =
        (c1 * b1 + c2 * b2 + c3 * b3) / (T : ℂ) := by
      linear_combination (-(1 / 2 : ℂ) - (4 * ↑pi * I / 3 + (x : ℂ) - ↑pi * I) / (T : ℂ)) * f6
    simp only [j6, pref0, u1, u₂, u₃]
    linear_combination (8 * I * exp (-(b1 + b2 + b3) / 2) * ((1 - (q : ℂ)) * kerZ z)) * j8
  rw [f5, show (∫ x in (0 : ℝ)..T,
      ∑' n : ℤ, qSmirnovIntegrand q b1 b2 b3 ((x + (n : ℝ) * T : ℝ) : ℂ)) =
      ∫ x in (0 : ℝ)..T, j6 (exp (2 * ↑pi * I * ((x : ℂ) / (T : ℂ)))) from
      intervalIntegral.integral_congr fun x _ => htsum_pt x,
    p76 hT j6]
  have j9 : ContinuousOn (fun z : ℂ => kerZ z / z) (sphere (0 : ℂ) 1) := by
    have hf : ∀ {u : ℂ}, ‖u‖ = 1 → ContinuousOn (fun z : ℂ => p20 p (u⁻¹ *
      z)) (sphere (0 : ℂ) 1) := by
      intro u hu
      refine (p22 f2 f3).continuousOn.comp (continuousOn_const.mul continuousOn_id) fun z hz => ?_
      change ‖u⁻¹ * z‖ < p⁻¹; have hzn : ‖z‖ = 1 := by simpa [mem_sphere, dist_zero_right] using hz
      rw [norm_mul, norm_inv, hu, inv_one, hzn, mul_one]; exact (one_lt_inv₀ f2).mpr f3
    have l0 : ∀ z ∈ sphere (0 : ℂ) 1, z ≠ 0 := fun z hz h0 => by
      rw [mem_sphere, h0, dist_self] at hz; norm_num at hz
    exact ((((hf f8).mul (hf f9)).mul (hf j0)).mul
      (continuousOn_const.sub (continuousOn_const.div continuousOn_id l0))).div
      continuousOn_id l0
  have l1 : ∀ {u : ℂ}, ‖u‖ = 1 →
      CircleIntegrable (fun z : ℂ => kerZ z * zetaQ ↑q (↑p ^ 2 * z / u) / z) 0 1 := by
    intro u hu
    have l2 : ContinuousOn (fun z : ℂ => zetaQ ↑q (↑p ^ 2 * z / u)) (sphere (0 : ℂ) 1) := by
      refine (p16 (q := q) hq0 hq1).continuousOn.comp
        ((continuousOn_const.mul continuousOn_id).div_const u) fun z hz => ?_
      have hzn : ‖z‖ = 1 := by simpa [mem_sphere, dist_zero_right] using hz
      change q < ‖↑p ^ 2 * z / u‖ ∧ ‖↑p ^ 2 * z / u‖ < 1; have hnm : ‖↑p ^ 2 * z / u‖ = p ^ 2 := by
        rw [norm_div, norm_mul, norm_pow, norm_real, Real.norm_of_nonneg f2.le,
          hzn, hu, mul_one, div_one]
      have hqp : q = p ^ 3 := by exact_mod_cast (p52 hq0).symm
      rw [hnm, hqp]
      exact ⟨pow_lt_pow_right_of_lt_one₀ f2 f3 (by norm_num),
        pow_lt_one₀ f2.le f3 (by norm_num)⟩
    exact ((j9.mul l2).circleIntegrable zero_le_one).congr fun z _ => by
      simp only [Pi.mul_apply, div_mul_eq_mul_div]
  have l3 : (∮ z in C(0, 1), kerZ z / z) = 0 := p26 f2 f3 zero_lt_one
      (by simp [f8, f3]) (by simp [f9, f3]) (by simp [j0, f3])
  set J : ℂ → ℂ := fun u => ∮ z in C(0, 1), kerZ z * zetaQ ↑q (↑p ^ 2 * z / u) / z
  have l4 : CircleIntegrable
      (fun z : ℂ => (pref0 * ((c1 * b1 + c2 * b2 + c3 * b3) / (T : ℂ))) * (kerZ z / z))
      0 1 := (j9.circleIntegrable zero_le_one).const_mul _
  have l5 : CircleIntegrable (fun z : ℂ => c1 * (kerZ z * zetaQ ↑q (↑p ^ 2 * z / u1) / z)) 0 1 :=
    (l1 f8).const_mul c1
  have l6 : CircleIntegrable (fun z : ℂ => c2 * (kerZ z * zetaQ ↑q (↑p ^ 2 * z / u₂) / z)) 0 1 :=
    (l1 f9).const_mul c2
  have l7 : CircleIntegrable (fun z : ℂ => c3 * (kerZ z * zetaQ ↑q (↑p ^ 2 * z / u₃) / z)) 0 1 :=
    (l1 j0).const_mul c3
  have l8 : ((T : ℂ) / (2 * ↑pi * I)) * (∮ z in C(0, 1), j6 z / z) =
      pref0 * (c1 * J u1 + c2 * J u₂ + c3 * J u₃) := by
    have l9 : (∮ z in C(0, 1), j6 z / z) = (∮ z in C(0, 1),
          (pref0 * ((c1 * b1 + c2 * b2 + c3 * b3) / (T : ℂ))) * (kerZ z / z)) +
        (∮ z in C(0, 1), (pref0 * (2 * ↑pi * I / (T : ℂ))) *
            (c1 * (kerZ z * zetaQ ↑q (↑p ^ 2 * z / u1) / z) +
              c2 * (kerZ z * zetaQ ↑q (↑p ^ 2 * z / u₂) / z) +
              c3 * (kerZ z * zetaQ ↑q (↑p ^ 2 * z / u₃) / z))) := by
      have hci12 : CircleIntegrable (fun z : ℂ => c1 * (kerZ z * zetaQ ↑q (↑p ^ 2 * z / u1) / z) +
            c2 * (kerZ z * zetaQ ↑q (↑p ^ 2 * z / u₂) / z)) 0 1 := l5.add l6
      have s0 : CircleIntegrable (fun z : ℂ => c1 * (kerZ z * zetaQ ↑q (↑p ^ 2 * z / u1) / z) +
            c2 * (kerZ z * zetaQ ↑q (↑p ^ 2 * z / u₂) / z) +
            c3 * (kerZ z * zetaQ ↑q (↑p ^ 2 * z / u₃) / z)) 0 1 := hci12.add l7
      have s1 : CircleIntegrable (fun z : ℂ => (pref0 * (2 * ↑pi * I / (T : ℂ))) *
            (c1 * (kerZ z * zetaQ ↑q (↑p ^ 2 * z / u1) / z) +
              c2 * (kerZ z * zetaQ ↑q (↑p ^ 2 * z / u₂) / z) +
              c3 * (kerZ z * zetaQ ↑q (↑p ^ 2 * z / u₃) / z))) 0 1 :=
        s0.const_mul _
      rw [← circleIntegral.integral_add l4 s1]
      refine circleIntegral.integral_congr zero_le_one fun z _ => ?_
      simp only [j6]; ring
    have hci12 : CircleIntegrable (fun z : ℂ => c1 * (kerZ z * zetaQ ↑q (↑p ^ 2 * z / u1) / z) +
          c2 * (kerZ z * zetaQ ↑q (↑p ^ 2 * z / u₂) / z)) 0 1 := l5.add l6
    rw [l9, circleIntegral.integral_const_mul, l3, mul_zero, zero_add,
      circleIntegral.integral_const_mul, circleIntegral.integral_add hci12 l7,
      circleIntegral.integral_add l5 l6, circleIntegral.integral_const_mul,
      circleIntegral.integral_const_mul, circleIntegral.integral_const_mul]
    have hTc : (T : ℂ) ≠ 0 := ofReal_ne_zero.mpr hT.ne'; have s2 : (2 * ↑pi * I) ≠ 0 := w3
    simp only [J]; field_simp [hTc, s2]
  rw [l8]
  have s3 : ∀ (a b c : ℂ), ‖a‖ = 1 → ‖b‖ = 1 → ‖c‖ = 1 → (∀ z : ℂ, kerZ z =
        p20 p (a⁻¹ * z) * p20 p (b⁻¹ * z) * p20 p (c⁻¹ * z) *
          (a⁻¹ + b⁻¹ + c⁻¹ - ((p : ℂ)⁻¹ + 1 + (p : ℂ)) / z)) →
      J c - J b = (2 * ↑pi * I) * monomialContourRHS p a⁻¹ b c := by
    intro a b c ha hb hc hkeq
    have hm := monomial_contour_integral f2 f3 (x := a⁻¹) (u₂ := b) (u₃ := c)
      (by rw [norm_inv, ha, inv_one]; exact (one_lt_inv₀ f2).mpr f3) hb hc
    rw [← hm]; unfold monomialContourIntegral; rw [← mul_assoc, mul_inv_cancel₀ w3, one_mul]
    simp only [J, ← circleIntegral.integral_sub (l1 hc) (l1 hb)]
    refine circleIntegral.integral_congr zero_le_one fun z _ => ?_
    rw [hkeq z]; unfold p20; simp only [hp3, div_eq_mul_inv]; ring_nf
  have s4 := s3 u1 u₂ u₃ f8 f9 j0 fun z => rfl
  have s5 := s3 u₂ u₃ u1 f9 j0 f8 fun z => by simp only [kerZ]; ring
  have s6 := s3 u₃ u1 u₂ j0 f8 f9 fun z => by simp only [kerZ]; ring
  set W : ℂ := -t6 * B1 * B2 * B3 / ((B1 - B2) * (B2 - B3) * (B3 - B1))
  have s7 : c1 * J u1 + c2 * J u₂ + c3 * J u₃ =
      W * (B1 * (J u₃ - J u₂) + B2 * (J u1 - J u₃) + B3 * (J u₂ - J u1)) := by
    have hs12 : B1 - B2 ≠ 0 := sub_ne_zero.mpr (f4 ht12)
    have hs23 : B2 - B3 ≠ 0 := sub_ne_zero.mpr (f4 ht23)
    have hs31 : B3 - B1 ≠ 0 := sub_ne_zero.mpr (f4 ht31); simp only [c1, c2, c3, W]
    rw [show B1 - B3 = -(B3 - B1) by ring, show B2 - B1 = -(B1 - B2) by ring,
      show B3 - B2 = -(B2 - B3) by ring]
    field_simp [hs12, hs23, hs31]; ring
  have s8 : qSmirnovPrefactor q b2 b3 b1 = qSmirnovPrefactor q b1 b2 b3 ∧
      qSmirnovPrefactor q b3 b1 b2 = qSmirnovPrefactor q b1 b2 b3 := by
    unfold qSmirnovPrefactor
    have h3 : ∀ (x y z : ℂ), -(y + z + x) = -(x + y + z) ∧
        (gammaQ ↑q (2 / 3 + (y - z) / (2 * ↑pi * I)) * gammaQ ↑q (2 / 3 + (z - y) / (2 * ↑pi * I)) *
          gammaQ ↑q (2 / 3 + (z - x) / (2 * ↑pi * I)) *
          gammaQ ↑q (2 / 3 + (x - z) / (2 * ↑pi * I)) *
          gammaQ ↑q (2 / 3 + (x - y) / (2 * ↑pi * I)) *
          gammaQ ↑q (2 / 3 + (y - x) / (2 * ↑pi * I))) =
        (gammaQ ↑q (2 / 3 + (x - y) / (2 * ↑pi * I)) * gammaQ ↑q (2 / 3 + (y - x) / (2 * ↑pi * I)) *
          gammaQ ↑q (2 / 3 + (y - z) / (2 * ↑pi * I)) *
          gammaQ ↑q (2 / 3 + (z - y) / (2 * ↑pi * I)) *
          gammaQ ↑q (2 / 3 + (z - x) / (2 * ↑pi * I)) *
          gammaQ ↑q (2 / 3 + (x - z) / (2 * ↑pi * I))) :=
      fun _ _ _ => ⟨by ring, by ring⟩
    refine ⟨?_, ?_⟩
    · rw [(h3 b1 b2 b3).1, (h3 b1 b2 b3).2]; ring
    · rw [← (h3 b3 b1 b2).1, ← (h3 b3 b1 b2).2]; ring
  have s9 : -t6 * B2 * B3 * B1 / ((B2 - B3) * (B3 - B1) * (B1 - B2)) = W ∧
      -t6 * B3 * B1 * B2 / ((B3 - B1) * (B1 - B2) * (B2 - B3)) = W := by
    exact ⟨by dsimp only [W]; rw [show -t6 * B2 * B3 * B1 = -t6 * B1 * B2 * B3 by
        ring, show (B2 - B3) * (B3 - B1) * (B1 - B2) = (B1 - B2) * (B2 - B3) * (B3 - B1) by ring],
      by dsimp only [W]; rw [show -t6 * B3 * B1 * B2 = -t6 * B1 * B2 * B3 by ring,
        show (B3 - B1) * (B1 - B2) * (B2 - B3) = (B1 - B2) * (B2 - B3) * (B3 - B1) by ring]⟩
  have u0 := p79 hq0 hq1 h1 h2 h3 ht12 ht23 ht31; have u2 := p79 hq0 hq1 h2 h3 h1 ht23 ht31 ht12
  have u3 := p79 hq0 hq1 h3 h1 h2 ht31 ht12 ht23; dsimp only at u0 u2 u3
  rw [s8.1, s9.1, show -(b2 + b3 + b1) / 2 = -(b1 + b2 + b3) / 2 by ring] at u2
  rw [s8.2, s9.2, show -(b3 + b1 + b2) / 2 = -(b1 + b2 + b3) / 2 by ring] at u3; rw [s7, s4, s5, s6]
  unfold fClosedForm; simp only [pref0, p, B1, B2, B3, u1, u₂, u₃, W] at u0 u2 u3 ⊢
  linear_combination u0 + u2 + u3

open Complex in
open Real (pi) in
private theorem p81 {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (b1 b2 b3 : ℂ) :
    qSmirnovPrefactor q b2 b1 b3 = qSmirnovPrefactor q b1 b2 b3 := by
  have hqc : ‖(q : ℂ)‖ < 1 := q7 hq0 hq1
  have f0 : ∀ a b : ℂ, thetaQ ↑q ((q : ℂ) ^ ((b - a) / (2 * ↑pi * I))) / sin ((b - a) / (2 * I)) =
      (q : ℂ) ^ ((b - a) / (2 * ↑pi * I)) * (thetaQ ↑q ((q : ℂ) ^ ((a - b) / (2 * ↑pi * I))) /
          sin ((a - b) / (2 * I))) := by
    intro a b
    have f1 : (q : ℂ) ^ ((b - a) / (2 * ↑pi * I)) = ((q : ℂ) ^ ((a - b) / (2 * ↑pi * I)))⁻¹ := by
      rw [show (b - a) / (2 * ↑pi * I) = -((a - b) / (2 * ↑pi * I)) by ring, cpow_neg]
    have hne : (q : ℂ) ^ ((a - b) / (2 * ↑pi * I)) ≠ 0 := by rw [k2 hq0]; exact exp_ne_zero _
    have f2 : sin ((b - a) / (2 * I)) = -sin ((a - b) / (2 * I)) := by
      rw [show (b - a) / (2 * I) = -((a - b) / (2 * I)) by ring,
        sin_neg]
    rw [f1, p5 hqc hne, f2, div_neg]; ring
  have f3 : (thetaQ ↑q ((q : ℂ) ^ ((b2 - b1) / (2 * ↑pi * I))) / sin ((b2 - b1) / (2 * I))) *
      (thetaQ ↑q ((q : ℂ) ^ ((b1 - b3) / (2 * ↑pi * I))) / sin ((b1 - b3) / (2 * I))) *
      (thetaQ ↑q ((q : ℂ) ^ ((b3 - b2) / (2 * ↑pi * I))) / sin ((b3 - b2) / (2 * I))) =
      (thetaQ ↑q ((q : ℂ) ^ ((b1 - b2) / (2 * ↑pi * I))) / sin ((b1 - b2) / (2 * I))) *
      (thetaQ ↑q ((q : ℂ) ^ ((b2 - b3) / (2 * ↑pi * I))) / sin ((b2 - b3) / (2 * I))) *
      (thetaQ ↑q ((q : ℂ) ^ ((b3 - b1) / (2 * ↑pi * I))) / sin ((b3 - b1) / (2 * I))) := by
    rw [f0 b1 b2, f0 b3 b1, f0 b2 b3]
    have hq1 : (q : ℂ) ^ ((b2 - b1) / (2 * ↑pi * I)) * (q : ℂ) ^ ((b1 - b3) / (2 * ↑pi * I)) *
        (q : ℂ) ^ ((b3 - b2) / (2 * ↑pi * I)) = 1 := by
      rw [← k4 hq0, ← k4 hq0, show (b2 - b1) / (2 * ↑pi * I) + (b1 - b3) / (2 * ↑pi * I) +
          (b3 - b2) / (2 * ↑pi * I) = 0 by ring, cpow_zero]
    linear_combination ((thetaQ ↑q ((q : ℂ) ^ ((b1 - b2) / (2 * ↑pi * I))) /
        sin ((b1 - b2) / (2 * I))) *
      (thetaQ ↑q ((q : ℂ) ^ ((b2 - b3) / (2 * ↑pi * I))) / sin ((b2 - b3) / (2 * I))) *
      (thetaQ ↑q ((q : ℂ) ^ ((b3 - b1) / (2 * ↑pi * I))) / sin ((b3 - b1) / (2 * I)))) * hq1
  unfold qSmirnovPrefactor; rw [f3, show -(b2 + b1 + b3) = -(b1 + b2 + b3) by ring]; ring

open Complex in
private theorem p82 {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {z : ℂ}
    (hz : thetaQ ↑(dualBase q) (exp z) ≠ 0) :
    thetaQ ↑(dualBase q) (exp (-z)) ≠ 0 := fun h0 =>
  hz (by
    rw [← neg_neg z, exp_neg, p5 (q7 (g8 q) (g9 hq0 hq1)) (exp_ne_zero _), h0, mul_zero])

open Complex in
private theorem p83 {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {z : ℂ} (hz : thetaQ ↑(dualBase q) (exp z) ≠ 0) :
    sin (z / (2 * I)) ≠ 0 := by
  intro h0; obtain ⟨n, hn⟩ := sin_eq_zero_iff.mp h0; apply hz
  refine (q8 hq0 hq1 z).mpr ⟨0, n, ?_⟩
  have hI : I ≠ 0 := I_ne_zero; have f0 : z = (2 * I) * ((n : ℂ) * (Real.pi : ℂ)) := by
    have := congr_arg ((2 * I) * ·) hn; field_simp [hI] at this; linear_combination this
  rw [f0]; push_cast; ring

open Complex in
open Real (pi) in
private theorem p84 {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {b2 b3 : ℂ} (h2 : |b2.im| < 2 * pi / 3) (h3 : |b3.im| < 2 * pi / 3)
    (ht23 : thetaQ ↑(dualBase q) (exp (b2 - b3)) ≠ 0) :
    let D : Set ℂ := {w : ℂ | |w.im| < 2 * pi / 3 ∧
      thetaQ ↑(dualBase q) (exp (w - b2)) ≠ 0 ∧
      thetaQ ↑(dualBase q) (exp (w - b3)) ≠ 0}
    DifferentiableOn ℂ
      (fun w : ℂ => qSmirnovPrefactor q w b2 b3 * fClosedForm (dualBase q) w b2 b3) D := by
  intro D; have f0 : ‖(q : ℂ)‖ < 1 := q7 hq0 hq1; have h1q : (1 - (q : ℂ)) ≠ 0 := by
    rw [← ofReal_one, ← ofReal_sub]; exact ofReal_ne_zero.mpr (sub_pos.mpr hq1).ne'
  have f1 : ∀ (g : ℂ → ℂ), Differentiable ℂ g → (∀ w ∈ D, 0 < (g w).re) →
      DifferentiableOn ℂ (fun w : ℂ => gammaQ ↑q (g w)) D := by
    intro g hg hpos; unfold gammaQ; have f2 : Differentiable ℂ (fun w : ℂ => (q : ℂ) ^ g w) := by
      have : (fun w : ℂ => (q : ℂ) ^ g w) = fun w : ℂ => exp (g w * (Real.log q : ℂ)) := by
        ext w; exact k2 hq0 _
      rw [this]; exact differentiable_exp.comp (hg.mul (differentiable_const _))
    have f3 : Differentiable ℂ (fun w : ℂ => (1 - (q : ℂ)) ^ (1 - g w)) := by
      have : (fun w : ℂ => (1 - (q : ℂ)) ^ (1 - g w)) =
          fun w : ℂ => exp (Complex.log (1 - (q : ℂ)) * (1 - g w)) := by
        ext w; exact cpow_def_of_ne_zero h1q _
      rw [this]
      exact differentiable_exp.comp ((differentiable_const _).mul ((differentiable_const _).sub hg))
    refine ((differentiableOn_const _).div ((n5 f0).comp f2).differentiableOn fun w hw => ?_).mul
      f3.differentiableOn
    refine m4 ?_ f0
    rw [k3 hq0]; exact Real.rpow_lt_one hq0.le hq1 (hpos w hw)
  have hre_pos : ∀ {a b : ℂ}, |a.im| < 2 * pi / 3 → |b.im| < 2 * pi / 3 →
      0 < ((2 / 3 : ℂ) + (a - b) / (2 * ↑pi * I)).re := by
    intro a b ha hb; rw [add_re, p55, sub_im, show ((2 / 3 : ℂ)).re = 2 / 3 by norm_num]
    have : -(2 / 3 : ℝ) < (a.im - b.im) / (2 * pi) := by
      rw [lt_div_iff₀ (mul_pos two_pos Real.pi_pos)]; linarith [(abs_lt.mp ha).1, (abs_lt.mp hb).2]
    linarith
  have f4 : DifferentiableOn ℂ (fun w : ℂ => qSmirnovPrefactor q w b2 b3) D := by
    unfold qSmirnovPrefactor
    have he1 : Differentiable ℂ (fun w : ℂ => exp (-(w + b2 + b3) / 2)) := differentiable_exp.comp
        (((differentiable_id.add (differentiable_const _)).add
          (differentiable_const _)).neg.div_const _)
    have he2 : Differentiable ℂ (fun w : ℂ => (q : ℂ) ^ (-(w + b2 + b3) / (6 * ↑pi * I))) := by
      have : (fun w : ℂ => (q : ℂ) ^ (-(w + b2 + b3) / (6 * ↑pi * I))) =
          fun w : ℂ => exp ((-(w + b2 + b3) / (6 * ↑pi * I)) *
            (Real.log q : ℂ)) := by ext w; exact k2 hq0 _
      rw [this]; exact differentiable_exp.comp
        ((((differentiable_id.add (differentiable_const _)).add
          (differentiable_const _)).neg.div_const _).mul (differentiable_const _))
    have hg1 := f1 _ ((differentiable_const _).add
      ((differentiable_id.sub (differentiable_const _)).div_const _))
      fun w hw => hre_pos hw.1 h2
    have hg2 := f1 _ ((differentiable_const _).add
      (((differentiable_const _).sub differentiable_id).div_const _))
      fun w hw => hre_pos h2 hw.1
    have hg5 := f1 _ ((differentiable_const _).add
      (((differentiable_const _).sub differentiable_id).div_const _))
      fun w hw => hre_pos h3 hw.1
    have hg6 := f1 _ ((differentiable_const _).add
      ((differentiable_id.sub (differentiable_const _)).div_const _))
      fun w hw => hre_pos hw.1 h3
    have f5 : DifferentiableOn ℂ (fun w : ℂ => thetaQ ↑q ((q : ℂ) ^ ((w - b2) / (2 * ↑pi * I))) /
          sin ((w - b2) / (2 * I))) D :=
      ((t4 hq0 hq1).comp (differentiable_id.sub (differentiable_const _))).differentiableOn.div
        (differentiable_sin.comp
          ((differentiable_id.sub (differentiable_const _)).div_const _)).differentiableOn
        fun w hw => p83 hq0 hq1 hw.2.1
    have f6 : DifferentiableOn ℂ (fun w : ℂ => thetaQ ↑q ((q : ℂ) ^ ((b3 - w) / (2 * ↑pi * I))) /
          sin ((b3 - w) / (2 * I))) D :=
      ((t4 hq0 hq1).comp ((differentiable_const _).sub differentiable_id)).differentiableOn.div
        (differentiable_sin.comp
          (((differentiable_const _).sub differentiable_id).div_const _)).differentiableOn
        fun w hw => p83 hq0 hq1 (by simpa only [neg_sub] using p82 hq0 hq1 hw.2.2)
    exact (((((differentiableOn_const _).mul he1.differentiableOn).mul he2.differentiableOn).mul
      (((((hg1.mul hg2).mul (differentiableOn_const _)).mul
        (differentiableOn_const _)).mul hg5).mul hg6)).mul
      ((f5.mul (differentiableOn_const _)).mul f6))
  have f7 : DifferentiableOn ℂ (fun w : ℂ => fClosedForm (dualBase q) w b2 b3) D := by
    unfold fClosedForm; have f8 := t0 (g8 q) (g9 hq0 hq1)
    have ht1 : DifferentiableOn ℂ (fun w : ℂ => exp w * (thetaQ ↑(dualBase q)
            (exp (2 * ↑pi * I / 3 + b2 - w)) *
          thetaQ ↑(dualBase q) (exp (2 * ↑pi * I / 3 + b3 - w))) /
        (thetaQ ↑(dualBase q) (exp (b2 - w)) * thetaQ ↑(dualBase q) (exp (b3 - w)))) D :=
      (differentiable_exp.mul ((f8.comp ((differentiable_const _).sub differentiable_id)).mul
          (f8.comp ((differentiable_const _).sub differentiable_id)))).differentiableOn.div
        ((f8.comp ((differentiable_const _).sub differentiable_id)).mul
          (f8.comp ((differentiable_const _).sub differentiable_id))).differentiableOn
        fun w hw => mul_ne_zero (by simpa only [neg_sub] using p82 hq0 hq1 hw.2.1)
          (by simpa only [neg_sub] using p82 hq0 hq1 hw.2.2)
    have ht2 : DifferentiableOn ℂ (fun w : ℂ => exp b2 * (thetaQ ↑(dualBase q)
            (exp (2 * ↑pi * I / 3 + b3 - b2)) *
          thetaQ ↑(dualBase q) (exp (2 * ↑pi * I / 3 + w - b2))) /
        (thetaQ ↑(dualBase q) (exp (b3 - b2)) * thetaQ ↑(dualBase q) (exp (w - b2)))) D :=
      ((differentiable_const _).mul ((differentiable_const _).mul
        (f8.comp (((differentiable_const _).add differentiable_id).sub
          (differentiable_const _))))).differentiableOn.div
        ((differentiable_const _).mul
          (f8.comp (differentiable_id.sub (differentiable_const _)))).differentiableOn
        fun w hw => mul_ne_zero (by simpa only [neg_sub] using p82 hq0 hq1 ht23) hw.2.1
    have ht3 : DifferentiableOn ℂ (fun w : ℂ => exp b3 * (thetaQ ↑(dualBase q)
            (exp (2 * ↑pi * I / 3 + w - b3)) *
          thetaQ ↑(dualBase q) (exp (2 * ↑pi * I / 3 + b2 - b3))) /
        (thetaQ ↑(dualBase q) (exp (w - b3)) * thetaQ ↑(dualBase q) (exp (b2 - b3)))) D :=
      ((differentiable_const _).mul ((f8.comp (((differentiable_const _).add differentiable_id).sub
          (differentiable_const _))).mul (differentiable_const _))).differentiableOn.div
        ((f8.comp (differentiable_id.sub (differentiable_const _))).mul
          (differentiable_const _)).differentiableOn
        fun w hw => mul_ne_zero hw.2.2 ht23
    exact (ht1.add ht2).add ht3
  exact f4.mul f7

private theorem p85 {T : ℝ} (hT : 0 < T) (a r₁ r₂ d : ℝ) (hδ0 : 0 < d) (hδT : d ≤ T) :
    ∃ x : ℝ, |x - a| < d ∧ (∀ m : ℤ, x - r₁ ≠ (m : ℝ) * T) ∧ (∀ m : ℤ, x - r₂ ≠ (m : ℝ) * T) := by
  have f0 : ∀ {r u v : ℝ}, u < v → v - u < T →
      ¬ ((∃ m : ℤ, u - r = (m : ℝ) * T) ∧ (∃ m : ℤ, v - r = (m : ℝ) * T)) := by
    rintro r u v huv hlt ⟨⟨m₁, hm₁⟩, ⟨m₂, hm₂⟩⟩
    have f1 : ((m₂ - m₁ : ℤ) : ℝ) * T = v - u := by push_cast; linarith
    have hgt : (0 : ℝ) < ((m₂ - m₁ : ℤ) : ℝ) := by
      have : 0 * T < ((m₂ - m₁ : ℤ) : ℝ) * T := by linarith
      exact lt_of_mul_lt_mul_right this hT.le
    have f2 : ((m₂ - m₁ : ℤ) : ℝ) < 1 := by
      have : ((m₂ - m₁ : ℤ) : ℝ) * T < 1 * T := by linarith
      exact lt_of_mul_lt_mul_right this hT.le
    have hi0 : 0 < m₂ - m₁ := by exact_mod_cast hgt
    have hi1 : m₂ - m₁ < 1 := by exact_mod_cast f2
    omega
  set x0 : ℝ := a; set x₁ : ℝ := a + d / 4; set x₂ : ℝ := a + d / 2
  have f3 : ∀ {x : ℝ}, |x - a| < d →
      ¬ (∃ m : ℤ, x - r₁ = (m : ℝ) * T) → ¬ (∃ m : ℤ, x - r₂ = (m : ℝ) * T) →
      ∃ y : ℝ, |y - a| < d ∧ (∀ m : ℤ, y - r₁ ≠ (m : ℝ) * T) ∧
        (∀ m : ℤ, y - r₂ ≠ (m : ℝ) * T) := fun hb h1 h2 =>
    ⟨_, hb, fun m hm => h1 ⟨m, hm⟩, fun m hm => h2 ⟨m, hm⟩⟩
  have hb0 : |x0 - a| < d := by simp [x0, hδ0]
  have f4 : |x₁ - a| < d := by
    simp only [x₁, add_sub_cancel_left, abs_of_pos (by linarith : 0 < d / 4)]; linarith
  have f5 : |x₂ - a| < d := by
    simp only [x₂, add_sub_cancel_left, abs_of_pos (by linarith : 0 < d / 2)]; linarith
  by_cases h01 : ∃ m : ℤ, x0 - r₁ = (m : ℝ) * T
  · have f6 : ¬ ∃ m : ℤ, x₁ - r₁ = (m : ℝ) * T := fun h =>
      f0 (by simp [x0, x₁]; linarith) (by simp [x0, x₁]; linarith) ⟨h01, h⟩
    have f7 : ¬ ∃ m : ℤ, x₂ - r₁ = (m : ℝ) * T := fun h =>
      f0 (by simp [x0, x₂]; linarith) (by simp [x0, x₂]; linarith) ⟨h01, h⟩
    by_cases h12 : ∃ m : ℤ, x₁ - r₂ = (m : ℝ) * T
    · exact f3 f5 f7 fun h =>
        f0 (by simp [x₁, x₂]; linarith) (by simp [x₁, x₂]; linarith) ⟨h12, h⟩
    · exact f3 f4 f6 h12
  · by_cases h02 : ∃ m : ℤ, x0 - r₂ = (m : ℝ) * T
    · have f8 : ¬ ∃ m : ℤ, x₁ - r₂ = (m : ℝ) * T := fun h =>
        f0 (by simp [x0, x₁]; linarith) (by simp [x0, x₁]; linarith) ⟨h02, h⟩
      have f9 : ¬ ∃ m : ℤ, x₂ - r₂ = (m : ℝ) * T := fun h =>
        f0 (by simp [x0, x₂]; linarith) (by simp [x0, x₂]; linarith) ⟨h02, h⟩
      by_cases h11 : ∃ m : ℤ, x₁ - r₁ = (m : ℝ) * T
      · exact f3 f5 (fun h =>
          f0 (by simp [x₁, x₂]; linarith) (by simp [x₁, x₂]; linarith) ⟨h11, h⟩) f9
      · exact f3 f4 h11 f8
    · exact f3 hb0 h01 h02

open Complex Metric in
open Real (pi) in
private theorem p86 {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {b2 b3 : ℂ} (h2 : |b2.im| < 2 * pi / 3) (h3 : |b3.im| < 2 * pi / 3)
    (ht23 : thetaQ ↑(dualBase q) (exp (b2 - b3)) ≠ 0)
    (hreal : ∀ x : ℝ, thetaQ ↑(dualBase q) (exp ((x : ℂ) - b2)) ≠ 0 →
      thetaQ ↑(dualBase q) (exp ((x : ℂ) - b3)) ≠ 0 →
      (∫ t : ℝ, qSmirnovIntegrand q (x : ℂ) b2 b3 (t : ℂ)) = qSmirnovPrefactor q (x : ℂ) b2 b3 *
          fClosedForm (dualBase q) (x : ℂ) b2 b3) :
    ∀ {b1 : ℂ}, |b1.im| < 2 * pi / 3 → thetaQ ↑(dualBase q) (exp (b1 - b2)) ≠ 0 →
      thetaQ ↑(dualBase q) (exp (b1 - b3)) ≠ 0 →
      (∫ t : ℝ, qSmirnovIntegrand q b1 b2 b3 (t : ℂ)) =
        qSmirnovPrefactor q b1 b2 b3 * fClosedForm (dualBase q) b1 b2 b3 := by
  set T : ℝ := g3 q; have hT : 0 < T := g6 hq0 hq1; have f0 : 0 < pi := Real.pi_pos
  set D : Set ℂ := {w : ℂ | |w.im| < 2 * pi / 3 ∧
    thetaQ ↑(dualBase q) (exp (w - b2)) ≠ 0 ∧
    thetaQ ↑(dualBase q) (exp (w - b3)) ≠ 0}
  have f1 := (t0 (g8 q) (g9 hq0 hq1)).continuous
  have hD_open : IsOpen D :=
    (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const).inter
      ((isOpen_ne.preimage (f1.comp (continuous_id.sub continuous_const))).inter
        (isOpen_ne.preimage (f1.comp (continuous_id.sub continuous_const))))
  have f2 : ∀ {w : ℂ}, |w.im| < 2 * pi / 3 → (∀ m : ℤ, w.re - b2.re ≠ (m : ℝ) * T) →
      (∀ m : ℤ, w.re - b3.re ≠ (m : ℝ) * T) → w ∈ D := by
    refine fun hw hr2 hr3 => ⟨hw, fun h0 => ?_, fun h0 => ?_⟩
    · obtain ⟨m, n, hmn⟩ := (q8 hq0 hq1 _).mp h0
      have hre := congr_arg Complex.re hmn
      rw [show (m : ℂ) * (g3 q : ℂ) = (((m : ℝ) * T : ℝ) : ℂ) by push_cast; rfl,
        show (n : ℂ) * (2 * ↑pi * I) = (((n : ℝ) * (2 * pi) : ℝ) : ℂ) * I by push_cast; ring] at hre
      simp only [sub_re, add_re, ofReal_re, mul_I_re, ofReal_im, neg_zero, add_zero] at hre
      exact hr2 m hre
    · obtain ⟨m, n, hmn⟩ := (q8 hq0 hq1 _).mp h0
      have hre := congr_arg Complex.re hmn
      rw [show (m : ℂ) * (g3 q : ℂ) = (((m : ℝ) * T : ℝ) : ℂ) by push_cast; rfl,
        show (n : ℂ) * (2 * ↑pi * I) = (((n : ℝ) * (2 * pi) : ℝ) : ℂ) * I by push_cast; ring] at hre
      simp only [sub_re, add_re, ofReal_re, mul_I_re, ofReal_im, neg_zero, add_zero] at hre
      exact hr3 m hre
  have f3 : ∀ {w : ℂ}, |w.im| < 2 * pi / 3 → w.im ≠ b2.im → w.im ≠ b3.im → w ∈ D := by
    have hnot : ∀ {w b : ℂ}, |w.im| < 2 * pi / 3 → |b.im| < 2 * pi / 3 →
        w.im ≠ b.im → thetaQ ↑(dualBase q) (exp (w - b)) ≠ 0 := by
      intro w b hw hb hne h0; obtain ⟨m, n, hmn⟩ := (q8 hq0 hq1 _).mp h0
      have f4 : w.im - b.im = (n : ℝ) * (2 * pi) := by
        have h0' := congr_arg Complex.im hmn
        rw [show (m : ℂ) * (g3 q : ℂ) = (((m : ℝ) * T : ℝ) : ℂ) by push_cast; rfl,
          show (n : ℂ) * (2 * ↑pi * I) =
            (((n : ℝ) * (2 * pi) : ℝ) : ℂ) * I by push_cast; ring] at h0'
        simpa only [sub_im, add_im, ofReal_im, mul_I_im, ofReal_re, zero_add] using h0'
      have hn1 : (n : ℝ) < 1 := lt_of_mul_lt_mul_right (show (n : ℝ) * (2 * pi) < 1 * (2 * pi) by
          linarith [(abs_lt.mp hw).2, (abs_lt.mp hb).1, f0]) (mul_pos two_pos f0).le
      have f5 : (-1 : ℝ) < (n : ℝ) := lt_of_mul_lt_mul_right
        (show (-1 : ℝ) * (2 * pi) < (n : ℝ) * (2 * pi) by
          linarith [(abs_lt.mp hw).1, (abs_lt.mp hb).2, f0]) (mul_pos two_pos f0).le
      have hi1 : n < 1 := by exact_mod_cast hn1
      have him1 : -1 < n := by exact_mod_cast f5
      have hn0 : n = 0 := by omega
      rw [hn0, Int.cast_zero, zero_mul] at f4; exact hne (sub_eq_zero.mp f4)
    intro w hw hi2 hi3; exact ⟨hw, hnot hw h2 hi2, hnot hw h3 hi3⟩
  have hy0_ex : ∃ y0 : ℝ, |y0| < 2 * pi / 3 ∧ y0 ≠ b2.im ∧ y0 ≠ b3.im := by
    by_cases ha : (0 : ℝ) ≠ b2.im ∧ (0 : ℝ) ≠ b3.im
    · exact ⟨0, by rw [abs_zero]; positivity, ha.1, ha.2⟩
    · by_cases hb : pi / 6 ≠ b2.im ∧ pi / 6 ≠ b3.im
      · exact ⟨pi / 6, by rw [abs_of_pos (by positivity)]; linarith, hb.1, hb.2⟩
      · refine ⟨-(pi / 6), by rw [abs_of_neg (by linarith)]; linarith, ?_, ?_⟩
        · intro hc; rcases not_and_or.mp ha with h | h <;>
            rcases not_and_or.mp hb with h' | h' <;>
            (push Not at h h'; linarith)
        · intro hc; rcases not_and_or.mp ha with h | h <;>
            rcases not_and_or.mp hb with h' | h' <;>
            (push Not at h h'; linarith)
  obtain ⟨y0, hy₀_lt, hy₀_2, hy₀_3⟩ := hy0_ex; have f6 : IsPreconnected D := by
    refine isPreconnected_of_forall_pair fun u hu v hv => ?_
    obtain ⟨εu, hεu, hbu⟩ := isOpen_iff.mp hD_open u hu
    obtain ⟨εv, hεv, hbv⟩ := isOpen_iff.mp hD_open v hv
    obtain ⟨xu, hxu_d, hxu2, hxu3⟩ := p85 hT u.re b2.re b3.re
      (min εu T) (lt_min hεu hT) (min_le_right _ _)
    obtain ⟨xv, hxv_d, hxv2, hxv3⟩ := p85 hT v.re b2.re b3.re
      (min εv T) (lt_min hεv hT) (min_le_right _ _)
    have f7 : (xu : ℂ) + (u.im : ℂ) * I ∈ ball u εu := by
      rw [mem_ball, Complex.dist_eq, show (xu : ℂ) + (u.im : ℂ) * I - u = ((xu - u.re : ℝ) : ℂ) by
          apply Complex.ext <;> simp,
        norm_real, Real.norm_eq_abs]
      exact hxu_d.trans_le (min_le_left _ _)
    have f8 : (xv : ℂ) + (v.im : ℂ) * I ∈ ball v εv := by
      rw [mem_ball, Complex.dist_eq, show (xv : ℂ) + (v.im : ℂ) * I - v = ((xv - v.re : ℝ) : ℂ) by
          apply Complex.ext <;> simp,
        norm_real, Real.norm_eq_abs]
      exact hxv_d.trans_le (min_le_left _ _)
    set Vu : Set ℂ := (fun y : ℝ => (xu : ℂ) + (y : ℂ) * I) '' Set.Ioo (-(2 * pi / 3)) (2 * pi / 3)
    set Vv : Set ℂ := (fun y : ℝ => (xv : ℂ) + (y : ℂ) * I) '' Set.Ioo (-(2 * pi / 3)) (2 * pi / 3)
    set H : Set ℂ := (fun x : ℝ => (x : ℂ) + (y0 : ℂ) * I) '' Set.univ; have f9 : Vu ⊆ D := by
      rintro _ ⟨y, hy, rfl⟩; refine f2 ?_ (by simpa using hxu2) (by simpa using hxu3)
      simpa using abs_lt.mpr hy
    have j0 : Vv ⊆ D := by
      rintro _ ⟨y, hy, rfl⟩; refine f2 ?_ (by simpa using hxv2) (by simpa using hxv3)
      simpa using abs_lt.mpr hy
    have j1 : H ⊆ D := by
      rintro _ ⟨x, _, rfl⟩
      exact f3 (by simpa using hy₀_lt) (by simpa using hy₀_2) (by simpa using hy₀_3)
    have j2 : IsPreconnected Vu := isPreconnected_Ioo.image _
      (continuous_const.add (continuous_ofReal.mul continuous_const)).continuousOn
    have j3 : IsPreconnected Vv := isPreconnected_Ioo.image _
      (continuous_const.add (continuous_ofReal.mul continuous_const)).continuousOn
    have j4 : IsPreconnected H := isPreconnected_univ.image _
      (continuous_ofReal.add continuous_const).continuousOn
    have hp1 : IsPreconnected (ball u εu ∪ Vu) :=
      (convex_ball u εu).isPreconnected.union ((xu : ℂ) + (u.im : ℂ) * I)
        f7 ⟨u.im, abs_lt.mp hu.1, rfl⟩ j2
    have hp2 : IsPreconnected ((ball u εu ∪ Vu) ∪ H) := hp1.union ((xu : ℂ) + (y0 : ℂ) * I)
        (Or.inr ⟨y0, abs_lt.mp hy₀_lt, rfl⟩) ⟨xu, Set.mem_univ _, rfl⟩ j4
    have hp3 : IsPreconnected (((ball u εu ∪ Vu) ∪ H) ∪ Vv) := hp2.union ((xv : ℂ) + (y0 : ℂ) * I)
        (Or.inr ⟨xv, Set.mem_univ _, rfl⟩) ⟨y0, abs_lt.mp hy₀_lt, rfl⟩ j3
    have hp4 : IsPreconnected ((((ball u εu ∪ Vu) ∪ H) ∪ Vv) ∪ ball v εv) :=
      hp3.union ((xv : ℂ) + (v.im : ℂ) * I)
        (Or.inr ⟨v.im, abs_lt.mp hv.1, rfl⟩) f8 (convex_ball v εv).isPreconnected
    refine ⟨_, ?_, Or.inl (Or.inl (Or.inl (Or.inl (mem_ball_self hεu)))),
      Or.inr (mem_ball_self hεv), hp4⟩
    exact Set.union_subset (Set.union_subset (Set.union_subset (Set.union_subset hbu f9) j1) j0) hbv
  obtain ⟨x0, _, hx₀2, hx₀3⟩ := p85 hT 0 b2.re b3.re T hT le_rfl
  have hx₀_mem : (x0 : ℂ) ∈ D := f2 (by rw [ofReal_im, abs_zero]; positivity)
    (by simpa using hx₀2) (by simpa using hx₀3)
  set F1 : ℂ → ℂ := fun w => ∫ t : ℝ, qSmirnovIntegrand q w b2 b3 (t : ℂ)
  set F2 : ℂ → ℂ := fun w => qSmirnovPrefactor q w b2 b3 * fClosedForm (dualBase q) w b2 b3
  have ha1 : AnalyticOnNhd ℂ F1 D := ((p72 hq0 hq1 h2 h3).mono fun _ hw => hw.1).analyticOnNhd
      hD_open
  have ha2 : AnalyticOnNhd ℂ F2 D := (p84 hq0 hq1 h2 h3 ht23).analyticOnNhd hD_open
  have j5 : ∃ᶠ z in nhdsWithin (x0 : ℂ) {(x0 : ℂ)}ᶜ, F1 z = F2 z := by
    rw [Filter.frequently_iff]; intro U hU; rw [mem_nhdsWithin] at hU
    obtain ⟨V, hVo, hxV, hVU⟩ := hU
    obtain ⟨r, hr, hbr⟩ := isOpen_iff.mp (hVo.inter hD_open) (x0 : ℂ) ⟨hxV, hx₀_mem⟩
    set x' : ℝ := x0 + r / 2; have j6 : (x' : ℂ) ∈ ball (x0 : ℂ) r := by
      rw [mem_ball, Complex.dist_eq, ← ofReal_sub, norm_real, Real.norm_eq_abs]
      simp only [x', add_sub_cancel_left, abs_of_pos (half_pos hr)]; exact half_lt_self hr
    have j7 : (x' : ℂ) ≠ (x0 : ℂ) := fun h => by
      have := ofReal_inj.mp h; simp only [x'] at this; linarith
    have j8 : (x' : ℂ) ∈ D := (hbr j6).2
    exact ⟨(x' : ℂ), hVU ⟨(hbr j6).1, j7⟩, hreal x' j8.2.1 j8.2.2⟩
  have heq := ha1.eqOn_of_preconnected_of_frequently_eq ha2 f6 hx₀_mem j5
  intro b1 h1 ht12 ht13; exact heq ⟨h1, ht12, ht13⟩

open Complex Filter in
/-- Exact evaluation of equation (5): for every `q in (0, 1)` and every triple
`beta_1, beta_2, beta_3` in the strip `|Im(beta_j)| < 2 * pi / 3` avoiding the dual
theta-divisor `theta_{q_1}(exp(beta_j - beta_k)) = 0`, the `q`-Smirnov integral is
absolutely integrable on `R` and equals `qSmirnovPrefactor q beta_1 beta_2 beta_3 *
fClosedForm (dualBase q) beta_1 beta_2 beta_3`. -/
theorem q_smirnov_integral_closed_form {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {β₁ β₂ β₃ : ℂ} (h1 : |β₁.im| < 2 * Real.pi / 3)
    (h2 : |β₂.im| < 2 * Real.pi / 3) (h3 : |β₃.im| < 2 * Real.pi / 3)
    (ht12 : thetaQ (dualBase q : ℂ) (Complex.exp (β₁ - β₂)) ≠ 0)
    (ht23 : thetaQ (dualBase q : ℂ) (Complex.exp (β₂ - β₃)) ≠ 0)
    (ht31 : thetaQ (dualBase q : ℂ) (Complex.exp (β₃ - β₁)) ≠ 0) :
    MeasureTheory.Integrable
        (fun x : ℝ => qSmirnovIntegrand q β₁ β₂ β₃ (x : ℂ)) ∧
      (∫ x : ℝ, qSmirnovIntegrand q β₁ β₂ β₃ (x : ℂ)) =
        qSmirnovPrefactor q β₁ β₂ β₃ *
          fClosedForm (dualBase q) β₁ β₂ β₃ := by
  refine ⟨p70 hq0 hq1 h1 h2 h3, ?_⟩
  have hpi : 0 < Real.pi := Real.pi_pos
  have f0 : ∀ r : ℝ, |(r : ℂ).im| < 2 * Real.pi / 3 := fun r => by
    rw [ofReal_im, abs_zero]; positivity
  have hneg : ∀ {a b : ℂ}, thetaQ ↑(dualBase q) (exp (a - b)) ≠ 0 →
      thetaQ ↑(dualBase q) (exp (b - a)) ≠ 0 := fun h => by
    simpa only [neg_sub] using p82 hq0 hq1 h
  have f1 : ∀ (a b c : ℂ), (∫ x : ℝ, qSmirnovIntegrand q b a c (x : ℂ)) =
        (∫ x : ℝ, qSmirnovIntegrand q a b c (x : ℂ)) ∧
      qSmirnovPrefactor q b a c * fClosedForm (dualBase q) b a c =
        qSmirnovPrefactor q a b c * fClosedForm (dualBase q) a b c := fun a b c =>
    ⟨MeasureTheory.integral_congr_ae (Eventually.of_forall fun x => by
        unfold qSmirnovIntegrand; ring),
      by rw [p81 hq0 hq1, (fClosedForm_symmetric_and_shift (dualBase q) a b c 0).1]⟩
  have f2 : ∀ (a b c : ℂ), (∫ x : ℝ, qSmirnovIntegrand q b c a (x : ℂ)) =
        (∫ x : ℝ, qSmirnovIntegrand q a b c (x : ℂ)) ∧
      qSmirnovPrefactor q b c a * fClosedForm (dualBase q) b c a =
        qSmirnovPrefactor q a b c * fClosedForm (dualBase q) a b c := fun a b c =>
    ⟨MeasureTheory.integral_congr_ae (Eventually.of_forall fun x => by
        unfold qSmirnovIntegrand; ring),
      by
        have hp : qSmirnovPrefactor q b c a = qSmirnovPrefactor q a b c := by
          unfold qSmirnovPrefactor; rw [show -(b + c + a) = -(a + b + c) by ring]
          have hg : gammaQ ↑q (2 / 3 + (b - c) / (2 * ↑Real.pi * I)) *
              gammaQ ↑q (2 / 3 + (c - b) / (2 * ↑Real.pi * I)) *
              gammaQ ↑q (2 / 3 + (c - a) / (2 * ↑Real.pi * I)) *
              gammaQ ↑q (2 / 3 + (a - c) / (2 * ↑Real.pi * I)) *
              gammaQ ↑q (2 / 3 + (a - b) / (2 * ↑Real.pi * I)) *
              gammaQ ↑q (2 / 3 + (b - a) / (2 * ↑Real.pi * I)) =
            gammaQ ↑q (2 / 3 + (a - b) / (2 * ↑Real.pi * I)) *
              gammaQ ↑q (2 / 3 + (b - a) / (2 * ↑Real.pi * I)) *
              gammaQ ↑q (2 / 3 + (b - c) / (2 * ↑Real.pi * I)) *
              gammaQ ↑q (2 / 3 + (c - b) / (2 * ↑Real.pi * I)) *
              gammaQ ↑q (2 / 3 + (c - a) / (2 * ↑Real.pi * I)) *
              gammaQ ↑q (2 / 3 + (a - c) / (2 * ↑Real.pi * I)) := by ring
          rw [hg]; ring
        rw [hp, (fClosedForm_symmetric_and_shift (dualBase q) a b c 0).2.2.1]⟩
  have f3 : ∀ {w1 : ℂ} (r2 r3 : ℝ), |w1.im| < 2 * Real.pi / 3 →
      thetaQ ↑(dualBase q) (exp (w1 - (r2 : ℂ))) ≠ 0 →
      thetaQ ↑(dualBase q) (exp ((r2 : ℂ) - (r3 : ℂ))) ≠ 0 →
      thetaQ ↑(dualBase q) (exp ((r3 : ℂ) - w1)) ≠ 0 →
      (∫ x : ℝ, qSmirnovIntegrand q w1 (r2 : ℂ) (r3 : ℂ) (x : ℂ)) =
        qSmirnovPrefactor q w1 (r2 : ℂ) (r3 : ℂ) *
          fClosedForm (dualBase q) w1 (r2 : ℂ) (r3 : ℂ) := fun r2 r3 hw1 h12 h23 h31 =>
    p86 hq0 hq1 (f0 r2) (f0 r3) h23 (fun x hx2 hx3 => p80 hq0 hq1 x r2 r3 hx2 h23 (hneg hx3))
      hw1 h12 (hneg h31)
  have f4 : ∀ {w1 w2 : ℂ} (r3 : ℝ), |w1.im| < 2 * Real.pi / 3 → |w2.im| < 2 * Real.pi / 3 →
      thetaQ ↑(dualBase q) (exp (w1 - w2)) ≠ 0 →
      thetaQ ↑(dualBase q) (exp (w2 - (r3 : ℂ))) ≠ 0 →
      thetaQ ↑(dualBase q) (exp ((r3 : ℂ) - w1)) ≠ 0 →
      (∫ x : ℝ, qSmirnovIntegrand q w1 w2 (r3 : ℂ) (x : ℂ)) = qSmirnovPrefactor q w1 w2 (r3 : ℂ) *
          fClosedForm (dualBase q) w1 w2 (r3 : ℂ) := by
    intro w1 w2 r3 hw1 hw2 h12 h23 h31; rw [← (f1 w1 w2 (r3 : ℂ)).1, ← (f1 w1 w2 (r3 : ℂ)).2]
    exact p86 hq0 hq1 hw1 (f0 r3) (hneg h31) (fun x hx1 hx3 => by
        rw [(f1 w1 (x : ℂ) (r3 : ℂ)).1, (f1 w1 (x : ℂ) (r3 : ℂ)).2]
        exact f3 x r3 hw1 (hneg hx1) hx3 h31)
      hw2 (hneg h12) h23
  rw [(f2 β₃ β₁ β₂).1, (f2 β₃ β₁ β₂).2]
  exact p86 hq0 hq1 h1 h2 ht12 (fun x hx1 hx2 => by
      rw [← (f2 (x : ℂ) β₁ β₂).1, ← (f2 (x : ℂ) β₁ β₂).2]
      exact f4 x h1 h2 ht12 (hneg hx2) hx1)
    h3 ht31 (hneg ht23)

open Complex in
open Real (pi) in
/-- Uniqueness of the `q`-Smirnov theta factor: any function `g` satisfying the integral
identity (5) agrees identically with `fClosedForm` on the non-resonant strip
`|Im(x)|, |Im(y)|, |Im(z)| < 2 * pi / 3` for every `q in (0, 1)` (eliminating arbitrary
`q`-dependent additive perturbations such as `q^239 * (exp x + v * exp y)`). -/
theorem q_smirnov_factor_unique
    (g : ℝ → ℂ → ℂ → ℂ → ℂ)
    (hg : ∀ q : ℝ, 0 < q → q < 1 → ∀ β₁ β₂ β₃ : ℂ,
      |β₁.im| < 2 * Real.pi / 3 → |β₂.im| < 2 * Real.pi / 3 →
      |β₃.im| < 2 * Real.pi / 3 →
      thetaQ (dualBase q : ℂ) (Complex.exp (β₁ - β₂)) ≠ 0 →
      thetaQ (dualBase q : ℂ) (Complex.exp (β₂ - β₃)) ≠ 0 →
      thetaQ (dualBase q : ℂ) (Complex.exp (β₃ - β₁)) ≠ 0 →
      (∫ x : ℝ, qSmirnovIntegrand q β₁ β₂ β₃ (x : ℂ)) =
        qSmirnovPrefactor q β₁ β₂ β₃ * g (dualBase q) β₁ β₂ β₃)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {x y z : ℂ}
    (hx : |x.im| < 2 * Real.pi / 3) (hy : |y.im| < 2 * Real.pi / 3)
    (hz : |z.im| < 2 * Real.pi / 3)
    (hxy : thetaQ (q : ℂ) (Complex.exp (x - y)) ≠ 0)
    (hyz : thetaQ (q : ℂ) (Complex.exp (y - z)) ≠ 0)
    (hzx : thetaQ (q : ℂ) (Complex.exp (z - x)) ≠ 0) :
    g q x y z = fClosedForm q x y z := by
  set q' : ℝ := dualBase q; have hq'0 : 0 < q' := g8 q; have hq'1 : q' < 1 := g9 hq0 hq1
  have f0 : dualBase q' = q := k0 hq0 hq1
  have hxy' : thetaQ (dualBase q' : ℂ) (exp (x - y)) ≠ 0 := by rwa [f0]
  have hyz' : thetaQ (dualBase q' : ℂ) (exp (y - z)) ≠ 0 := by rwa [f0]
  have hzx' : thetaQ (dualBase q' : ℂ) (exp (z - x)) ≠ 0 := by rwa [f0]
  have heq : qSmirnovPrefactor q' x y z * g q x y z =
      qSmirnovPrefactor q' x y z * fClosedForm q x y z := by
    have h1 := hg q' hq'0 hq'1 x y z hx hy hz hxy' hyz' hzx'
    have h2 := (q_smirnov_integral_closed_form hq'0 hq'1 hx hy hz hxy' hyz' hzx').2
    rw [f0] at h1 h2; exact h1.symm.trans h2
  refine mul_left_cancel₀ ?_ heq
  have f1 : ‖(q' : ℂ)‖ < 1 := q7 hq'0 hq'1; have f2 : qPochhammer (q' : ℂ) (q' : ℂ) ≠ 0 := m8 f1
  have f3 : (1 - (q' : ℂ)) ≠ 0 := by
    rw [← ofReal_one, ← ofReal_sub]; exact ofReal_ne_zero.mpr (sub_pos.mpr hq'1).ne'
  have f4 : ∀ {w : ℂ}, 0 < w.re → gammaQ (q' : ℂ) w ≠ 0 := by
    intro w hw; unfold gammaQ; refine mul_ne_zero (div_ne_zero f2 (m4 ?_ f1)) ?_
    · rw [k3 hq'0]; exact Real.rpow_lt_one hq'0.le hq'1 hw
    · rw [cpow_def_of_ne_zero f3]; exact exp_ne_zero _
  have f5 : ∀ {a b : ℂ}, |a.im| < 2 * pi / 3 → |b.im| < 2 * pi / 3 →
      0 < ((2 / 3 : ℂ) + (a - b) / (2 * ↑pi * I)).re := by
    intro a b ha hb; rw [add_re, p55, sub_im, show ((2 / 3 : ℂ)).re = 2 / 3 by norm_num]
    have : -(2 / 3 : ℝ) < (a.im - b.im) / (2 * pi) := by
      rw [lt_div_iff₀ (mul_pos two_pos Real.pi_pos)]; linarith [(abs_lt.mp ha).1, (abs_lt.mp hb).2]
    linarith
  have f6 : ∀ {a b : ℂ}, thetaQ (dualBase q' : ℂ) (exp (a - b)) ≠ 0 →
      thetaQ (q' : ℂ) ((q' : ℂ) ^ ((a - b) / (2 * ↑pi * I))) /
        sin ((a - b) / (2 * I)) ≠ 0 := fun h =>
    div_ne_zero (fun h0 => h ((q8 hq'0 hq'1 _).mpr ((q9 hq'0 hq'1 _).mp h0))) (p83 hq'0 hq'1 h)
  have f7 : ∀ w : ℂ, (q' : ℂ) ^ w ≠ 0 := fun w => by
    rw [k2 hq'0]; exact exp_ne_zero _
  unfold qSmirnovPrefactor
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_)
    (exp_ne_zero _)) (f7 _)) ?_)
    (mul_ne_zero (mul_ne_zero (f6 hxy') (f6 hyz')) (f6 hzx'))
  · exact div_ne_zero (by simpa only [neg_mul] using neg_ne_zero.mpr w3)
      (pow_ne_zero 9 f2)
  · exact div_ne_zero (pow_ne_zero 2 (f4 (by norm_num))) (f4 (by norm_num))
  · exact div_ne_zero (f7 _) (pow_ne_zero 2 f3)
  · exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (f4 (f5 hx hy)) (f4 (f5 hy hx))) (f4 (f5 hy hz)))
      (f4 (f5 hz hy))) (f4 (f5 hz hx))) (f4 (f5 hx hz))

/-- Complete resolution of MathOverflow 286612: there exists a closed-form finite rational
combination of exponential products and `theta_q` functions (with no extraneous `q`-powers),
namely `fClosedForm`, that is symmetric in `(x, y, z)` and simultaneously satisfies the
diagonal translation law (1), both forms of the special-value identity (2), the small-`q`
expansion (3) to `O(q^2)`, the dual `q_1 -> 0^+` asymptotic (4) both for all real parameters
and in the complex strip `max |Im(x_j - x_k)| < 2 * pi / 3`, and the full `q`-analog of
F. A. Smirnov's quantum field theory integral (5) across `|Im(beta_j)| < 2 * pi / 3`. -/
theorem mathoverflow_286612 :
    ∃ f : ℝ → ℂ → ℂ → ℂ → ℂ,
      IsFiniteThetaRational f ∧
      (∀ q : ℝ, ∀ x y z : ℂ,
        f q y x z = f q x y z ∧ f q x z y = f q x y z ∧ f q y z x = f q x y z) ∧
      (∀ q : ℝ, ∀ x y z c : ℂ,
        f q (x + c) (y + c) (z + c) = Complex.exp c * f q x y z) ∧
      (∀ q : ℝ, 0 < q → q < 1 → ∀ z : ℂ,
        thetaQ (q : ℂ) (Complex.exp (-z)) ≠ 0 →
        thetaQ (q : ℂ) (Complex.exp (2 * (Real.pi : ℂ) * Complex.I / 3 - z)) ≠ 0 →
        f q (2 * (Real.pi : ℂ) * Complex.I / 3) 0 z =
            (Complex.exp z - 1) *
              thetaQ (q : ℂ) (Complex.exp (4 * (Real.pi : ℂ) * Complex.I / 3 - z)) /
              thetaQ (q : ℂ) (Complex.exp (-z)) ∧
          f q (2 * (Real.pi : ℂ) * Complex.I / 3) 0 z =
            (Complex.exp z - 1) * Complex.exp (-((Real.pi : ℂ) * Complex.I) / 3) *
              (dualBase q : ℂ) ^
                ((-1 / 9 : ℂ) + z / (6 * (Real.pi : ℂ) * Complex.I)) *
              thetaQ (dualBase q : ℂ)
                ((dualBase q : ℂ) ^
                  ((1 / 3 : ℂ) + z / (2 * (Real.pi : ℂ) * Complex.I))) /
              thetaQ (dualBase q : ℂ)
                ((dualBase q : ℂ) ^ (z / (2 * (Real.pi : ℂ) * Complex.I)))) ∧
      (∀ x y z : ℂ,
        Complex.exp x ≠ Complex.exp y →
        Complex.exp y ≠ Complex.exp z →
        Complex.exp z ≠ Complex.exp x →
        ∃ C δ : ℝ, 0 < δ ∧ ∀ q : ℝ, 0 < q → q < δ →
          ‖f q x y z - (smallQLeading x y z + (q : ℂ) * smallQFirstCoeff x y z)‖ ≤
            C * q ^ 2) ∧
      (∀ x y z : ℝ,
        ∃ C δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ q : ℝ, δ < q → q < 1 →
          dualAsympDen (dualBase q) (x : ℂ) (y : ℂ) (z : ℂ) ≠ 0 →
          ‖(dualBase q : ℂ) ^ (2 / 9 : ℂ) *
                dualAsympDen (dualBase q) (x : ℂ) (y : ℂ) (z : ℂ) *
                f q (x : ℂ) (y : ℂ) (z : ℂ) -
              Complex.exp (-((Real.pi : ℂ) * Complex.I) / 3) *
                dualAsympNum (dualBase q) (x : ℂ) (y : ℂ) (z : ℂ)‖ ≤
            C * (dualBase q) ^ (1 / 3 : ℝ)) ∧
      (∀ x y z : ℂ,
        x.im ≠ y.im → y.im ≠ z.im → z.im ≠ x.im →
        max |x.im - y.im| (max |y.im - z.im| |z.im - x.im|) < 2 * Real.pi / 3 →
        ∃ C δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ q : ℝ, δ < q → q < 1 →
          dualAsympDen (dualBase q) x y z ≠ 0 ∧
          dualAsympLeading (dualBase q) x y z ≠ 0 ∧
          ‖f q x y z - dualAsympLeading (dualBase q) x y z‖ ≤
            C * ‖dualAsympLeading (dualBase q) x y z‖ *
              (dualBase q) ^
                (1 / 3 -
                  max |x.im - y.im| (max |y.im - z.im| |z.im - x.im|) /
                    (2 * Real.pi))) ∧
      (∀ q : ℝ, 0 < q → q < 1 → ∀ β₁ β₂ β₃ : ℂ,
        |β₁.im| < 2 * Real.pi / 3 →
        |β₂.im| < 2 * Real.pi / 3 →
        |β₃.im| < 2 * Real.pi / 3 →
        thetaQ (dualBase q : ℂ) (Complex.exp (β₁ - β₂)) ≠ 0 →
        thetaQ (dualBase q : ℂ) (Complex.exp (β₂ - β₃)) ≠ 0 →
        thetaQ (dualBase q : ℂ) (Complex.exp (β₃ - β₁)) ≠ 0 →
        MeasureTheory.Integrable
            (fun x : ℝ => qSmirnovIntegrand q β₁ β₂ β₃ (x : ℂ)) ∧
          (∫ x : ℝ, qSmirnovIntegrand q β₁ β₂ β₃ (x : ℂ)) =
            qSmirnovPrefactor q β₁ β₂ β₃ * f (dualBase q) β₁ β₂ β₃) := by
  refine ⟨fClosedForm, fClosedForm_isFiniteThetaRational, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q x y z
    obtain ⟨h1, h2, h3, _⟩ := fClosedForm_symmetric_and_shift q x y z 0; exact ⟨h1, h2, h3⟩
  · exact fun q x y z c => (fClosedForm_symmetric_and_shift q x y z c).2.2.2
  · exact fun q hq0 hq1 z hz1 hz2 => fClosedForm_special_value hq0 hq1 z hz1 hz2
  · exact fClosedForm_small_q_expansion
  · exact fClosedForm_dual_asymptotic_real
  · exact fClosedForm_dual_asymptotic_strip
  · exact fun q hq0 hq1 β₁ β₂ β₃ h1 h2 h3 ht12 ht23 ht31 =>
      q_smirnov_integral_closed_form hq0 hq1 h1 h2 h3 ht12 ht23 ht31

end Mathoverflow286612

open OMA.S_mo_286612 in
theorem OMA.solution : type_of% @OMA.S_mo_286612.main := by
  obtain ⟨f, ⟨num, den, hden, heq⟩, hsym, hsh, hsp, hsm, hdr, hds, hint⟩ :=
    Mathoverflow286612.mathoverflow_286612
  let tr : Mathoverflow286612.ThetaTerm → ThetaTerm :=
    fun t => ⟨t.coeff, t.expWeight, t.factors⟩
  have htr : ∀ (ts : List Mathoverflow286612.ThetaTerm) (q : ℝ) (x y z : ℂ),
      evalThetaSum (ts.map tr) q x y z = Mathoverflow286612.evalThetaSum ts q x y z := by
    intro ts q x y z
    unfold evalThetaSum Mathoverflow286612.evalThetaSum
    rw [List.map_map]
    rfl
  refine ⟨f, ⟨num.map tr, den.map tr, fun q hq0 hq1 => ?_, fun q x y z hq0 hq1 hne => ?_⟩,
    hsym, hsh, hsp, hsm, hdr, hds, hint⟩
  · obtain ⟨x, y, z, hne⟩ := hden q hq0 hq1
    exact ⟨x, y, z, by rwa [htr]⟩
  · rw [htr, htr]
    exact heq q x y z hq0 hq1 (by rwa [htr] at hne)
