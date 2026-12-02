import OMAStatements.S_mo_256685

namespace Mathoverflow256685

open Complex Filter Topology
open scoped BigOperators Real

/-- The primitive cube root of unity $\zeta_3 = e^{2\pi i/3}$. -/
noncomputable def zeta3 : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)

/-- The auxiliary Dedekind eta quotient
$u(\tau) = \eta((\tau+2)/6)\eta((\tau-3)/6) / (\eta(\tau/6)\eta((\tau-1)/6))$. -/
noncomputable def etaQuotU (τ : ℂ) : ℂ :=
  ModularForm.eta ((τ + 2) / 6) * ModularForm.eta ((τ - 3) / 6) /
    (ModularForm.eta (τ / 6) * ModularForm.eta ((τ - 1) / 6))

/-- The eta quotient $\alpha(\tau) = u(\tau) + u(\tau)^{-1}$. -/
noncomputable def alpha (τ : ℂ) : ℂ :=
  let u := ModularForm.eta ((τ + 2) / 6) * ModularForm.eta ((τ - 3) / 6) /
    (ModularForm.eta (τ / 6) * ModularForm.eta ((τ - 1) / 6))
  u + u⁻¹

/-- The Somos--McKay--Thompson eta quotient $\beta(\tau)$ (cf. OEIS A227587). -/
noncomputable def beta (τ : ℂ) : ℂ :=
  -1 - (ModularForm.eta (2 * τ / 3) * ModularForm.eta τ ^ 4 * ModularForm.eta (6 * τ) /
    (ModularForm.eta (τ / 3) ^ 2 * ModularForm.eta (2 * τ) ^ 2 * ModularForm.eta (3 * τ) ^ 2)) ^ 2

/-! ### Section 1: $q$-Pochhammer Products and Self-Contained Jacobi Triple Product -/

private lemma zeta3_cubed : zeta3 ^ 3 = 1 := by
  rw [zeta3, ← Complex.exp_nat_mul]
  have h : (3 : ℕ) * (2 * (Real.pi : ℂ) * Complex.I / 3) = 2 * Real.pi * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_two_pi_mul_I]

private lemma zeta3_ne_one : zeta3 ≠ 1 := by
  intro h
  have him : zeta3.im = Real.sin (2 * Real.pi / 3) := by
    have heq : 2 * (Real.pi : ℂ) * Complex.I / 3 = ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [zeta3, heq, Complex.exp_mul_I]
    norm_cast
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero, zero_add]
  rw [h, Complex.one_im] at him
  have hpos : 0 < Real.sin (2 * Real.pi / 3) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  linarith

private lemma zeta3_ne_zero : zeta3 ≠ 0 := Complex.exp_ne_zero _

private lemma zeta3_geom : 1 + zeta3 + zeta3 ^ 2 = 0 := by
  have hfac : (zeta3 - 1) * (1 + zeta3 + zeta3 ^ 2) = 0 := by
    calc (zeta3 - 1) * (1 + zeta3 + zeta3 ^ 2) = zeta3 ^ 3 - 1 := by ring
      _ = 0 := by rw [zeta3_cubed, sub_self]
  exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr zeta3_ne_one)

private lemma norm_zeta3 : ‖zeta3‖ = 1 := by
  have heq : 2 * (Real.pi : ℂ) * Complex.I / 3 = ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [zeta3, heq, Complex.norm_exp_ofReal_mul_I]

private lemma cube_factor (w : ℂ) :
    (1 - w) * (1 - zeta3 * w) * (1 - zeta3 ^ 2 * w) = 1 - w ^ 3 := by
  have hz3 := zeta3_cubed
  have hzg := zeta3_geom
  have hz2 : zeta3 ^ 2 = -1 - zeta3 := by linear_combination hzg
  calc (1 - w) * (1 - zeta3 * w) * (1 - zeta3 ^ 2 * w)
      = 1 - (1 + zeta3 + zeta3 ^ 2) * w + (zeta3 + zeta3 ^ 2 + zeta3 ^ 3) * w ^ 2 -
          zeta3 ^ 3 * w ^ 3 := by ring
    _ = 1 - w ^ 3 := by rw [hzg, hz3, hz2]; ring

/-- Infinite $q$-Pochhammer symbol $(a; q)_\infty = \prod_{m \ge 0} (1 - a q^m)$. -/
private noncomputable def poch (a q : ℂ) : ℂ := ∏' m : ℕ, (1 - a * q ^ m)

/-- Euler product $(q; q)_\infty = \prod_{m \ge 0} (1 - q^{m+1})$. -/
private noncomputable def euler (q : ℂ) : ℂ := ∏' m : ℕ, (1 - q ^ (m + 1))

private lemma euler_eq_poch (q : ℂ) : euler q = poch q q := by
  unfold euler poch
  congr 1; ext m; rw [pow_succ']

private lemma summable_norm_poch (a : ℂ) {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun m : ℕ => ‖-(a * q ^ m)‖ := by
  have hs : Summable fun m : ℕ => ‖a‖ * ‖q‖ ^ m :=
    (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left ‖a‖
  refine hs.congr fun m => ?_
  rw [norm_neg, norm_mul, norm_pow]

private lemma multipliable_poch (a : ℂ) {q : ℂ} (hq : ‖q‖ < 1) :
    Multipliable fun m : ℕ => 1 - a * q ^ m := by
  have h := multipliable_one_add_of_summable (f := fun m : ℕ => -(a * q ^ m))
    (summable_norm_poch a hq)
  simpa only [sub_eq_add_neg] using h

private lemma tendsto_poch (a : ℂ) {q : ℂ} (hq : ‖q‖ < 1) :
    Tendsto (fun N : ℕ => ∏ m ∈ Finset.range N, (1 - a * q ^ m)) atTop (nhds (poch a q)) :=
  (multipliable_poch a hq).hasProd.tendsto_prod_nat

private lemma tendsto_euler {q : ℂ} (hq : ‖q‖ < 1) :
    Tendsto (fun N : ℕ => ∏ m ∈ Finset.range N, (1 - q ^ (m + 1))) atTop (nhds (euler q)) := by
  rw [euler_eq_poch]
  simpa only [pow_succ'] using tendsto_poch q hq

private lemma poch_ne_zero {a q : ℂ} (hq : ‖q‖ < 1) (hne : ∀ m : ℕ, 1 - a * q ^ m ≠ 0) :
    poch a q ≠ 0 := by
  have h := tprod_one_add_ne_zero_of_summable (f := fun m : ℕ => -(a * q ^ m))
    (fun m => by simpa only [← sub_eq_add_neg] using hne m) (summable_norm_poch a hq)
  simpa only [poch, sub_eq_add_neg] using h

private lemma euler_ne_zero {q : ℂ} (hq : ‖q‖ < 1) : euler q ≠ 0 := by
  rw [euler_eq_poch]
  refine poch_ne_zero hq fun m h => ?_
  have h1 : q ^ (m + 1) = 1 := by rw [← pow_succ'] at h; linear_combination -h
  have hn : ‖q‖ ^ (m + 1) = 1 := by rw [← norm_pow, h1, norm_one]
  have hlt : ‖q‖ ^ (m + 1) < 1 := pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero m)
  linarith

private lemma poch_step (a : ℂ) {q : ℂ} (hq : ‖q‖ < 1) :
    poch a q = (1 - a) * poch (a * q) q := by
  have h1 : Tendsto (fun N : ℕ => ∏ m ∈ Finset.range (N + 1), (1 - a * q ^ m))
      atTop (nhds (poch a q)) :=
    (tendsto_poch a hq).comp (tendsto_add_atTop_nat 1)
  have h2 : Tendsto (fun N : ℕ => (1 - a) * ∏ m ∈ Finset.range N, (1 - a * q * q ^ m))
      atTop (nhds ((1 - a) * poch (a * q) q)) :=
    (tendsto_poch (a * q) hq).const_mul (1 - a)
  refine tendsto_nhds_unique h1 (h2.congr fun N => ?_)
  rw [Finset.prod_range_succ', pow_zero, mul_one, mul_comm]
  congr 1; refine Finset.prod_congr rfl fun m _ => by ring

private lemma prod_range_two_mul {M : Type*} [CommMonoid M] (f : ℕ → M) (N : ℕ) :
    ∏ m ∈ Finset.range (2 * N), f m =
      (∏ k ∈ Finset.range N, f (2 * k)) * (∏ k ∈ Finset.range N, f (2 * k + 1)) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, Finset.prod_range_succ, Finset.prod_range_succ, ih,
      Finset.prod_range_succ, Finset.prod_range_succ]
    simp only [mul_assoc, mul_left_comm, mul_comm]

private lemma prod_range_three_mul {M : Type*} [CommMonoid M] (f : ℕ → M) (N : ℕ) :
    ∏ m ∈ Finset.range (3 * N), f m =
      (∏ k ∈ Finset.range N, f (3 * k)) * (∏ k ∈ Finset.range N, f (3 * k + 1)) *
        (∏ k ∈ Finset.range N, f (3 * k + 2)) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ,
      ih, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ]
    simp only [mul_assoc, mul_left_comm, mul_comm]

private lemma tendsto_mul_atTop (c : ℕ) (hc : 0 < c) :
    Tendsto (fun N : ℕ => c * N) atTop atTop :=
  tendsto_atTop_atTop.mpr fun b => ⟨b, fun N hN =>
    le_trans (by simpa using Nat.mul_le_mul_right b hc) (Nat.mul_le_mul_left c hN)⟩

private lemma norm_pow_lt_one {q : ℂ} (hq : ‖q‖ < 1) {k : ℕ} (hk : 0 < k) :
    ‖q ^ k‖ < 1 := by
  rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (Nat.ne_of_gt hk)

private lemma poch_even_odd (a : ℂ) {q : ℂ} (hq : ‖q‖ < 1) :
    poch a q = poch a (q ^ 2) * poch (a * q) (q ^ 2) := by
  have hq2 := norm_pow_lt_one hq (by omega : 0 < 2)
  have hL := (tendsto_poch a hq).comp (tendsto_mul_atTop 2 (by omega))
  have hR := (tendsto_poch a hq2).mul (tendsto_poch (a * q) hq2)
  refine tendsto_nhds_unique hL (hR.congr fun N => ?_)
  dsimp only [Function.comp_def]
  rw [prod_range_two_mul]
  congr 1
  · refine Finset.prod_congr rfl fun k _ => by rw [← pow_mul]
  · refine Finset.prod_congr rfl fun k _ => by rw [← pow_mul, mul_assoc, ← pow_succ']

private lemma poch_mod3 (a : ℂ) {q : ℂ} (hq : ‖q‖ < 1) :
    poch a q = poch a (q ^ 3) * poch (a * q) (q ^ 3) * poch (a * q ^ 2) (q ^ 3) := by
  have hq3 := norm_pow_lt_one hq (by omega : 0 < 3)
  have hL := (tendsto_poch a hq).comp (tendsto_mul_atTop 3 (by omega))
  have hR := ((tendsto_poch a hq3).mul (tendsto_poch (a * q) hq3)).mul
    (tendsto_poch (a * q ^ 2) hq3)
  refine tendsto_nhds_unique hL (hR.congr fun N => ?_)
  dsimp only [Function.comp_def]
  rw [prod_range_three_mul]
  congr 1
  · congr 1
    · refine Finset.prod_congr rfl fun k _ => by rw [← pow_mul]
    · refine Finset.prod_congr rfl fun k _ => by rw [← pow_mul, mul_assoc, ← pow_succ']
  · refine Finset.prod_congr rfl fun k _ => by rw [← pow_mul, mul_assoc, ← pow_add, add_comm 2]

private lemma euler_split_parity {q : ℂ} (hq : ‖q‖ < 1) :
    euler q = poch q (q ^ 2) * euler (q ^ 2) := by
  rw [euler_eq_poch q, poch_even_odd q hq, euler_eq_poch (q ^ 2), sq q]

private lemma euler_split_mod3 {q : ℂ} (hq : ‖q‖ < 1) :
    euler q = poch q (q ^ 3) * poch (q ^ 2) (q ^ 3) * euler (q ^ 3) := by
  rw [euler_eq_poch q, poch_mod3 q hq, euler_eq_poch (q ^ 3)]
  have h2 : q * q = q ^ 2 := (sq q).symm
  have h3 : q * q ^ 2 = q ^ 3 := by ring
  rw [h2, h3]

private lemma poch_neg_mul {q : ℂ} (hq : ‖q‖ < 1) :
    poch (-q) q * poch q (q ^ 2) = 1 := by
  have hq2 := norm_pow_lt_one hq (by omega : 0 < 2)
  have he : euler (q ^ 2) = poch (-q) q * poch q (q ^ 2) * euler (q ^ 2) := by
    have h1 : euler q = poch q (q ^ 2) * euler (q ^ 2) := euler_split_parity hq
    have h2 : poch (-q) q * euler q = euler (q ^ 2) := by
      refine tendsto_nhds_unique ((tendsto_poch (-q) hq).mul (tendsto_euler hq))
        ((tendsto_euler hq2).congr fun N => ?_)
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun m _ => by ring
    calc euler (q ^ 2) = poch (-q) q * euler q := h2.symm
      _ = poch (-q) q * poch q (q ^ 2) * euler (q ^ 2) := by rw [h1, mul_assoc]
  exact mul_right_cancel₀ (euler_ne_zero hq2) (by rw [one_mul]; exact he.symm)

private lemma euler_mul_neg {q : ℂ} (hq : ‖q‖ < 1) :
    euler q * euler (-q) * euler (q ^ 4) = euler (q ^ 2) ^ 3 := by
  have hq2 := norm_pow_lt_one hq (by omega : 0 < 2)
  have hL := ((tendsto_euler hq).mul (tendsto_euler (by simpa using hq : ‖-q‖ < 1))).comp
    (tendsto_mul_atTop 2 (by omega))
  have hmid : euler q * euler (-q) = poch (q ^ 2) (q ^ 4) * euler (q ^ 2) ^ 2 := by
    have hq4 := norm_pow_lt_one hq (by omega : 0 < 4)
    refine tendsto_nhds_unique hL
      (((tendsto_poch (q ^ 2) hq4).mul ((tendsto_euler hq2).pow 2)).congr fun N => ?_)
    dsimp only [Function.comp_def]
    rw [← Finset.prod_mul_distrib, prod_range_two_mul, pow_two (∏ _ ∈ _, _),
      ← Finset.prod_mul_distrib]
    congr 1
    · refine Finset.prod_congr rfl fun k _ => ?_
      have hodd : (-q) ^ (2 * k + 1) = -(q ^ (2 * k + 1)) := Odd.neg_pow ⟨k, rfl⟩ q
      rw [hodd]; ring
    · refine Finset.prod_congr rfl fun k _ => ?_
      have heven : (-q) ^ (2 * k + 1 + 1) = q ^ (2 * k + 2) :=
        Even.neg_pow ⟨k + 1, by omega⟩ q
      rw [heven]; ring
  have hsp : poch (q ^ 2) (q ^ 4) * euler (q ^ 4) = euler (q ^ 2) := by
    have h := euler_split_parity hq2
    have h4 : (q ^ 2) ^ 2 = q ^ 4 := by ring
    rw [h4] at h; exact h.symm
  calc euler q * euler (-q) * euler (q ^ 4)
      = poch (q ^ 2) (q ^ 4) * euler (q ^ 4) * euler (q ^ 2) ^ 2 := by rw [hmid]; ring
    _ = euler (q ^ 2) ^ 3 := by rw [hsp]; ring

private lemma euler_cube_norm {q : ℂ} (hq : ‖q‖ < 1) :
    euler q * euler (zeta3 * q) * euler (zeta3 ^ 2 * q) * euler (q ^ 9) = euler (q ^ 3) ^ 4 := by
  have h1 : ‖zeta3 * q‖ < 1 := by rwa [norm_mul, norm_zeta3, one_mul]
  have h2 : ‖zeta3 ^ 2 * q‖ < 1 := by rwa [norm_mul, norm_pow, norm_zeta3, one_pow, one_mul]
  have hq3 := norm_pow_lt_one hq (by omega : 0 < 3)
  have hq9 := norm_pow_lt_one hq (by omega : 0 < 9)
  have hprod : euler q * euler (zeta3 * q) * euler (zeta3 ^ 2 * q) =
      poch (q ^ 3) (q ^ 9) * poch (q ^ 6) (q ^ 9) * euler (q ^ 3) ^ 3 := by
    have hL := (((tendsto_euler hq).mul (tendsto_euler h1)).mul (tendsto_euler h2)).comp
      (tendsto_mul_atTop 3 (by omega))
    have hR := (((tendsto_poch (q ^ 3) hq9).mul (tendsto_poch (q ^ 6) hq9)).mul
      ((tendsto_euler hq3).pow 3))
    refine tendsto_nhds_unique hL (hR.congr fun N => ?_)
    dsimp only [Function.comp_def]
    have hmerge : ∀ m : ℕ,
        (1 - q ^ (m + 1)) * (1 - (zeta3 * q) ^ (m + 1)) * (1 - (zeta3 ^ 2 * q) ^ (m + 1)) =
          if (m + 1) % 3 = 0 then (1 - q ^ (m + 1)) ^ 3 else 1 - q ^ (3 * (m + 1)) := by
      intro m
      rw [mul_pow, mul_pow, ← pow_mul, show 2 * (m + 1) = (m + 1) * 2 by ring, pow_mul]
      have hmod : zeta3 ^ (m + 1) = zeta3 ^ ((m + 1) % 3) := by
        conv_lhs => rw [← Nat.div_add_mod (m + 1) 3]
        rw [pow_add, pow_mul, zeta3_cubed, one_pow, one_mul]
      rw [hmod]
      have hlt : (m + 1) % 3 < 3 := Nat.mod_lt _ (by omega)
      rcases (by omega : (m + 1) % 3 = 0 ∨ (m + 1) % 3 = 1 ∨ (m + 1) % 3 = 2) with hr | hr | hr
      · rw [hr, if_pos rfl]; simp; ring
      · rw [hr, if_neg (by omega), pow_one, cube_factor, ← pow_mul, mul_comm (m + 1) 3]
      · rw [hr, if_neg (by omega)]
        have hz4 : (zeta3 ^ 2) ^ 2 = zeta3 := by
          calc (zeta3 ^ 2) ^ 2 = zeta3 ^ 3 * zeta3 := by ring
            _ = zeta3 := by rw [zeta3_cubed, one_mul]
        rw [hz4]
        calc (1 - q ^ (m + 1)) * (1 - zeta3 ^ 2 * q ^ (m + 1)) * (1 - zeta3 * q ^ (m + 1))
            = (1 - q ^ (m + 1)) * (1 - zeta3 * q ^ (m + 1)) * (1 - zeta3 ^ 2 * q ^ (m + 1)) := by
              ring
          _ = 1 - q ^ (3 * (m + 1)) := by rw [cube_factor, ← pow_mul, mul_comm (m + 1) 3]
    have hL : (∏ m ∈ Finset.range (3 * N), (1 - q ^ (m + 1))) *
          (∏ m ∈ Finset.range (3 * N), (1 - (zeta3 * q) ^ (m + 1))) *
          (∏ m ∈ Finset.range (3 * N), (1 - (zeta3 ^ 2 * q) ^ (m + 1))) =
        ∏ m ∈ Finset.range (3 * N),
          ((1 - q ^ (m + 1)) * (1 - (zeta3 * q) ^ (m + 1)) *
            (1 - (zeta3 ^ 2 * q) ^ (m + 1))) := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    rw [hL, prod_range_three_mul]
    congr 1
    · congr 1
      · refine Finset.prod_congr rfl fun k _ => ?_
        rw [hmerge (3 * k), if_neg (by omega)]; ring
      · refine Finset.prod_congr rfl fun k _ => ?_
        rw [hmerge (3 * k + 1), if_neg (by omega)]; ring
    · rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [hmerge (3 * k + 2), if_pos (by omega)]; ring
  have hsp : poch (q ^ 3) (q ^ 9) * poch (q ^ 6) (q ^ 9) * euler (q ^ 9) = euler (q ^ 3) := by
    have h := euler_split_mod3 hq3
    have h6 : (q ^ 3) ^ 2 = q ^ 6 := by ring
    have h9 : (q ^ 3) ^ 3 = q ^ 9 := by ring
    rw [h6, h9] at h; exact h.symm
  calc euler q * euler (zeta3 * q) * euler (zeta3 ^ 2 * q) * euler (q ^ 9)
      = poch (q ^ 3) (q ^ 9) * poch (q ^ 6) (q ^ 9) * euler (q ^ 9) * euler (q ^ 3) ^ 3 := by
        rw [hprod]; ring
    _ = euler (q ^ 3) ^ 4 := by rw [hsp]; ring

/-- Finite Euler product $(u; u)_k = \prod_{j=0}^{k-1} (1 - u^{j+1})$. -/
private def finPoch (u : ℂ) (k : ℕ) : ℂ := ∏ j ∈ Finset.range k, (1 - u ^ (j + 1))

private lemma finPoch_zero (u : ℂ) : finPoch u 0 = 1 := rfl

private lemma finPoch_succ (u : ℂ) (k : ℕ) :
    finPoch u (k + 1) = finPoch u k * (1 - u ^ (k + 1)) :=
  Finset.prod_range_succ _ k

private lemma finPoch_ne_zero {u : ℂ} (hu : ‖u‖ < 1) (k : ℕ) : finPoch u k ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr fun j _ h => ?_
  have h1 : u ^ (j + 1) = 1 := by linear_combination -h
  have hn : ‖u‖ ^ (j + 1) = 1 := by rw [← norm_pow, h1, norm_one]
  exact absurd hn (ne_of_lt (pow_lt_one₀ (norm_nonneg u) hu (Nat.succ_ne_zero j)))

/-- Symmetric Gaussian $q$-binomial coefficient $\binom{2N}{N + n}_u$ for $n \in \mathbb{Z}$. -/
private noncomputable def qBinom (u : ℂ) (N : ℕ) (n : ℤ) : ℂ :=
  if -↑N ≤ n ∧ n ≤ ↑N then
    finPoch u (2 * N) / (finPoch u (↑N - n).toNat * finPoch u (↑N + n).toNat)
  else 0

private lemma qBinom_step {u : ℂ} (hu : ‖u‖ < 1) (N : ℕ) (n : ℤ)
    (hlo : -(↑(N + 1) : ℤ) ≤ n) (hhi : n ≤ ↑(N + 1)) :
    qBinom u (N + 1) n = (1 + u ^ (2 * N + 1)) * qBinom u N n +
      u ^ (↑N + 1 - n).toNat * qBinom u N (n - 1) +
      u ^ (↑N + 1 + n).toNat * qBinom u N (n + 1) := by
  have hfn := finPoch_ne_zero hu
  rcases eq_or_lt_of_le hlo with rfl | hlo'
  · have h1 : qBinom u (N + 1) (-(↑(N + 1) : ℤ)) = 1 := by
      rw [qBinom, if_pos ⟨le_rfl, by omega⟩]
      have ha : ((↑(N + 1) : ℤ) - -(↑(N + 1) : ℤ)).toNat = 2 * (N + 1) := by omega
      have hb : ((↑(N + 1) : ℤ) + -(↑(N + 1) : ℤ)).toNat = 0 := by omega
      rw [ha, hb, finPoch_zero, mul_one, div_self (hfn _)]
    have h2 : qBinom u N (-(↑(N + 1) : ℤ)) = 0 := by rw [qBinom, if_neg (by omega)]
    have h3 : qBinom u N (-(↑(N + 1) : ℤ) - 1) = 0 := by rw [qBinom, if_neg (by omega)]
    have h4 : qBinom u N (-(↑(N + 1) : ℤ) + 1) = 1 := by
      rw [qBinom, if_pos ⟨by omega, by omega⟩]
      have ha : ((↑N : ℤ) - (-(↑(N + 1) : ℤ) + 1)).toNat = 2 * N := by omega
      have hb : ((↑N : ℤ) + (-(↑(N + 1) : ℤ) + 1)).toNat = 0 := by omega
      rw [ha, hb, finPoch_zero, mul_one, div_self (hfn _)]
    have hc : ((↑N : ℤ) + 1 + -(↑(N + 1) : ℤ)).toNat = 0 := by omega
    rw [h1, h2, h3, h4, hc, pow_zero]; ring
  rcases eq_or_lt_of_le hhi with rfl | hhi'
  · have h1 : qBinom u (N + 1) (↑(N + 1) : ℤ) = 1 := by
      rw [qBinom, if_pos ⟨by omega, le_rfl⟩]
      have ha : ((↑(N + 1) : ℤ) - (↑(N + 1) : ℤ)).toNat = 0 := by omega
      have hb : ((↑(N + 1) : ℤ) + (↑(N + 1) : ℤ)).toNat = 2 * (N + 1) := by omega
      rw [ha, hb, finPoch_zero, one_mul, div_self (hfn _)]
    have h2 : qBinom u N (↑(N + 1) : ℤ) = 0 := by rw [qBinom, if_neg (by omega)]
    have h3 : qBinom u N ((↑(N + 1) : ℤ) + 1) = 0 := by rw [qBinom, if_neg (by omega)]
    have h4 : qBinom u N ((↑(N + 1) : ℤ) - 1) = 1 := by
      rw [qBinom, if_pos ⟨by omega, by omega⟩]
      have ha : ((↑N : ℤ) - ((↑(N + 1) : ℤ) - 1)).toNat = 0 := by omega
      have hb : ((↑N : ℤ) + ((↑(N + 1) : ℤ) - 1)).toNat = 2 * N := by omega
      rw [ha, hb, finPoch_zero, one_mul, div_self (hfn _)]
    have hc : ((↑N : ℤ) + 1 - (↑(N + 1) : ℤ)).toNat = 0 := by omega
    rw [h1, h2, h3, h4, hc, pow_zero]; ring
  -- Interior case `-N ≤ n ≤ N`: set `a = N - n ≥ 0`, `b = N + n ≥ 0`, `a + b = 2 * N`.
  set a : ℕ := (↑N - n).toNat
  set b : ℕ := (↑N + n).toNat
  have hab : a + b = 2 * N := by omega
  have hLHS : qBinom u (N + 1) n =
      finPoch u (2 * N) * (1 - u ^ (2 * N + 1)) * (1 - u ^ (2 * N + 2)) /
        (finPoch u (a + 1) * finPoch u (b + 1)) := by
    rw [qBinom, if_pos ⟨hlo, hhi⟩]
    have h2N : 2 * (N + 1) = 2 * N + 1 + 1 := by omega
    have ha1 : ((↑(N + 1) : ℤ) - n).toNat = a + 1 := by omega
    have hb1 : ((↑(N + 1) : ℤ) + n).toNat = b + 1 := by omega
    rw [h2N, finPoch_succ, finPoch_succ, ha1, hb1]
  have hM : qBinom u N n = finPoch u (2 * N) / (finPoch u a * finPoch u b) := by
    rw [qBinom, if_pos ⟨by omega, by omega⟩]
  have hL : u ^ (↑N + 1 - n).toNat * qBinom u N (n - 1) =
      u ^ (a + 1) * finPoch u (2 * N) * (1 - u ^ b) / (finPoch u (a + 1) * finPoch u b) := by
    have ha1 : (↑N + 1 - n).toNat = a + 1 := by omega
    rw [ha1]
    rcases Nat.eq_zero_or_pos b with hb0 | hbp
    · have h0 : qBinom u N (n - 1) = 0 := by rw [qBinom, if_neg (by omega)]
      rw [h0, hb0, pow_zero, sub_self, mul_zero, mul_zero, zero_div]
    · rw [qBinom, if_pos ⟨by omega, by omega⟩]
      have ha' : (↑N - (n - 1)).toNat = a + 1 := by omega
      have hb' : (↑N + (n - 1)).toNat = b - 1 := by omega
      have hbf : finPoch u b = finPoch u (b - 1) * (1 - u ^ b) := by
        conv_lhs => rw [← Nat.sub_add_cancel hbp]
        rw [finPoch_succ, Nat.sub_add_cancel hbp]
      have h1ne := hfn (b - 1); have h3ne := hfn (a + 1)
      have hub : 1 - u ^ b ≠ 0 := right_ne_zero_of_mul (hbf ▸ hfn b)
      rw [ha', hb', hbf]; field_simp
  have hR : u ^ (↑N + 1 + n).toNat * qBinom u N (n + 1) =
      u ^ (b + 1) * finPoch u (2 * N) * (1 - u ^ a) / (finPoch u a * finPoch u (b + 1)) := by
    have hb1 : (↑N + 1 + n).toNat = b + 1 := by omega
    rw [hb1]
    rcases Nat.eq_zero_or_pos a with ha0 | hap
    · have h0 : qBinom u N (n + 1) = 0 := by rw [qBinom, if_neg (by omega)]
      rw [h0, ha0, pow_zero, sub_self, mul_zero, mul_zero, zero_div]
    · rw [qBinom, if_pos ⟨by omega, by omega⟩]
      have ha' : (↑N - (n + 1)).toNat = a - 1 := by omega
      have hb' : (↑N + (n + 1)).toNat = b + 1 := by omega
      have haf : finPoch u a = finPoch u (a - 1) * (1 - u ^ a) := by
        conv_lhs => rw [← Nat.sub_add_cancel hap]
        rw [finPoch_succ, Nat.sub_add_cancel hap]
      have h1ne := hfn (a - 1); have h3ne := hfn (b + 1)
      have hua : 1 - u ^ a ≠ 0 := right_ne_zero_of_mul (haf ▸ hfn a)
      rw [ha', hb', haf]; field_simp
  rw [hLHS, hM, hL, hR]
  have hfa := hfn a; have hfb := hfn b; have hfa1 := hfn (a + 1); have hfb1 := hfn (b + 1)
  have hpa : finPoch u (a + 1) = finPoch u a * (1 - u ^ a * u) := by
    rw [finPoch_succ, pow_succ]
  have hpb : finPoch u (b + 1) = finPoch u b * (1 - u ^ b * u) := by
    rw [finPoch_succ, pow_succ]
  have hu1 : u ^ (2 * N + 1) = u ^ a * u ^ b * u := by rw [← pow_add, hab, pow_succ]
  have hu2 : u ^ (2 * N + 2) = u ^ a * u ^ b * u ^ 2 := by rw [← pow_add, hab, pow_add]
  have hua1 : 1 - u ^ a * u ≠ 0 := right_ne_zero_of_mul (hpa ▸ hfa1)
  have hub1 : 1 - u ^ b * u ≠ 0 := right_ne_zero_of_mul (hpb ▸ hfb1)
  rw [div_eq_iff (mul_ne_zero hfa1 hfb1), hpa, hpb, pow_succ u a, pow_succ u b, hu1, hu2]
  field_simp; ring

private lemma jacobi_finite {q z : ℂ} (hq : ‖q‖ < 1) (hz : z ≠ 0) (N : ℕ) :
    ∏ m ∈ Finset.range N, ((1 + z * q ^ (2 * m + 1)) * (1 + z⁻¹ * q ^ (2 * m + 1))) =
      ∑ n ∈ Finset.Icc (-(↑N : ℤ)) ↑N,
        qBinom (q ^ 2) N n * q ^ (n ^ 2).toNat * z ^ n := by
  have hq2 := norm_pow_lt_one hq (by omega : 0 < 2)
  induction N with
  | zero =>
    simp [qBinom, finPoch]
  | succ N ih =>
    rw [Finset.prod_range_succ, ih]
    set S := Finset.Icc (-(↑(N + 1) : ℤ)) ↑(N + 1)
    have hfac : (1 + z * q ^ (2 * N + 1)) * (1 + z⁻¹ * q ^ (2 * N + 1)) =
        (1 + (q ^ 2) ^ (2 * N + 1)) + q ^ (2 * N + 1) * z + q ^ (2 * N + 1) * z⁻¹ := by
      have hzz : z * q ^ (2 * N + 1) * (z⁻¹ * q ^ (2 * N + 1)) = (q ^ 2) ^ (2 * N + 1) := by
        calc z * q ^ (2 * N + 1) * (z⁻¹ * q ^ (2 * N + 1))
            = (z * z⁻¹) * (q ^ (2 * N + 1) * q ^ (2 * N + 1)) := by ring
          _ = (q ^ 2) ^ (2 * N + 1) := by rw [mul_inv_cancel₀ hz, one_mul, ← pow_add]; ring
      calc (1 + z * q ^ (2 * N + 1)) * (1 + z⁻¹ * q ^ (2 * N + 1))
          = 1 + q ^ (2 * N + 1) * z + q ^ (2 * N + 1) * z⁻¹ +
              z * q ^ (2 * N + 1) * (z⁻¹ * q ^ (2 * N + 1)) := by ring
        _ = (1 + (q ^ 2) ^ (2 * N + 1)) + q ^ (2 * N + 1) * z + q ^ (2 * N + 1) * z⁻¹ := by
            rw [hzz]; ring
    rw [hfac, mul_add, mul_add, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
    have hs0 : (∑ n ∈ Finset.Icc (-(↑N : ℤ)) ↑N,
          qBinom (q ^ 2) N n * q ^ (n ^ 2).toNat * z ^ n * (1 + (q ^ 2) ^ (2 * N + 1))) =
        ∑ n ∈ S, (1 + (q ^ 2) ^ (2 * N + 1)) * qBinom (q ^ 2) N n *
          q ^ (n ^ 2).toNat * z ^ n := by
      rw [Finset.sum_subset (s₂ := S) (fun n hn => by
        change n ∈ Finset.Icc (-(↑(N + 1) : ℤ)) ↑(N + 1)
        simp only [Finset.mem_Icc] at hn ⊢; omega)
        (fun n _ hn => by
          simp only [Finset.mem_Icc] at hn
          rw [qBinom, if_neg hn, zero_mul, zero_mul, zero_mul])]
      exact Finset.sum_congr rfl fun n _ => by ring
    have hs1 : (∑ m ∈ Finset.Icc (-(↑N : ℤ)) ↑N,
          qBinom (q ^ 2) N m * q ^ (m ^ 2).toNat * z ^ m * (q ^ (2 * N + 1) * z)) =
        ∑ n ∈ S, (q ^ 2) ^ (↑N + 1 - n).toNat * qBinom (q ^ 2) N (n - 1) *
          q ^ (n ^ 2).toNat * z ^ n := by
      have hbij : (∑ m ∈ Finset.Icc (-(↑N : ℤ)) ↑N,
            qBinom (q ^ 2) N m * q ^ (m ^ 2).toNat * z ^ m * (q ^ (2 * N + 1) * z)) =
          ∑ n ∈ Finset.Icc (-(↑N : ℤ) + 1) (↑N + 1),
            (q ^ 2) ^ (↑N + 1 - n).toNat * qBinom (q ^ 2) N (n - 1) *
              q ^ (n ^ 2).toNat * z ^ n := by
        refine Finset.sum_bij (fun m _ => m + 1)
          (fun m hm => by simp only [Finset.mem_Icc] at hm ⊢; omega)
          (fun _ _ _ _ h => by omega)
          (fun n hn => ⟨n - 1, by simp only [Finset.mem_Icc] at hn ⊢; omega, by omega⟩)
          (fun m hm => ?_)
        simp only [Finset.mem_Icc] at hm
        have hsub : m + 1 - 1 = m := by omega
        have hexp : (m ^ 2).toNat + (2 * N + 1) =
            2 * (↑N + 1 - (m + 1)).toNat + ((m + 1) ^ 2).toNat := by
          have h1 : (((m ^ 2).toNat : ℤ)) = m ^ 2 := Int.toNat_of_nonneg (sq_nonneg m)
          have h2 : ((((m + 1) ^ 2).toNat : ℤ)) = (m + 1) ^ 2 :=
            Int.toNat_of_nonneg (sq_nonneg (m + 1))
          have h3 : (((↑N + 1 - (m + 1)).toNat : ℤ)) = ↑N - m :=
            by rw [Int.toNat_of_nonneg (by omega)]; omega
          have hz_eq : ((m ^ 2).toNat + (2 * N + 1) : ℤ) =
              2 * (↑N + 1 - (m + 1)).toNat + ((m + 1) ^ 2).toNat := by
            rw [h1, h2, h3]; ring
          exact Int.ofNat.inj hz_eq
        have hqp : q ^ (m ^ 2).toNat * q ^ (2 * N + 1) =
            (q ^ 2) ^ (↑N + 1 - (m + 1)).toNat * q ^ ((m + 1) ^ 2).toNat := by
          rw [← pow_add, hexp, pow_add, pow_mul]
        have hzp : z ^ m * z = z ^ (m + 1) := by rw [zpow_add_one₀ hz]
        change qBinom (q ^ 2) N m * q ^ (m ^ 2).toNat * z ^ m * (q ^ (2 * N + 1) * z) =
          (q ^ 2) ^ (↑N + 1 - (m + 1)).toNat * qBinom (q ^ 2) N (m + 1 - 1) *
            q ^ ((m + 1) ^ 2).toNat * z ^ (m + 1)
        rw [hsub, ← hzp]; linear_combination qBinom (q ^ 2) N m * (z ^ m * z) * hqp
      rw [hbij]
      exact Finset.sum_subset (fun n hn => by simp only [S, Finset.mem_Icc] at hn ⊢; omega)
        (fun n hnS hn => by
          simp only [S, Finset.mem_Icc] at hnS hn
          rw [qBinom, if_neg (by omega), mul_zero, zero_mul, zero_mul])
    have hs2 : (∑ m ∈ Finset.Icc (-(↑N : ℤ)) ↑N,
          qBinom (q ^ 2) N m * q ^ (m ^ 2).toNat * z ^ m * (q ^ (2 * N + 1) * z⁻¹)) =
        ∑ n ∈ S, (q ^ 2) ^ (↑N + 1 + n).toNat * qBinom (q ^ 2) N (n + 1) *
          q ^ (n ^ 2).toNat * z ^ n := by
      have hbij : (∑ m ∈ Finset.Icc (-(↑N : ℤ)) ↑N,
            qBinom (q ^ 2) N m * q ^ (m ^ 2).toNat * z ^ m * (q ^ (2 * N + 1) * z⁻¹)) =
          ∑ n ∈ Finset.Icc (-(↑N : ℤ) - 1) (↑N - 1),
            (q ^ 2) ^ (↑N + 1 + n).toNat * qBinom (q ^ 2) N (n + 1) *
              q ^ (n ^ 2).toNat * z ^ n := by
        refine Finset.sum_bij (fun m _ => m - 1)
          (fun m hm => by simp only [Finset.mem_Icc] at hm ⊢; omega)
          (fun _ _ _ _ h => by omega)
          (fun n hn => ⟨n + 1, by simp only [Finset.mem_Icc] at hn ⊢; omega, by omega⟩)
          (fun m hm => ?_)
        simp only [Finset.mem_Icc] at hm
        have hadd : m - 1 + 1 = m := by omega
        have hexp : (m ^ 2).toNat + (2 * N + 1) =
            2 * (↑N + 1 + (m - 1)).toNat + ((m - 1) ^ 2).toNat := by
          have h1 : (((m ^ 2).toNat : ℤ)) = m ^ 2 := Int.toNat_of_nonneg (sq_nonneg m)
          have h2 : ((((m - 1) ^ 2).toNat : ℤ)) = (m - 1) ^ 2 :=
            Int.toNat_of_nonneg (sq_nonneg (m - 1))
          have h3 : (((↑N + 1 + (m - 1)).toNat : ℤ)) = ↑N + m :=
            by rw [Int.toNat_of_nonneg (by omega)]; omega
          have hz_eq : ((m ^ 2).toNat + (2 * N + 1) : ℤ) =
              2 * (↑N + 1 + (m - 1)).toNat + ((m - 1) ^ 2).toNat := by
            rw [h1, h2, h3]; ring
          exact Int.ofNat.inj hz_eq
        have hqp : q ^ (m ^ 2).toNat * q ^ (2 * N + 1) =
            (q ^ 2) ^ (↑N + 1 + (m - 1)).toNat * q ^ ((m - 1) ^ 2).toNat := by
          rw [← pow_add, hexp, pow_add, pow_mul]
        have hzp : z ^ m * z⁻¹ = z ^ (m - 1) := by rw [zpow_sub_one₀ hz]
        change qBinom (q ^ 2) N m * q ^ (m ^ 2).toNat * z ^ m * (q ^ (2 * N + 1) * z⁻¹) =
          (q ^ 2) ^ (↑N + 1 + (m - 1)).toNat * qBinom (q ^ 2) N (m - 1 + 1) *
            q ^ ((m - 1) ^ 2).toNat * z ^ (m - 1)
        rw [hadd, ← hzp]; linear_combination qBinom (q ^ 2) N m * (z ^ m * z⁻¹) * hqp
      rw [hbij]
      exact Finset.sum_subset (fun n hn => by simp only [S, Finset.mem_Icc] at hn ⊢; omega)
        (fun n hnS hn => by
          simp only [S, Finset.mem_Icc] at hnS hn
          rw [qBinom, if_neg (by omega), mul_zero, zero_mul, zero_mul])
    rw [hs0, hs1, hs2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n hn => ?_
    simp only [S, Finset.mem_Icc] at hn
    rw [qBinom_step hq2 N n hn.1 hn.2]; ring

private lemma norm_qBinom_bound {u : ℂ} (hu : ‖u‖ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (n : ℤ), ‖qBinom u N n‖ ≤ C := by
  have hr : 0 ≤ ‖u‖ := norm_nonneg u
  have h1r : 0 < 1 - ‖u‖ := sub_pos.mpr hu
  set c : ℝ := 2 / (1 - ‖u‖)
  have hc0 : 0 ≤ c := by positivity
  have hsum : Summable fun j : ℕ => c * ‖u‖ ^ (j + 1) :=
    ((summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one hr hu)).mul_left c
  refine ⟨Real.exp (∑' j : ℕ, c * ‖u‖ ^ (j + 1)), Real.exp_nonneg _, fun N n => ?_⟩
  unfold qBinom
  split_ifs with h
  · set a : ℕ := (↑N - n).toNat
    set b : ℕ := (↑N + n).toNat
    have hab : b + a = 2 * N := by omega
    have hsplit : finPoch u (2 * N) =
        finPoch u b * ∏ j ∈ Finset.range a, (1 - u ^ (b + j + 1)) := by
      rw [← hab]; unfold finPoch
      rw [Finset.prod_range_add]
    have hcancel : finPoch u (2 * N) / (finPoch u a * finPoch u b) =
        ∏ j ∈ Finset.range a, ((1 - u ^ (b + j + 1)) / (1 - u ^ (j + 1))) := by
      rw [hsplit, mul_comm (finPoch u a) (finPoch u b),
        mul_div_mul_left _ _ (finPoch_ne_zero hu b), Finset.prod_div_distrib, finPoch]
    rw [hcancel, norm_prod]
    calc ∏ j ∈ Finset.range a, ‖(1 - u ^ (b + j + 1)) / (1 - u ^ (j + 1))‖
        ≤ ∏ j ∈ Finset.range a, Real.exp (c * ‖u‖ ^ (j + 1)) := by
          have hpr : ∀ k : ℕ, (∀ j < k,
              ‖(1 - u ^ (b + j + 1)) / (1 - u ^ (j + 1))‖ ≤ Real.exp (c * ‖u‖ ^ (j + 1))) →
              ∏ j ∈ Finset.range k, ‖(1 - u ^ (b + j + 1)) / (1 - u ^ (j + 1))‖ ≤
                ∏ j ∈ Finset.range k, Real.exp (c * ‖u‖ ^ (j + 1)) := by
            intro k; induction k with
            | zero => intro _; simp
            | succ k ih =>
              intro hk; rw [Finset.prod_range_succ, Finset.prod_range_succ]
              exact mul_le_mul (ih fun j hj => hk j (Nat.lt_succ_of_lt hj))
                (hk k (Nat.lt_succ_self k)) (norm_nonneg _)
                (Finset.prod_nonneg fun _ _ => Real.exp_nonneg _)
          refine hpr a fun j _ => ?_
          rw [norm_div]
          have hpow1 : ‖u‖ ^ (j + 1) ≤ ‖u‖ := by
            rw [pow_succ']
            exact mul_le_of_le_one_right hr (pow_le_one₀ hr (le_of_lt hu))
          have hden : 1 - ‖u‖ ^ (j + 1) ≤ ‖1 - u ^ (j + 1)‖ := by
            have := norm_sub_norm_le (1 : ℂ) (u ^ (j + 1))
            rwa [norm_one, norm_pow] at this
          have hden_pos : 0 < 1 - ‖u‖ ^ (j + 1) := by linarith
          have hnum : ‖1 - u ^ (b + j + 1)‖ ≤ 1 + ‖u‖ ^ (j + 1) := by
            calc ‖1 - u ^ (b + j + 1)‖ ≤ ‖(1 : ℂ)‖ + ‖u ^ (b + j + 1)‖ := norm_sub_le _ _
              _ = 1 + ‖u‖ ^ (b + j + 1) := by rw [norm_one, norm_pow]
              _ ≤ 1 + ‖u‖ ^ (j + 1) := by
                  have hle : ‖u‖ ^ (b + j + 1) ≤ ‖u‖ ^ (j + 1) := by
                    rw [show b + j + 1 = (j + 1) + b by omega, pow_add]
                    exact mul_le_of_le_one_right (pow_nonneg hr _) (pow_le_one₀ hr (le_of_lt hu))
                  linarith
          have hfrac : ‖1 - u ^ (b + j + 1)‖ / ‖1 - u ^ (j + 1)‖ ≤
              1 + c * ‖u‖ ^ (j + 1) := by
            calc ‖1 - u ^ (b + j + 1)‖ / ‖1 - u ^ (j + 1)‖
                ≤ (1 + ‖u‖ ^ (j + 1)) / (1 - ‖u‖ ^ (j + 1)) :=
                  div_le_div₀ (by positivity) hnum hden_pos hden
              _ = 1 + 2 * ‖u‖ ^ (j + 1) / (1 - ‖u‖ ^ (j + 1)) := by
                  have hne : 1 - ‖u‖ ^ (j + 1) ≠ 0 := ne_of_gt hden_pos
                  field_simp; ring
              _ ≤ 1 + c * ‖u‖ ^ (j + 1) := by
                  simp only [c, add_le_add_iff_left, div_mul_eq_mul_div]
                  exact div_le_div_of_nonneg_left (by positivity) h1r (by linarith)
          exact le_trans hfrac (by linarith [Real.add_one_le_exp (c * ‖u‖ ^ (j + 1))])
      _ = Real.exp (∑ j ∈ Finset.range a, c * ‖u‖ ^ (j + 1)) := (Real.exp_sum _ _).symm
      _ ≤ Real.exp (∑' j : ℕ, c * ‖u‖ ^ (j + 1)) :=
          Real.exp_le_exp.mpr (hsum.sum_le_tsum (Finset.range a) fun j _ => by positivity)
  · rw [norm_zero]; exact Real.exp_nonneg _

private lemma tendsto_qBinom {u : ℂ} (hu : ‖u‖ < 1) (n : ℤ) :
    Tendsto (fun N : ℕ => qBinom u N n) atTop (nhds (euler u)⁻¹) := by
  have heu := euler_ne_zero hu
  have hfp : Tendsto (finPoch u) atTop (nhds (euler u)) := tendsto_euler hu
  have hnum : Tendsto (fun N : ℕ => finPoch u (2 * N)) atTop (nhds (euler u)) :=
    hfp.comp (tendsto_mul_atTop 2 (by omega))
  have hsub : Tendsto (fun N : ℕ => (↑N - n).toNat) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b => ⟨b + n.natAbs, fun N hN => by omega⟩
  have hadd : Tendsto (fun N : ℕ => (↑N + n).toNat) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b => ⟨b + n.natAbs, fun N hN => by omega⟩
  have hlim : Tendsto (fun N : ℕ =>
      finPoch u (2 * N) / (finPoch u (↑N - n).toNat * finPoch u (↑N + n).toNat))
      atTop (nhds (euler u / (euler u * euler u))) :=
    hnum.div ((hfp.comp hsub).mul (hfp.comp hadd)) (mul_ne_zero heu heu)
  have hinv : euler u / (euler u * euler u) = (euler u)⁻¹ := by field_simp
  rw [hinv] at hlim
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop n.natAbs] with N hN
  rw [qBinom, if_pos ⟨by omega, by omega⟩]

private lemma summable_jacobi_norm {q z : ℂ} (hq : ‖q‖ < 1) (hz : z ≠ 0) :
    Summable fun n : ℤ => ‖q‖ ^ (n ^ 2).toNat * ‖z‖ ^ n := by
  set R : ℝ := max ‖z‖ ‖z‖⁻¹
  have hRpos : 0 < R := lt_of_lt_of_le (norm_pos_iff.mpr hz) (le_max_left _ _)
  have hpow_le : ∀ k : ℕ, ‖z‖ ^ (k : ℤ) ≤ R ^ k ∧ ‖z‖ ^ (-(k : ℤ)) ≤ R ^ k := fun k => by
    constructor
    · rw [zpow_natCast]
      exact pow_le_pow_left₀ (norm_nonneg z) (le_max_left _ _) k
    · rw [zpow_neg, zpow_natCast, ← inv_pow]
      exact pow_le_pow_left₀ (inv_nonneg.mpr (norm_nonneg z)) (le_max_right _ _) k
  have hnat : Summable fun k : ℕ => ‖q‖ ^ (k ^ 2) * R ^ k := by
    rcases eq_or_lt_of_le (norm_nonneg q) with hq0 | hqpos
    · refine summable_of_ne_finset_zero (s := {0}) fun k hk => ?_
      have hk0 : k ≠ 0 := by simpa using hk
      rw [← hq0, zero_pow (pow_ne_zero 2 hk0), zero_mul]
    · obtain ⟨K, hK⟩ : ∃ K : ℕ, ‖q‖ ^ K * R ≤ 1 := by
        obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (inv_pos.mpr hRpos) hq
        exact ⟨K, by
          have := mul_le_mul_of_nonneg_right (le_of_lt hK) (le_of_lt hRpos)
          rwa [inv_mul_cancel₀ (ne_of_gt hRpos)] at this⟩
      have hgeom : Summable fun k : ℕ => ‖q‖ ^ k :=
        summable_geometric_of_lt_one (le_of_lt hqpos) hq
      refine (summable_nat_add_iff (K + 1)).mp
        (Summable.of_nonneg_of_le (fun _ => by positivity) (fun m => ?_)
          ((summable_nat_add_iff (K + 1)).mpr hgeom))
      have hsq : (m + (K + 1)) ^ 2 = (m + (K + 1)) + K * (m + (K + 1)) + m * (m + (K + 1)) := by
        ring
      calc ‖q‖ ^ ((m + (K + 1)) ^ 2) * R ^ (m + (K + 1))
          = ‖q‖ ^ (m + (K + 1)) * (‖q‖ ^ K * R) ^ (m + (K + 1)) *
              ‖q‖ ^ (m * (m + (K + 1))) := by rw [hsq, pow_add, pow_add, mul_pow, pow_mul]; ring
        _ ≤ ‖q‖ ^ (m + (K + 1)) * 1 * 1 := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left
              (pow_le_one₀ (by positivity) hK) (by positivity))
              (pow_le_one₀ (le_of_lt hqpos) (le_of_lt hq)) (by positivity) (by positivity)
        _ = ‖q‖ ^ (m + (K + 1)) := by ring
  refine summable_int_iff_summable_nat_and_neg.mpr ⟨?_, ?_⟩
  · refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_) hnat
    have htk : (((k : ℤ) ^ 2).toNat) = k ^ 2 := by
      have : ((k : ℤ) ^ 2) = ((k ^ 2 : ℕ) : ℤ) := by push_cast; ring
      rw [this, Int.toNat_natCast]
    rw [htk]; exact mul_le_mul_of_nonneg_left (hpow_le k).1 (by positivity)
  · refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_) hnat
    have htk : (((-(k : ℤ)) ^ 2).toNat) = k ^ 2 := by
      have : ((-(k : ℤ)) ^ 2) = ((k ^ 2 : ℕ) : ℤ) := by push_cast; ring
      rw [this, Int.toNat_natCast]
    rw [htk]; exact mul_le_mul_of_nonneg_left (hpow_le k).2 (by positivity)

/-- **Jacobi's Triple Product Identity** on the open unit disc: for $\|q\| < 1$ and $z \ne 0$,
$\sum_{n \in \mathbb{Z}} z^n q^{n^2} = (q^2; q^2)_\infty (-zq; q^2)_\infty (-z^{-1}q; q^2)_\infty$.
-/
private lemma jacobi_triple_product {q z : ℂ} (hq : ‖q‖ < 1) (hz : z ≠ 0) :
    HasSum (fun n : ℤ => z ^ n * q ^ (n ^ 2).toNat)
      (euler (q ^ 2) * poch (-z * q) (q ^ 2) * poch (-z⁻¹ * q) (q ^ 2)) := by
  have hq2 := norm_pow_lt_one hq (by omega : 0 < 2)
  obtain ⟨C, _, hC⟩ := norm_qBinom_bound hq2
  set F : ℕ → ℤ → ℂ := fun N n => qBinom (q ^ 2) N n * q ^ (n ^ 2).toNat * z ^ n
  set g : ℤ → ℂ := fun n => (euler (q ^ 2))⁻¹ * q ^ (n ^ 2).toNat * z ^ n
  set bound : ℤ → ℝ := fun n => C * (‖q‖ ^ (n ^ 2).toNat * ‖z‖ ^ n)
  have hbound_sum : Summable bound := (summable_jacobi_norm hq hz).mul_left C
  have hF_le : ∀ N n, ‖F N n‖ ≤ bound n := fun N n => by
    simp only [F, bound, norm_mul, norm_pow, norm_zpow, mul_assoc]
    exact mul_le_mul_of_nonneg_right (hC N n) (mul_nonneg (pow_nonneg (norm_nonneg q) _)
      (zpow_nonneg (norm_nonneg z) n))
  have hF_lim : ∀ n : ℤ, Tendsto (fun N => F N n) atTop (nhds (g n)) := fun n =>
    ((tendsto_qBinom hq2 n).mul_const _).mul_const _
  have hF_sum : ∀ N : ℕ, Summable (F N) := fun N =>
    Summable.of_norm_bounded hbound_sum (hF_le N)
  have hg_le : ∀ n : ℤ, ‖g n‖ ≤ C * (‖q‖ ^ (n ^ 2).toNat * ‖z‖ ^ n) := fun n =>
    le_of_tendsto (continuous_norm.continuousAt.tendsto.comp (hF_lim n))
      (Eventually.of_forall fun N => hF_le N n)
  have hg_sum : Summable g := Summable.of_norm_bounded hbound_sum hg_le
  have htsum_lim : Tendsto (fun N => ∑' n : ℤ, F N n) atTop (nhds (∑' n : ℤ, g n)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hs_ex : ∃ s : Finset ℤ,
        (∑' n : ℤ, C * (‖q‖ ^ (n ^ 2).toNat * ‖z‖ ^ n)) -
          (∑ n ∈ s, C * (‖q‖ ^ (n ^ 2).toNat * ‖z‖ ^ n)) < ε / 4 := by
      obtain ⟨s, hs⟩ := eventually_atTop.mp
        (Metric.tendsto_nhds.mp hbound_sum.hasSum (ε / 4) (by linarith))
      refine ⟨s, ?_⟩
      have hd := hs s (le_refl s)
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr
        (hbound_sum.sum_le_tsum s fun n _ => le_trans (norm_nonneg (g n)) (hg_le n)))] at hd
      linarith
    obtain ⟨s, hs⟩ := hs_ex
    have hfin : Tendsto (fun N => ∑ n ∈ s, F N n) atTop (nhds (∑ n ∈ s, g n)) :=
      tendsto_finsetSum s fun n _ => hF_lim n
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hfin (ε / 2) (by linarith)
    refine ⟨M, fun N hN => ?_⟩
    rw [dist_eq_norm]
    have hbn : ∀ n : ℤ, 0 ≤ C * (‖q‖ ^ (n ^ 2).toNat * ‖z‖ ^ n) :=
      fun n => le_trans (norm_nonneg (g n)) (hg_le n)
    have hsplit : (∑' n : ℤ, F N n) - (∑' n : ℤ, g n) =
        ((∑ n ∈ s, F N n) - (∑ n ∈ s, g n)) +
          ∑' n : {x : ℤ // x ∉ s}, (F N n - g n) := by
      have h1 : (∑ n ∈ s, F N n) + ∑' n : {x : ℤ // x ∉ s}, F N n = ∑' n : ℤ, F N n :=
        (hF_sum N).sum_add_tsum_compl (s := s)
      have h2 : (∑ n ∈ s, g n) + ∑' n : {x : ℤ // x ∉ s}, g n = ∑' n : ℤ, g n :=
        hg_sum.sum_add_tsum_compl (s := s)
      have h3 : (∑' n : {x : ℤ // x ∉ s}, (F N n - g n)) =
          (∑' n : {x : ℤ // x ∉ s}, F N n) - ∑' n : {x : ℤ // x ∉ s}, g n :=
        ((hF_sum N).subtype (· ∉ s)).tsum_sub (hg_sum.subtype (· ∉ s))
      rw [h3]; linear_combination -h1 + h2
    have hcompl_le : ‖∑' n : {x : ℤ // x ∉ s}, (F N n - g n)‖ ≤
        2 * ((∑' n : ℤ, C * (‖q‖ ^ (n ^ 2).toNat * ‖z‖ ^ n)) -
          ∑ n ∈ s, C * (‖q‖ ^ (n ^ 2).toNat * ‖z‖ ^ n)) := by
      have hsub_b : Summable (fun n : {x : ℤ // x ∉ s} =>
          2 * (C * (‖q‖ ^ ((n : ℤ) ^ 2).toNat * ‖z‖ ^ (n : ℤ)))) :=
        (hbound_sum.subtype (· ∉ s)).mul_left 2
      have hle1 : ‖∑' n : {x : ℤ // x ∉ s}, (F N n - g n)‖ ≤
          ∑' n : {x : ℤ // x ∉ s},
            2 * (C * (‖q‖ ^ ((n : ℤ) ^ 2).toNat * ‖z‖ ^ (n : ℤ))) :=
        norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
          (fun n => by
            calc ‖F N n - g n‖ ≤ ‖F N n‖ + ‖g n‖ := norm_sub_le _ _
              _ ≤ 2 * (C * (‖q‖ ^ ((n : ℤ) ^ 2).toNat * ‖z‖ ^ (n : ℤ))) := by
                linarith [hF_le N n, hg_le n]) hsub_b) |>.trans
          (Summable.tsum_le_tsum (fun n => by
            calc ‖F N n - g n‖ ≤ ‖F N n‖ + ‖g n‖ := norm_sub_le _ _
              _ ≤ 2 * (C * (‖q‖ ^ ((n : ℤ) ^ 2).toNat * ‖z‖ ^ (n : ℤ))) := by
                linarith [hF_le N n, hg_le n])
            (((hF_sum N).sub hg_sum).subtype (· ∉ s)).norm hsub_b)
      have hbc : (∑ n ∈ s, C * (‖q‖ ^ (n ^ 2).toNat * ‖z‖ ^ n)) +
          (∑' n : {x : ℤ // x ∉ s}, C * (‖q‖ ^ ((n : ℤ) ^ 2).toNat * ‖z‖ ^ (n : ℤ))) =
          ∑' n : ℤ, C * (‖q‖ ^ (n ^ 2).toNat * ‖z‖ ^ n) :=
        hbound_sum.sum_add_tsum_compl (s := s)
      rw [tsum_mul_left] at hle1
      linarith
    have hfin_lt : ‖(∑ n ∈ s, F N n) - (∑ n ∈ s, g n)‖ < ε / 2 := by
      simpa only [dist_eq_norm] using hM N hN
    calc ‖(∑' n : ℤ, F N n) - (∑' n : ℤ, g n)‖
        ≤ ‖(∑ n ∈ s, F N n) - (∑ n ∈ s, g n)‖ +
            ‖∑' n : {x : ℤ // x ∉ s}, (F N n - g n)‖ := by rw [hsplit]; exact norm_add_le _ _
      _ < ε / 2 + 2 * (ε / 4) := by linarith
      _ = ε := by ring
  have hF_eq : ∀ N : ℕ, ∑' n : ℤ, F N n =
      ∏ m ∈ Finset.range N, ((1 + z * q ^ (2 * m + 1)) * (1 + z⁻¹ * q ^ (2 * m + 1))) := by
    intro N
    rw [jacobi_finite hq hz N]
    refine tsum_eq_sum fun n hn => ?_
    simp only [Finset.mem_Icc] at hn
    simp only [F, qBinom, if_neg hn, zero_mul]
  have hprod_lim : Tendsto (fun N => ∑' n : ℤ, F N n) atTop
      (nhds (poch (-z * q) (q ^ 2) * poch (-z⁻¹ * q) (q ^ 2))) := by
    refine (((tendsto_poch (-z * q) hq2).mul (tendsto_poch (-z⁻¹ * q) hq2)).congr fun N => ?_)
    rw [hF_eq N, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun m _ => by
      have hp : q ^ (2 * m + 1) = q * (q ^ 2) ^ m := by rw [← pow_mul]; ring
      rw [hp]; ring
  have heq : ∑' n : ℤ, g n = poch (-z * q) (q ^ 2) * poch (-z⁻¹ * q) (q ^ 2) :=
    tendsto_nhds_unique htsum_lim hprod_lim
  have hsum_main : Summable fun n : ℤ => z ^ n * q ^ (n ^ 2).toNat :=
    Summable.of_norm (by
      refine (summable_jacobi_norm hq hz).congr fun n => ?_
      rw [norm_mul, norm_zpow, norm_pow, mul_comm])
  have hg_has : HasSum g ((euler (q ^ 2))⁻¹ * ∑' n : ℤ, z ^ n * q ^ (n ^ 2).toNat) := by
    simpa only [g, mul_assoc, mul_comm (q ^ _)] using hsum_main.hasSum.mul_left (euler (q ^ 2))⁻¹
  have hval : ∑' n : ℤ, z ^ n * q ^ (n ^ 2).toNat =
      euler (q ^ 2) * poch (-z * q) (q ^ 2) * poch (-z⁻¹ * q) (q ^ 2) := by
    have h1 := hg_has.tsum_eq.symm.trans heq
    calc ∑' n : ℤ, z ^ n * q ^ (n ^ 2).toNat
        = euler (q ^ 2) * ((euler (q ^ 2))⁻¹ * ∑' n : ℤ, z ^ n * q ^ (n ^ 2).toNat) := by
          rw [← mul_assoc, mul_inv_cancel₀ (euler_ne_zero hq2), one_mul]
      _ = euler (q ^ 2) * poch (-z * q) (q ^ 2) * poch (-z⁻¹ * q) (q ^ 2) := by
          rw [h1, mul_assoc]
  rw [← hval]; exact hsum_main.hasSum

/-! ### Section 2: Ramanujan's Theta Functions $\varphi, \psi$, Mod-$3$ Dissections, and Norms -/

private lemma tsum_int_mod3 {f : ℤ → ℂ} (hf : Summable f) :
    ∑' n : ℤ, f n = (∑' m : ℤ, f (3 * m)) + (∑' m : ℤ, f (3 * m + 1)) +
      (∑' m : ℤ, f (3 * m - 1)) := by
  have hemb : ∀ r : ℤ, Function.Injective (fun m : ℤ => 3 * m + r) :=
    fun r a b (h : 3 * a + r = 3 * b + r) => by omega
  have hs0 : Summable fun m : ℤ => f (3 * m) :=
    hf.comp_injective (fun a b (h : 3 * a = 3 * b) => by omega)
  have hs1 : Summable fun m : ℤ => f (3 * m + 1) := hf.comp_injective (hemb 1)
  have hs2 : Summable fun m : ℤ => f (3 * m - 1) :=
    hf.comp_injective (fun _ _ h => by omega)
  have hIcc : Tendsto (fun N : ℕ => ∑ n ∈ Finset.Icc (-3 * (N : ℤ) - 1) (3 * (N : ℤ) + 1), f n)
      atTop (nhds (∑' n : ℤ, f n)) :=
    hf.hasSum.comp (tendsto_atTop_atTop.mpr fun S => by
      by_cases hne : S.Nonempty
      · set M : ℕ := S.sup' hne (fun n => n.natAbs)
        refine ⟨M, fun N hN n hn => Finset.mem_Icc.mpr ?_⟩
        have hle : n.natAbs ≤ M := Finset.le_sup' (fun k : ℤ => k.natAbs) hn
        omega
      · exact ⟨0, fun _ _ n hn => absurd ⟨n, hn⟩ hne⟩)
  have hsub : ∀ g : ℤ → ℂ, Summable g →
      Tendsto (fun N : ℕ => ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), g m)
        atTop (nhds (∑' m : ℤ, g m)) := fun g hg =>
    hg.hasSum.comp (tendsto_atTop_atTop.mpr fun S => by
      by_cases hne : S.Nonempty
      · set M : ℕ := S.sup' hne (fun n => n.natAbs)
        refine ⟨M, fun N hN n hn => Finset.mem_Icc.mpr ?_⟩
        have hle : n.natAbs ≤ M := Finset.le_sup' (fun k : ℤ => k.natAbs) hn
        omega
      · exact ⟨0, fun _ _ n hn => absurd ⟨n, hn⟩ hne⟩)
  have hR := ((hsub _ hs0).add (hsub _ hs1)).add (hsub _ hs2)
  refine tendsto_nhds_unique hIcc (hR.congr fun N => ?_)
  set I := Finset.Icc (-(N : ℤ)) (N : ℤ)
  let e0 : ℤ ↪ ℤ := ⟨fun m => 3 * m, fun a b (h : 3 * a = 3 * b) => by omega⟩
  let e1 : ℤ ↪ ℤ := ⟨fun m => 3 * m + 1, fun a b (h : 3 * a + 1 = 3 * b + 1) => by omega⟩
  let e2 : ℤ ↪ ℤ := ⟨fun m => 3 * m - 1, fun a b (h : 3 * a - 1 = 3 * b - 1) => by omega⟩
  have hd01 : Disjoint (I.map e0) (I.map e1) := Finset.disjoint_left.mpr fun x hx0 hx1 => by
    obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hx0
    obtain ⟨b, _, hb⟩ := Finset.mem_map.mp hx1
    change 3 * b + 1 = 3 * a at hb; omega
  have hd012 : Disjoint (I.map e0 ∪ I.map e1) (I.map e2) :=
    Finset.disjoint_left.mpr fun x hx01 hx2 => by
      obtain ⟨c, _, rfl⟩ := Finset.mem_map.mp hx2
      rcases Finset.mem_union.mp hx01 with hx0 | hx1
      · obtain ⟨a, _, ha⟩ := Finset.mem_map.mp hx0
        change 3 * a = 3 * c - 1 at ha; omega
      · obtain ⟨b, _, hb⟩ := Finset.mem_map.mp hx1
        change 3 * b + 1 = 3 * c - 1 at hb; omega
  have hunion : I.map e0 ∪ I.map e1 ∪ I.map e2 =
      Finset.Icc (-3 * (N : ℤ) - 1) (3 * (N : ℤ) + 1) := by
    ext x
    simp only [I, e0, e1, e2, Finset.mem_union, Finset.mem_map, Finset.mem_Icc]
    change ((((∃ a, (-↑N ≤ a ∧ a ≤ ↑N) ∧ 3 * a = x) ∨
        ∃ a, (-↑N ≤ a ∧ a ≤ ↑N) ∧ 3 * a + 1 = x) ∨
        ∃ a, (-↑N ≤ a ∧ a ≤ ↑N) ∧ 3 * a - 1 = x) ↔
      -3 * ↑N - 1 ≤ x ∧ x ≤ 3 * ↑N + 1)
    constructor
    · rintro ((⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩) | ⟨c, hc, rfl⟩) <;> omega
    · intro hx
      rcases (by omega : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2) with h | h | h
      · exact Or.inl (Or.inl ⟨x / 3, by omega, by omega⟩)
      · exact Or.inl (Or.inr ⟨x / 3, by omega, by omega⟩)
      · exact Or.inr ⟨x / 3 + 1, by omega, by omega⟩
  have hm0 : ∑ m ∈ I, f (3 * m) = ∑ x ∈ I.map e0, f x := (Finset.sum_map I e0 f).symm
  have hm1 : ∑ m ∈ I, f (3 * m + 1) = ∑ x ∈ I.map e1, f x := (Finset.sum_map I e1 f).symm
  have hm2 : ∑ m ∈ I, f (3 * m - 1) = ∑ x ∈ I.map e2, f x := (Finset.sum_map I e2 f).symm
  rw [hm0, hm1, hm2, ← Finset.sum_union hd01, ← Finset.sum_union hd012, hunion]

/-- Ramanujan's theta function $\varphi(q) = (-q; -q)_\infty^2 / (q^2; q^2)_\infty$, so that
$\varphi(-q) = (q; q)_\infty^2 / (q^2; q^2)_\infty$. -/
private noncomputable def rPhi (q : ℂ) : ℂ := euler (-q) ^ 2 / euler (q ^ 2)

/-- Ramanujan's theta function $\psi(q) = (q^2; q^2)_\infty^2 / (q; q)_\infty$. -/
private noncomputable def rPsi (q : ℂ) : ℂ := euler (q ^ 2) ^ 2 / euler q

/-- The cubic-dissection companion $a(q) = q (q^3; q^3)_\infty (q^{18}; q^{18})_\infty^2 /
((q^6; q^6)_\infty (q^9; q^9)_\infty)$ of $\varphi(-q) = \varphi(-q^9) - 2 a(q)$. -/
private noncomputable def rCubic (q : ℂ) : ℂ :=
  q * (euler (q ^ 3) * euler (q ^ 18) ^ 2 / (euler (q ^ 6) * euler (q ^ 9)))

private lemma rPhi_neg (q : ℂ) : rPhi (-q) = euler q ^ 2 / euler (q ^ 2) := by
  simp only [rPhi, neg_neg, neg_sq]

private lemma rPhi_ne_zero {q : ℂ} (hq : ‖q‖ < 1) : rPhi q ≠ 0 :=
  div_ne_zero (pow_ne_zero 2 (euler_ne_zero (by simpa using hq)))
    (euler_ne_zero (norm_pow_lt_one hq (by omega : 0 < 2)))

private lemma rCubic_zeta {q : ℂ} {ζ : ℂ} (hζ : ζ ^ 3 = 1) :
    rCubic (ζ * q) = ζ * rCubic q := by
  have hp : ∀ k : ℕ, (ζ * q) ^ (3 * k) = q ^ (3 * k) := fun k => by
    rw [mul_pow, pow_mul, hζ, one_pow, one_mul]
  simp only [rCubic, hp 1, show (6 : ℕ) = 3 * 2 from rfl, hp 2,
    show (9 : ℕ) = 3 * 3 from rfl, hp 3, show (18 : ℕ) = 3 * 6 from rfl, hp 6, mul_assoc]

private lemma hasSum_rPhi_neg {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℤ => (-1 : ℂ) ^ n * q ^ (n ^ 2).toNat) (rPhi (-q)) := by
  have hj := jacobi_triple_product hq (by norm_num : (-1 : ℂ) ≠ 0)
  have hval : euler (q ^ 2) * poch (-(-1) * q) (q ^ 2) * poch (-(-1)⁻¹ * q) (q ^ 2) =
      rPhi (-q) := by
    have h1 : -(-1 : ℂ) * q = q := by ring
    have h2 : -(-1 : ℂ)⁻¹ * q = q := by norm_num
    rw [h1, h2, rPhi_neg, euler_split_parity hq]
    have he2 := euler_ne_zero (norm_pow_lt_one hq (by omega : 0 < 2))
    field_simp
  rwa [hval] at hj

/-- **Gauss's identity**: $\varphi(q)\varphi(-q) = \varphi(-q^2)^2$ for $\|q\| < 1$. -/
private lemma rPhi_gauss {q : ℂ} (hq : ‖q‖ < 1) :
    rPhi q * rPhi (-q) = rPhi (-(q ^ 2)) ^ 2 := by
  have he2 := euler_ne_zero (norm_pow_lt_one hq (by omega : 0 < 2))
  have he4 := euler_ne_zero (norm_pow_lt_one hq (by omega : 0 < 4))
  have hmn := euler_mul_neg hq
  rw [rPhi, rPhi_neg, rPhi_neg, show (q ^ 2) ^ 2 = q ^ 4 by ring]
  rw [div_mul_div_comm, div_pow, div_eq_div_iff (mul_ne_zero he2 he2) (pow_ne_zero 2 he4)]
  calc euler (-q) ^ 2 * euler q ^ 2 * euler (q ^ 4) ^ 2
      = (euler q * euler (-q) * euler (q ^ 4)) ^ 2 := by ring
    _ = (euler (q ^ 2) ^ 3) ^ 2 := by rw [hmn]
    _ = (euler (q ^ 2) ^ 2) ^ 2 * (euler (q ^ 2) * euler (q ^ 2)) := by ring

private lemma toNat_sq_eq (a : ℤ) (k : ℕ) (h : a ^ 2 = (k : ℤ)) : (a ^ 2).toNat = k := by
  rw [h, Int.toNat_natCast]

/-- **Mod-$3$ dissection of $\varphi(-q)$**: $\varphi(-q) = \varphi(-q^9) - 2\,a(q)$. -/
private lemma rPhi_neg_trisect {q : ℂ} (hq : ‖q‖ < 1) :
    rPhi (-q) = rPhi (-(q ^ 9)) - 2 * rCubic q := by
  have hs := hasSum_rPhi_neg hq
  rw [← hs.tsum_eq, tsum_int_mod3 hs.summable]
  have hq3 := norm_pow_lt_one hq (by omega : 0 < 3)
  have hq6 := norm_pow_lt_one hq (by omega : 0 < 6)
  have hq9 := norm_pow_lt_one hq (by omega : 0 < 9)
  have hq18 := norm_pow_lt_one hq (by omega : 0 < 18)
  -- Residue `3 * m`: equals `rPhi (-(q ^ 9))`.
  have h0 : (∑' m : ℤ, (-1 : ℂ) ^ (3 * m) * q ^ ((3 * m) ^ 2).toNat) = rPhi (-(q ^ 9)) := by
    rw [← (hasSum_rPhi_neg hq9).tsum_eq]
    refine tsum_congr fun m => ?_
    have hsgn : (-1 : ℂ) ^ (3 * m) = (-1 : ℂ) ^ m := by
      rw [zpow_mul]; norm_num
    have hsq : ((3 * m) ^ 2).toNat = 9 * (m ^ 2).toNat := by
      refine toNat_sq_eq (3 * m) (9 * (m ^ 2).toNat) ?_
      push_cast; rw [Int.toNat_of_nonneg (sq_nonneg m)]; ring
    rw [hsgn, hsq, pow_mul]
  -- Residue `3 * m - 1` equals residue `3 * m + 1` via `m ↦ -m`.
  have hsym : (∑' m : ℤ, (-1 : ℂ) ^ (3 * m - 1) * q ^ ((3 * m - 1) ^ 2).toNat) =
      ∑' m : ℤ, (-1 : ℂ) ^ (3 * m + 1) * q ^ ((3 * m + 1) ^ 2).toNat := by
    rw [← Equiv.tsum_eq (Equiv.neg ℤ)]
    refine tsum_congr fun m => ?_
    simp only [Equiv.neg_apply]
    have hsq : (3 * -m - 1) ^ 2 = (3 * m + 1) ^ 2 := by ring
    rw [hsq]
    congr 1
    rw [show 3 * -m - 1 = -(3 * m + 1) by omega, zpow_neg]
    rcases Int.even_or_odd (3 * m + 1) with he | ho
    · rw [he.neg_one_zpow, inv_one]
    · rw [ho.neg_one_zpow]; norm_num
  -- Residue `3 * m + 1`: equals `-rCubic q` by Jacobi triple product at `(q^9, -q^6)`.
  have h1 : (∑' m : ℤ, (-1 : ℂ) ^ (3 * m + 1) * q ^ ((3 * m + 1) ^ 2).toNat) = -rCubic q := by
    by_cases hq0 : q = 0
    · subst hq0
      have hterm : (fun m : ℤ => (-1 : ℂ) ^ (3 * m + 1) * (0 : ℂ) ^ ((3 * m + 1) ^ 2).toNat) =
          0 := by
        ext m
        have hne : ((3 * m + 1) ^ 2).toNat ≠ 0 := by
          have : 0 < (3 * m + 1) ^ 2 := sq_pos_of_ne_zero (by omega)
          omega
        simp [zero_pow hne]
      have hts :
          (∑' m : ℤ, (-1 : ℂ) ^ (3 * m + 1) * (0 : ℂ) ^ ((3 * m + 1) ^ 2).toNat) = 0 := by
        convert tsum_zero with m; exact congr_fun hterm m
      rw [hts, rCubic, zero_mul, neg_zero]
    have hz : -(q ^ 6) ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 6 hq0)
    have hj := jacobi_triple_product hq9 hz
    have hser : (∑' m : ℤ, (-1 : ℂ) ^ (3 * m + 1) * q ^ ((3 * m + 1) ^ 2).toNat) =
        -q * ∑' m : ℤ, (-(q ^ 6)) ^ m * (q ^ 9) ^ (m ^ 2).toNat := by
      rw [← tsum_mul_left]
      refine tsum_congr fun m => ?_
      have hs1 : (-1 : ℂ) ^ (3 * m + 1) = -((-1 : ℂ) ^ m) := by
        rw [zpow_add_one₀ (by norm_num), zpow_mul]; norm_num
      have hzm : (-(q ^ 6)) ^ m = (-1 : ℂ) ^ m * (q : ℂ) ^ (6 * m) := by
        have hneg : ∀ k : ℤ, (-(q ^ 6)) ^ k = (-1 : ℂ) ^ k * (q ^ 6) ^ k := fun k => by
          cases k with
          | ofNat n => simp only [Int.ofNat_eq_natCast, zpow_natCast]; exact neg_pow (q ^ 6) n
          | negSucc n =>
            simp only [zpow_negSucc, neg_pow (q ^ 6) (n + 1), mul_inv]
        rw [hneg m, ← zpow_natCast q 6, ← zpow_mul]; rfl
      have hqp : (q : ℂ) ^ (6 * m) * (q ^ 9) ^ (m ^ 2).toNat * q =
          q ^ ((3 * m + 1) ^ 2).toNat := by
        have h1 : (q ^ 9) ^ (m ^ 2).toNat = q ^ (9 * m ^ 2) := by
          rw [← pow_mul, ← zpow_natCast q, Nat.cast_mul, Int.toNat_of_nonneg (sq_nonneg m)]; rfl
        have h2 : q ^ ((3 * m + 1) ^ 2).toNat = q ^ ((3 * m + 1) ^ 2) := by
          rw [← zpow_natCast q, Int.toNat_of_nonneg (sq_nonneg (3 * m + 1))]
        rw [h1, h2, ← zpow_add₀ hq0, ← zpow_add_one₀ hq0]; congr 1; ring
      rw [hs1, hzm, ← hqp]; ring
    rw [hser, hj.tsum_eq]
    -- Identify `euler (q^18) * poch (q^15) (q^18) * poch (q^3) (q^18)` with `rCubic q / q`.
    have ha1 : -(-(q ^ 6)) * q ^ 9 = q ^ 15 := by ring
    have ha2 : -(-(q ^ 6))⁻¹ * q ^ 9 = q ^ 3 := by
      have hq6_ne : q ^ 6 ≠ 0 := pow_ne_zero 6 hq0
      rw [neg_inv, neg_neg]; field_simp
    have hq18_eq : (q ^ 9) ^ 2 = q ^ 18 := by ring
    rw [ha1, ha2, hq18_eq]
    -- From `poch_mod3 (q^3) (q^6)`: `poch (q^3) (q^6) = poch (q^3) (q^18) * poch (q^9) (q^18)
    --   * poch (q^15) (q^18)`, with `poch (q^3) (q^6) = euler (q^3) / euler (q^6)` and
    --   `poch (q^9) (q^18) = euler (q^9) / euler (q^18)`.
    have hpm := poch_mod3 (q ^ 3) hq6
    rw [show (q ^ 6) ^ 3 = q ^ 18 by ring, show q ^ 3 * q ^ 6 = q ^ 9 by ring,
      show q ^ 3 * (q ^ 6) ^ 2 = q ^ 15 by ring] at hpm
    have he3 := euler_split_parity hq3
    rw [show (q ^ 3) ^ 2 = q ^ 6 by ring] at he3
    have he9 := euler_split_parity hq9
    rw [hq18_eq] at he9
    have he6_ne := euler_ne_zero hq6
    have he9_ne := euler_ne_zero hq9
    have he18_ne := euler_ne_zero hq18
    have hprod : euler (q ^ 18) * poch (q ^ 15) (q ^ 18) * poch (q ^ 3) (q ^ 18) *
        (euler (q ^ 6) * euler (q ^ 9)) = euler (q ^ 3) * euler (q ^ 18) ^ 2 := by
      calc euler (q ^ 18) * poch (q ^ 15) (q ^ 18) * poch (q ^ 3) (q ^ 18) *
              (euler (q ^ 6) * euler (q ^ 9))
          = poch (q ^ 3) (q ^ 18) * (poch (q ^ 9) (q ^ 18) * euler (q ^ 18)) *
              poch (q ^ 15) (q ^ 18) * euler (q ^ 6) * euler (q ^ 18) := by
            rw [he9]; ring
        _ = (poch (q ^ 3) (q ^ 18) * poch (q ^ 9) (q ^ 18) * poch (q ^ 15) (q ^ 18)) *
              euler (q ^ 6) * euler (q ^ 18) ^ 2 := by ring
        _ = (poch (q ^ 3) (q ^ 6) * euler (q ^ 6)) * euler (q ^ 18) ^ 2 := by
            rw [← hpm, mul_assoc]
        _ = euler (q ^ 3) * euler (q ^ 18) ^ 2 := by rw [he3]
    rw [rCubic]
    have hdiv : euler (q ^ 18) * poch (q ^ 15) (q ^ 18) * poch (q ^ 3) (q ^ 18) =
        euler (q ^ 3) * euler (q ^ 18) ^ 2 / (euler (q ^ 6) * euler (q ^ 9)) :=
      (eq_div_iff (mul_ne_zero he6_ne he9_ne)).mpr hprod
    rw [hdiv]; ring
  rw [h0, hsym, h1]; ring

/-- **Mod-$3$ dissection of $\varphi(q)$** (with root-of-unity twist $\zeta^3 = 1$). -/
private lemma rPhi_pos_trisect {q ζ : ℂ} (hq : ‖q‖ < 1) (hζ : ζ ^ 3 = 1) (hn : ‖ζ‖ = 1) :
    rPhi (ζ * q) = rPhi (q ^ 9) + 2 * ζ * (-rCubic (-q)) := by
  have h1 : ‖-(ζ * q)‖ < 1 := by rwa [norm_neg, norm_mul, hn, one_mul]
  have h := rPhi_neg_trisect h1
  rw [neg_neg, show -(ζ * q) = ζ * (-q) by ring, rCubic_zeta hζ] at h
  have h9 : -((ζ * -q) ^ 9) = q ^ 9 := by
    rw [mul_pow, show (9 : ℕ) = 3 * 3 from rfl, pow_mul, hζ, one_pow, one_mul]
    exact (congr_arg Neg.neg (Odd.neg_pow ⟨4, by omega⟩ q)).trans (neg_neg _)
  rw [h9] at h; linear_combination h

/-- **Cube-root norm of $\varphi(-q)$**:
$\varphi(-q^9)\bigl(\varphi(-q^9)^3 - 8\,a(q)^3\bigr) = \varphi(-q^3)^4$. -/
private lemma rPhi_neg_cube_norm {q : ℂ} (hq : ‖q‖ < 1) :
    rPhi (-(q ^ 9)) * (rPhi (-(q ^ 9)) ^ 3 - 8 * rCubic q ^ 3) = rPhi (-(q ^ 3)) ^ 4 := by
  have h1 : ‖zeta3 * q‖ < 1 := by rwa [norm_mul, norm_zeta3, one_mul]
  have h2 : ‖zeta3 ^ 2 * q‖ < 1 := by rwa [norm_mul, norm_pow, norm_zeta3, one_pow, one_mul]
  have hz3 := zeta3_cubed
  have hz6 : (zeta3 ^ 2) ^ 3 = 1 := by rw [← pow_mul, mul_comm 2 3, pow_mul, hz3, one_pow]
  have ht0 := rPhi_neg_trisect hq
  have ht1 := rPhi_neg_trisect h1
  have ht2 := rPhi_neg_trisect h2
  rw [rCubic_zeta hz3, show (zeta3 * q) ^ 9 = q ^ 9 by
    rw [mul_pow, show (9 : ℕ) = 3 * 3 from rfl, pow_mul, hz3, one_pow, one_mul]] at ht1
  rw [rCubic_zeta hz6, show (zeta3 ^ 2 * q) ^ 9 = q ^ 9 by
    rw [mul_pow, show (9 : ℕ) = 3 * 3 from rfl, pow_mul, hz6, one_pow, one_mul]] at ht2
  have hcub : rPhi (-q) * rPhi (-(zeta3 * q)) * rPhi (-(zeta3 ^ 2 * q)) =
      rPhi (-(q ^ 9)) ^ 3 - 8 * rCubic q ^ 3 := by
    rw [ht0, ht1, ht2]
    set R := rPhi (-(q ^ 9))
    set A := rCubic q
    by_cases hR : R = 0
    · rw [hR]
      calc (0 - 2 * A) * (0 - 2 * (zeta3 * A)) * (0 - 2 * (zeta3 ^ 2 * A))
          = -8 * zeta3 ^ 3 * A ^ 3 := by ring
        _ = 0 ^ 3 - 8 * A ^ 3 := by rw [hz3]; ring
    · have hcf := cube_factor (2 * A / R)
      have hmul : R ^ 3 * ((1 - 2 * A / R) * (1 - zeta3 * (2 * A / R)) *
          (1 - zeta3 ^ 2 * (2 * A / R))) = R ^ 3 * (1 - (2 * A / R) ^ 3) := by rw [hcf]
      have hL : R ^ 3 * ((1 - 2 * A / R) * (1 - zeta3 * (2 * A / R)) *
          (1 - zeta3 ^ 2 * (2 * A / R))) =
          (R - 2 * A) * (R - 2 * (zeta3 * A)) * (R - 2 * (zeta3 ^ 2 * A)) := by field_simp
      have hR' : R ^ 3 * (1 - (2 * A / R) ^ 3) = R ^ 3 - 8 * A ^ 3 := by
        rw [div_pow, mul_sub, mul_one, mul_div_cancel₀ _ (pow_ne_zero 3 hR)]; ring
      rw [← hL, hmul, hR']
  rw [← hcub]
  -- Evaluate the product directly from `euler_cube_norm` at `q` and `q ^ 2`.
  have hq2 := norm_pow_lt_one hq (by omega : 0 < 2)
  have hcn1 := euler_cube_norm hq
  have hcn2 := euler_cube_norm hq2
  have hz4 : zeta3 ^ 4 = zeta3 := by
    calc zeta3 ^ 4 = zeta3 ^ 3 * zeta3 := by ring
      _ = zeta3 := by rw [hz3, one_mul]
  rw [show (q ^ 2) ^ 9 = q ^ 18 by ring, show (q ^ 2) ^ 3 = q ^ 6 by ring] at hcn2
  simp only [rPhi_neg, mul_pow, show (zeta3 ^ 2) ^ 2 = zeta3 from by rw [← pow_mul, hz4],
    show (q ^ 9) ^ 2 = q ^ 18 by ring, show (q ^ 3) ^ 2 = q ^ 6 by ring]
  have he2_0 := euler_ne_zero hq2
  have he2_1 := euler_ne_zero (by rwa [norm_mul, norm_zeta3, one_mul] : ‖zeta3 * q ^ 2‖ < 1)
  have he2_2 := euler_ne_zero
    (by rwa [norm_mul, norm_pow, norm_zeta3, one_pow, one_mul] : ‖zeta3 ^ 2 * q ^ 2‖ < 1)
  have he2_1' : euler (q ^ 2 * zeta3) ≠ 0 := mul_comm zeta3 (q ^ 2) ▸ he2_1
  have he2_2' : euler (q ^ 2 * zeta3 ^ 2) ≠ 0 := mul_comm (zeta3 ^ 2) (q ^ 2) ▸ he2_2
  have he6 := euler_ne_zero (norm_pow_lt_one hq (by omega : 0 < 6))
  have he9 := euler_ne_zero (norm_pow_lt_one hq (by omega : 0 < 9))
  have he18 := euler_ne_zero (norm_pow_lt_one hq (by omega : 0 < 18))
  field_simp
  simp only [mul_comm q zeta3, mul_comm q (zeta3 ^ 2),
    mul_comm (q ^ 2) zeta3, mul_comm (q ^ 2) (zeta3 ^ 2)]
  calc euler (q ^ 9) ^ 2 * euler q ^ 2 * euler (zeta3 * q) ^ 2 *
          euler (zeta3 ^ 2 * q) ^ 2 * euler (q ^ 6) ^ 4
      = (euler q * euler (zeta3 * q) * euler (zeta3 ^ 2 * q) * euler (q ^ 9)) ^ 2 *
          euler (q ^ 6) ^ 4 := by ring
    _ = (euler (q ^ 3) ^ 4) ^ 2 * (euler (q ^ 2) * euler (zeta3 * q ^ 2) *
          euler (zeta3 ^ 2 * q ^ 2) * euler (q ^ 18)) := by
        rw [hcn1, ← hcn2]
    _ = euler (q ^ 18) * euler (q ^ 2) * euler (zeta3 ^ 2 * q ^ 2) *
          euler (zeta3 * q ^ 2) * euler (q ^ 3) ^ 8 := by ring

/-- Series expansion $2\,\psi(x^2) = \sum_{n \in \mathbb{Z}} x^{n(n+1)}$ for $\|x\| < 1$. -/
private lemma hasSum_two_rPsi {x : ℂ} (hx : ‖x‖ < 1) :
    HasSum (fun n : ℤ => x ^ (n ^ 2 + n).toNat) (2 * rPsi (x ^ 2)) := by
  by_cases hx0 : x = 0
  · subst hx0
    have hval : 2 * rPsi ((0 : ℂ) ^ 2) = 2 := by
      simp [rPsi, euler]
    rw [hval]
    have hsupp : ∀ n : ℤ, n ∉ ({-1, 0} : Finset ℤ) → (0 : ℂ) ^ (n ^ 2 + n).toNat = 0 := by
      intro n hn
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      have hpos : 0 < n ^ 2 + n := by
        rcases lt_or_gt_of_ne hn.1 with hlt | hgt
        · nlinarith
        · have hge : 1 ≤ n := by omega
          nlinarith
      exact zero_pow (by omega)
    have hs : HasSum (fun n : ℤ => (0 : ℂ) ^ (n ^ 2 + n).toNat)
        (∑ n ∈ ({-1, 0} : Finset ℤ), (0 : ℂ) ^ (n ^ 2 + n).toNat) :=
      hasSum_sum_of_ne_finset_zero hsupp
    have h2 : ∑ n ∈ ({-1, 0} : Finset ℤ), (0 : ℂ) ^ (n ^ 2 + n).toNat = 2 := by norm_num
    rwa [h2] at hs
  have hj := jacobi_triple_product hx hx0
  have hx2 := norm_pow_lt_one hx (by omega : 0 < 2)
  have hx4 := norm_pow_lt_one hx (by omega : 0 < 4)
  have hterm : (fun n : ℤ => x ^ (n ^ 2 + n).toNat) =
      (fun n : ℤ => x ^ n * x ^ (n ^ 2).toNat) := by
    ext n
    have hnn : 0 ≤ n ^ 2 + n := by
      rcases le_or_gt 0 n with h | h
      · nlinarith
      · have hle : n ≤ -1 := by omega
        nlinarith
    rw [← zpow_natCast x (n ^ 2 + n).toNat, Int.toNat_of_nonneg hnn,
      ← zpow_natCast x (n ^ 2).toNat, Int.toNat_of_nonneg (sq_nonneg n),
      ← zpow_add₀ hx0, add_comm n]
  rw [hterm]
  have hprod : euler (x ^ 2) * poch (-x * x) (x ^ 2) * poch (-x⁻¹ * x) (x ^ 2) =
      2 * rPsi (x ^ 2) := by
    rw [show -x * x = -(x ^ 2) by ring,
      show -x⁻¹ * x = (-1 : ℂ) by rw [neg_mul, inv_mul_cancel₀ hx0]]
    rw [poch_step (-1) hx2, show (1 : ℂ) - -1 = 2 by norm_num,
      show (-1 : ℂ) * x ^ 2 = -(x ^ 2) by ring]
    -- `poch (-u) u * euler u = euler (u ^ 2)` (with `u = x ^ 2`).
    have hpe : poch (-(x ^ 2)) (x ^ 2) * euler (x ^ 2) = euler ((x ^ 2) ^ 2) := by
      have h1 := euler_split_parity hx2
      have h2 := poch_neg_mul hx2
      calc poch (-(x ^ 2)) (x ^ 2) * euler (x ^ 2)
          = (poch (-(x ^ 2)) (x ^ 2) * poch (x ^ 2) ((x ^ 2) ^ 2)) * euler ((x ^ 2) ^ 2) := by
            rw [h1]; ring
        _ = euler ((x ^ 2) ^ 2) := by rw [h2, one_mul]
    rw [rPsi]
    have he2 := euler_ne_zero hx2
    field_simp
    rw [show x ^ 4 = (x ^ 2) ^ 2 by ring, ← hpe]; ring
  rwa [← hprod]

/-- **Mod-$3$ dissection of $\psi(q)$** for $q = x^2$ with $\|x\| < 1$:
$\psi(q) = \frac{(p^2;p^2)_\infty}{(-p^0)(p;p)_\infty} \varphi(-p^3) +
  \frac{(p^2;p^2)_\infty}{(p;p)_\infty} a(q)$, where $p = q^3$. -/
private lemma rPsi_trisect {x : ℂ} (hx : ‖x‖ < 1) :
    let q := x ^ 2
    let p := q ^ 3
    rPsi q = (euler (p ^ 2) / euler p) * rPhi (-(p ^ 3)) +
      (euler (p ^ 2) / euler p) * rCubic q := by
  intro q p
  have hq : ‖q‖ < 1 := norm_pow_lt_one hx (by omega : 0 < 2)
  have hp : ‖p‖ < 1 := norm_pow_lt_one hq (by omega : 0 < 3)
  have hs := hasSum_two_rPsi hx
  have hsum_eq := hs.tsum_eq.symm.trans (tsum_int_mod3 hs.summable)
  -- `n = 3 * m + 1`: `(3m+1)^2 + (3m+1) = 9(m^2 + m) + 2`, giving `q * (2 * rPsi (q ^ 9))`.
  have hx9 := norm_pow_lt_one hx (by omega : 0 < 9)
  have h1 : (∑' m : ℤ, x ^ ((3 * m + 1) ^ 2 + (3 * m + 1)).toNat) =
      2 * (q * rPsi (p ^ 3)) := by
    have h1' : (∑' m : ℤ, x ^ ((3 * m + 1) ^ 2 + (3 * m + 1)).toNat) =
        q * ∑' m : ℤ, (x ^ 9) ^ (m ^ 2 + m).toNat := by
      rw [← tsum_mul_left]
      refine tsum_congr fun m => ?_
      have hmnn : 0 ≤ m ^ 2 + m := by
        rcases le_or_gt 0 m with h | h
        · nlinarith
        · have : m ≤ -1 := by omega
          nlinarith
      have hidx : ((3 * m + 1) ^ 2 + (3 * m + 1)).toNat = 2 + 9 * (m ^ 2 + m).toNat := by
        have hz : (((3 * m + 1) ^ 2 + (3 * m + 1)).toNat : ℤ) =
            (2 + 9 * (m ^ 2 + m).toNat : ℕ) := by
          rw [Int.toNat_of_nonneg (by nlinarith)]; push_cast
          rw [Int.toNat_of_nonneg hmnn]; ring
        exact Int.ofNat.inj hz
      rw [hidx, pow_add, pow_mul]
    rw [h1', (hasSum_two_rPsi hx9).tsum_eq]
    have hxp : (x ^ 9) ^ 2 = p ^ 3 := by simp only [p, q]; ring
    rw [hxp]; ring
  -- `n = 3 * m - 1` equals `n = 3 * m` via `m ↦ -m`.
  have hsym : (∑' m : ℤ, x ^ ((3 * m - 1) ^ 2 + (3 * m - 1)).toNat) =
      ∑' m : ℤ, x ^ ((3 * m) ^ 2 + 3 * m).toNat := by
    rw [← Equiv.tsum_eq (Equiv.neg ℤ)]
    refine tsum_congr fun m => ?_
    simp only [Equiv.neg_apply]
    congr 2; ring
  -- `n = 3 * m`: `(3m)^2 + 3m = 9 m^2 + 3m`, Jacobi triple product at `(x^9, x^3)`.
  have h0 : (∑' m : ℤ, x ^ ((3 * m) ^ 2 + 3 * m).toNat) =
      (euler (p ^ 2) / euler p) * rPhi (-(p ^ 3)) := by
    by_cases hx0 : x = 0
    · have hq0 : q = 0 := by simp [q, hx0]
      have hp0 : p = 0 := by simp [p, hq0]
      have he0 : euler 0 = 1 := by
        simp only [euler, zero_pow (Nat.succ_ne_zero _), sub_zero, tprod_one]
      have hr0 : rPhi 0 = 1 := by
        rw [← neg_zero, rPhi_neg, zero_pow (by omega : 2 ≠ 0), he0, one_pow, div_one]
      rw [hp0, zero_pow (by omega : 2 ≠ 0), zero_pow (by omega : 3 ≠ 0), neg_zero, he0, hr0,
        div_one, one_mul]
      have hsupp : ∀ m : ℤ, m ∉ ({0} : Finset ℤ) →
          (0 : ℂ) ^ ((3 * m) ^ 2 + 3 * m).toNat = 0 := fun m hm => by
        have hm0 : m ≠ 0 := by simpa using hm
        have hpos : 0 < (3 * m) ^ 2 + 3 * m := by
          rcases lt_or_gt_of_ne hm0 with h | h
          · have : m ≤ -1 := by omega
            nlinarith
          · have : 1 ≤ m := by omega
            nlinarith
        exact zero_pow (by omega)
      rw [hx0, tsum_eq_sum hsupp]; simp
    have hj := jacobi_triple_product hx9 (pow_ne_zero 3 hx0)
    have hser : (fun m : ℤ => x ^ ((3 * m) ^ 2 + 3 * m).toNat) =
        (fun m : ℤ => (x ^ 3) ^ m * (x ^ 9) ^ (m ^ 2).toNat) := by
      ext m
      have hnn : 0 ≤ (3 * m) ^ 2 + 3 * m := by
        rcases eq_or_ne m 0 with rfl | hm0
        · norm_num
        · rcases lt_or_gt_of_ne hm0 with h | h
          · have : m ≤ -1 := by omega
            nlinarith
          · have : 1 ≤ m := by omega
            nlinarith
      rw [← zpow_natCast x, Int.toNat_of_nonneg hnn, ← zpow_natCast (x ^ 9),
        ← zpow_natCast x 9, ← zpow_mul, Int.toNat_of_nonneg (sq_nonneg m),
        ← zpow_natCast x 3, ← zpow_mul, ← zpow_add₀ hx0]
      congr 1; ring
    rw [hser, hj.tsum_eq]
    have hp_eq : x ^ 6 = p := by simp only [p, q]; ring
    have ha1 : -(x ^ 3) * x ^ 9 = -(p ^ 2) := by rw [← hp_eq]; ring
    have ha2 : -(x ^ 3)⁻¹ * x ^ 9 = -p := by
      rw [← hp_eq]; have := pow_ne_zero 3 hx0; field_simp
    have hp3 : (x ^ 9) ^ 2 = p ^ 3 := by rw [← hp_eq]; ring
    rw [ha1, ha2, hp3]
    -- `poch (-p) p = poch (-p) (p^3) * poch (-p^2) (p^3) * poch (-p^3) (p^3)`, with
    -- `poch (-p) p = euler (p^2) / euler p` and `poch (-p^3) (p^3) = euler (p^6) / euler (p^3)`.
    have hpm := poch_mod3 (-p) hp
    rw [show -p * p = -(p ^ 2) by ring, show -p * p ^ 2 = -(p ^ 3) by ring] at hpm
    have hp3_lt := norm_pow_lt_one hp (by omega : 0 < 3)
    have hpe1 : poch (-p) p * euler p = euler (p ^ 2) := by
      rw [euler_split_parity hp, ← mul_assoc, poch_neg_mul hp, one_mul]
    have hpe3 : poch (-(p ^ 3)) (p ^ 3) * euler (p ^ 3) = euler (p ^ 6) := by
      rw [euler_split_parity hp3_lt, ← mul_assoc, poch_neg_mul hp3_lt, one_mul]; congr 1; ring
    have hep := euler_ne_zero hp
    have hep3 := euler_ne_zero hp3_lt
    have hep6 := euler_ne_zero (norm_pow_lt_one hp (by omega : 0 < 6))
    rw [rPhi_neg, show (p ^ 3) ^ 2 = p ^ 6 by ring, div_mul_div_comm,
      eq_div_iff (mul_ne_zero hep hep6)]
    calc euler (p ^ 3) * poch (-(p ^ 2)) (p ^ 3) * poch (-p) (p ^ 3) * (euler p * euler (p ^ 6))
        = (poch (-p) (p ^ 3) * poch (-(p ^ 2)) (p ^ 3) * poch (-(p ^ 3)) (p ^ 3)) * euler p *
            euler (p ^ 3) ^ 2 := by rw [← hpe3]; ring
      _ = (poch (-p) p * euler p) * euler (p ^ 3) ^ 2 := by rw [← hpm, mul_assoc]
      _ = euler (p ^ 2) * euler (p ^ 3) ^ 2 := by rw [hpe1]
  -- Also identify `q * rPsi (p ^ 3) = (euler (p ^ 2) / euler p) * rCubic q`.
  have hS : q * rPsi (p ^ 3) = (euler (p ^ 2) / euler p) * rCubic q := by
    have hep := euler_ne_zero hp
    have hep2 := euler_ne_zero (norm_pow_lt_one hp (by omega : 0 < 2))
    have hep3 := euler_ne_zero (norm_pow_lt_one hp (by omega : 0 < 3))
    have hq_pow : ∀ k : ℕ, q ^ (3 * k) = p ^ k := fun k => by simp only [p]; rw [pow_mul]
    simp only [rPsi, rCubic, show (6 : ℕ) = 3 * 2 from rfl, show (9 : ℕ) = 3 * 3 from rfl,
      show (18 : ℕ) = 3 * 6 from rfl, hq_pow 1, hq_pow 2, hq_pow 3, hq_pow 6,
      show (p ^ 3) ^ 2 = p ^ 6 by ring]
    field_simp
  rw [hsym, h0, h1, hS] at hsum_eq
  linear_combination hsum_eq / 2

/-- **Cube-root identity for $\psi(q)$**: for $q = x^2$ with $\|x\| < 1$ and $p = q^3$,
$a(q)\bigl(\varphi(-p^3)^3 + a(q)^3\bigr) = q\,(p^2; p^2)_\infty^4$. -/
private lemma rPsi_cube_identity {x : ℂ} (hx : ‖x‖ < 1) :
    let q := x ^ 2
    let p := q ^ 3
    rCubic q * (rPhi (-(p ^ 3)) ^ 3 + rCubic q ^ 3) = q * euler (p ^ 2) ^ 4 := by
  intro q p
  have hq : ‖q‖ < 1 := norm_pow_lt_one hx (by omega : 0 < 2)
  have hp : ‖p‖ < 1 := norm_pow_lt_one hq (by omega : 0 < 3)
  have hz3 := zeta3_cubed
  have hz4 : zeta3 ^ 4 = zeta3 := by
    calc zeta3 ^ 4 = zeta3 ^ 3 * zeta3 := by ring
      _ = zeta3 := by rw [hz3, one_mul]
  have hz6 : (zeta3 ^ 2) ^ 3 = 1 := by rw [← pow_mul, mul_comm 2 3, pow_mul, hz3, one_pow]
  have hx1 : ‖zeta3 ^ 2 * x‖ < 1 := by rwa [norm_mul, norm_pow, norm_zeta3, one_pow, one_mul]
  have hx2 : ‖zeta3 * x‖ < 1 := by rwa [norm_mul, norm_zeta3, one_mul]
  have ht0 := rPsi_trisect hx
  have ht1 := rPsi_trisect hx1
  have ht2 := rPsi_trisect hx2
  dsimp only at ht0 ht1 ht2
  have hsq1 : (zeta3 ^ 2 * x) ^ 2 = zeta3 * q := by
    rw [mul_pow, ← pow_mul, hz4]
  have hsq2 : (zeta3 * x) ^ 2 = zeta3 ^ 2 * q := by rw [mul_pow]
  have hcb1 : (zeta3 * q) ^ 3 = p := by rw [mul_pow, hz3, one_mul]
  have hcb2 : (zeta3 ^ 2 * q) ^ 3 = p := by rw [mul_pow, hz6, one_mul]
  rw [hsq1, hcb1, rCubic_zeta hz3] at ht1
  rw [hsq2, hcb2, rCubic_zeta hz6] at ht2
  set E := euler (p ^ 2) / euler p
  set R := rPhi (-(p ^ 3))
  set A := rCubic q
  have hplus : (R + A) * (R + zeta3 * A) * (R + zeta3 ^ 2 * A) = R ^ 3 + A ^ 3 := by
    by_cases hR : R = 0
    · rw [hR]; simp only [zero_add, zero_pow (by omega : 3 ≠ 0)]
      calc A * (zeta3 * A) * (zeta3 ^ 2 * A) = zeta3 ^ 3 * A ^ 3 := by ring
        _ = A ^ 3 := by rw [hz3, one_mul]
    · have hcf := cube_factor (-A / R)
      have hL : R ^ 3 * ((1 - -A / R) * (1 - zeta3 * (-A / R)) *
          (1 - zeta3 ^ 2 * (-A / R))) =
          (R + A) * (R + zeta3 * A) * (R + zeta3 ^ 2 * A) := by field_simp; ring
      have hR' : R ^ 3 * (1 - (-A / R) ^ 3) = R ^ 3 + A ^ 3 := by field_simp; ring
      rw [← hL, hcf, hR']
  have hcub : rPsi q * rPsi (zeta3 * q) * rPsi (zeta3 ^ 2 * q) = E ^ 3 * (R ^ 3 + A ^ 3) := by
    calc rPsi q * rPsi (zeta3 * q) * rPsi (zeta3 ^ 2 * q)
        = (E * R + E * A) * (E * R + E * (zeta3 * A)) * (E * R + E * (zeta3 ^ 2 * A)) := by
          rw [ht0, ht1, ht2]
      _ = E ^ 3 * ((R + A) * (R + zeta3 * A) * (R + zeta3 ^ 2 * A)) := by ring
      _ = E ^ 3 * (R ^ 3 + A ^ 3) := by rw [hplus]
  -- Direct cube-root product of `rPsi`: `euler(p^2)^8 * euler(p^3) / (euler(p)^4 * euler(p^6)^2)`.
  have hq2 := norm_pow_lt_one hq (by omega : 0 < 2)
  have hcn1 := euler_cube_norm hq
  have hcn2 := euler_cube_norm hq2
  have hq_pow : ∀ k : ℕ, q ^ (3 * k) = p ^ k := fun k => by simp only [p]; rw [pow_mul]
  rw [show q ^ 3 = p from rfl, show q ^ 9 = p ^ 3 from hq_pow 3] at hcn1
  rw [show (q ^ 2) ^ 3 = p ^ 2 by simp only [p]; ring,
    show (q ^ 2) ^ 9 = p ^ 6 by simp only [p]; ring] at hcn2
  have hep := euler_ne_zero hp
  have hep2 := euler_ne_zero (norm_pow_lt_one hp (by omega : 0 < 2))
  have hep3 := euler_ne_zero (norm_pow_lt_one hp (by omega : 0 < 3))
  have hep6 := euler_ne_zero (norm_pow_lt_one hp (by omega : 0 < 6))
  have heq0 := euler_ne_zero hq
  have heq1 := euler_ne_zero (by rwa [norm_mul, norm_zeta3, one_mul] : ‖zeta3 * q‖ < 1)
  have heq2 := euler_ne_zero
    (by rwa [norm_mul, norm_pow, norm_zeta3, one_pow, one_mul] : ‖zeta3 ^ 2 * q‖ < 1)
  have hnorm : rPsi q * rPsi (zeta3 * q) * rPsi (zeta3 ^ 2 * q) =
      euler (p ^ 2) ^ 8 * euler (p ^ 3) / (euler p ^ 4 * euler (p ^ 6) ^ 2) := by
    have heq1' : euler (q * zeta3) ≠ 0 := mul_comm zeta3 q ▸ heq1
    have heq2' : euler (q * zeta3 ^ 2) ≠ 0 := mul_comm (zeta3 ^ 2) q ▸ heq2
    simp only [rPsi, mul_pow, show (zeta3 ^ 2) ^ 2 = zeta3 from by rw [← pow_mul, hz4]]
    field_simp
    simp only [mul_comm q zeta3, mul_comm q (zeta3 ^ 2),
      mul_comm (q ^ 2) zeta3, mul_comm (q ^ 2) (zeta3 ^ 2)]
    calc euler (q ^ 2) ^ 2 * euler (zeta3 ^ 2 * q ^ 2) ^ 2 * euler (zeta3 * q ^ 2) ^ 2 *
            euler p ^ 4 * euler (p ^ 6) ^ 2
        = (euler (q ^ 2) * euler (zeta3 * q ^ 2) * euler (zeta3 ^ 2 * q ^ 2) *
            euler (p ^ 6)) ^ 2 * euler p ^ 4 := by ring
      _ = (euler (p ^ 2) ^ 4) ^ 2 *
            (euler q * euler (zeta3 * q) * euler (zeta3 ^ 2 * q) * euler (p ^ 3)) := by
          rw [hcn2, ← hcn1]
      _ = euler q * euler (zeta3 * q) * euler (zeta3 ^ 2 * q) *
            euler (p ^ 2) ^ 8 * euler (p ^ 3) := by ring
  have hE_ne : E ≠ 0 := div_ne_zero hep2 hep
  have hRA : R ^ 3 + A ^ 3 =
      euler (p ^ 2) ^ 5 * euler (p ^ 3) / (euler p * euler (p ^ 6) ^ 2) := by
    have heq' := hcub.symm.trans hnorm
    simp only [E] at heq'
    rw [eq_div_iff (mul_ne_zero hep (pow_ne_zero 2 hep6))]
    have hcl : E ^ 3 * (R ^ 3 + A ^ 3) * (euler p ^ 4 * euler (p ^ 6) ^ 2) =
        euler (p ^ 2) ^ 8 * euler (p ^ 3) := by
      rw [← hcub, hnorm, div_mul_cancel₀ _ (mul_ne_zero (pow_ne_zero 4 hep) (pow_ne_zero 2 hep6))]
    have hcl2 : euler (p ^ 2) ^ 3 * ((R ^ 3 + A ^ 3) * (euler p * euler (p ^ 6) ^ 2)) =
        euler (p ^ 2) ^ 3 * (euler (p ^ 2) ^ 5 * euler (p ^ 3)) := by
      calc euler (p ^ 2) ^ 3 * ((R ^ 3 + A ^ 3) * (euler p * euler (p ^ 6) ^ 2))
          = E ^ 3 * (R ^ 3 + A ^ 3) * (euler p ^ 4 * euler (p ^ 6) ^ 2) := by
            simp only [E]; field_simp
        _ = euler (p ^ 2) ^ 8 * euler (p ^ 3) := hcl
        _ = euler (p ^ 2) ^ 3 * (euler (p ^ 2) ^ 5 * euler (p ^ 3)) := by ring
    exact mul_left_cancel₀ (pow_ne_zero 3 hep2) hcl2
  have hA_def : A = q * (euler p * euler (p ^ 6) ^ 2 / (euler (p ^ 2) * euler (p ^ 3))) := by
    simp only [A, rCubic]
    rw [show q ^ 3 = p from rfl, show q ^ 6 = p ^ 2 from hq_pow 2,
      show q ^ 9 = p ^ 3 from hq_pow 3, show q ^ 18 = p ^ 6 from hq_pow 6]
  rw [hRA, hA_def]
  field_simp

/-! ### Section 3: Dedekind Eta Bridge, the $\beta$ Identity, and Shift-Bilinear Duality -/

private noncomputable def qExp (z : ℂ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * z)

private lemma norm_qExp_lt_one {z : ℂ} (hz : 0 < z.im) : ‖qExp z‖ < 1 := by
  rw [qExp, Complex.norm_exp, Real.exp_lt_one_iff]
  have hre : (2 * (Real.pi : ℂ) * Complex.I * z).re = -(2 * Real.pi * z.im) := by
    simp [mul_assoc, Complex.mul_re]
  rw [hre]; nlinarith [Real.pi_pos]

private lemma eta_eq_exp_euler (z : ℂ) :
    ModularForm.eta z = Complex.exp (2 * Real.pi * Complex.I * z / 24) * euler (qExp z) := by
  rw [ModularForm.eta, euler, qExp]
  have hqP : Function.Periodic.qParam 24 z = Complex.exp (2 * ↑Real.pi * Complex.I * z / 24) := by
    rw [Function.Periodic.qParam]; norm_num
  rw [hqP]; congr 1; congr 1; ext n
  simp only [ModularForm.eta_q, Function.Periodic.qParam, ← Complex.exp_nat_mul]
  congr 2; push_cast; ring

private lemma eta_pos_ne_zero {z : ℂ} (hz : 0 < z.im) : ModularForm.eta z ≠ 0 :=
  eta_eq_exp_euler z ▸ mul_ne_zero (Complex.exp_ne_zero _) (euler_ne_zero (norm_qExp_lt_one hz))

private lemma exp_add_sum {a b c d : ℂ} (h : a + b = c + d) :
    Complex.exp a * Complex.exp b = Complex.exp c * Complex.exp d := by
  rw [← Complex.exp_add, ← Complex.exp_add, h]

/-- Internal square eta quotient $W(\tau) = -\beta(\tau) - 1$. -/
private noncomputable def etaW (τ : ℂ) : ℂ :=
  (ModularForm.eta (2 * τ / 3) * ModularForm.eta τ ^ 4 * ModularForm.eta (6 * τ) /
    (ModularForm.eta (τ / 3) ^ 2 * ModularForm.eta (2 * τ) ^ 2 * ModularForm.eta (3 * τ) ^ 2)) ^ 2

private lemma beta_eq_neg_one_sub_etaW (τ : ℂ) : beta τ = -1 - etaW τ := rfl

private lemma etaW_ne_zero {τ : ℂ} (hτ : 0 < τ.im) : etaW τ ≠ 0 := by
  have him : ∀ c : ℝ, 0 < c → 0 < ((c : ℂ) * τ).im := fun c hc => by
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    positivity
  refine pow_ne_zero 2 (div_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_)
    (mul_ne_zero (mul_ne_zero ?_ ?_) ?_))
  · rw [show 2 * τ / 3 = ((2 / 3 : ℝ) : ℂ) * τ by push_cast; ring]
    exact eta_pos_ne_zero (him _ (by norm_num))
  · exact pow_ne_zero 4 (eta_pos_ne_zero hτ)
  · simpa using eta_pos_ne_zero (him 6 (by norm_num))
  · rw [show τ / 3 = ((1 / 3 : ℝ) : ℂ) * τ by push_cast; ring]
    exact pow_ne_zero 2 (eta_pos_ne_zero (him _ (by norm_num)))
  · simpa using pow_ne_zero 2 (eta_pos_ne_zero (him 2 (by norm_num)))
  · simpa using pow_ne_zero 2 (eta_pos_ne_zero (him 3 (by norm_num)))

private lemma etaW_in_terms_of_rPhi {τ : ℂ} (hτ : 0 < τ.im) :
    let q := qExp (τ / 3)
    let R := rPhi (-(q ^ 9))
    let A := rCubic q
    etaW τ = (rPhi (-(q ^ 3)) ^ 2 / (rPhi (-q) * R)) ^ 2 ∧
      etaW τ = (R ^ 2 + 2 * R * A + 4 * A ^ 2) / (R * (R - 2 * A)) ∧
      R ≠ 0 ∧ R - 2 * A ≠ 0 := by
  intro q R A
  have hq : ‖q‖ < 1 := norm_qExp_lt_one (by simp; linarith)
  have hqpow : ∀ k : ℕ, qExp ((k : ℂ) * (τ / 3)) = q ^ k := fun k => by
    simp only [q, qExp, ← Complex.exp_nat_mul]; congr 1; ring
  have he1 : qExp (τ / 3) = q := rfl
  have he2 : qExp (2 * τ / 3) = q ^ 2 := by
    rw [show 2 * τ / 3 = (2 : ℂ) * (τ / 3) by ring]; exact hqpow 2
  have he3 : qExp τ = q ^ 3 := by
    rw [show τ = (3 : ℂ) * (τ / 3) by ring]; exact hqpow 3
  have he6 : qExp (2 * τ) = q ^ 6 := by
    rw [show 2 * τ = (6 : ℂ) * (τ / 3) by ring]; exact hqpow 6
  have he9 : qExp (3 * τ) = q ^ 9 := by
    rw [show 3 * τ = (9 : ℂ) * (τ / 3) by ring]; exact hqpow 9
  have he18 : qExp (6 * τ) = q ^ 18 := by
    rw [show 6 * τ = (18 : ℂ) * (τ / 3) by ring]; exact hqpow 18
  have hv : ModularForm.eta (2 * τ / 3) * ModularForm.eta τ ^ 4 * ModularForm.eta (6 * τ) /
      (ModularForm.eta (τ / 3) ^ 2 * ModularForm.eta (2 * τ) ^ 2 * ModularForm.eta (3 * τ) ^ 2) =
      rPhi (-(q ^ 3)) ^ 2 / (rPhi (-q) * R) := by
    simp only [eta_eq_exp_euler, he2, he3, he6, he9, he18, R, rPhi_neg,
      show (q ^ 3) ^ 2 = q ^ 6 by ring, show (q ^ 9) ^ 2 = q ^ 18 by ring, mul_pow]
    -- The exponential prefactors equal `exp(2πiτ * (2/3 + 4 + 6)/24) = exp(2πiτ * 32/72)` both in
    -- numerator and denominator (`2/3 + 4 + 6 = 32/3 = 2/3 + 4 + 6`)!
    set c := 2 * (Real.pi : ℂ) * Complex.I
    have hphase_num : Complex.exp (c * (2 * τ / 3) / 24) * Complex.exp (c * τ / 24) ^ 4 *
        Complex.exp (c * (6 * τ) / 24) = Complex.exp (c * τ * (4 / 9)) := by
      simp only [← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1; push_cast; ring
    have hphase_den : Complex.exp (c * (τ / 3) / 24) ^ 2 * Complex.exp (c * (2 * τ) / 24) ^ 2 *
        Complex.exp (c * (3 * τ) / 24) ^ 2 = Complex.exp (c * τ * (4 / 9)) := by
      simp only [← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1; push_cast; ring
    have hne : ∀ k : ℕ, 0 < k → euler (q ^ k) ≠ 0 := fun k hk =>
      euler_ne_zero (norm_pow_lt_one hq hk)
    have h1 := hne 1 (by omega); have h2 := hne 2 (by omega); have h3 := hne 3 (by omega)
    have h6 := hne 6 (by omega); have h9 := hne 9 (by omega); have h18 := hne 18 (by omega)
    have hp_ne : Complex.exp (c * τ * (4 / 9)) ≠ 0 := Complex.exp_ne_zero _
    rw [show euler q = euler (q ^ 1) by rw [pow_one]] at *
    have hnum : Complex.exp (c * (2 * τ / 3) / 24) * euler (q ^ 2) *
          (Complex.exp (c * τ / 24) ^ 4 * euler (q ^ 3) ^ 4) *
          (Complex.exp (c * (6 * τ) / 24) * euler (q ^ 18)) =
        Complex.exp (c * τ * (4 / 9)) * (euler (q ^ 2) * euler (q ^ 3) ^ 4 * euler (q ^ 18)) := by
      rw [← hphase_num]; ring
    have hden : Complex.exp (c * (τ / 3) / 24) ^ 2 * euler (q ^ 1) ^ 2 *
          (Complex.exp (c * (2 * τ) / 24) ^ 2 * euler (q ^ 6) ^ 2) *
          (Complex.exp (c * (3 * τ) / 24) ^ 2 * euler (q ^ 9) ^ 2) =
        Complex.exp (c * τ * (4 / 9)) *
          (euler (q ^ 1) ^ 2 * euler (q ^ 6) ^ 2 * euler (q ^ 9) ^ 2) := by
      rw [← hphase_den]; ring
    rw [hnum, hden, mul_div_mul_left _ _ hp_ne]
    field_simp
  have hR_ne : R ≠ 0 := rPhi_ne_zero (by simpa using norm_pow_lt_one hq (by omega : 0 < 9))
  have hP_eq : rPhi (-q) = R - 2 * A := rPhi_neg_trisect hq
  have hP_ne : R - 2 * A ≠ 0 := hP_eq ▸ rPhi_ne_zero (by simpa using hq)
  have hnorm : R * (R ^ 3 - 8 * A ^ 3) = rPhi (-(q ^ 3)) ^ 4 := rPhi_neg_cube_norm hq
  have hW1 : etaW τ = (rPhi (-(q ^ 3)) ^ 2 / (rPhi (-q) * R)) ^ 2 := by rw [etaW, hv]
  have hW2 : etaW τ = (R ^ 2 + 2 * R * A + 4 * A ^ 2) / (R * (R - 2 * A)) := by
    have hcf : R ^ 3 - 8 * A ^ 3 = (R - 2 * A) * (R ^ 2 + 2 * R * A + 4 * A ^ 2) := by ring
    rw [hW1, div_pow, ← pow_mul, ← hnorm, hcf, hP_eq]
    field_simp
  exact ⟨hW1, hW2, hR_ne, hP_ne⟩

/-- The discriminant $\beta(\tau)^2 - 4$ never vanishes on the upper half-plane, and satisfies
the exact Dedekind eta-quotient identity
$(\beta(\tau) + 1) / (\beta(\tau)^2 - 4) = -\frac{1}{16} (\eta(\tau) / \eta(2\tau))^8$. -/
theorem beta_sq_ne_four {τ : ℂ} (hτ : 0 < τ.im) : beta τ ^ 2 ≠ 4 := by
  obtain ⟨_, hW, hR_ne, hP_ne⟩ := etaW_in_terms_of_rPhi hτ
  set x := qExp (τ / 6)
  have hx : ‖x‖ < 1 := norm_qExp_lt_one (by simp; linarith)
  have hxq : x ^ 2 = qExp (τ / 3) := by
    simp only [x, qExp, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  set q := qExp (τ / 3)
  set R := rPhi (-(q ^ 9))
  set A := rCubic q
  have hpsi : A * (R ^ 3 + A ^ 3) = q * euler (q ^ 6) ^ 4 := by
    have h := rPsi_cube_identity hx
    dsimp only at h
    rwa [hxq, show (q ^ 3) ^ 3 = q ^ 9 by ring, show (q ^ 3) ^ 2 = q ^ 6 by ring] at h
  have hfac : beta τ ^ 2 - 4 = 16 * (A * (R ^ 3 + A ^ 3)) / (R * (R - 2 * A)) ^ 2 := by
    rw [beta_eq_neg_one_sub_etaW, hW]; field_simp; ring
  refine sub_ne_zero.mp ?_
  rw [hfac, hpsi]
  have hq_ne : q ≠ 0 := Complex.exp_ne_zero _
  have he6_ne : euler (q ^ 6) ≠ 0 :=
    euler_ne_zero (norm_pow_lt_one (norm_qExp_lt_one (by simp; linarith)) (by omega : 0 < 6))
  exact div_ne_zero (mul_ne_zero (by norm_num) (mul_ne_zero hq_ne (pow_ne_zero 4 he6_ne)))
    (pow_ne_zero 2 (mul_ne_zero hR_ne hP_ne))

/-- Direct level-$6$ Dedekind eta identity for $\beta(\tau)$ on the entire upper half-plane. -/
theorem beta_eta_identity {τ : ℂ} (hτ : 0 < τ.im) :
    (beta τ + 1) / (beta τ ^ 2 - 4) =
      -(1 / 16) * (ModularForm.eta τ / ModularForm.eta (2 * τ)) ^ 8 := by
  obtain ⟨_, hW, hR_ne, hP_ne⟩ := etaW_in_terms_of_rPhi hτ
  set x := qExp (τ / 6)
  have hx : ‖x‖ < 1 := norm_qExp_lt_one (by simp; linarith)
  set q := qExp (τ / 3)
  have hq : ‖q‖ < 1 := norm_qExp_lt_one (by simp; linarith)
  have hxq : x ^ 2 = q := by
    simp only [x, q, qExp, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  set R := rPhi (-(q ^ 9))
  set A := rCubic q
  have hnorm : R * (R ^ 3 - 8 * A ^ 3) = rPhi (-(q ^ 3)) ^ 4 := rPhi_neg_cube_norm hq
  have hpsi : A * (R ^ 3 + A ^ 3) = q * euler (q ^ 6) ^ 4 := by
    have h := rPsi_cube_identity hx
    dsimp only at h
    rwa [hxq, show (q ^ 3) ^ 3 = q ^ 9 by ring, show (q ^ 3) ^ 2 = q ^ 6 by ring] at h
  have hnum : beta τ + 1 = -((R ^ 2 + 2 * R * A + 4 * A ^ 2) / (R * (R - 2 * A))) := by
    rw [beta_eq_neg_one_sub_etaW, hW]; ring
  have hden : beta τ ^ 2 - 4 = 16 * (A * (R ^ 3 + A ^ 3)) / (R * (R - 2 * A)) ^ 2 := by
    rw [beta_eq_neg_one_sub_etaW, hW]; field_simp; ring
  have hden_ne : A * (R ^ 3 + A ^ 3) ≠ 0 := by
    rw [hpsi]
    exact mul_ne_zero (Complex.exp_ne_zero _)
      (pow_ne_zero 4 (euler_ne_zero (norm_pow_lt_one hq (by omega : 0 < 6))))
  have hrat : (beta τ + 1) / (beta τ ^ 2 - 4) =
      -(rPhi (-(q ^ 3)) ^ 4 / (16 * (q * euler (q ^ 6) ^ 4))) := by
    rw [hnum, hden, ← hnorm, ← hpsi]
    field_simp; ring
  rw [hrat, rPhi_neg, show (q ^ 3) ^ 2 = q ^ 6 by ring]
  -- Match `(η(τ) / η(2τ)) ^ 8 = q⁻¹ * (euler (q^3) / euler (q^6)) ^ 8`.
  have he3 : qExp τ = q ^ 3 := by
    simp only [q, qExp, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have he6 : qExp (2 * τ) = q ^ 6 := by
    simp only [q, qExp, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have heta8 : (ModularForm.eta τ / ModularForm.eta (2 * τ)) ^ 8 =
      euler (q ^ 3) ^ 8 / (q * euler (q ^ 6) ^ 8) := by
    rw [eta_eq_exp_euler τ, eta_eq_exp_euler (2 * τ), he3, he6, div_pow, mul_pow, mul_pow,
      ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
    have hq_ne : q ≠ 0 := Complex.exp_ne_zero _
    have he6_ne : euler (q ^ 6) ≠ 0 := euler_ne_zero (norm_pow_lt_one hq (by omega : 0 < 6))
    have hph : Complex.exp (↑(8 : ℕ) * (2 * ↑Real.pi * Complex.I * τ / 24)) * q =
        Complex.exp (↑(8 : ℕ) * (2 * ↑Real.pi * Complex.I * (2 * τ) / 24)) := by
      simp only [q, qExp, ← Complex.exp_add]; congr 1; push_cast; ring
    have he2_ne : Complex.exp (↑(8 : ℕ) * (2 * ↑Real.pi * Complex.I * (2 * τ) / 24)) ≠ 0 :=
      Complex.exp_ne_zero _
    rw [div_eq_div_iff (mul_ne_zero he2_ne (pow_ne_zero 8 he6_ne))
      (mul_ne_zero hq_ne (pow_ne_zero 8 he6_ne))]
    calc Complex.exp (↑(8 : ℕ) * (2 * ↑Real.pi * Complex.I * τ / 24)) * euler (q ^ 3) ^ 8 *
            (q * euler (q ^ 6) ^ 8)
        = (Complex.exp (↑(8 : ℕ) * (2 * ↑Real.pi * Complex.I * τ / 24)) * q) *
            euler (q ^ 3) ^ 8 * euler (q ^ 6) ^ 8 := by ring
      _ = euler (q ^ 3) ^ 8 *
            (Complex.exp (↑(8 : ℕ) * (2 * ↑Real.pi * Complex.I * (2 * τ) / 24)) *
              euler (q ^ 6) ^ 8) := by rw [hph]; ring
  rw [heta8]
  have hq_ne : q ≠ 0 := Complex.exp_ne_zero _
  have he6_ne : euler (q ^ 6) ≠ 0 := euler_ne_zero (norm_pow_lt_one hq (by omega : 0 < 6))
  field_simp

/-- **Unconditional Shift-Bilinear Eta-Quotient Duality**: for every $\tau$ in the upper
half-plane, $(\alpha(\tau) + 1)(\beta(\tau + 1) + 1) = -3$. -/
theorem alpha_beta_shift_duality {τ : ℂ} (hτ : 0 < τ.im) :
    (alpha τ + 1) * (beta (τ + 1) + 1) = -3 := by
  set τ₁ : ℂ := τ + 1
  have hτ₁ : 0 < τ₁.im := by simp [τ₁, hτ]
  set x : ℂ := qExp (τ₁ / 6)
  have hx : ‖x‖ < 1 := norm_qExp_lt_one (by simp [τ₁]; linarith)
  set q₁ : ℂ := qExp (τ₁ / 3)
  have hq₁ : ‖q₁‖ < 1 := norm_qExp_lt_one (by simp [τ₁]; linarith)
  have hxq : x ^ 2 = q₁ := by
    simp only [x, q₁, qExp, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hz3 := zeta3_cubed
  have hzg := zeta3_geom
  have hz4 : zeta3 ^ 4 = zeta3 := by
    calc zeta3 ^ 4 = zeta3 ^ 3 * zeta3 := by ring
      _ = zeta3 := by rw [hz3, one_mul]
  have hz6 : (zeta3 ^ 2) ^ 3 = 1 := by rw [← pow_mul, mul_comm 2 3, pow_mul, hz3, one_pow]
  -- Step 1: Identify the four `qExp` arguments of `u(τ)` in terms of `x` and `zeta3`.
  have harg1 : qExp ((τ + 2) / 6) = -(zeta3 ^ 2 * x) := by
    have hexp : qExp ((τ + 2) / 6) = Complex.exp ((Real.pi : ℂ) * Complex.I / 3) * x := by
      simp only [x, τ₁, qExp, ← Complex.exp_add]; congr 1; ring
    have h6 : Complex.exp ((Real.pi : ℂ) * Complex.I / 3) = -(zeta3 ^ 2) := by
      have : -(zeta3 ^ 2) =
          Complex.exp ((Real.pi : ℂ) * Complex.I) *
            Complex.exp (↑(2 : ℕ) * (2 * (Real.pi : ℂ) * Complex.I / 3)) := by
        rw [Complex.exp_pi_mul_I, zeta3, ← Complex.exp_nat_mul]; ring
      rw [this, ← Complex.exp_add,
        show (Real.pi : ℂ) * Complex.I + ↑(2 : ℕ) * (2 * (Real.pi : ℂ) * Complex.I / 3) =
          (Real.pi : ℂ) * Complex.I / 3 + 2 * (Real.pi : ℂ) * Complex.I by
          push_cast; ring,
        Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    rw [hexp, h6, neg_mul]
  have harg2 : qExp ((τ - 3) / 6) = zeta3 * x := by
    have : qExp ((τ - 3) / 6) =
        zeta3 * Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I)) * x := by
      simp only [x, τ₁, zeta3, qExp, ← Complex.exp_add]; congr 1; ring
    rw [this, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one, mul_one]
  have harg3 : qExp (τ / 6) = -(zeta3 * x) := by
    have hexp : qExp (τ / 6) = Complex.exp (-((Real.pi : ℂ) * Complex.I / 3)) * x := by
      simp only [x, τ₁, qExp, ← Complex.exp_add]; congr 1; ring
    have h6 : Complex.exp (-((Real.pi : ℂ) * Complex.I / 3)) = -zeta3 := by
      have : -zeta3 = Complex.exp (-(Real.pi : ℂ) * Complex.I) * zeta3 := by
        rw [show -(Real.pi : ℂ) * Complex.I = -((Real.pi : ℂ) * Complex.I) by ring,
          Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num
      rw [this, zeta3, ← Complex.exp_add]; congr 1; ring
    rw [hexp, h6, neg_mul]
  have harg4 : qExp ((τ - 1) / 6) = zeta3 ^ 2 * x := by
    have : qExp ((τ - 1) / 6) =
        zeta3 ^ 2 * Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I)) * x := by
      simp only [x, τ₁, zeta3, qExp, ← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1; push_cast; ring
    rw [this, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one, mul_one]
  -- Step 2: Phase cancellation in `u(τ)` (`(τ+2)/6 + (τ-3)/6 = τ/6 + (τ-1)/6`).
  set u := etaQuotU τ
  have hu_euler : u = euler (-(zeta3 ^ 2 * x)) * euler (zeta3 * x) /
      (euler (-(zeta3 * x)) * euler (zeta3 ^ 2 * x)) := by
    simp only [u, etaQuotU, eta_eq_exp_euler, harg1, harg2, harg3, harg4]
    set c := 2 * (Real.pi : ℂ) * Complex.I
    have hph : Complex.exp (c * ((τ + 2) / 6) / 24) * Complex.exp (c * ((τ - 3) / 6) / 24) =
        Complex.exp (c * (τ / 6) / 24) * Complex.exp (c * ((τ - 1) / 6) / 24) :=
      exp_add_sum (by ring)
    have hp_ne : Complex.exp (c * (τ / 6) / 24) * Complex.exp (c * ((τ - 1) / 6) / 24) ≠ 0 :=
      mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)
    rw [show Complex.exp (c * ((τ + 2) / 6) / 24) * euler (-(zeta3 ^ 2 * x)) *
          (Complex.exp (c * ((τ - 3) / 6) / 24) * euler (zeta3 * x)) =
        (Complex.exp (c * (τ / 6) / 24) * Complex.exp (c * ((τ - 1) / 6) / 24)) *
          (euler (-(zeta3 ^ 2 * x)) * euler (zeta3 * x)) by rw [← hph]; ring,
      show Complex.exp (c * (τ / 6) / 24) * euler (-(zeta3 * x)) *
          (Complex.exp (c * ((τ - 1) / 6) / 24) * euler (zeta3 ^ 2 * x)) =
        (Complex.exp (c * (τ / 6) / 24) * Complex.exp (c * ((τ - 1) / 6) / 24)) *
          (euler (-(zeta3 * x)) * euler (zeta3 ^ 2 * x)) by ring,
      mul_div_mul_left _ _ hp_ne]
  -- Step 3: Rewrite `u = [φ(ζ₃² x) φ(-ζ₃² q₁)] / [φ(ζ₃ x) φ(-ζ₃ q₁)]` using `euler_mul_neg`.
  have hratio : ∀ w : ℂ, ‖w‖ < 1 →
      euler (-w) / euler w = rPhi w / rPhi (-(w ^ 2)) := fun w hw => by
    have hmn := euler_mul_neg hw
    have hew := euler_ne_zero hw
    have he2 := euler_ne_zero (norm_pow_lt_one hw (by omega : 0 < 2))
    have he4 := euler_ne_zero (norm_pow_lt_one hw (by omega : 0 < 4))
    have hnw2 : ‖-(w ^ 2)‖ < 1 := by rw [norm_neg]; exact norm_pow_lt_one hw (by omega : 0 < 2)
    have hp2 := rPhi_ne_zero hnw2
    rw [div_eq_div_iff hew hp2, rPhi_neg, rPhi, show (w ^ 2) ^ 2 = w ^ 4 by ring]
    field_simp
    calc euler (-w) * euler (w ^ 2) ^ 3
        = euler (-w) * (euler w * euler (-w) * euler (w ^ 4)) := by rw [← hmn]
      _ = euler (-w) ^ 2 * euler w * euler (w ^ 4) := by ring
      _ = euler (-w) ^ 2 * euler (w ^ 4) * euler w := by ring
  have hw1 : ‖zeta3 * x‖ < 1 := by rwa [norm_mul, norm_zeta3, one_mul]
  have hw2 : ‖zeta3 ^ 2 * x‖ < 1 := by rwa [norm_mul, norm_pow, norm_zeta3, one_pow, one_mul]
  have hw1_sq : (zeta3 * x) ^ 2 = zeta3 ^ 2 * q₁ := by rw [mul_pow, hxq]
  have hw2_sq : (zeta3 ^ 2 * x) ^ 2 = zeta3 * q₁ := by rw [mul_pow, ← pow_mul, hz4, hxq]
  have hu_phi : u = (rPhi (zeta3 ^ 2 * x) * rPhi (-(zeta3 ^ 2 * q₁))) /
      (rPhi (zeta3 * x) * rPhi (-(zeta3 * q₁))) := by
    have hr1 := hratio (zeta3 * x) hw1
    have hr2 := hratio (zeta3 ^ 2 * x) hw2
    rw [hw1_sq] at hr1; rw [hw2_sq] at hr2
    have hdiv : u = (euler (-(zeta3 ^ 2 * x)) / euler (zeta3 ^ 2 * x)) /
        (euler (-(zeta3 * x)) / euler (zeta3 * x)) := by
      rw [hu_euler]
      have := euler_ne_zero hw1
      have := euler_ne_zero (by rw [norm_neg]; exact hw1 : ‖-(zeta3 * x)‖ < 1)
      have := euler_ne_zero hw2
      field_simp
    rw [hdiv, hr1, hr2]
    have := rPhi_ne_zero hw1
    have hq1_1 : ‖-(zeta3 * q₁)‖ < 1 := by
      rw [norm_neg, norm_mul, norm_zeta3, one_mul]; exact hq₁
    have hq1_2 : ‖-(zeta3 ^ 2 * q₁)‖ < 1 := by
      rw [norm_neg, norm_mul, norm_pow, norm_zeta3, one_pow, one_mul]; exact hq₁
    have := rPhi_ne_zero hq1_2
    have := rPhi_ne_zero hq1_1
    field_simp
  -- Step 4: Substitute mod-3 dissections of `φ(x)`, `φ(-x)`, and `φ(-q₁)`.
  set R₀ := rPhi (x ^ 9)
  set A₀ := -rCubic (-x)
  set r₀ := rPhi (-(x ^ 9))
  set a₀ := rCubic x
  set R₁ := rPhi (-(q₁ ^ 9))
  set A₁ := rCubic q₁
  have hpos : ∀ ζ : ℂ, ζ ^ 3 = 1 → ‖ζ‖ = 1 → rPhi (ζ * x) = R₀ + 2 * ζ * A₀ :=
    fun ζ h1 h2 => rPhi_pos_trisect hx h1 h2
  have hneg : ∀ ζ : ℂ, ζ ^ 3 = 1 → ‖ζ‖ = 1 → rPhi (-(ζ * x)) = r₀ - 2 * ζ * a₀ := by
    intro ζ h1 h2
    have ht := rPhi_neg_trisect (by rwa [norm_mul, h2, one_mul] : ‖ζ * x‖ < 1)
    rw [rCubic_zeta h1, show (ζ * x) ^ 9 = x ^ 9 by
      rw [mul_pow, show (9 : ℕ) = 3 * 3 from rfl, pow_mul, h1, one_pow, one_mul]] at ht
    simpa only [r₀, a₀] using (by linear_combination ht : rPhi (-(ζ * x)) = r₀ - 2 * ζ * a₀)
  have hneg1 : ∀ ζ : ℂ, ζ ^ 3 = 1 → ‖ζ‖ = 1 → rPhi (-(ζ * q₁)) = R₁ - 2 * ζ * A₁ := by
    intro ζ h1 h2
    have ht := rPhi_neg_trisect (by rwa [norm_mul, h2, one_mul] : ‖ζ * q₁‖ < 1)
    rw [rCubic_zeta h1, show (ζ * q₁) ^ 9 = q₁ ^ 9 by
      rw [mul_pow, show (9 : ℕ) = 3 * 3 from rfl, pow_mul, h1, one_pow, one_mul]] at ht
    exact (by linear_combination ht : rPhi (-(ζ * q₁)) = R₁ - 2 * ζ * A₁)
  -- Step 5: Equate `1, ζ₃, ζ₃²` components in Gauss's identity at `x`, `ζ₃ x`, `ζ₃² x`.
  have hg_eq : ∀ ζ : ℂ, ζ ^ 3 = 1 → ‖ζ‖ = 1 →
      (R₀ + 2 * ζ * A₀) * (r₀ - 2 * ζ * a₀) = (R₁ - 2 * ζ ^ 2 * A₁) ^ 2 := by
    intro ζ h1 h2
    have hg := rPhi_gauss (by rwa [norm_mul, h2, one_mul] : ‖ζ * x‖ < 1)
    rwa [hpos ζ h1 h2, hneg ζ h1 h2, mul_pow, hxq,
      hneg1 (ζ ^ 2) (by rw [← pow_mul, mul_comm 2 3, pow_mul, h1, one_pow])
        (by rw [norm_pow, h2, one_pow])] at hg
  have hg0 := hg_eq 1 (one_pow 3) norm_one
  have hg1 := hg_eq zeta3 hz3 norm_zeta3
  have hg2 := hg_eq (zeta3 ^ 2) hz6 (by rw [norm_pow, norm_zeta3, one_pow])
  -- Extract the three Fourier modes by averaging with `1`, `ζ₃²`, `ζ₃` (`1 + ζ₃ + ζ₃² = 0`).
  have hz2_eq : zeta3 ^ 2 = -1 - zeta3 := by linear_combination hzg
  have hrel0 : R₀ * r₀ = R₁ ^ 2 := by
    have hsum : (R₀ + 2 * 1 * A₀) * (r₀ - 2 * 1 * a₀) +
        (R₀ + 2 * zeta3 * A₀) * (r₀ - 2 * zeta3 * a₀) +
        (R₀ + 2 * zeta3 ^ 2 * A₀) * (r₀ - 2 * zeta3 ^ 2 * a₀) =
        (R₁ - 2 * (1 : ℂ) ^ 2 * A₁) ^ 2 + (R₁ - 2 * zeta3 ^ 2 * A₁) ^ 2 +
        (R₁ - 2 * (zeta3 ^ 2) ^ 2 * A₁) ^ 2 := by rw [hg0, hg1, hg2]
    have hsimp : 3 * (R₀ * r₀ - R₁ ^ 2) = 0 := by
      have h0 : ((R₀ + 2 * 1 * A₀) * (r₀ - 2 * 1 * a₀) +
          (R₀ + 2 * zeta3 * A₀) * (r₀ - 2 * zeta3 * a₀) +
          (R₀ + 2 * zeta3 ^ 2 * A₀) * (r₀ - 2 * zeta3 ^ 2 * a₀)) -
          ((R₁ - 2 * (1 : ℂ) ^ 2 * A₁) ^ 2 + (R₁ - 2 * zeta3 ^ 2 * A₁) ^ 2 +
          (R₁ - 2 * (zeta3 ^ 2) ^ 2 * A₁) ^ 2) = 0 := sub_eq_zero.mpr hsum
      have hred : 3 * (R₀ * r₀ - R₁ ^ 2) =
          ((R₀ + 2 * 1 * A₀) * (r₀ - 2 * 1 * a₀) +
            (R₀ + 2 * zeta3 * A₀) * (r₀ - 2 * zeta3 * a₀) +
            (R₀ + 2 * zeta3 ^ 2 * A₀) * (r₀ - 2 * zeta3 ^ 2 * a₀)) -
          ((R₁ - 2 * (1 : ℂ) ^ 2 * A₁) ^ 2 + (R₁ - 2 * zeta3 ^ 2 * A₁) ^ 2 +
            (R₁ - 2 * (zeta3 ^ 2) ^ 2 * A₁) ^ 2) := by
        have hstep : ((R₀ + 2 * 1 * A₀) * (r₀ - 2 * 1 * a₀) +
            (R₀ + 2 * zeta3 * A₀) * (r₀ - 2 * zeta3 * a₀) +
            (R₀ + 2 * zeta3 ^ 2 * A₀) * (r₀ - 2 * zeta3 ^ 2 * a₀)) -
          ((R₁ - 2 * (1 : ℂ) ^ 2 * A₁) ^ 2 + (R₁ - 2 * zeta3 ^ 2 * A₁) ^ 2 +
            (R₁ - 2 * (zeta3 ^ 2) ^ 2 * A₁) ^ 2) =
          3 * (R₀ * r₀ - R₁ ^ 2) +
            (2 * A₀ * r₀ - 2 * R₀ * a₀) * (1 + zeta3 + zeta3 ^ 2) +
            (-4 * A₀ * a₀ + 4 * R₁ * A₁) * (1 + zeta3 ^ 2 + zeta3 ^ 4) +
            (-4 * A₁ ^ 2) * (1 + zeta3 ^ 4 + zeta3 ^ 8) := by ring
        have hz8 : zeta3 ^ 8 = zeta3 ^ 2 := by
          calc zeta3 ^ 8 = (zeta3 ^ 3) ^ 2 * zeta3 ^ 2 := by ring
            _ = zeta3 ^ 2 := by rw [hz3]; ring
        rw [hstep, hz4, hz8, hzg,
          show 1 + zeta3 ^ 2 + zeta3 = 1 + zeta3 + zeta3 ^ 2 by ring, hzg]; ring
      rw [hred, h0]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hsimp).resolve_left (by norm_num))
  have hrel1 : A₀ * r₀ - R₀ * a₀ = 2 * A₁ ^ 2 := by
    have hsum : (R₀ + 2 * 1 * A₀) * (r₀ - 2 * 1 * a₀) +
        zeta3 ^ 2 * ((R₀ + 2 * zeta3 * A₀) * (r₀ - 2 * zeta3 * a₀)) +
        zeta3 * ((R₀ + 2 * zeta3 ^ 2 * A₀) * (r₀ - 2 * zeta3 ^ 2 * a₀)) =
        (R₁ - 2 * (1 : ℂ) ^ 2 * A₁) ^ 2 + zeta3 ^ 2 * (R₁ - 2 * zeta3 ^ 2 * A₁) ^ 2 +
        zeta3 * (R₁ - 2 * (zeta3 ^ 2) ^ 2 * A₁) ^ 2 := by rw [hg0, hg1, hg2]
    have h0 := sub_eq_zero.mpr hsum
    have hsimp : 6 * (A₀ * r₀ - R₀ * a₀ - 2 * A₁ ^ 2) = 0 := by
      have hz5 : zeta3 ^ 5 = zeta3 ^ 2 := by
        calc zeta3 ^ 5 = zeta3 ^ 3 * zeta3 ^ 2 := by ring
          _ = zeta3 ^ 2 := by rw [hz3, one_mul]
      have hstep : ((R₀ + 2 * 1 * A₀) * (r₀ - 2 * 1 * a₀) +
          zeta3 ^ 2 * ((R₀ + 2 * zeta3 * A₀) * (r₀ - 2 * zeta3 * a₀)) +
          zeta3 * ((R₀ + 2 * zeta3 ^ 2 * A₀) * (r₀ - 2 * zeta3 ^ 2 * a₀))) -
        ((R₁ - 2 * (1 : ℂ) ^ 2 * A₁) ^ 2 + zeta3 ^ 2 * (R₁ - 2 * zeta3 ^ 2 * A₁) ^ 2 +
          zeta3 * (R₁ - 2 * (zeta3 ^ 2) ^ 2 * A₁) ^ 2) =
        (R₀ * r₀ - R₁ ^ 2) * (1 + zeta3 + zeta3 ^ 2) +
          (2 * A₀ * r₀ - 2 * R₀ * a₀) * (1 + 2 * zeta3 ^ 3) +
          (-4 * A₀ * a₀ + 4 * R₁ * A₁) * (1 + zeta3 ^ 4 + zeta3 ^ 5) +
          (-4 * A₁ ^ 2) * (1 + zeta3 ^ 6 + zeta3 ^ 9) := by ring
      have hz6' : zeta3 ^ 6 = 1 := by
        calc zeta3 ^ 6 = (zeta3 ^ 3) ^ 2 := by ring
          _ = 1 := by rw [hz3, one_pow]
      have hz9 : zeta3 ^ 9 = 1 := by
        calc zeta3 ^ 9 = (zeta3 ^ 3) ^ 3 := by ring
          _ = 1 := by rw [hz3, one_pow]
      rw [hstep, hz3, hz4, hz5, hz6', hz9, hzg] at h0
      linear_combination h0
    exact sub_eq_zero.mp ((mul_eq_zero.mp hsimp).resolve_left (by norm_num))
  have hrel2 : A₀ * a₀ = R₁ * A₁ := by
    have h0 := sub_eq_zero.mpr hg0
    have hsimp : -4 * (A₀ * a₀ - R₁ * A₁) = 0 := by
      linear_combination h0 - hrel0 - 2 * hrel1
    exact sub_eq_zero.mp ((mul_eq_zero.mp hsimp).resolve_left (by norm_num))
  -- Step 6: Pure polynomial cancellation for `alpha τ + 1 = u + u⁻¹ + 1 = 3 / etaW τ₁`.
  set c₀ := R₀ * R₁
  set c₁ := 2 * (A₀ * R₁ - R₀ * A₁)
  set c₂ := -4 * A₀ * A₁
  set N₁ := (R₀ + 2 * zeta3 * A₀) * (R₁ - 2 * zeta3 * A₁)
  set N₂ := (R₀ + 2 * zeta3 ^ 2 * A₀) * (R₁ - 2 * zeta3 ^ 2 * A₁)
  have hN1_ne : N₁ ≠ 0 := mul_ne_zero
    (hpos zeta3 hz3 norm_zeta3 ▸ rPhi_ne_zero hw1)
    (hneg1 zeta3 hz3 norm_zeta3 ▸ rPhi_ne_zero
      (by rw [norm_neg, norm_mul, norm_zeta3, one_mul]; exact hq₁))
  have hN2_ne : N₂ ≠ 0 := mul_ne_zero
    (hpos (zeta3 ^ 2) hz6 (by rw [norm_pow, norm_zeta3, one_pow]) ▸ rPhi_ne_zero hw2)
    (hneg1 (zeta3 ^ 2) hz6 (by rw [norm_pow, norm_zeta3, one_pow]) ▸
      rPhi_ne_zero
        (by rw [norm_neg, norm_mul, norm_pow, norm_zeta3, one_pow, one_mul]; exact hq₁))
  have hu_N : u = N₂ / N₁ := by
    rw [hu_phi, hpos (zeta3 ^ 2) hz6 (by rw [norm_pow, norm_zeta3, one_pow]),
      hneg1 (zeta3 ^ 2) hz6 (by rw [norm_pow, norm_zeta3, one_pow]),
      hpos zeta3 hz3 norm_zeta3, hneg1 zeta3 hz3 norm_zeta3]
  have hN1_c : N₁ = c₀ + c₁ * zeta3 + c₂ * zeta3 ^ 2 := by simp only [N₁, c₀, c₁, c₂]; ring
  have hN2_c : N₂ = c₀ + c₁ * zeta3 ^ 2 + c₂ * zeta3 := by
    simp only [N₂, c₀, c₁, c₂]
    calc (R₀ + 2 * zeta3 ^ 2 * A₀) * (R₁ - 2 * zeta3 ^ 2 * A₁)
        = R₀ * R₁ + 2 * (A₀ * R₁ - R₀ * A₁) * zeta3 ^ 2 + (-4 * A₀ * A₁) * zeta3 ^ 4 := by ring
      _ = R₀ * R₁ + 2 * (A₀ * R₁ - R₀ * A₁) * zeta3 ^ 2 + (-4 * A₀ * A₁) * zeta3 := by rw [hz4]
  have hnum_id : N₂ ^ 2 + N₁ * N₂ + N₁ ^ 2 = 3 * (c₀ - c₁) * (c₀ - c₂) := by
    rw [hN1_c, hN2_c]
    have hsumN : (c₀ + c₁ * zeta3 ^ 2 + c₂ * zeta3) + (c₀ + c₁ * zeta3 + c₂ * zeta3 ^ 2) =
        2 * c₀ - c₁ - c₂ := by linear_combination (c₁ + c₂) * hzg
    have hprodN : (c₀ + c₁ * zeta3 ^ 2 + c₂ * zeta3) * (c₀ + c₁ * zeta3 + c₂ * zeta3 ^ 2) =
        c₀ ^ 2 + c₁ ^ 2 + c₂ ^ 2 - c₀ * c₁ - c₀ * c₂ - c₁ * c₂ := by
      calc (c₀ + c₁ * zeta3 ^ 2 + c₂ * zeta3) * (c₀ + c₁ * zeta3 + c₂ * zeta3 ^ 2)
          = c₀ ^ 2 + (c₀ * c₁ + c₀ * c₂) * (zeta3 + zeta3 ^ 2) +
              (c₁ ^ 2 + c₂ ^ 2) * zeta3 ^ 3 + c₁ * c₂ * (zeta3 ^ 2 + zeta3 ^ 4) := by ring
        _ = c₀ ^ 2 + c₁ ^ 2 + c₂ ^ 2 - c₀ * c₁ - c₀ * c₂ - c₁ * c₂ := by
            rw [hz4, hz3, show zeta3 + zeta3 ^ 2 = -1 by linear_combination hzg,
              show zeta3 ^ 2 + zeta3 = -1 by linear_combination hzg]; ring
    calc (c₀ + c₁ * zeta3 ^ 2 + c₂ * zeta3) ^ 2 +
            (c₀ + c₁ * zeta3 + c₂ * zeta3 ^ 2) * (c₀ + c₁ * zeta3 ^ 2 + c₂ * zeta3) +
            (c₀ + c₁ * zeta3 + c₂ * zeta3 ^ 2) ^ 2
        = ((c₀ + c₁ * zeta3 ^ 2 + c₂ * zeta3) + (c₀ + c₁ * zeta3 + c₂ * zeta3 ^ 2)) ^ 2 -
            (c₀ + c₁ * zeta3 ^ 2 + c₂ * zeta3) * (c₀ + c₁ * zeta3 + c₂ * zeta3 ^ 2) := by ring
      _ = (2 * c₀ - c₁ - c₂) ^ 2 -
            (c₀ ^ 2 + c₁ ^ 2 + c₂ ^ 2 - c₀ * c₁ - c₀ * c₂ - c₁ * c₂) := by rw [hsumN, hprodN]
      _ = 3 * (c₀ - c₁) * (c₀ - c₂) := by ring
  have hden_id : N₁ * N₂ =
      (R₀ ^ 2 - 2 * R₀ * A₀ + 4 * A₀ ^ 2) * (R₁ ^ 2 + 2 * R₁ * A₁ + 4 * A₁ ^ 2) := by
    have hf1 : (R₀ + 2 * zeta3 * A₀) * (R₀ + 2 * zeta3 ^ 2 * A₀) =
        R₀ ^ 2 - 2 * R₀ * A₀ + 4 * A₀ ^ 2 := by
      calc (R₀ + 2 * zeta3 * A₀) * (R₀ + 2 * zeta3 ^ 2 * A₀)
          = R₀ ^ 2 + 2 * R₀ * A₀ * (zeta3 + zeta3 ^ 2) + 4 * A₀ ^ 2 * zeta3 ^ 3 := by ring
        _ = R₀ ^ 2 - 2 * R₀ * A₀ + 4 * A₀ ^ 2 := by
            rw [hz3, show zeta3 + zeta3 ^ 2 = -1 by linear_combination hzg]; ring
    have hf2 : (R₁ - 2 * zeta3 * A₁) * (R₁ - 2 * zeta3 ^ 2 * A₁) =
        R₁ ^ 2 + 2 * R₁ * A₁ + 4 * A₁ ^ 2 := by
      calc (R₁ - 2 * zeta3 * A₁) * (R₁ - 2 * zeta3 ^ 2 * A₁)
          = R₁ ^ 2 - 2 * R₁ * A₁ * (zeta3 + zeta3 ^ 2) + 4 * A₁ ^ 2 * zeta3 ^ 3 := by ring
        _ = R₁ ^ 2 + 2 * R₁ * A₁ + 4 * A₁ ^ 2 := by
            rw [hz3, show zeta3 + zeta3 ^ 2 = -1 by linear_combination hzg]; ring
    calc N₁ * N₂
        = ((R₀ + 2 * zeta3 * A₀) * (R₀ + 2 * zeta3 ^ 2 * A₀)) *
            ((R₁ - 2 * zeta3 * A₁) * (R₁ - 2 * zeta3 ^ 2 * A₁)) := by ring
      _ = (R₀ ^ 2 - 2 * R₀ * A₀ + 4 * A₀ ^ 2) * (R₁ ^ 2 + 2 * R₁ * A₁ + 4 * A₁ ^ 2) := by
          rw [hf1, hf2]
  have hkey : (c₀ - c₁) * (c₀ - c₂) =
      (R₀ ^ 2 - 2 * R₀ * A₀ + 4 * A₀ ^ 2) * (R₁ * (R₁ - 2 * A₁)) := by
    have hr0_ne : r₀ ≠ 0 :=
      rPhi_ne_zero (by simpa using norm_pow_lt_one hx (by omega : 0 < 9))
    set X := A₀ * r₀
    have hX : X ^ 2 = 2 * A₁ ^ 2 * X + R₁ ^ 3 * A₁ := by
      have hprod : X * (X - 2 * A₁ ^ 2) = R₁ ^ 3 * A₁ := by
        have hsub : X - 2 * A₁ ^ 2 = R₀ * a₀ := by linear_combination hrel1
        calc X * (X - 2 * A₁ ^ 2) = (R₀ * r₀) * (A₀ * a₀) := by rw [hsub]; simp only [X]; ring
          _ = R₁ ^ 3 * A₁ := by rw [hrel0, hrel2]; ring
      linear_combination hprod
    refine mul_left_cancel₀ (pow_ne_zero 2 hr0_ne) ?_
    have hc1 : r₀ * (c₀ - c₁) = R₁ ^ 3 - 2 * R₁ * X + 2 * R₁ ^ 2 * A₁ := by
      calc r₀ * (c₀ - c₁) = (R₀ * r₀) * R₁ - 2 * R₁ * X + 2 * (R₀ * r₀) * A₁ := by
            simp only [c₀, c₁, X]; ring
        _ = R₁ ^ 3 - 2 * R₁ * X + 2 * R₁ ^ 2 * A₁ := by rw [hrel0]; ring
    have hc2 : r₀ * (c₀ - c₂) = R₁ ^ 3 + 4 * A₁ * X := by
      calc r₀ * (c₀ - c₂) = (R₀ * r₀) * R₁ + 4 * A₁ * X := by simp only [c₀, c₂, X]; ring
        _ = R₁ ^ 3 + 4 * A₁ * X := by rw [hrel0]; ring
    have hd0 : r₀ ^ 2 * (R₀ ^ 2 - 2 * R₀ * A₀ + 4 * A₀ ^ 2) =
        R₁ ^ 4 + 4 * R₁ ^ 3 * A₁ + (8 * A₁ ^ 2 - 2 * R₁ ^ 2) * X := by
      calc r₀ ^ 2 * (R₀ ^ 2 - 2 * R₀ * A₀ + 4 * A₀ ^ 2)
          = (R₀ * r₀) ^ 2 - 2 * (R₀ * r₀) * X + 4 * X ^ 2 := by simp only [X]; ring
        _ = R₁ ^ 4 + 4 * R₁ ^ 3 * A₁ + (8 * A₁ ^ 2 - 2 * R₁ ^ 2) * X := by
            rw [hrel0, hX]; ring
    calc r₀ ^ 2 * ((c₀ - c₁) * (c₀ - c₂))
        = (r₀ * (c₀ - c₁)) * (r₀ * (c₀ - c₂)) := by ring
      _ = (R₁ ^ 3 - 2 * R₁ * X + 2 * R₁ ^ 2 * A₁) * (R₁ ^ 3 + 4 * A₁ * X) := by rw [hc1, hc2]
      _ = R₁ ^ 6 + 2 * R₁ ^ 5 * A₁ + (4 * R₁ ^ 3 * A₁ - 2 * R₁ ^ 4 + 8 * R₁ ^ 2 * A₁ ^ 2) * X -
            8 * R₁ * A₁ * X ^ 2 := by ring
      _ = (R₁ ^ 4 + 4 * R₁ ^ 3 * A₁ + (8 * A₁ ^ 2 - 2 * R₁ ^ 2) * X) * (R₁ * (R₁ - 2 * A₁)) := by
          rw [hX]; ring
      _ = r₀ ^ 2 * ((R₀ ^ 2 - 2 * R₀ * A₀ + 4 * A₀ ^ 2) * (R₁ * (R₁ - 2 * A₁))) := by
          rw [← hd0]; ring
  -- Combine with `beta (τ + 1) + 1 = -etaW τ₁ = -(R₁² + 2 R₁ A₁ + 4 A₁²) / (R₁ (R₁ - 2 A₁))`.
  obtain ⟨_, hW1, hR1_ne, hP1_ne⟩ := etaW_in_terms_of_rPhi hτ₁
  have halpha1 : alpha τ + 1 = (N₂ ^ 2 + N₁ * N₂ + N₁ ^ 2) / (N₁ * N₂) := by
    change u + u⁻¹ + 1 = _
    rw [hu_N, inv_div]; field_simp; ring
  have hprod_ne : N₁ * N₂ ≠ 0 := mul_ne_zero hN1_ne hN2_ne
  rw [hden_id] at hprod_ne
  have hf1_ne : R₀ ^ 2 - 2 * R₀ * A₀ + 4 * A₀ ^ 2 ≠ 0 := left_ne_zero_of_mul hprod_ne
  have hf2_ne : R₁ ^ 2 + 2 * R₁ * A₁ + 4 * A₁ ^ 2 ≠ 0 := right_ne_zero_of_mul hprod_ne
  rw [halpha1, hnum_id, hden_id, mul_assoc 3, hkey, beta_eq_neg_one_sub_etaW, hW1]
  have hd_ne : R₁ * (R₁ - 2 * A₁) ≠ 0 := mul_ne_zero hR1_ne hP1_ne
  set F₁ := R₀ ^ 2 - 2 * R₀ * A₀ + 4 * A₀ ^ 2
  set F₂ := R₁ ^ 2 + 2 * R₁ * A₁ + 4 * A₁ ^ 2
  set D₁ := R₁ * (R₁ - 2 * A₁)
  calc 3 * (F₁ * D₁) / (F₁ * F₂) * (-1 - F₂ / D₁ + 1)
      = (3 * (F₁ * D₁) / (F₁ * F₂)) * (-(F₂ / D₁)) := by ring
    _ = -3 := by field_simp

/-- The discriminant $\alpha(\tau)^2 - 4$ never vanishes on the upper half-plane. -/
theorem alpha_sq_ne_four {τ : ℂ} (hτ : 0 < τ.im) : alpha τ ^ 2 ≠ 4 := by
  have hτ₁ : 0 < (τ + 1).im := by simp [hτ]
  have hdual := alpha_beta_shift_duality hτ
  have hb1_ne : beta (τ + 1) + 1 ≠ 0 := fun h0 => by rw [h0, mul_zero] at hdual; norm_num at hdual
  have hfac : (beta (τ + 1) + 1) ^ 2 * (alpha τ ^ 2 - 4) = -3 * (beta (τ + 1) ^ 2 - 4) := by
    set A := alpha τ + 1
    set B := beta (τ + 1) + 1
    have hAB : A * B = -3 := hdual
    calc B ^ 2 * (alpha τ ^ 2 - 4)
        = (A * B) ^ 2 - 2 * B * (A * B) - 3 * B ^ 2 := by simp only [A, B]; ring
      _ = (-3) ^ 2 - 2 * B * (-3) - 3 * B ^ 2 := by rw [hAB]
      _ = -3 * (beta (τ + 1) ^ 2 - 4) := by simp only [B]; ring
  intro h4
  rw [h4, sub_self, mul_zero] at hfac
  exact beta_sq_ne_four hτ₁
    (sub_eq_zero.mp ((mul_eq_zero.mp hfac.symm).resolve_left (by norm_num)))

private lemma eta_ratio_eight_shift (τ : ℂ) :
    (ModularForm.eta (τ + 1) / ModularForm.eta (2 * (τ + 1))) ^ 8 =
      zeta3⁻¹ * (ModularForm.eta τ / ModularForm.eta (2 * τ)) ^ 8 := by
  have hper : ∀ z : ℂ, ∀ k : ℕ, qExp (z + k) = qExp z := fun z k => by
    simp only [qExp, mul_add, Complex.exp_add,
      show 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) = ↑k * (2 * (Real.pi : ℂ) * Complex.I) by ring,
      Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, mul_one]
  have he1 : ModularForm.eta (τ + 1) =
      Complex.exp (2 * Real.pi * Complex.I / 24) * ModularForm.eta τ := by
    rw [eta_eq_exp_euler (τ + 1), eta_eq_exp_euler τ,
      show qExp (τ + 1) = qExp τ from by simpa using hper τ 1, ← mul_assoc, ← Complex.exp_add]
    congr 2; ring
  have he2 : ModularForm.eta (2 * (τ + 1)) =
      Complex.exp (2 * Real.pi * Complex.I * 2 / 24) * ModularForm.eta (2 * τ) := by
    rw [eta_eq_exp_euler (2 * (τ + 1)), eta_eq_exp_euler (2 * τ),
      show 2 * (τ + 1) = 2 * τ + (2 : ℕ) by push_cast; ring, hper (2 * τ) 2,
      ← mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring
  rw [he1, he2, mul_div_mul_comm, mul_pow, div_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul,
    ← Complex.exp_sub, zeta3, ← Complex.exp_neg]
  congr 2; push_cast; ring

/-! ### Section 4: Main Theorems (MathOverflow 256685) -/

/-- **Unconditional resolution of MathOverflow 256685**: both conjectured Dedekind eta-quotient
identities hold for *every* $\tau \in \mathbb{C}$ with $\mathrm{Im}(\tau) > 0$ (no denominator
exclusions are needed since $\alpha(\tau)^2 \ne 4$ and $\beta(\tau)^2 \ne 4$ on the entire upper
half-plane). -/
theorem mathoverflow_256685_unconditional :
    ∀ τ : ℂ, 0 < τ.im →
      -(1 / (16 * zeta3)) * (ModularForm.eta τ / ModularForm.eta (2 * τ)) ^ 8 =
          (alpha τ + 1) / (alpha τ ^ 2 - 4) ∧
        (alpha τ + 1) / (alpha τ ^ 2 - 4) = (beta τ + 1) / (zeta3 * (beta τ ^ 2 - 4)) := by
  intro τ hτ
  have hτ₁ : 0 < (τ + 1).im := by simp [hτ]
  have hz_ne := zeta3_ne_zero
  have ha4 : alpha τ ^ 2 - 4 ≠ 0 := sub_ne_zero.mpr (alpha_sq_ne_four hτ)
  have hb14 : beta (τ + 1) ^ 2 - 4 ≠ 0 := sub_ne_zero.mpr (beta_sq_ne_four hτ₁)
  have hdual := alpha_beta_shift_duality hτ
  have hb1_ne : beta (τ + 1) + 1 ≠ 0 := fun h0 => by rw [h0, mul_zero] at hdual; norm_num at hdual
  have hab_eq : (alpha τ + 1) / (alpha τ ^ 2 - 4) =
      (beta (τ + 1) + 1) / (beta (τ + 1) ^ 2 - 4) := by
    rw [div_eq_div_iff ha4 hb14]
    refine mul_left_cancel₀ hb1_ne ?_
    set A := alpha τ + 1
    set B := beta (τ + 1) + 1
    calc B * (A * (beta (τ + 1) ^ 2 - 4))
        = (A * B) * (B ^ 2 - 2 * B - 3) := by simp only [B]; ring
      _ = (-3) * (B ^ 2 - 2 * B - 3) := by rw [hdual]
      _ = (-3) ^ 2 - 2 * B * (-3) - 3 * B ^ 2 := by ring
      _ = (A * B) ^ 2 - 2 * B * (A * B) - 3 * B ^ 2 := by rw [hdual]
      _ = B * (B * (alpha τ ^ 2 - 4)) := by simp only [A, B]; ring
  have hfirst : -(1 / (16 * zeta3)) * (ModularForm.eta τ / ModularForm.eta (2 * τ)) ^ 8 =
      (alpha τ + 1) / (alpha τ ^ 2 - 4) := by
    rw [hab_eq, beta_eta_identity hτ₁, eta_ratio_eight_shift]
    field_simp
  have hsecond : (alpha τ + 1) / (alpha τ ^ 2 - 4) =
      (beta τ + 1) / (zeta3 * (beta τ ^ 2 - 4)) := by
    calc (alpha τ + 1) / (alpha τ ^ 2 - 4)
        = (-(1 / 16) * (ModularForm.eta τ / ModularForm.eta (2 * τ)) ^ 8) / zeta3 := by
          rw [← hfirst]; ring
      _ = ((beta τ + 1) / (beta τ ^ 2 - 4)) / zeta3 := by rw [← beta_eta_identity hτ]
      _ = (beta τ + 1) / (zeta3 * (beta τ ^ 2 - 4)) := by rw [div_div, mul_comm]
  exact ⟨hfirst, hsecond⟩

/-- **MathOverflow 256685** (Tito Piezas III, December 8, 2016): exact proof of the conjectured
double Dedekind eta-quotient identity for the tribonacci integral general case. -/
theorem mathoverflow_256685 :
    ∀ τ : ℂ, 0 < τ.im → alpha τ ^ 2 ≠ 4 → beta τ ^ 2 ≠ 4 →
      -(1 / (16 * zeta3)) * (ModularForm.eta τ / ModularForm.eta (2 * τ)) ^ 8 =
          (alpha τ + 1) / (alpha τ ^ 2 - 4) ∧
        (alpha τ + 1) / (alpha τ ^ 2 - 4) = (beta τ + 1) / (zeta3 * (beta τ ^ 2 - 4)) :=
  fun τ hτ _ _ => mathoverflow_256685_unconditional τ hτ

end Mathoverflow256685

theorem OMA.solution : type_of% @OMA.S_mo_256685.main :=
  Mathoverflow256685.mathoverflow_256685
