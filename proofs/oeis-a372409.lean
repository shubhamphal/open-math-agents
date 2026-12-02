import OMAStatements.S_oeis_a372409

/-! # Solution to `oeis-a372409` (Zhi-Wei Sun's Conjectures 1 and 2 on OEIS A372409) -/

open scoped BigOperators
open Complex Filter Finset Topology

namespace OeisA372409

/-! ## Section 1. Cyclotomic units, quadratic characters, and the Gauss sum -/

/-- The canonical primitive `p`-th root of unity `exp(2 * pi * I / p)`. -/
private noncomputable def zeta (p : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (p : ℂ))

private lemma isPrimitiveRoot_zeta {p : ℕ} (hp : 0 < p) : IsPrimitiveRoot (zeta p) p := by
  simpa [zeta] using Complex.isPrimitiveRoot_exp p hp.ne'

private lemma zeta_ne_zero (p : ℕ) : zeta p ≠ 0 :=
  Complex.exp_ne_zero _

private lemma zeta_pow_p {p : ℕ} (hp : 0 < p) : zeta p ^ p = 1 :=
  (isPrimitiveRoot_zeta hp).pow_eq_one

private lemma zeta_zpow_eq_of_emod_eq {p : ℕ} (hp : 0 < p) {a b : ℤ}
    (hab : a % (p : ℤ) = b % (p : ℤ)) : zeta p ^ a = zeta p ^ b := by
  have h1 : zeta p ^ a = zeta p ^ (a % (p : ℤ)) := by
    conv_lhs => rw [← Int.mul_ediv_add_emod a p]
    rw [zpow_add₀ (zeta_ne_zero p), zpow_mul, zpow_natCast, zeta_pow_p hp, one_zpow, one_mul]
  have h2 : zeta p ^ b = zeta p ^ (b % (p : ℤ)) := by
    conv_lhs => rw [← Int.mul_ediv_add_emod b p]
    rw [zpow_add₀ (zeta_ne_zero p), zpow_mul, zpow_natCast, zeta_pow_p hp, one_zpow, one_mul]
  rw [h1, h2, hab]

private lemma zeta_zpow_eq_one_iff {p : ℕ} (hp : 0 < p) (a : ℤ) :
    zeta p ^ a = 1 ↔ (p : ℤ) ∣ a := by
  have h0 : 0 ≤ a % (p : ℤ) := Int.emod_nonneg a (Nat.cast_ne_zero.mpr hp.ne')
  have hlt : (a % (p : ℤ)).toNat < p := by
    have : a % (p : ℤ) < (p : ℤ) := Int.emod_lt_of_pos a (Nat.cast_pos.mpr hp)
    omega
  have heq : zeta p ^ a = zeta p ^ (a % (p : ℤ)).toNat := by
    rw [zeta_zpow_eq_of_emod_eq hp (Int.emod_emod a p).symm, ← zpow_natCast]
    congr 1
    exact (Int.toNat_of_nonneg h0).symm
  rw [heq, (isPrimitiveRoot_zeta hp).pow_eq_one_iff_dvd]
  constructor
  · intro hd
    have hzero : (a % (p : ℤ)).toNat = 0 := Nat.eq_zero_of_dvd_of_lt hd hlt
    have : a % (p : ℤ) = 0 := by omega
    exact Int.dvd_of_emod_eq_zero this
  · intro hd
    have : a % (p : ℤ) = 0 := Int.emod_eq_zero_of_dvd hd
    have : (a % (p : ℤ)).toNat = 0 := by omega
    simp [this]

private lemma zeta_zpow_eq_iff {p : ℕ} (hp : 0 < p) (a b : ℤ) :
    zeta p ^ a = zeta p ^ b ↔ (p : ℤ) ∣ a - b := by
  rw [← zeta_zpow_eq_one_iff hp (a - b), zpow_sub₀ (zeta_ne_zero p),
    div_eq_one_iff_eq (zpow_ne_zero b (zeta_ne_zero p))]

private lemma isIntegral_zeta_pow {p : ℕ} (hp : 0 < p) (k : ℕ) :
    IsIntegral ℤ (zeta p ^ k) := by
  refine ⟨Polynomial.X ^ p - 1, Polynomial.monic_X_pow_sub_C 1 hp.ne', ?_⟩
  simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_one]
  rw [← pow_mul, mul_comm, pow_mul, zeta_pow_p hp, one_pow, sub_self]

private lemma isIntegral_zeta_zpow {p : ℕ} (hp : 0 < p) (a : ℤ) :
    IsIntegral ℤ (zeta p ^ a) := by
  have h0 : 0 ≤ a % (p : ℤ) := Int.emod_nonneg a (Nat.cast_ne_zero.mpr hp.ne')
  rw [zeta_zpow_eq_of_emod_eq hp (Int.emod_emod a p).symm, ← Int.toNat_of_nonneg h0, zpow_natCast]
  exact isIntegral_zeta_pow hp _

/-- Algebraic units of the ring of algebraic integers in `ℂ`. -/
private def IsCycUnit (u : ℂ) : Prop :=
  u ≠ 0 ∧ IsIntegral ℤ u ∧ IsIntegral ℤ u⁻¹

private lemma IsCycUnit.one : IsCycUnit 1 :=
  ⟨one_ne_zero, isIntegral_one, by simpa using (isIntegral_one : IsIntegral ℤ (1 : ℂ))⟩

private lemma IsCycUnit.neg {u : ℂ} (hu : IsCycUnit u) : IsCycUnit (-u) :=
  ⟨neg_ne_zero.mpr hu.1, hu.2.1.neg, by rw [inv_neg]; exact hu.2.2.neg⟩

private lemma IsCycUnit.neg_one : IsCycUnit (-1) := IsCycUnit.one.neg

private lemma IsCycUnit.inv {u : ℂ} (hu : IsCycUnit u) : IsCycUnit u⁻¹ :=
  ⟨inv_ne_zero hu.1, hu.2.2, by simpa using hu.2.1⟩

private lemma IsCycUnit.mul {u v : ℂ} (hu : IsCycUnit u) (hv : IsCycUnit v) :
    IsCycUnit (u * v) :=
  ⟨mul_ne_zero hu.1 hv.1, hu.2.1.mul hv.2.1, by rw [mul_inv]; exact hu.2.2.mul hv.2.2⟩

private lemma IsCycUnit.div {u v : ℂ} (hu : IsCycUnit u) (hv : IsCycUnit v) :
    IsCycUnit (u / v) := by
  rw [div_eq_mul_inv]
  exact hu.mul hv.inv

private lemma IsCycUnit.pow {u : ℂ} (hu : IsCycUnit u) (k : ℕ) : IsCycUnit (u ^ k) := by
  induction k with
  | zero => simpa using IsCycUnit.one
  | succ k ih => rw [pow_succ]; exact ih.mul hu

private lemma IsCycUnit.prod {ι : Type*} (s : Finset ι) {f : ι → ℂ}
    (hf : ∀ i ∈ s, IsCycUnit (f i)) : IsCycUnit (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsCycUnit.one
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (hf a (mem_insert_self a s)).mul (ih fun i hi => hf i (mem_insert_of_mem hi))

private lemma isIntegral_of_sq {u : ℂ} (h : IsIntegral ℤ (u ^ 2)) : IsIntegral ℤ u := by
  rcases h with ⟨P, hPm, hP0⟩
  refine ⟨P.comp (Polynomial.X ^ 2), hPm.comp (Polynomial.monic_X_pow 2) (by simp), ?_⟩
  rw [Polynomial.eval₂_comp, Polynomial.eval₂_X_pow]
  exact hP0

private lemma isCycUnit_of_sq {u : ℂ} (h : IsCycUnit (u ^ 2)) : IsCycUnit u :=
  ⟨fun hu => h.1 (by simp [hu]), isIntegral_of_sq h.2.1,
    isIntegral_of_sq (by simpa [inv_pow] using h.2.2)⟩

private lemma isCycUnit_zeta_zpow {p : ℕ} (hp : 0 < p) (a : ℤ) : IsCycUnit (zeta p ^ a) :=
  ⟨zpow_ne_zero a (zeta_ne_zero p), isIntegral_zeta_zpow hp a,
    by rw [← zpow_neg]; exact isIntegral_zeta_zpow hp (-a)⟩

private lemma isCycUnit_one_sub_zeta_div {p : ℕ} (hp : p.Prime) {a : ℤ}
    (ha : ¬ (p : ℤ) ∣ a) : IsCycUnit ((1 - zeta p ^ a) / (1 - zeta p)) := by
  have hp0 : 0 < p := hp.pos
  have h1 : 1 - zeta p ≠ 0 := by
    rw [sub_ne_zero, ne_comm, ← zpow_one (zeta p), ne_eq, zeta_zpow_eq_one_iff hp0]
    intro hd
    exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp hd)
  have ha1 : 1 - zeta p ^ a ≠ 0 := by
    rw [sub_ne_zero, ne_comm, ne_eq, zeta_zpow_eq_one_iff hp0]
    exact ha
  have hgeom : ∀ (w : ℂ) (m : ℕ), w ≠ 1 →
      (1 - w ^ m) / (1 - w) = ∑ j ∈ range m, w ^ j := by
    intro w m hw
    have hsub : 1 - w ≠ 0 := sub_ne_zero.mpr hw.symm
    rw [div_eq_iff hsub]
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ, add_mul, ← ih, pow_succ]
      ring
  have hpos : 0 ≤ a % (p : ℤ) := Int.emod_nonneg a (Nat.cast_ne_zero.mpr hp0.ne')
  set k : ℕ := (a % (p : ℤ)).toNat
  have hka : zeta p ^ a = zeta p ^ k := by
    rw [zeta_zpow_eq_of_emod_eq hp0 (Int.emod_emod a p).symm, ← zpow_natCast]
    congr 1
    exact (Int.toNat_of_nonneg hpos).symm
  have hk0 : k ≠ 0 := by
    intro hk
    apply ha
    apply Int.dvd_of_emod_eq_zero
    have : (k : ℤ) = a % (p : ℤ) := Int.toNat_of_nonneg hpos
    omega
  have hkp : k < p := by
    have : a % (p : ℤ) < (p : ℤ) := Int.emod_lt_of_pos a (Nat.cast_pos.mpr hp0)
    omega
  have hfwd : IsIntegral ℤ ((1 - zeta p ^ a) / (1 - zeta p)) := by
    rw [hka, hgeom (zeta p) k (fun h => h1 (sub_eq_zero.mpr h.symm))]
    exact IsIntegral.sum _ fun j _ => isIntegral_zeta_pow hp0 j
  have hcop : Nat.Coprime k p := (hp.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hk0) hkp)).symm
  have hinv_mod : ∃ m : ℕ, k * m % p = 1 := by
    have hbez := Nat.gcd_eq_gcd_ab k p
    rw [hcop.gcd_eq_one, Nat.cast_one] at hbez
    set m : ℕ := ((Nat.gcdA k p) % (p : ℤ)).toNat
    refine ⟨m, ?_⟩
    have h0 := Int.emod_nonneg (Nat.gcdA k p) (Nat.cast_ne_zero.mpr hp0.ne')
    have hmZ : (m : ℤ) = (Nat.gcdA k p) % (p : ℤ) := Int.toNat_of_nonneg h0
    have hmodZ : ((k : ℤ) * (m : ℤ)) % (p : ℤ) = 1 % (p : ℤ) := by
      rw [hmZ, Int.mul_emod (k : ℤ), Int.emod_emod, ← Int.mul_emod,
        show (k : ℤ) * Nat.gcdA k p = 1 + (p : ℤ) * (-Nat.gcdB k p) by linarith,
        Int.add_mul_emod_self_left]
    rw [Int.emod_eq_of_lt zero_le_one (by exact_mod_cast hp.one_lt)] at hmodZ
    exact_mod_cast hmodZ
  rcases hinv_mod with ⟨m, hm⟩
  have hkm : (zeta p ^ k) ^ m = zeta p := by
    have h1 : zeta p ^ ((k * m : ℕ) : ℤ) = zeta p ^ (1 : ℤ) :=
      zeta_zpow_eq_of_emod_eq hp0 (by
        have hlt : 1 % (p : ℤ) = 1 := Int.emod_eq_of_lt zero_le_one (by exact_mod_cast hp.one_lt)
        rw [hlt]; exact_mod_cast hm)
    rw [zpow_natCast, zpow_one, pow_mul] at h1
    exact h1
  have hbwd : IsIntegral ℤ (((1 - zeta p ^ a) / (1 - zeta p))⁻¹) := by
    have hzk : zeta p ^ k ≠ 1 := fun h => ha1 (by rw [hka, h, sub_self])
    have hrew : ((1 - zeta p ^ a) / (1 - zeta p))⁻¹ =
        (1 - (zeta p ^ k) ^ m) / (1 - zeta p ^ k) := by rw [inv_div, hka, hkm]
    rw [hrew, hgeom (zeta p ^ k) m hzk]
    exact IsIntegral.sum _ fun j _ => by
      rw [← pow_mul]
      exact isIntegral_zeta_pow hp0 (k * j)
  exact ⟨div_ne_zero ha1 h1, hfwd, hbwd⟩

private lemma isCycUnit_zeta_sub_div {p : ℕ} (hp : p.Prime) {a b : ℤ}
    (hab : ¬ (p : ℤ) ∣ a - b) :
    IsCycUnit ((zeta p ^ a - zeta p ^ b) / (1 - zeta p)) := by
  have heq : (zeta p ^ a - zeta p ^ b) / (1 - zeta p) =
      -(zeta p ^ b) * ((1 - zeta p ^ (a - b)) / (1 - zeta p)) := by
    rw [zpow_sub₀ (zeta_ne_zero p)]
    have hb : zeta p ^ b ≠ 0 := zpow_ne_zero b (zeta_ne_zero p)
    field_simp [hb]
    ring
  rw [heq]
  exact (isCycUnit_zeta_zpow hp.pos b).neg.mul (isCycUnit_one_sub_zeta_div hp hab)

private lemma isCycUnit_one_add_zeta {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {a : ℤ}
    (ha : ¬ (p : ℤ) ∣ a) : IsCycUnit (1 + zeta p ^ a) := by
  have h2a : ¬ (p : ℤ) ∣ 2 * a := by
    intro hd
    have hcp : IsCoprime (p : ℤ) 2 :=
      Nat.isCoprime_iff_coprime.mpr (hp.coprime_iff_not_dvd.mpr fun h =>
        hp2 (le_antisymm (Nat.le_of_dvd (by omega) h) hp.two_le))
    exact ha (hcp.dvd_of_dvd_mul_left hd)
  have hsub : 1 - zeta p ^ a ≠ 0 := by
    rw [sub_ne_zero, ne_comm, ne_eq, zeta_zpow_eq_one_iff hp.pos]
    exact ha
  have h1 : 1 - zeta p ≠ 0 := by
    rw [sub_ne_zero, ne_comm, ← zpow_one (zeta p), ne_eq, zeta_zpow_eq_one_iff hp.pos]
    intro hd
    exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp hd)
  have heq : 1 + zeta p ^ a =
      ((1 - zeta p ^ (2 * a)) / (1 - zeta p)) / ((1 - zeta p ^ a) / (1 - zeta p)) := by
    have hsq : zeta p ^ (2 * a) = (zeta p ^ a) ^ 2 := by
      rw [two_mul, zpow_add₀ (zeta_ne_zero p), sq]
    rw [hsq]
    field_simp [hsub, h1]
    ring
  rw [heq]
  exact (isCycUnit_one_sub_zeta_div hp h2a).div (isCycUnit_one_sub_zeta_div hp ha)

private lemma isCycUnit_zeta_add {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {a b : ℤ}
    (hab : ¬ (p : ℤ) ∣ a - b) : IsCycUnit (zeta p ^ a + zeta p ^ b) := by
  have heq : zeta p ^ a + zeta p ^ b = zeta p ^ b * (1 + zeta p ^ (a - b)) := by
    have hb : zeta p ^ b ≠ 0 := zpow_ne_zero b (zeta_ne_zero p)
    rw [zpow_sub₀ (zeta_ne_zero p)]
    field_simp [hb]
    ring
  rw [heq]
  exact (isCycUnit_zeta_zpow hp.pos b).mul (isCycUnit_one_add_zeta hp hp2 hab)

/-- If `a / b` is integral over `ℤ` with `b ≠ 0`, then `b ∣ a`. -/
private lemma int_dvd_of_isIntegral_div {a b : ℤ} (hb : b ≠ 0)
    (h : IsIntegral ℤ ((a : ℂ) / (b : ℂ))) : b ∣ a := by
  rcases h with ⟨P, hPm, hP0⟩
  set d := P.natDegree
  have hsum : (a : ℂ) ^ d + ∑ i ∈ range d, (P.coeff i : ℂ) * (a : ℂ) ^ i * (b : ℂ) ^ (d - i) =
      0 := by
    have hbC : (b : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hb
    have hmul : (b : ℂ) ^ d * Polynomial.eval₂ (algebraMap ℤ ℂ) ((a : ℂ) / (b : ℂ)) P = 0 := by
      rw [hP0, mul_zero]
    rw [Polynomial.eval₂_eq_sum_range, sum_range_succ, hPm.coeff_natDegree, map_one, one_mul,
      mul_add] at hmul
    rw [← hmul, add_comm]
    congr 1
    · rw [mul_sum]
      refine sum_congr rfl fun i hi => ?_
      have hid : i ≤ d := Nat.le_of_lt (mem_range.mp hi)
      have hbd : (b : ℂ) ^ d = (b : ℂ) ^ i * (b : ℂ) ^ (d - i) := by
        rw [← pow_add, Nat.add_sub_of_le hid]
      rw [hbd, div_pow, eq_intCast]
      have hbi : (b : ℂ) ^ i ≠ 0 := pow_ne_zero i hbC
      field_simp [hbi]
    · rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero d hbC)]
  have hsumZ : a ^ d + ∑ i ∈ range d, P.coeff i * a ^ i * b ^ (d - i) = 0 := by
    exact_mod_cast hsum
  set g : ℤ := ↑(Int.gcd a b)
  have hg_pos : 0 < g := Int.natCast_pos.mpr (Nat.gcd_pos_of_pos_right a.natAbs
    (Int.natAbs_pos.mpr hb))
  have hga : g ∣ a := Int.gcd_dvd_left a b
  have hgb : g ∣ b := Int.gcd_dvd_right a b
  set a' := a / g
  set b' := b / g
  have ha_eq : a = g * a' := (Int.mul_ediv_cancel' hga).symm
  have hb_eq : b = g * b' := (Int.mul_ediv_cancel' hgb).symm
  have hcop : IsCoprime b' a' := by
    apply Int.isCoprime_iff_gcd_eq_one.mpr
    have hgcd : Int.gcd (g * a') (g * b') = g.natAbs * Int.gcd a' b' :=
      Int.gcd_mul_left g a' b'
    rw [← ha_eq, ← hb_eq] at hgcd
    have hgn : g.natAbs = Int.gcd a b := Int.natAbs_natCast _
    rw [hgn] at hgcd
    have hpos : 0 < Int.gcd a b := Nat.gcd_pos_of_pos_right a.natAbs (Int.natAbs_pos.mpr hb)
    have : Int.gcd a' b' = 1 := by nlinarith
    rwa [Int.gcd_comm]
  have hdvd_pow : b' ∣ a' ^ d := by
    have hscaled : g ^ d * (a' ^ d + ∑ i ∈ range d, P.coeff i * a' ^ i * b' ^ (d - i)) = 0 := by
      rw [mul_add, ← mul_pow, ← ha_eq, mul_sum, ← hsumZ]
      congr 1
      refine sum_congr rfl fun i hi => ?_
      have hid : i ≤ d := Nat.le_of_lt (mem_range.mp hi)
      have hgd : g ^ d = g ^ i * g ^ (d - i) := by rw [← pow_add, Nat.add_sub_of_le hid]
      calc g ^ d * (P.coeff i * a' ^ i * b' ^ (d - i))
          = P.coeff i * (g * a') ^ i * (g * b') ^ (d - i) := by rw [hgd, mul_pow, mul_pow]; ring
        _ = P.coeff i * a ^ i * b ^ (d - i) := by rw [← ha_eq, ← hb_eq]
    have hzero : a' ^ d + ∑ i ∈ range d, P.coeff i * a' ^ i * b' ^ (d - i) = 0 :=
      (mul_eq_zero.mp hscaled).resolve_left (pow_ne_zero d hg_pos.ne')
    have hbdvd : b' ∣ ∑ i ∈ range d, P.coeff i * a' ^ i * b' ^ (d - i) := by
      refine dvd_sum fun i hi => ?_
      have hpos_sub : 1 ≤ d - i := by have := mem_range.mp hi; omega
      exact dvd_mul_of_dvd_right (dvd_pow_self b' (by omega)) _
    have : a' ^ d = -(∑ i ∈ range d, P.coeff i * a' ^ i * b' ^ (d - i)) :=
      eq_neg_of_add_eq_zero_left hzero
    rw [this]
    exact hbdvd.neg_right
  have hunit : IsUnit b' :=
    isUnit_of_dvd_one (hcop.pow_right.dvd_of_dvd_mul_left (by simpa using hdvd_pow))
  rw [ha_eq, hb_eq]
  exact mul_dvd_mul_left g (hunit.dvd)

private lemma int_eq_one_or_neg_one_of_isCycUnit {m : ℤ} (h : IsCycUnit (m : ℂ)) :
    m = 1 ∨ m = -1 := by
  have hm : m ≠ 0 := fun hm0 => h.1 (by simp [hm0])
  have hd : m ∣ 1 := int_dvd_of_isIntegral_div hm (by simpa using h.2.2)
  exact Int.isUnit_iff.mp (isUnit_of_dvd_one hd)

private lemma int_eq_pow_two_or_neg_of_isCycUnit {m : ℤ} {n : ℕ}
    (h : IsCycUnit ((m : ℂ) / (2 : ℂ) ^ n)) :
    m = (2 : ℤ) ^ n ∨ m = -((2 : ℤ) ^ n) := by
  have hd : (2 : ℤ) ^ n ∣ m :=
    int_dvd_of_isIntegral_div (by positivity) (by simpa using h.2.1)
  rcases hd with ⟨k, rfl⟩
  have h2C : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero n two_ne_zero
  have hk : IsCycUnit (k : ℂ) := by
    convert h using 1
    push_cast
    rw [mul_div_cancel_left₀ _ h2C]
  rcases int_eq_one_or_neg_one_of_isCycUnit hk with rfl | rfl
  · left; ring
  · right; ring

/-- The cyclotomic identity `∏_{a=1}^{p-1} (X - zeta p ^ a) = ∑_{j=0}^{p-1} X ^ j`. -/
private lemma prod_X_sub_zeta_pow {p : ℕ} (hp : p.Prime) :
    ∏ a ∈ Icc 1 (p - 1), (Polynomial.X - Polynomial.C (zeta p ^ a)) =
      ∑ j ∈ range p, (Polynomial.X : Polynomial ℂ) ^ j := by
  set P : Polynomial ℂ := (Polynomial.X - 1) *
    ∏ a ∈ Icc 1 (p - 1), (Polynomial.X - Polynomial.C (zeta p ^ a))
  set Q : Polynomial ℂ := Polynomial.X ^ p - 1
  have hP_eq : P = ∏ a ∈ range p, (Polynomial.X - Polynomial.C (zeta p ^ a)) := by
    have hsplit : range p = insert 0 (Icc 1 (p - 1)) := by
      ext a
      simp only [mem_range, mem_insert, mem_Icc]
      have := hp.pos
      omega
    rw [hsplit, prod_insert (by simp), pow_zero, map_one]
  have hPm : P.Monic := by
    rw [hP_eq]
    exact Polynomial.monic_prod_of_monic _ _ fun a _ => Polynomial.monic_X_sub_C _
  have hQm : Q.Monic := Polynomial.monic_X_pow_sub_C 1 hp.ne_zero
  have hdegP : P.natDegree = p := by
    rw [hP_eq, Polynomial.natDegree_prod_of_monic _ _ fun a _ => Polynomial.monic_X_sub_C _]
    have h1 : ∀ a ∈ range p, (Polynomial.X - Polynomial.C (zeta p ^ a)).natDegree = 1 :=
      fun a _ => Polynomial.natDegree_X_sub_C _
    rw [sum_congr rfl h1, sum_const, card_range, smul_eq_mul, mul_one]
  have hdegQ : Q.natDegree = p := Polynomial.natDegree_X_pow_sub_C
  have hinj : ∀ a ∈ range p, ∀ b ∈ range p, zeta p ^ a = zeta p ^ b → a = b := by
    intro a ha b hb hab
    rw [← zpow_natCast, ← zpow_natCast, zeta_zpow_eq_iff hp.pos] at hab
    rw [mem_range] at ha hb
    rcases hab with ⟨k, hk⟩
    have hk0 : k = 0 := by nlinarith
    rw [hk0, mul_zero] at hk
    omega
  have hdvd : P ∣ Q := by
    rw [hP_eq]
    have hprod_eq : ∏ a ∈ range p, (Polynomial.X - Polynomial.C (zeta p ^ a)) =
        ∏ w ∈ (range p).image (fun a => zeta p ^ a), (Polynomial.X - Polynomial.C w) := by
      rw [prod_image fun a ha b hb h => hinj a ha b hb h]
    rw [hprod_eq]
    refine Finset.prod_dvd_of_coprime (fun u _ v _ huv => ?_) (fun w hw => ?_)
    · have hsub : u - v ≠ 0 := sub_ne_zero.mpr huv
      refine ⟨-Polynomial.C (u - v)⁻¹, Polynomial.C (u - v)⁻¹, ?_⟩
      have hmul : Polynomial.C (u - v)⁻¹ * Polynomial.C (u - v) = 1 := by
        rw [← map_mul, inv_mul_cancel₀ hsub, map_one]
      calc -Polynomial.C (u - v)⁻¹ * (Polynomial.X - Polynomial.C u) +
              Polynomial.C (u - v)⁻¹ * (Polynomial.X - Polynomial.C v)
          = Polynomial.C (u - v)⁻¹ * (Polynomial.C u - Polynomial.C v) := by ring
        _ = 1 := by rw [← map_sub, hmul]
    · rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
      rcases mem_image.mp hw with ⟨a, _, rfl⟩
      simp only [Q, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_one]
      rw [← pow_mul, mul_comm, pow_mul, zeta_pow_p hp.pos, one_pow, sub_self]
  have hPQ : P = Q := by
    rcases hdvd with ⟨R, hR⟩
    have hR0 : R ≠ 0 := fun h => by simp [h, hQm.ne_zero] at hR
    have hdegR : R.natDegree = 0 := by
      have := Polynomial.natDegree_mul hPm.ne_zero hR0
      rw [← hR, hdegP, hdegQ] at this
      omega
    rw [Polynomial.eq_C_of_natDegree_eq_zero hdegR] at hR
    have hlc := congr_arg Polynomial.leadingCoeff hR
    rw [hQm.leadingCoeff, Polynomial.leadingCoeff_mul, hPm.leadingCoeff, one_mul,
      Polynomial.leadingCoeff_C] at hlc
    rw [hR, ← hlc, map_one, mul_one]
  have hQ_fac : Q = (Polynomial.X - 1) * ∑ j ∈ range p, (Polynomial.X : Polynomial ℂ) ^ j := by
    simpa [Q, mul_comm] using (geom_sum_mul (Polynomial.X : Polynomial ℂ) p).symm
  have hX1 : (Polynomial.X - 1 : Polynomial ℂ) ≠ 0 := Polynomial.X_sub_C_ne_zero 1
  exact mul_left_cancel₀ hX1 (hPQ.trans hQ_fac)

private lemma prod_one_sub_zeta_pow {p : ℕ} (hp : p.Prime) :
    ∏ a ∈ Icc 1 (p - 1), (1 - zeta p ^ a) = (p : ℂ) := by
  have := congr_arg (Polynomial.eval (1 : ℂ)) (prod_X_sub_zeta_pow hp)
  simpa [Polynomial.eval_prod, Polynomial.eval_finsetSum] using this

private lemma isCycUnit_p_div_one_sub_zeta_pow {p : ℕ} (hp : p.Prime) :
    IsCycUnit ((p : ℂ) / (1 - zeta p) ^ (p - 1)) := by
  have hrew : (1 - zeta p) ^ (p - 1) = ∏ _a ∈ Icc 1 (p - 1), (1 - zeta p) := by simp
  rw [← prod_one_sub_zeta_pow hp, hrew, ← prod_div_distrib]
  refine IsCycUnit.prod _ fun a ha => ?_
  rw [← zpow_natCast]
  refine isCycUnit_one_sub_zeta_div hp ?_
  rw [mem_Icc] at ha
  intro hd
  exact Nat.not_dvd_of_pos_of_lt ha.1 (by omega) (Int.natCast_dvd_natCast.mp hd)

private lemma sum_zeta_zpow_mul {p : ℕ} (hp : p.Prime) (m : ℤ) :
    ∑ a ∈ range p, zeta p ^ ((a : ℤ) * m) = if (p : ℤ) ∣ m then (p : ℂ) else 0 := by
  split_ifs with hd
  · have h1 : ∀ a ∈ range p, zeta p ^ ((a : ℤ) * m) = 1 := fun a _ =>
      (zeta_zpow_eq_one_iff hp.pos _).mpr (dvd_mul_of_dvd_right hd _)
    rw [sum_congr rfl h1, sum_const, card_range, nsmul_eq_mul, mul_one]
  · have hne : zeta p ^ m ≠ 1 := mt (zeta_zpow_eq_one_iff hp.pos m).mp hd
    have hrew : ∑ a ∈ range p, zeta p ^ ((a : ℤ) * m) = ∑ a ∈ range p, (zeta p ^ m) ^ a :=
      sum_congr rfl fun a _ => by rw [mul_comm, zpow_mul, zpow_natCast]
    rw [hrew, geom_sum_eq hne, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
      zeta_pow_p hp.pos, one_zpow, sub_self, zero_div]

/-! ### Elementary properties of `jacobiSym · p` for an odd prime `p` -/

private lemma jacobiSym_prime_eq_zero_iff {p : ℕ} (hp : p.Prime) (a : ℤ) :
    jacobiSym a p = 0 ↔ (p : ℤ) ∣ a := by
  have hf : Fact p.Prime := ⟨hp⟩
  rw [← jacobiSym.legendreSym.to_jacobiSym, legendreSym.eq_zero_iff,
    ZMod.intCast_zmod_eq_zero_iff_dvd]

private lemma jacobiSym_sq_one {p : ℕ} (hp : p.Prime) {a : ℤ} (ha : ¬ (p : ℤ) ∣ a) :
    jacobiSym a p ^ 2 = 1 := by
  have hf : Fact p.Prime := ⟨hp⟩
  have hne : (a : ZMod p) ≠ 0 := by rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  rw [← jacobiSym.legendreSym.to_jacobiSym]
  rcases legendreSym.eq_one_or_neg_one p hne with h1 | h1 <;> simp [h1]

private lemma jacobiSym_eq_one_or_neg_one {p : ℕ} (hp : p.Prime) {a : ℤ}
    (ha : ¬ (p : ℤ) ∣ a) : jacobiSym a p = 1 ∨ jacobiSym a p = -1 :=
  sq_eq_one_iff.mp (jacobiSym_sq_one hp ha)

private lemma jacobiSym_mod_add_p (a : ℤ) (p : ℕ) :
    jacobiSym ((p : ℤ) + a) p = jacobiSym a p := by
  rw [jacobiSym.mod_left ((p : ℤ) + a) p, Int.add_emod_left, ← jacobiSym.mod_left a p]

private lemma jacobiSym_neg_one_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    jacobiSym (-1) p = (-1 : ℤ) ^ ((p - 1) / 2) := by
  have hodd : Odd p := hp.odd_of_ne_two hp2
  rw [jacobiSym.at_neg_one hodd, ZMod.χ₄_nat_eq_if_mod_four]
  have hmod : p % 4 = 1 ∨ p % 4 = 3 := by rcases hodd with ⟨k, rfl⟩; omega
  have hne2 : p % 2 ≠ 0 := by rcases hodd with ⟨k, rfl⟩; omega
  rw [if_neg hne2]
  rcases hmod with h1 | h3
  · rw [if_pos h1]
    have hev : Even ((p - 1) / 2) := ⟨p / 4, by omega⟩
    exact (hev.neg_one_pow : (-1 : ℤ) ^ ((p - 1) / 2) = 1).symm
  · have hne : p % 4 ≠ 1 := by omega
    rw [if_neg hne]
    have hod : Odd ((p - 1) / 2) := ⟨p / 4, by omega⟩
    exact (hod.neg_one_pow : (-1 : ℤ) ^ ((p - 1) / 2) = -1).symm

private lemma jacobiSym_two_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    jacobiSym 2 p = (-1 : ℤ) ^ (((p - 1) / 2) * ((p - 1) / 2 + 1) / 2) := by
  have hodd : Odd p := hp.odd_of_ne_two hp2
  rw [jacobiSym.at_two hodd, ZMod.χ₈_nat_eq_if_mod_eight]
  set n := (p - 1) / 2
  have hpn : p = 2 * n + 1 := by rcases hodd with ⟨k, rfl⟩; omega
  set q := n / 4
  have hq : n = 4 * q ∨ n = 4 * q + 1 ∨ n = 4 * q + 2 ∨ n = 4 * q + 3 := by omega
  have h1 : p % 2 ≠ 0 := by omega
  rw [if_neg h1]
  rcases hq with hn | hn | hn | hn
  · rw [if_pos (by omega : p % 8 = 1 ∨ p % 8 = 7), hn]
    symm; exact (show Even (4 * q * (4 * q + 1) / 2) from
      ⟨q * (4 * q + 1), by
        have : 4 * q * (4 * q + 1) = 2 * (2 * (q * (4 * q + 1))) := by ring
        omega⟩).neg_one_pow
  · rw [if_neg (by omega : ¬ (p % 8 = 1 ∨ p % 8 = 7)), hn]
    symm; exact (show Odd ((4 * q + 1) * (4 * q + 1 + 1) / 2) from
      ⟨4 * q * q + 3 * q, by
        have : (4 * q + 1) * (4 * q + 1 + 1) = 2 * (2 * (4 * q * q + 3 * q) + 1) := by ring
        omega⟩).neg_one_pow
  · rw [if_neg (by omega : ¬ (p % 8 = 1 ∨ p % 8 = 7)), hn]
    symm; exact (show Odd ((4 * q + 2) * (4 * q + 2 + 1) / 2) from
      ⟨4 * q * q + 5 * q + 1, by
        have : (4 * q + 2) * (4 * q + 2 + 1) = 2 * (2 * (4 * q * q + 5 * q + 1) + 1) := by ring
        omega⟩).neg_one_pow
  · rw [if_pos (by omega : p % 8 = 1 ∨ p % 8 = 7), hn]
    symm; exact (show Even ((4 * q + 3) * (4 * q + 3 + 1) / 2) from
      ⟨(4 * q + 3) * (q + 1), by
        have : (4 * q + 3) * (4 * q + 3 + 1) = 2 * (2 * ((4 * q + 3) * (q + 1))) := by ring
        omega⟩).neg_one_pow

private lemma jacobiSym_three_mul_neg_one {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    (-1 : ℤ) ^ ((p - 1) / 2) * jacobiSym 3 p = jacobiSym (p : ℤ) 3 := by
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  have hodd3 : Odd (3 : ℕ) := ⟨1, by ring⟩
  have hqr := jacobiSym.quadratic_reciprocity hodd hodd3
  have h3div : 3 / 2 = 1 := by norm_num
  have hpm : p / 2 = (p - 1) / 2 := by rcases hodd with ⟨k, rfl⟩; omega
  rw [h3div, mul_one, hpm] at hqr
  exact hqr.symm

private lemma jacobiSym_euler {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (a : ℤ) :
    ((jacobiSym a p : ℤ) : ZMod p) = (a : ZMod p) ^ ((p - 1) / 2) := by
  have h : Fact p.Prime := ⟨hp⟩
  rw [← jacobiSym.legendreSym.to_jacobiSym, legendreSym.eq_pow]
  have hpm : p / 2 = (p - 1) / 2 := by
    rcases hp.odd_of_ne_two hp2 with ⟨k, rfl⟩
    omega
  rw [hpm]

private lemma sum_jacobiSym_Icc {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ∑ a ∈ Icc 1 (p - 1), jacobiSym (a : ℤ) p = 0 := by
  have h : Fact p.Prime := ⟨hp⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hg_nqr : jacobiSym (g.val.val : ℤ) p = -1 := by
    have hnd : ¬ (p : ℤ) ∣ (g.val.val : ℤ) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_natCast, ZMod.natCast_zmod_val]
      exact Units.ne_zero g
    rcases jacobiSym_eq_one_or_neg_one hp hnd with h1 | h1
    · exfalso
      have heul := jacobiSym_euler hp hp2 (g.val.val : ℤ)
      rw [h1] at heul
      simp only [Int.cast_one, Int.cast_natCast, ZMod.natCast_zmod_val] at heul
      have hupow : g ^ ((p - 1) / 2) = 1 := by
        ext
        simpa using heul.symm
      have hord : orderOf g ∣ (p - 1) / 2 := orderOf_dvd_of_pow_eq_one hupow
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
        ZMod.card_units_eq_totient, Nat.totient_prime hp] at hord
      have hp3 : 3 ≤ p := by have := hp.two_le; omega
      exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) hord
    · exact h1
  set S := ∑ a ∈ Icc 1 (p - 1), jacobiSym (a : ℤ) p
  have hbij : S = ∑ a ∈ Icc 1 (p - 1), jacobiSym (((g.val.val * a % p : ℕ) : ℤ)) p := by
    symm
    refine sum_bij (fun a _ => g.val.val * a % p) (fun a ha => ?_) (fun a ha b hb hab => ?_)
      (fun b hb => ?_) (fun _ _ => rfl)
    · rw [mem_Icc] at ha ⊢
      refine ⟨Nat.pos_of_ne_zero ?_, by have := Nat.mod_lt (g.val.val * a) hp.pos; omega⟩
      intro h0
      have hz : ((g.val.val * a : ℕ) : ZMod p) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_of_mod_eq_zero h0)
      rw [Nat.cast_mul, ZMod.natCast_zmod_val, mul_eq_zero] at hz
      rcases hz with h1 | h2
      · exact Units.ne_zero g h1
      · exact Nat.not_dvd_of_pos_of_lt ha.1 (by omega) ((ZMod.natCast_eq_zero_iff _ _).mp h2)
    · rw [mem_Icc] at ha hb
      have hz : ((g.val.val * a : ℕ) : ZMod p) = ((g.val.val * b : ℕ) : ZMod p) :=
        (ZMod.natCast_eq_natCast_iff' _ _ p).mpr hab
      simp only [Nat.cast_mul, ZMod.natCast_zmod_val] at hz
      have hab' : (a : ZMod p) = (b : ZMod p) := mul_left_cancel₀ (Units.ne_zero g) hz
      have hmod := (ZMod.natCast_eq_natCast_iff' a b p).mp hab'
      rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod
    · rw [mem_Icc] at hb
      set a := ((g⁻¹).val.val * b) % p
      have ha_mem : a ∈ Icc 1 (p - 1) := by
        rw [mem_Icc]
        refine ⟨Nat.pos_of_ne_zero ?_, by have := Nat.mod_lt ((g⁻¹).val.val * b) hp.pos; omega⟩
        intro h0
        have hz : (((g⁻¹).val.val * b : ℕ) : ZMod p) = 0 :=
          (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_of_mod_eq_zero h0)
        rw [Nat.cast_mul, ZMod.natCast_zmod_val, mul_eq_zero] at hz
        rcases hz with h1 | h2
        · exact Units.ne_zero g⁻¹ h1
        · exact Nat.not_dvd_of_pos_of_lt hb.1 (by omega) ((ZMod.natCast_eq_zero_iff _ _).mp h2)
      refine ⟨a, ha_mem, ?_⟩
      have hz : ((g.val.val * a : ℕ) : ZMod p) = (b : ZMod p) := by
        simp only [a, Nat.cast_mul, ZMod.natCast_mod, ZMod.natCast_zmod_val, ← mul_assoc,
          Units.mul_inv, one_mul]
      have hmod := (ZMod.natCast_eq_natCast_iff' _ _ p).mp hz
      have hbp : b < p := by omega
      rwa [Nat.mod_eq_of_lt hbp] at hmod
  have hneg : S = -S := by
    calc S = ∑ a ∈ Icc 1 (p - 1), jacobiSym (((g.val.val * a % p : ℕ) : ℤ)) p := hbij
      _ = ∑ a ∈ Icc 1 (p - 1), jacobiSym (g.val.val : ℤ) p * jacobiSym (a : ℤ) p := by
        refine sum_congr rfl fun a _ => ?_
        have hmodZ : (((g.val.val * a % p : ℕ) : ℤ)) = ((g.val.val * a : ℕ) : ℤ) % (p : ℤ) :=
          Int.natCast_emod (g.val.val * a) p
        rw [hmodZ, ← jacobiSym.mod_left ((g.val.val * a : ℕ) : ℤ) p, Nat.cast_mul,
          jacobiSym.mul_left]
      _ = -S := by rw [← mul_sum, hg_nqr, neg_one_mul]
  omega

private lemma card_qr_eq_card_nqr_half {p : ℕ} (hp : p.Prime) (hp1 : p % 4 = 1) :
    ((Icc 1 ((p - 1) / 2)).filter (fun k : ℕ => jacobiSym (k : ℤ) p = 1)).card =
      ((Icc 1 ((p - 1) / 2)).filter (fun k : ℕ => jacobiSym (k : ℤ) p = -1)).card := by
  set n := (p - 1) / 2
  have hp2 : p ≠ 2 := by omega
  have hlam : jacobiSym (-1) p = 1 := by
    rw [jacobiSym_neg_one_prime hp hp2]
    exact (show Even n from ⟨p / 4, by omega⟩).neg_one_pow
  have hsum0 := sum_jacobiSym_Icc hp hp2
  have hsplit : ∑ a ∈ Icc 1 (p - 1), jacobiSym (a : ℤ) p =
      2 * ∑ k ∈ Icc 1 n, jacobiSym (k : ℤ) p := by
    have hunion : Icc 1 (p - 1) = Icc 1 n ∪ Icc (n + 1) (p - 1) := by
      ext a; simp only [mem_Icc, mem_union]; omega
    have hdisj : Disjoint (Icc 1 n) (Icc (n + 1) (p - 1)) := by
      rw [disjoint_left]; intro a ha hb; rw [mem_Icc] at ha hb; omega
    rw [hunion, sum_union hdisj, two_mul]
    congr 1
    refine sum_bij (fun a _ => p - a) (fun a ha => by rw [mem_Icc] at ha ⊢; omega)
      (fun a ha b hb h => by rw [mem_Icc] at ha hb; omega)
      (fun b hb => ⟨p - b, by rw [mem_Icc] at hb ⊢; omega, by rw [mem_Icc] at hb; omega⟩)
      (fun a ha => ?_)
    rw [mem_Icc] at ha
    have hsub : ((p - a : ℕ) : ℤ) = (p : ℤ) + (-1) * (a : ℤ) := by omega
    rw [hsub, jacobiSym_mod_add_p, jacobiSym.mul_left, hlam, one_mul]
  have hhalf : ∑ k ∈ Icc 1 n, jacobiSym (k : ℤ) p = 0 := by omega
  set Sp := (Icc 1 n).filter (fun k : ℕ => jacobiSym (k : ℤ) p = 1)
  set Sm := (Icc 1 n).filter (fun k : ℕ => jacobiSym (k : ℤ) p = -1)
  have hpart : Icc 1 n = Sp ∪ Sm := by
    ext k
    simp only [Sp, Sm, mem_union, mem_filter, mem_Icc]
    constructor
    · intro hk
      have hnd : ¬ (p : ℤ) ∣ (k : ℤ) := fun hd =>
        Nat.not_dvd_of_pos_of_lt hk.1 (by omega) (Int.natCast_dvd_natCast.mp hd)
      rcases jacobiSym_eq_one_or_neg_one hp hnd with h1 | h1
      · exact Or.inl ⟨hk, h1⟩
      · exact Or.inr ⟨hk, h1⟩
    · rintro (⟨hk, _⟩ | ⟨hk, _⟩) <;> exact hk
  have hdisj : Disjoint Sp Sm := by
    rw [disjoint_left]
    intro k h1 h2
    simp only [Sp, Sm, mem_filter] at h1 h2
    omega
  rw [hpart, sum_union hdisj] at hhalf
  have h1 : ∑ k ∈ Sp, jacobiSym (k : ℤ) p = (Sp.card : ℤ) := by
    rw [sum_congr rfl fun k hk => (mem_filter.mp hk).2, sum_const, nsmul_eq_mul, mul_one]
  have h2 : ∑ k ∈ Sm, jacobiSym (k : ℤ) p = -(Sm.card : ℤ) := by
    rw [sum_congr rfl fun k hk => (mem_filter.mp hk).2, sum_const, nsmul_eq_mul, mul_neg_one]
  omega

/-! ### Quadratic Gauss sum and its exact sign for `p % 4 = 3` -/

/-- The quadratic Gauss sum `τ_p = ∑_{a=1}^{p-1} (a/p) * zeta(p)^a`. -/
private noncomputable def tau (p : ℕ) : ℂ :=
  ∑ a ∈ Icc 1 (p - 1), (jacobiSym (a : ℤ) p : ℂ) * zeta p ^ a

private lemma gauss_shift {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (m : ℤ) :
    ∑ a ∈ Icc 1 (p - 1), (jacobiSym (a : ℤ) p : ℂ) * zeta p ^ ((a : ℤ) * m) =
      (jacobiSym m p : ℂ) * tau p := by
  by_cases hpm : (p : ℤ) ∣ m
  · rw [(jacobiSym_prime_eq_zero_iff hp m).mpr hpm, Int.cast_zero, zero_mul]
    have h1 : ∀ a ∈ Icc 1 (p - 1), zeta p ^ ((a : ℤ) * m) = 1 := fun a _ =>
      (zeta_zpow_eq_one_iff hp.pos _).mpr (dvd_mul_of_dvd_right hpm _)
    calc ∑ a ∈ Icc 1 (p - 1), (jacobiSym (a : ℤ) p : ℂ) * zeta p ^ ((a : ℤ) * m)
        = ∑ a ∈ Icc 1 (p - 1), (jacobiSym (a : ℤ) p : ℂ) :=
          sum_congr rfl fun a ha => by rw [h1 a ha, mul_one]
      _ = ((∑ a ∈ Icc 1 (p - 1), jacobiSym (a : ℤ) p : ℤ) : ℂ) := by push_cast; rfl
      _ = 0 := by rw [sum_jacobiSym_Icc hp hp2, Int.cast_zero]
  · have h : Fact p.Prime := ⟨hp⟩
    have hmZ : (m : ZMod p) ≠ 0 := by rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hsq := jacobiSym_sq_one hp hpm
    symm
    calc (jacobiSym m p : ℂ) * tau p
        = ∑ b ∈ Icc 1 (p - 1), (jacobiSym m p : ℂ) * ((jacobiSym (b : ℤ) p : ℂ) * zeta p ^ b) := by
          rw [tau, mul_sum]
      _ = ∑ a ∈ Icc 1 (p - 1), (jacobiSym (a : ℤ) p : ℂ) * zeta p ^ ((a : ℤ) * m) := by
          symm
          refine sum_bij (fun a _ => ((a : ℤ) * m % (p : ℤ)).toNat)
            (fun a ha => ?_) (fun a ha b hb hab => ?_) (fun b hb => ?_) (fun a ha => ?_)
          · rw [mem_Icc] at ha ⊢
            have hpZ : (0 : ℤ) < (p : ℤ) := Nat.cast_pos.mpr hp.pos
            have h0 : 0 ≤ (a : ℤ) * m % (p : ℤ) := Int.emod_nonneg _ hpZ.ne'
            have hlt : (a : ℤ) * m % (p : ℤ) < (p : ℤ) := Int.emod_lt_of_pos _ hpZ
            have hnd : ¬ (p : ℤ) ∣ (a : ℤ) * m := by
              rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_mul, mul_eq_zero]
              rintro (h1 | h2)
              · exact Nat.not_dvd_of_pos_of_lt ha.1 (by omega)
                  ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h1 |> Int.natCast_dvd_natCast.mp)
              · exact hmZ h2
            have hne0 : (a : ℤ) * m % (p : ℤ) ≠ 0 := mt Int.dvd_of_emod_eq_zero hnd
            omega
          · rw [mem_Icc] at ha hb
            have h0a := Int.emod_nonneg ((a : ℤ) * m) (Nat.cast_ne_zero.mpr hp.ne_zero)
            have h0b := Int.emod_nonneg ((b : ℤ) * m) (Nat.cast_ne_zero.mpr hp.ne_zero)
            have hmod : (a : ℤ) * m % (p : ℤ) = (b : ℤ) * m % (p : ℤ) := by omega
            have hz : ((a : ℤ) : ZMod p) * (m : ZMod p) = ((b : ℤ) : ZMod p) * (m : ZMod p) := by
              rw [← Int.cast_mul, ← Int.cast_mul, ZMod.intCast_eq_intCast_iff]
              exact hmod
            have habZ : (a : ZMod p) = (b : ZMod p) := by simpa using mul_right_cancel₀ hmZ hz
            have hm' := (ZMod.natCast_eq_natCast_iff' a b p).mp habZ
            rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hm'
          · rw [mem_Icc] at hb
            set minv : ℕ := (m : ZMod p)⁻¹.val
            set a : ℕ := (b * minv) % p
            have ha_mem : a ∈ Icc 1 (p - 1) := by
              rw [mem_Icc]
              refine ⟨Nat.pos_of_ne_zero ?_, by have := Nat.mod_lt (b * minv) hp.pos; omega⟩
              intro h0
              have hz : ((b * minv : ℕ) : ZMod p) = 0 :=
                (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_of_mod_eq_zero h0)
              rw [Nat.cast_mul, mul_eq_zero] at hz
              rcases hz with h1 | h2
              · exact Nat.not_dvd_of_pos_of_lt hb.1 (by omega)
                  ((ZMod.natCast_eq_zero_iff _ _).mp h1)
              · rw [ZMod.natCast_zmod_val, inv_eq_zero] at h2
                exact hmZ h2
            refine ⟨a, ha_mem, ?_⟩
            have hz : (((a : ℤ) * m : ℤ) : ZMod p) = ((b : ℤ) : ZMod p) := by
              simp only [a, minv, Int.cast_mul, Int.cast_natCast, ZMod.natCast_mod,
                Nat.cast_mul, ZMod.natCast_zmod_val, mul_assoc, inv_mul_cancel₀ hmZ, mul_one]
            have hmod : (a : ℤ) * m % (p : ℤ) = (b : ℤ) % (p : ℤ) :=
              (ZMod.intCast_eq_intCast_iff _ _ p).mp hz
            rw [hmod, Int.emod_eq_of_lt (by omega) (by omega)]
            omega
          · set k := ((a : ℤ) * m % (p : ℤ)).toNat
            have h0 := Int.emod_nonneg ((a : ℤ) * m) (Nat.cast_ne_zero.mpr hp.ne_zero)
            have hkZ : (k : ℤ) = (a : ℤ) * m % (p : ℤ) := Int.toNat_of_nonneg h0
            have hzeta : zeta p ^ ((a : ℤ) * m) = zeta p ^ k := by
              rw [← zpow_natCast, hkZ]
              exact zeta_zpow_eq_of_emod_eq hp.pos (Int.emod_emod _ _).symm
            have hjac : jacobiSym m p * jacobiSym (k : ℤ) p = jacobiSym (a : ℤ) p := by
              rw [hkZ, ← jacobiSym.mod_left ((a : ℤ) * m) p, jacobiSym.mul_left]
              calc jacobiSym m p * (jacobiSym (a : ℤ) p * jacobiSym m p)
                  = jacobiSym (a : ℤ) p * jacobiSym m p ^ 2 := by ring
                _ = jacobiSym (a : ℤ) p := by rw [hsq, mul_one]
            rw [hzeta, ← mul_assoc]
            congr 1
            exact_mod_cast hjac.symm

private lemma tau_sq {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    tau p ^ 2 = (-1 : ℂ) ^ ((p - 1) / 2) * (p : ℂ) := by
  calc tau p ^ 2
      = ∑ b ∈ Icc 1 (p - 1), ((jacobiSym (b : ℤ) p : ℂ) * tau p) * zeta p ^ b := by
        rw [sq, tau, sum_mul]
        refine sum_congr rfl fun b _ => by ring
    _ = ∑ b ∈ Icc 1 (p - 1),
          (∑ c ∈ Icc 1 (p - 1), (jacobiSym (c : ℤ) p : ℂ) * zeta p ^ ((c : ℤ) * (b : ℤ))) *
            zeta p ^ b := by
        refine sum_congr rfl fun b _ => by rw [gauss_shift hp hp2 (b : ℤ)]
    _ = ∑ c ∈ Icc 1 (p - 1), (jacobiSym (c : ℤ) p : ℂ) *
          ∑ b ∈ Icc 1 (p - 1), zeta p ^ ((b : ℤ) * ((c : ℤ) + 1)) := by
        simp_rw [sum_mul]
        rw [sum_comm]
        refine sum_congr rfl fun c _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun b _ => ?_
        rw [mul_assoc, ← zpow_natCast (zeta p) b, ← zpow_add₀ (zeta_ne_zero p)]
        congr 2
        ring
    _ = ∑ c ∈ Icc 1 (p - 1), (jacobiSym (c : ℤ) p : ℂ) *
          ((if (p : ℤ) ∣ (c : ℤ) + 1 then (p : ℂ) else 0) - 1) := by
        refine sum_congr rfl fun c _ => ?_
        congr 1
        have htot := sum_zeta_zpow_mul hp ((c : ℤ) + 1)
        have hsp : range p = insert 0 (Icc 1 (p - 1)) := by
          ext b; simp only [mem_range, mem_insert, mem_Icc]; have := hp.pos; omega
        rw [hsp, sum_insert (by simp), Nat.cast_zero, zero_mul, zpow_zero] at htot
        linear_combination htot
    _ = (jacobiSym ((p - 1 : ℕ) : ℤ) p : ℂ) * (p : ℂ) := by
        simp_rw [mul_sub, mul_one, sum_sub_distrib]
        have hzero : ∑ c ∈ Icc 1 (p - 1), (jacobiSym (c : ℤ) p : ℂ) = 0 := by
          exact_mod_cast sum_jacobiSym_Icc hp hp2
        rw [hzero, sub_zero]
        have hmem : p - 1 ∈ Icc 1 (p - 1) := by have := hp.two_le; simp; omega
        rw [sum_eq_single (p - 1)]
        · have hd : (p : ℤ) ∣ ((p - 1 : ℕ) : ℤ) + 1 := ⟨1, by have := hp.pos; omega⟩
          rw [if_pos hd]
        · intro c hc hne
          rw [mem_Icc] at hc
          have hnd : ¬ (p : ℤ) ∣ (c : ℤ) + 1 := fun hd =>
            Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
              (show p ∣ c + 1 from Int.natCast_dvd_natCast.mp (by exact_mod_cast hd))
          rw [if_neg hnd, mul_zero]
        · intro h; exact (h hmem).elim
    _ = (-1 : ℂ) ^ ((p - 1) / 2) * (p : ℂ) := by
        congr 1
        have hpm : ((p - 1 : ℕ) : ℤ) = (p : ℤ) + (-1) := by have := hp.pos; omega
        have hjac : jacobiSym ((p - 1 : ℕ) : ℤ) p = (-1 : ℤ) ^ ((p - 1) / 2) := by
          rw [hpm, jacobiSym_mod_add_p,
            jacobiSym_neg_one_prime hp hp2]
        exact_mod_cast hjac

private lemma tau_ne_zero {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : tau p ≠ 0 := by
  intro h0
  have := tau_sq hp hp2
  rw [h0, zero_pow two_ne_zero] at this
  have hne : (-1 : ℂ) ^ ((p - 1) / 2) * (p : ℂ) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by norm_num)) (Nat.cast_ne_zero.mpr hp.ne_zero)
  exact hne this.symm

private lemma isCycUnit_tau_div {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    IsCycUnit (tau p / (1 - zeta p) ^ ((p - 1) / 2)) := by
  apply isCycUnit_of_sq
  rw [div_pow, tau_sq hp hp2, ← pow_mul]
  have h2n : (p - 1) / 2 * 2 = p - 1 := by
    rcases hp.odd_of_ne_two hp2 with ⟨k, rfl⟩; omega
  rw [h2n, mul_div_assoc]
  exact (IsCycUnit.neg_one.pow _).mul (isCycUnit_p_div_one_sub_zeta_pow hp)

/-- Power-sum vanishing in `ZMod p`: `∑_{a=1}^{p-1} a^k = 0` when `0 < k < p - 1`. -/
private lemma zmod_sum_pow_eq_zero {p k : ℕ} (hp : p.Prime) (hk0 : 0 < k) (hkp : k < p - 1) :
    ∑ a ∈ Icc 1 (p - 1), (a : ZMod p) ^ k = 0 := by
  have h : Fact p.Prime := ⟨hp⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hgk : (g.val : ZMod p) ^ k ≠ 1 := by
    intro h1
    have hu : g ^ k = 1 := by ext; simpa using h1
    have hd : orderOf g ∣ k := orderOf_dvd_of_pow_eq_one hu
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
      ZMod.card_units_eq_totient, Nat.totient_prime hp] at hd
    exact Nat.not_dvd_of_pos_of_lt hk0 hkp hd
  set S : ZMod p := ∑ a ∈ Icc 1 (p - 1), (a : ZMod p) ^ k
  have hS : (g.val : ZMod p) ^ k * S = S := by
    rw [mul_sum]
    refine sum_bij (fun a _ => (g.val.val * a) % p)
      (fun a ha => ?_) (fun a ha b hb hab => ?_) (fun b hb => ?_) (fun a _ => ?_)
    · rw [mem_Icc] at ha ⊢
      refine ⟨Nat.pos_of_ne_zero ?_, by have := Nat.mod_lt (g.val.val * a) hp.pos; omega⟩
      intro h0
      have hz : ((g.val.val * a : ℕ) : ZMod p) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_of_mod_eq_zero h0)
      rw [Nat.cast_mul, ZMod.natCast_zmod_val, mul_eq_zero] at hz
      rcases hz with h1 | h2
      · exact Units.ne_zero g h1
      · exact Nat.not_dvd_of_pos_of_lt ha.1 (by omega) ((ZMod.natCast_eq_zero_iff _ _).mp h2)
    · rw [mem_Icc] at ha hb
      have hz : ((g.val.val * a : ℕ) : ZMod p) = ((g.val.val * b : ℕ) : ZMod p) :=
        (ZMod.natCast_eq_natCast_iff' _ _ p).mpr hab
      simp only [Nat.cast_mul, ZMod.natCast_zmod_val] at hz
      have hab' := mul_left_cancel₀ (Units.ne_zero g) hz
      have hm := (ZMod.natCast_eq_natCast_iff' a b p).mp hab'
      rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hm
    · rw [mem_Icc] at hb
      set a := ((g⁻¹).val.val * b) % p
      refine ⟨a, ?_, ?_⟩
      · rw [mem_Icc]
        refine ⟨Nat.pos_of_ne_zero ?_, by have := Nat.mod_lt ((g⁻¹).val.val * b) hp.pos; omega⟩
        intro h0
        have hz : (((g⁻¹).val.val * b : ℕ) : ZMod p) = 0 :=
          (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_of_mod_eq_zero h0)
        rw [Nat.cast_mul, ZMod.natCast_zmod_val, mul_eq_zero] at hz
        rcases hz with h1 | h2
        · exact Units.ne_zero g⁻¹ h1
        · exact Nat.not_dvd_of_pos_of_lt hb.1 (by omega) ((ZMod.natCast_eq_zero_iff _ _).mp h2)
      · have hz : ((g.val.val * a : ℕ) : ZMod p) = (b : ZMod p) := by
          simp only [a, Nat.cast_mul, ZMod.natCast_mod, ZMod.natCast_zmod_val, ← mul_assoc,
            Units.mul_inv, one_mul]
        have hm := (ZMod.natCast_eq_natCast_iff' _ _ p).mp hz
        have hbp : b < p := by omega
        rwa [Nat.mod_eq_of_lt hbp] at hm
    · simp [mul_pow]
  have hsub : ((g.val : ZMod p) ^ k - 1) * S = 0 := by linear_combination hS
  exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hgk)

private lemma zmod_sum_poly_mul_pow {p n : ℕ} (hp : p.Prime) (hpn : p = 2 * n + 1)
    (P : Polynomial (ZMod p)) (hdeg : P.natDegree < n) :
    ∑ a ∈ Icc 1 (p - 1), (a : ZMod p) ^ n * P.eval (a : ZMod p) = 0 := by
  by_cases hP : P = 0
  · simp [hP]
  have hev : ∀ x : ZMod p, P.eval x = ∑ j ∈ range (P.natDegree + 1), P.coeff j * x ^ j :=
    fun x => Polynomial.eval_eq_sum_range x
  simp_rw [hev, mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun j hj => ?_
  have hjn : j < n := by have := mem_range.mp hj; omega
  have hrew : ∑ a ∈ Icc 1 (p - 1), (a : ZMod p) ^ n * (P.coeff j * (a : ZMod p) ^ j) =
      P.coeff j * ∑ a ∈ Icc 1 (p - 1), (a : ZMod p) ^ (n + j) := by
    rw [mul_sum]
    refine sum_congr rfl fun a _ => by rw [pow_add]; ring
  rw [hrew, zmod_sum_pow_eq_zero hp (by omega) (by omega), mul_zero]

private lemma descPochhammer_eval_nat (p m a : ℕ) :
    (descPochhammer (ZMod p) m).eval (a : ZMod p) = ((m.factorial * a.choose m : ℕ) : ZMod p) := by
  rw [← Nat.descFactorial_eq_factorial_mul_choose]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [descPochhammer_succ_right, Polynomial.eval_mul, ih, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_natCast, Nat.descFactorial_succ, Nat.cast_mul, mul_comm]
    by_cases hma : m ≤ a
    · rw [Nat.cast_sub hma]
    · have h0 : a.descFactorial m = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
      simp [h0]

/-- Gauss's sign determination `tau p = I * sqrt(p)` for primes `p = 3 (mod 4)`, proved by
Kronecker's cyclotomic product `P = ∏_{r=1}^n (zeta p ^ (2r - 1) - zeta p ^ (-(2r - 1)))`. -/
private lemma tau_eq_I_mul_sqrt {p : ℕ} (hp : p.Prime) (hp3 : p % 4 = 3) :
    tau p = Complex.I * (Real.sqrt (p : ℝ) : ℂ) := by
  have h : Fact p.Prime := ⟨hp⟩
  set n := (p - 1) / 2
  have hpn : p = 2 * n + 1 := by omega
  have hn_odd : Odd n := ⟨p / 4, by omega⟩
  have hn_pos : 0 < n := by omega
  have hp2 : p ≠ 2 := by omega
  set P : ℂ := ∏ r ∈ Icc 1 n,
    (zeta p ^ ((2 * (r : ℤ) - 1)) - zeta p ^ (-(2 * (r : ℤ) - 1)))
  have hsin_term : ∀ m : ℤ, zeta p ^ m - zeta p ^ (-m) =
      2 * Complex.I * (Real.sin (2 * Real.pi * (m : ℝ) / (p : ℝ)) : ℂ) := by
    intro m
    have hexp : ∀ k : ℤ, zeta p ^ k =
        Complex.exp (((2 * Real.pi * (k : ℝ) / (p : ℝ) : ℝ) : ℂ) * Complex.I) := by
      intro k
      rw [zeta, ← Complex.exp_int_mul]
      congr 1
      push_cast
      ring
    rw [hexp m, hexp (-m), Complex.ofReal_sin, Complex.sin]
    set θ : ℂ := ((2 * Real.pi * (m : ℝ) / (p : ℝ) : ℝ) : ℂ)
    have he1 : Complex.exp (((2 * Real.pi * ((-m : ℤ) : ℝ) / (p : ℝ) : ℝ) : ℂ) * Complex.I) =
        Complex.exp (-θ * Complex.I) := by congr 1; dsimp [θ]; push_cast; ring
    have he2 : Complex.exp (-(((2 * Real.pi * (m : ℝ) / (p : ℝ) : ℝ) : ℂ)) * Complex.I) =
        Complex.exp (-θ * Complex.I) := rfl
    rw [he1, he2]
    have h2I : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
    dsimp only [θ]
    field_simp [h2I]
    rw [Complex.I_sq]
    ring
  have hP_val : P = (2 * Complex.I) ^ n *
      ((∏ r ∈ Icc 1 n,
        Real.sin (2 * Real.pi * ((2 * (r : ℤ) - 1 : ℤ) : ℝ) / (p : ℝ)) : ℝ) : ℂ) := by
    calc P = ∏ r ∈ Icc 1 n,
          ((2 * Complex.I) *
            (Real.sin (2 * Real.pi * ((2 * (r : ℤ) - 1 : ℤ) : ℝ) / (p : ℝ)) : ℂ)) :=
          prod_congr rfl fun r _ => hsin_term _
      _ = (2 * Complex.I) ^ n *
          ∏ r ∈ Icc 1 n, (Real.sin (2 * Real.pi * ((2 * (r : ℤ) - 1 : ℤ) : ℝ) / (p : ℝ)) : ℂ) := by
          rw [prod_mul_distrib, prod_const]
          have hcard : (Icc 1 n).card = n := by simp
          rw [hcard]
      _ = _ := by push_cast; rfl
  set sProd : ℝ := ∏ r ∈ Icc 1 n, Real.sin (2 * Real.pi * ((2 * (r : ℤ) - 1 : ℤ) : ℝ) / (p : ℝ))
  have hsProd_sign : (-1 : ℝ) ^ ((n - 1) / 2) * sProd > 0 := by
    set m0 := (n + 1) / 2
    have hunion : Icc 1 n = Icc 1 m0 ∪ Icc (m0 + 1) n := by
      ext r; simp only [mem_Icc, mem_union]; omega
    have hdisj : Disjoint (Icc 1 m0) (Icc (m0 + 1) n) := by
      rw [disjoint_left]; intro r h1 h2; rw [mem_Icc] at h1 h2; omega
    have hpos1 : 0 < ∏ r ∈ Icc 1 m0,
        Real.sin (2 * Real.pi * ((2 * (r : ℤ) - 1 : ℤ) : ℝ) / (p : ℝ)) := by
      refine prod_pos fun r hr => Real.sin_pos_of_pos_of_lt_pi ?_ ?_
      · rw [mem_Icc] at hr
        have hnum : (0 : ℝ) < ((2 * (r : ℤ) - 1 : ℤ) : ℝ) :=
          Int.cast_pos.mpr (by omega)
        exact div_pos (mul_pos (mul_pos two_pos Real.pi_pos) hnum) (Nat.cast_pos.mpr hp.pos)
      · rw [mem_Icc] at hr
        rw [div_lt_iff₀ (Nat.cast_pos.mpr hp.pos)]
        have hlt : (2 * ((2 * (r : ℤ) - 1 : ℤ) : ℝ)) < (p : ℝ) := by
          exact_mod_cast (show 2 * (2 * (r : ℤ) - 1) < (p : ℤ) by omega)
        nlinarith [Real.pi_pos]
    have hpos2 : 0 < ∏ r ∈ Icc (m0 + 1) n,
        (-Real.sin (2 * Real.pi * ((2 * (r : ℤ) - 1 : ℤ) : ℝ) / (p : ℝ))) := by
      refine prod_pos fun r hr => ?_
      rw [mem_Icc] at hr
      set θ : ℝ := 2 * Real.pi * ((2 * (r : ℤ) - 1 : ℤ) : ℝ) / (p : ℝ)
      have hgt : Real.pi < θ := by
        dsimp only [θ]
        rw [lt_div_iff₀ (Nat.cast_pos.mpr hp.pos)]
        have : (p : ℝ) < 2 * ((2 * (r : ℤ) - 1 : ℤ) : ℝ) := by
          exact_mod_cast (show (p : ℤ) < 2 * (2 * (r : ℤ) - 1) by omega)
        nlinarith [Real.pi_pos]
      have hlt : θ < 2 * Real.pi := by
        dsimp only [θ]
        rw [div_lt_iff₀ (Nat.cast_pos.mpr hp.pos)]
        have : ((2 * (r : ℤ) - 1 : ℤ) : ℝ) < (p : ℝ) := by
          exact_mod_cast (show 2 * (r : ℤ) - 1 < (p : ℤ) by omega)
        nlinarith [Real.pi_pos]
      have hsub : Real.sin (θ - Real.pi) = -Real.sin θ := Real.sin_sub_pi θ
      rw [← hsub]
      exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have hcard2 : (Icc (m0 + 1) n).card = (n - 1) / 2 := by simp; omega
    have hprod2 : ∏ r ∈ Icc (m0 + 1) n,
        (-Real.sin (2 * Real.pi * ((2 * (r : ℤ) - 1 : ℤ) : ℝ) / (p : ℝ))) =
        (-1 : ℝ) ^ ((n - 1) / 2) *
          ∏ r ∈ Icc (m0 + 1) n,
            Real.sin (2 * Real.pi * ((2 * (r : ℤ) - 1 : ℤ) : ℝ) / (p : ℝ)) := by
      conv_lhs => arg 2; ext r; rw [neg_eq_neg_one_mul]
      rw [prod_mul_distrib, prod_const, hcard2]
    have hsplit : (-1 : ℝ) ^ ((n - 1) / 2) * sProd =
        (∏ r ∈ Icc 1 m0, Real.sin (2 * Real.pi * ((2 * (r : ℤ) - 1 : ℤ) : ℝ) / (p : ℝ))) *
          (∏ r ∈ Icc (m0 + 1) n,
            (-Real.sin (2 * Real.pi * ((2 * (r : ℤ) - 1 : ℤ) : ℝ) / (p : ℝ)))) := by
      dsimp only [sProd]
      rw [hunion, prod_union hdisj, hprod2]
      ring
    rw [hsplit]
    exact mul_pos hpos1 hpos2
  have hcop_p2 : IsCoprime (p : ℤ) 2 :=
    Nat.isCoprime_iff_coprime.mpr (hp.coprime_iff_not_dvd.mpr fun hd =>
      hp2 (le_antisymm (Nat.le_of_dvd (by omega) hd) hp.two_le))
  have hcop_p4 : IsCoprime (p : ℤ) 4 := by
    rw [show (4 : ℤ) = 2 * 2 by norm_num]
    exact hcop_p2.mul_right hcop_p2
  have hP_sq : P ^ 2 = -(p : ℂ) := by
    rw [sq]
    have hpair : P * P = (∏ r ∈ Icc 1 n,
        ((1 - zeta p ^ (2 * (2 * (r : ℤ) - 1))) *
          (1 - zeta p ^ (-(2 * (2 * (r : ℤ) - 1)))))) * (-1 : ℂ) ^ n := by
      have hterm : ∀ r ∈ Icc 1 n,
          (zeta p ^ (2 * (r : ℤ) - 1) - zeta p ^ (-(2 * (r : ℤ) - 1))) *
            (zeta p ^ (2 * (r : ℤ) - 1) - zeta p ^ (-(2 * (r : ℤ) - 1))) =
            ((1 - zeta p ^ (2 * (2 * (r : ℤ) - 1))) *
              (1 - zeta p ^ (-(2 * (2 * (r : ℤ) - 1))))) * (-1 : ℂ) := by
        intro r _
        set w := zeta p ^ (2 * (r : ℤ) - 1)
        have hw : w ≠ 0 := zpow_ne_zero _ (zeta_ne_zero p)
        have h1 : zeta p ^ (-(2 * (r : ℤ) - 1)) = w⁻¹ := zpow_neg _ _
        have h2 : zeta p ^ (2 * (2 * (r : ℤ) - 1)) = w ^ 2 := by
          dsimp only [w]; rw [← zpow_natCast w 2, ← zpow_mul]; congr 1; ring
        have h3 : zeta p ^ (-(2 * (2 * (r : ℤ) - 1))) = (w ^ 2)⁻¹ := by
          rw [zpow_neg, h2]
        rw [h1, h2, h3]
        field_simp [hw]
        ring
      have hconst_n : ∏ _r ∈ Icc 1 n, (-1 : ℂ) = (-1 : ℂ) ^ n := by simp
      rw [← prod_mul_distrib, prod_congr rfl hterm, prod_mul_distrib, hconst_n]
    have hbij_prod : ∏ r ∈ Icc 1 n,
        ((1 - zeta p ^ (2 * (2 * (r : ℤ) - 1))) *
          (1 - zeta p ^ (-(2 * (2 * (r : ℤ) - 1))))) =
        ∏ a ∈ Icc 1 (p - 1), (1 - zeta p ^ a) := by
      let f1 : ℕ → ℕ := fun r => ((2 * (2 * (r : ℤ) - 1)) % (p : ℤ)).toNat
      let f2 : ℕ → ℕ := fun r => ((-(2 * (2 * (r : ℤ) - 1))) % (p : ℤ)).toNat
      have hnd_r : ∀ r ∈ Icc 1 n, ¬ (p : ℤ) ∣ 2 * (2 * (r : ℤ) - 1) := by
        intro r hr hd
        rw [mem_Icc] at hr
        have hd' : (p : ℤ) ∣ 2 * (r : ℤ) - 1 := hcop_p2.dvd_of_dvd_mul_left hd
        have : p ∣ (2 * r - 1) := Int.natCast_dvd_natCast.mp (by convert hd'; omega)
        exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) this
      have hf1_mem : ∀ r ∈ Icc 1 n, f1 r ∈ Icc 1 (p - 1) := by
        intro r hr
        have h0 := Int.emod_nonneg (2 * (2 * (r : ℤ) - 1)) (Nat.cast_ne_zero.mpr hp.ne_zero)
        have hlt := Int.emod_lt_of_pos (2 * (2 * (r : ℤ) - 1)) (Nat.cast_pos.mpr hp.pos)
        have hne : (2 * (2 * (r : ℤ) - 1)) % (p : ℤ) ≠ 0 :=
          mt Int.dvd_of_emod_eq_zero (hnd_r r hr)
        rw [mem_Icc]; dsimp only [f1]; omega
      have hf2_mem : ∀ r ∈ Icc 1 n, f2 r ∈ Icc 1 (p - 1) := by
        intro r hr
        have h0 := Int.emod_nonneg (-(2 * (2 * (r : ℤ) - 1))) (Nat.cast_ne_zero.mpr hp.ne_zero)
        have hlt := Int.emod_lt_of_pos (-(2 * (2 * (r : ℤ) - 1))) (Nat.cast_pos.mpr hp.pos)
        have hne : (-(2 * (2 * (r : ℤ) - 1))) % (p : ℤ) ≠ 0 :=
          mt (fun h => (hnd_r r hr) (dvd_neg.mp (Int.dvd_of_emod_eq_zero h))) id
        rw [mem_Icc]; dsimp only [f2]; omega
      have hsub_dvd : ∀ a b : ℤ, a % (p : ℤ) = b % (p : ℤ) → (p : ℤ) ∣ a - b := fun a b hm => by
        refine ⟨a / (p : ℤ) - b / (p : ℤ), ?_⟩
        have h1 := Int.mul_ediv_add_emod a (p : ℤ)
        have h2 := Int.mul_ediv_add_emod b (p : ℤ)
        linarith
      have hf1_inj : Set.InjOn f1 (Icc 1 n) := by
        intro r1 hr1 r2 hr2 heq
        simp only [mem_coe, mem_Icc] at hr1 hr2
        have h01 := Int.emod_nonneg (2 * (2 * (r1 : ℤ) - 1)) (Nat.cast_ne_zero.mpr hp.ne_zero)
        have h02 := Int.emod_nonneg (2 * (2 * (r2 : ℤ) - 1)) (Nat.cast_ne_zero.mpr hp.ne_zero)
        have hm : (2 * (2 * (r1 : ℤ) - 1)) % (p : ℤ) = (2 * (2 * (r2 : ℤ) - 1)) % (p : ℤ) := by
          dsimp only [f1] at heq; omega
        have hd : (p : ℤ) ∣ 4 * ((r1 : ℤ) - (r2 : ℤ)) := by
          convert hsub_dvd _ _ hm using 1; ring
        rcases hcop_p4.dvd_of_dvd_mul_left hd with ⟨k, hk⟩
        have hk0 : k = 0 := by nlinarith
        rw [hk0, mul_zero] at hk; omega
      have hf2_inj : Set.InjOn f2 (Icc 1 n) := by
        intro r1 hr1 r2 hr2 heq
        simp only [mem_coe, mem_Icc] at hr1 hr2
        have h01 := Int.emod_nonneg (-(2 * (2 * (r1 : ℤ) - 1))) (Nat.cast_ne_zero.mpr hp.ne_zero)
        have h02 := Int.emod_nonneg (-(2 * (2 * (r2 : ℤ) - 1))) (Nat.cast_ne_zero.mpr hp.ne_zero)
        have hm : (-(2 * (2 * (r1 : ℤ) - 1))) % (p : ℤ) =
            (-(2 * (2 * (r2 : ℤ) - 1))) % (p : ℤ) := by
          dsimp only [f2] at heq; omega
        have hd : (p : ℤ) ∣ 4 * ((r2 : ℤ) - (r1 : ℤ)) := by
          convert hsub_dvd _ _ hm using 1; ring
        rcases hcop_p4.dvd_of_dvd_mul_left hd with ⟨k, hk⟩
        have hk0 : k = 0 := by nlinarith
        rw [hk0, mul_zero] at hk; omega
      have hdisj_f : Disjoint ((Icc 1 n).image f1) ((Icc 1 n).image f2) := by
        rw [disjoint_left]
        intro a ha1 ha2
        rcases mem_image.mp ha1 with ⟨r1, hr1, rfl⟩
        rcases mem_image.mp ha2 with ⟨r2, hr2, heq⟩
        rw [mem_Icc] at hr1 hr2
        have h01 := Int.emod_nonneg (2 * (2 * (r1 : ℤ) - 1)) (Nat.cast_ne_zero.mpr hp.ne_zero)
        have h02 := Int.emod_nonneg (-(2 * (2 * (r2 : ℤ) - 1))) (Nat.cast_ne_zero.mpr hp.ne_zero)
        have hm : (2 * (2 * (r1 : ℤ) - 1)) % (p : ℤ) =
            (-(2 * (2 * (r2 : ℤ) - 1))) % (p : ℤ) := by
          dsimp only [f1, f2] at heq; omega
        have hd : (p : ℤ) ∣ 4 * ((r1 : ℤ) + (r2 : ℤ) - 1) := by
          convert hsub_dvd _ _ hm using 1; ring
        rcases hcop_p4.dvd_of_dvd_mul_left hd with ⟨k, hk⟩
        have hpos_s : (0 : ℤ) < (r1 : ℤ) + (r2 : ℤ) - 1 := by omega
        have hlt_s : (r1 : ℤ) + (r2 : ℤ) - 1 < (p : ℤ) := by omega
        have hk1 : 1 ≤ k := by nlinarith
        nlinarith
      have hunion_f : (Icc 1 n).image f1 ∪ (Icc 1 n).image f2 = Icc 1 (p - 1) := by
        apply eq_of_subset_of_card_le
        · rw [union_subset_iff]
          exact ⟨image_subset_iff.mpr hf1_mem, image_subset_iff.mpr hf2_mem⟩
        · rw [card_union_of_disjoint hdisj_f, card_image_of_injOn hf1_inj,
            card_image_of_injOn hf2_inj]
          simp; omega
      rw [← hunion_f, prod_union hdisj_f, prod_image hf1_inj, prod_image hf2_inj,
        ← prod_mul_distrib]
      refine prod_congr rfl fun r hr => ?_
      have h01 := Int.emod_nonneg (2 * (2 * (r : ℤ) - 1)) (Nat.cast_ne_zero.mpr hp.ne_zero)
      have h02 := Int.emod_nonneg (-(2 * (2 * (r : ℤ) - 1))) (Nat.cast_ne_zero.mpr hp.ne_zero)
      have hz1 : zeta p ^ (f1 r) = zeta p ^ (2 * (2 * (r : ℤ) - 1)) := by
        rw [← zpow_natCast, show ((f1 r : ℕ) : ℤ) = _ from Int.toNat_of_nonneg h01]
        exact zeta_zpow_eq_of_emod_eq hp.pos (Int.emod_emod _ _)
      have hz2 : zeta p ^ (f2 r) = zeta p ^ (-(2 * (2 * (r : ℤ) - 1))) := by
        rw [← zpow_natCast, show ((f2 r : ℕ) : ℤ) = _ from Int.toNat_of_nonneg h02]
        exact zeta_zpow_eq_of_emod_eq hp.pos (Int.emod_emod _ _)
      rw [hz1, hz2]
    have hneg_n : (-1 : ℂ) ^ n = -1 := hn_odd.neg_one_pow
    rw [hpair, hbij_prod, prod_one_sub_zeta_pow hp, hneg_n]
    ring
  have hP_eq : P = Complex.I * (Real.sqrt (p : ℝ) : ℂ) := by
    have hIn : Complex.I ^ n = ((-1 : ℝ) ^ ((n - 1) / 2) : ℂ) * Complex.I := by
      have hn2 : n = 2 * ((n - 1) / 2) + 1 := by omega
      conv_lhs => rw [hn2]
      rw [pow_succ, pow_mul, Complex.I_sq]
      push_cast; rfl
    set t : ℝ := (2 : ℝ) ^ n * ((-1 : ℝ) ^ ((n - 1) / 2) * sProd)
    have ht_pos : 0 < t := mul_pos (by positivity) hsProd_sign
    have hPt : P = Complex.I * (t : ℂ) := by
      rw [hP_val, mul_pow, hIn]
      dsimp only [t]
      push_cast
      ring
    have htsq : t ^ 2 = (p : ℝ) := by
      have h1 : (-(t ^ 2 : ℝ) : ℂ) = -(p : ℂ) := by
        calc (-(t ^ 2 : ℝ) : ℂ) = (Complex.I * (t : ℂ)) ^ 2 := by
              push_cast; rw [mul_pow, Complex.I_sq]; ring
          _ = P ^ 2 := by rw [← hPt]
          _ = -(p : ℂ) := hP_sq
      exact_mod_cast neg_inj.mp h1
    have ht_sqrt : t = Real.sqrt (p : ℝ) := by
      rw [← htsq, Real.sqrt_sq ht_pos.le]
    rw [hPt, ht_sqrt]
  have htau_pm : tau p = P ∨ tau p = -P := by
    apply sq_eq_sq_iff_eq_or_eq_neg.mp
    rw [tau_sq hp hp2, hn_odd.neg_one_pow, neg_one_mul, hP_sq]
  rcases htau_pm with hpos | hneg
  · exact hpos.trans hP_eq
  exfalso
  set π1 : ℂ := 1 - zeta p
  have hpi_int : IsIntegral ℤ π1 :=
    isIntegral_one.sub (by simpa using isIntegral_zeta_pow hp.pos 1)
  have hp_div_pi : ∃ u : ℂ, IsIntegral ℤ u ∧ (p : ℂ) = π1 ^ (n + 1) * u := by
    rcases isCycUnit_p_div_one_sub_zeta_pow hp with ⟨_, hu, _⟩
    refine ⟨((p : ℂ) / π1 ^ (p - 1)) * π1 ^ (n - 1), hu.mul (hpi_int.pow _), ?_⟩
    have hpi_ne : π1 ≠ 0 := by
      dsimp only [π1]
      rw [sub_ne_zero, ne_comm, ← zpow_one (zeta p), ne_eq, zeta_zpow_eq_one_iff hp.pos]
      exact fun hd => hp.not_dvd_one (Int.natCast_dvd_natCast.mp hd)
    have hexp : n + 1 + (n - 1) = p - 1 := by omega
    calc (p : ℂ) = ((p : ℂ) / π1 ^ (p - 1)) * π1 ^ (p - 1) :=
          (div_mul_cancel₀ _ (pow_ne_zero _ hpi_ne)).symm
      _ = ((p : ℂ) / π1 ^ (p - 1)) * (π1 ^ (n + 1) * π1 ^ (n - 1)) := by
          rw [← pow_add, hexp]
      _ = π1 ^ (n + 1) * (((p : ℂ) / π1 ^ (p - 1)) * π1 ^ (n - 1)) := by ring
  have hfactor : ∀ r : ℕ, 1 ≤ r → ∃ v : ℂ, IsIntegral ℤ v ∧
      zeta p ^ (2 * (r : ℤ) - 1) - zeta p ^ (-(2 * (r : ℤ) - 1)) =
        ((-2 * (2 * (r : ℤ) - 1) : ℤ) : ℂ) * π1 + π1 ^ 2 * v := by
    intro r hr1
    set k : ℕ := 2 * (2 * r - 1)
    have hzk : zeta p ^ (2 * (r : ℤ) - 1) - zeta p ^ (-(2 * (r : ℤ) - 1)) =
        -(zeta p ^ (-(2 * (r : ℤ) - 1))) * (1 - zeta p ^ k) := by
      have hexp : zeta p ^ (-(2 * (r : ℤ) - 1)) * zeta p ^ k = zeta p ^ (2 * (r : ℤ) - 1) := by
        rw [← zpow_natCast (zeta p) k, ← zpow_add₀ (zeta_ne_zero p)]
        congr 1; dsimp [k]; omega
      linear_combination -hexp
    have h1zk : 1 - zeta p ^ k = π1 * ∑ j ∈ range k, zeta p ^ j := by
      have hne : zeta p ≠ 1 := by
        rw [← zpow_one (zeta p), ne_eq, zeta_zpow_eq_one_iff hp.pos]
        exact fun hd => hp.not_dvd_one (Int.natCast_dvd_natCast.mp hd)
      have := geom_sum_mul_neg (zeta p) k
      dsimp only [π1]
      linear_combination -this
    have hsum_mod : ∀ j : ℕ, ∃ u : ℂ, IsIntegral ℤ u ∧ zeta p ^ j = 1 - π1 * u := by
      intro j
      refine ⟨∑ i ∈ range j, zeta p ^ i, IsIntegral.sum _ fun i _ => isIntegral_zeta_pow hp.pos i,
        ?_⟩
      have := geom_sum_mul_neg (zeta p) j
      dsimp only [π1]
      linear_combination this
    choose uj huj_int huj_eq using hsum_mod
    have hinv_mod : ∃ u0 : ℂ, IsIntegral ℤ u0 ∧
        zeta p ^ (-(2 * (r : ℤ) - 1)) = 1 - π1 * u0 := by
      have h0 := Int.emod_nonneg (-(2 * (r : ℤ) - 1)) (Nat.cast_ne_zero.mpr hp.ne_zero)
      set m := (-(2 * (r : ℤ) - 1) % (p : ℤ)).toNat
      have hm : zeta p ^ (-(2 * (r : ℤ) - 1)) = zeta p ^ m := by
        rw [← zpow_natCast, show (m : ℤ) = _ from Int.toNat_of_nonneg h0]
        exact zeta_zpow_eq_of_emod_eq hp.pos (Int.emod_emod _ _).symm
      exact ⟨uj m, huj_int m, hm.trans (huj_eq m)⟩
    rcases hinv_mod with ⟨u0, hu0_int, hu0_eq⟩
    set S1 : ℂ := ∑ j ∈ range k, uj j
    have hS1_int : IsIntegral ℤ S1 := IsIntegral.sum _ fun j _ => huj_int j
    have hS1_eq : ∑ j ∈ range k, zeta p ^ j = (k : ℂ) - π1 * S1 := by
      calc ∑ j ∈ range k, zeta p ^ j = ∑ j ∈ range k, (1 - π1 * uj j) :=
            sum_congr rfl fun j _ => huj_eq j
        _ = (k : ℂ) - π1 * S1 := by simp [S1, sum_sub_distrib, mul_sum]
    refine ⟨S1 + u0 * (k : ℂ) - π1 * u0 * S1,
      ((hS1_int.add (hu0_int.mul (isIntegral_intCast k))).sub
        ((hpi_int.mul hu0_int).mul hS1_int)), ?_⟩
    have hk_cast : -(k : ℂ) = ((-2 * (2 * (r : ℤ) - 1) : ℤ) : ℂ) := by
      have : -(k : ℤ) = -2 * (2 * (r : ℤ) - 1) := by dsimp [k]; omega
      exact_mod_cast this
    rw [hzk, h1zk, hu0_eq, hS1_eq, ← hk_cast]
    ring
  have hprod_cong : ∀ m : ℕ, ∃ w : ℂ, IsIntegral ℤ w ∧
      ∏ r ∈ Icc 1 m, (zeta p ^ (2 * (r : ℤ) - 1) - zeta p ^ (-(2 * (r : ℤ) - 1))) =
        ((∏ r ∈ Icc 1 m, (-2 * (2 * (r : ℤ) - 1) : ℤ) : ℤ) : ℂ) * π1 ^ m +
          π1 ^ (m + 1) * w := by
    intro m
    induction m with
    | zero => refine ⟨0, isIntegral_zero, by simp⟩
    | succ m ih =>
      rcases ih with ⟨w, hw_int, hw_eq⟩
      rcases hfactor (m + 1) (by omega) with ⟨v, hv_int, hv_eq⟩
      have hsp : Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := by
        ext r; simp only [mem_Icc, mem_insert]; omega
      rw [hsp, prod_insert (by simp), prod_insert (by simp), hw_eq, hv_eq]
      set cm : ℤ := ∏ r ∈ Icc 1 m, (-2 * (2 * (r : ℤ) - 1))
      set c1 : ℤ := -2 * (2 * ((m + 1 : ℕ) : ℤ) - 1)
      refine ⟨(cm : ℂ) * v + (c1 : ℂ) * w + π1 * v * w,
        (((isIntegral_intCast cm).mul hv_int).add ((isIntegral_intCast c1).mul hw_int)).add
          ((hpi_int.mul hv_int).mul hw_int), ?_⟩
      push_cast
      ring
  rcases hprod_cong n with ⟨wP, hwP_int, hwP_eq⟩
  set cP : ℤ := ∏ r ∈ Icc 1 n, (-2 * (2 * (r : ℤ) - 1))
  set sTau : ℕ → ℤ := fun m => ∑ a ∈ Icc 1 (p - 1), jacobiSym (a : ℤ) p * (a.choose m : ℤ)
  have htau_exp : tau p = ∑ m ∈ range p, (-1 : ℂ) ^ m * (sTau m : ℂ) * π1 ^ m := by
    have hbin : ∀ a ∈ Icc 1 (p - 1),
        zeta p ^ a = ∑ m ∈ range p, (-1 : ℂ) ^ m * (a.choose m : ℂ) * π1 ^ m := by
      intro a ha
      rw [mem_Icc] at ha
      have hz : zeta p = -π1 + 1 := by dsimp [π1]; ring
      rw [hz, add_pow]
      have hsub : range (a + 1) ⊆ range p := range_mono (by omega)
      rw [sum_subset hsub]
      · refine sum_congr rfl fun m _ => ?_
        rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow]
        ring
      · intro m _ hma
        rw [mem_range, not_lt] at hma
        rw [Nat.choose_eq_zero_of_lt hma]
        simp
    dsimp only [tau]
    calc ∑ a ∈ Icc 1 (p - 1), (jacobiSym (a : ℤ) p : ℂ) * zeta p ^ a
        = ∑ a ∈ Icc 1 (p - 1), (jacobiSym (a : ℤ) p : ℂ) *
            ∑ m ∈ range p, (-1 : ℂ) ^ m * (a.choose m : ℂ) * π1 ^ m :=
          sum_congr rfl fun a ha => by rw [hbin a ha]
      _ = ∑ m ∈ range p, (-1 : ℂ) ^ m * (sTau m : ℂ) * π1 ^ m := by
          simp_rw [mul_sum]
          rw [sum_comm]
          refine sum_congr rfl fun m _ => ?_
          dsimp only [sTau]
          push_cast
          rw [mul_sum, sum_mul]
          refine sum_congr rfl fun a _ => by ring
  have hnot_dvd_fac : ∀ m < p, ¬ p ∣ m.factorial := by
    intro m
    induction m with
    | zero => intro _ hd; exact hp.not_dvd_one hd
    | succ m ih =>
      intro hlt hd
      rcases hp.dvd_mul.mp (by rwa [Nat.factorial_succ] at hd) with h1 | h2
      · exact Nat.not_dvd_of_pos_of_lt (by omega) hlt h1
      · exact ih (by omega) h2
  have hsTau_zero : ∀ m < n, (p : ℤ) ∣ sTau m := by
    intro m hmn
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hmfac : (m.factorial : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact hnot_dvd_fac m (by omega)
    apply mul_left_cancel₀ hmfac
    rw [mul_zero]
    calc (m.factorial : ZMod p) * (sTau m : ZMod p)
        = ∑ a ∈ Icc 1 (p - 1),
            (a : ZMod p) ^ n * (descPochhammer (ZMod p) m).eval (a : ZMod p) := by
          dsimp only [sTau]
          push_cast
          rw [mul_sum]
          refine sum_congr rfl fun a _ => ?_
          rw [jacobiSym_euler hp hp2 (a : ℤ), descPochhammer_eval_nat]
          push_cast
          ring
      _ = 0 := zmod_sum_poly_mul_pow hp hpn _ (by rw [descPochhammer_natDegree]; exact hmn)
  set cT : ℤ := (-1) ^ n * sTau n
  have htau_cong : ∃ wT : ℂ, IsIntegral ℤ wT ∧
      tau p = (cT : ℂ) * π1 ^ n + π1 ^ (n + 1) * wT := by
    rcases hp_div_pi with ⟨up, hup_int, hup_eq⟩
    have hlow : ∃ w1 : ℂ, IsIntegral ℤ w1 ∧
        ∑ m ∈ range n, (-1 : ℂ) ^ m * (sTau m : ℂ) * π1 ^ m = π1 ^ (n + 1) * w1 := by
      have hterm : ∀ m : ℕ, ∃ wm : ℂ, IsIntegral ℤ wm ∧
          (if m < n then (-1 : ℂ) ^ m * (sTau m : ℂ) * π1 ^ m else 0) = π1 ^ (n + 1) * wm := by
        intro m
        by_cases hmn : m < n
        · rcases hsTau_zero m hmn with ⟨q, hq⟩
          refine ⟨(-1 : ℂ) ^ m * (q : ℂ) * up * π1 ^ m,
            ((((IsIntegral.neg isIntegral_one).pow m).mul (isIntegral_intCast q)).mul hup_int).mul
              (hpi_int.pow m), ?_⟩
          rw [if_pos hmn, hq]
          push_cast
          rw [hup_eq]
          ring
        · exact ⟨0, isIntegral_zero, by simp [hmn]⟩
      choose wm hwm_int hwm_eq using hterm
      refine ⟨∑ m ∈ range n, wm m, IsIntegral.sum _ fun m _ => hwm_int m, ?_⟩
      rw [mul_sum]
      refine sum_congr rfl fun m hm => ?_
      have := hwm_eq m
      rwa [if_pos (mem_range.mp hm)] at this
    have hhigh : ∃ w2 : ℂ, IsIntegral ℤ w2 ∧
        ∑ m ∈ Ico (n + 1) p, (-1 : ℂ) ^ m * (sTau m : ℂ) * π1 ^ m = π1 ^ (n + 1) * w2 := by
      refine ⟨∑ m ∈ Ico (n + 1) p, (-1 : ℂ) ^ m * (sTau m : ℂ) * π1 ^ (m - (n + 1)),
        IsIntegral.sum _ fun m _ =>
          (((IsIntegral.neg isIntegral_one).pow m).mul (isIntegral_intCast _)).mul
            (hpi_int.pow _), ?_⟩
      rw [mul_sum]
      refine sum_congr rfl fun m hm => ?_
      have hle : n + 1 ≤ m := (mem_Ico.mp hm).1
      have hpow : π1 ^ (n + 1) * π1 ^ (m - (n + 1)) = π1 ^ m := by
        rw [← pow_add, Nat.add_sub_of_le hle]
      calc (-1 : ℂ) ^ m * (sTau m : ℂ) * π1 ^ m
          = (-1 : ℂ) ^ m * (sTau m : ℂ) * (π1 ^ (n + 1) * π1 ^ (m - (n + 1))) := by rw [hpow]
        _ = π1 ^ (n + 1) * ((-1 : ℂ) ^ m * (sTau m : ℂ) * π1 ^ (m - (n + 1))) := by ring
    rcases hlow with ⟨w1, hw1_int, hw1_eq⟩
    rcases hhigh with ⟨w2, hw2_int, hw2_eq⟩
    refine ⟨w1 + w2, hw1_int.add hw2_int, ?_⟩
    have hpart : range p = insert n (range n ∪ Ico (n + 1) p) := by
      ext m; simp only [mem_range, mem_insert, mem_union, mem_Ico]; omega
    have hnot : n ∉ range n ∪ Ico (n + 1) p := by simp
    have hdis : Disjoint (range n) (Ico (n + 1) p) := by
      rw [disjoint_left]; intro m h1 h2; simp only [mem_range, mem_Ico] at h1 h2; omega
    rw [htau_exp, hpart, sum_insert hnot, sum_union hdis, hw1_eq, hw2_eq]
    dsimp only [cT]
    push_cast
    ring
  have hcp_eq_ct : (p : ℤ) ∣ cP - cT := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero]
    have hnfac_ne : (n.factorial : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact hnot_dvd_fac n (by omega)
    apply mul_left_cancel₀ hnfac_ne
    have hcP_val : (n.factorial : ZMod p) * (cP : ZMod p) = 1 := by
      have hfac_split : ((p - 1).factorial : ZMod p) =
          (∏ r ∈ Icc 1 n, ((2 * r - 1 : ℕ) : ZMod p)) *
            (∏ r ∈ Icc 1 n, ((2 * r : ℕ) : ZMod p)) := by
        have hfp : ∀ m : ℕ, ((2 * m).factorial : ZMod p) =
            (∏ r ∈ Icc 1 m, ((2 * r - 1 : ℕ) : ZMod p)) *
              (∏ r ∈ Icc 1 m, ((2 * r : ℕ) : ZMod p)) := by
          intro m
          induction m with
          | zero => simp
          | succ m ih =>
            have h2m : 2 * (m + 1) = 2 * m + 2 := by ring
            have hsp : Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := by
              ext r; simp only [mem_Icc, mem_insert]; omega
            rw [h2m, Nat.factorial_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_mul, ih,
              hsp, prod_insert (by simp), prod_insert (by simp)]
            have hsub : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
            rw [hsub]
            ring_nf
        have hpm1 : p - 1 = 2 * n := by omega
        rw [hpm1, hfp n]
      have heven_prod : ∏ r ∈ Icc 1 n, ((2 * r : ℕ) : ZMod p) =
          (2 : ZMod p) ^ n * (n.factorial : ZMod p) := by
        have hfe : ∀ m : ℕ, ∏ r ∈ Icc 1 m, ((2 * r : ℕ) : ZMod p) =
            (2 : ZMod p) ^ m * (m.factorial : ZMod p) := by
          intro m
          induction m with
          | zero => simp
          | succ m ih =>
            have hsp : Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := by
              ext r; simp only [mem_Icc, mem_insert]; omega
            rw [hsp, prod_insert (by simp), ih, pow_succ, Nat.factorial_succ]
            push_cast; ring
        exact hfe n
      have hcP_prod : (cP : ZMod p) =
          (-2 : ZMod p) ^ n * ∏ r ∈ Icc 1 n, ((2 * r - 1 : ℕ) : ZMod p) := by
        dsimp only [cP]
        push_cast
        have hcn : (-2 : ZMod p) ^ n = ∏ _r ∈ Icc 1 n, (-2 : ZMod p) := by simp
        rw [hcn, ← prod_mul_distrib]
        refine prod_congr rfl fun r hr => ?_
        rw [mem_Icc] at hr
        have hcast : ((2 * r - 1 : ℕ) : ZMod p) = 2 * (r : ZMod p) - 1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_mul]; simp
        rw [hcast]
      have hwil : ((p - 1).factorial : ZMod p) = -1 := ZMod.wilsons_lemma p
      have hneg2 : (-2 : ZMod p) ^ n = -(2 : ZMod p) ^ n := by
        rw [neg_eq_neg_one_mul, mul_pow, hn_odd.neg_one_pow, neg_one_mul]
      rw [hcP_prod, hneg2]
      calc (n.factorial : ZMod p) * (-(2 : ZMod p) ^ n *
              ∏ r ∈ Icc 1 n, ((2 * r - 1 : ℕ) : ZMod p))
          = -((∏ r ∈ Icc 1 n, ((2 * r - 1 : ℕ) : ZMod p)) *
              ((2 : ZMod p) ^ n * (n.factorial : ZMod p))) := by ring
        _ = -((p - 1).factorial : ZMod p) := by rw [← heven_prod, ← hfac_split]
        _ = 1 := by rw [hwil, neg_neg]
    have hcT_val : (n.factorial : ZMod p) * (cT : ZMod p) = 1 := by
      set Q : Polynomial (ZMod p) := descPochhammer (ZMod p) n - Polynomial.X ^ n
      have hQdeg : Q.natDegree < n := by
        have hm1 : (descPochhammer (ZMod p) n).Monic := monic_descPochhammer (ZMod p) n
        have hm2 : (Polynomial.X ^ n : Polynomial (ZMod p)).Monic := Polynomial.monic_X_pow n
        have hd1 : (descPochhammer (ZMod p) n).natDegree = n := descPochhammer_natDegree (ZMod p) n
        have hd2 : (Polynomial.X ^ n : Polynomial (ZMod p)).natDegree = n :=
          Polynomial.natDegree_X_pow n
        by_cases hQ0 : Q = 0
        · simp [hQ0, hn_pos]
        refine lt_of_le_of_ne ?_ ?_
        · dsimp only [Q]
          exact (Polynomial.natDegree_sub_le _ _).trans (by rw [hd1, hd2, max_self])
        · intro heq
          have hc : Q.coeff n = 0 := by
            dsimp only [Q]
            have hc1 : (descPochhammer (ZMod p) n).coeff n = 1 := by
              simpa [Polynomial.leadingCoeff, hd1] using hm1.leadingCoeff
            have hc2 : (Polynomial.X ^ n : Polynomial (ZMod p)).coeff n = 1 := by simp
            rw [Polynomial.coeff_sub, hc1, hc2, sub_self]
          exact hQ0 (Polynomial.leadingCoeff_eq_zero.mp (by rwa [Polynomial.leadingCoeff, heq]))
      have hsum_n : (n.factorial : ZMod p) * (sTau n : ZMod p) = -1 := by
        calc (n.factorial : ZMod p) * (sTau n : ZMod p)
            = ∑ a ∈ Icc 1 (p - 1),
                (a : ZMod p) ^ n * (descPochhammer (ZMod p) n).eval (a : ZMod p) := by
              dsimp only [sTau]; push_cast; rw [mul_sum]
              refine sum_congr rfl fun a _ => ?_
              rw [jacobiSym_euler hp hp2 (a : ℤ), descPochhammer_eval_nat]
              push_cast; ring
          _ = (∑ a ∈ Icc 1 (p - 1), (a : ZMod p) ^ (p - 1)) +
                ∑ a ∈ Icc 1 (p - 1), (a : ZMod p) ^ n * Q.eval (a : ZMod p) := by
              rw [← sum_add_distrib]
              refine sum_congr rfl fun a _ => ?_
              have h2n : p - 1 = n + n := by omega
              rw [h2n, pow_add]
              simp only [Q, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X]
              ring
          _ = ∑ a ∈ Icc 1 (p - 1), (1 : ZMod p) := by
              rw [zmod_sum_poly_mul_pow hp hpn Q hQdeg, add_zero]
              refine sum_congr rfl fun a ha => ?_
              rw [mem_Icc] at ha
              have hane : (a : ZMod p) ≠ 0 := by
                rw [Ne, ZMod.natCast_eq_zero_iff]
                exact Nat.not_dvd_of_pos_of_lt ha.1 (by omega)
              exact ZMod.pow_card_sub_one_eq_one hane
          _ = -1 := by
              simp only [sum_const, Nat.card_Icc, show p - 1 + 1 - 1 = p - 1 by omega,
                nsmul_eq_mul, mul_one]
              rw [Nat.cast_sub hp.pos, ZMod.natCast_self, zero_sub, Nat.cast_one]
      dsimp only [cT]
      rw [hn_odd.neg_one_pow]
      push_cast
      linear_combination -hsum_n
    rw [hcP_val, hcT_val]
  rcases htau_cong with ⟨wT, hwT_int, hwT_eq⟩
  rcases hcp_eq_ct with ⟨qd, hqd⟩
  rcases hp_div_pi with ⟨up, hup_int, hup_eq⟩
  have h2P : ∃ W : ℂ, IsIntegral ℤ W ∧ 2 * P = π1 ^ (n + 1) * W := by
    refine ⟨(qd : ℂ) * up * π1 ^ n + wP - wT,
      ((((isIntegral_intCast qd).mul hup_int).mul (hpi_int.pow n)).add hwP_int).sub hwT_int, ?_⟩
    have h2 : 2 * P = P - tau p := by rw [hneg]; ring
    have hcd : (cP : ℂ) - (cT : ℂ) = (qd : ℂ) * (p : ℂ) := by
      have : cP - cT = qd * (p : ℤ) := by linarith
      exact_mod_cast this
    rw [h2, show P = (cP : ℂ) * π1 ^ n + π1 ^ (n + 1) * wP from hwP_eq, hwT_eq]
    calc (cP : ℂ) * π1 ^ n + π1 ^ (n + 1) * wP - ((cT : ℂ) * π1 ^ n + π1 ^ (n + 1) * wT)
        = ((cP : ℂ) - (cT : ℂ)) * π1 ^ n + π1 ^ (n + 1) * (wP - wT) := by ring
      _ = (qd : ℂ) * (π1 ^ (n + 1) * up) * π1 ^ n + π1 ^ (n + 1) * (wP - wT) := by
          rw [hcd, hup_eq]
      _ = π1 ^ (n + 1) * ((qd : ℂ) * up * π1 ^ n + wP - wT) := by ring
  rcases h2P with ⟨W, hW_int, h2P_eq⟩
  have hsq2 : -(4 * (p : ℂ)) = π1 ^ (2 * n + 2) * W ^ 2 := by
    calc -(4 * (p : ℂ)) = (2 * P) ^ 2 := by rw [mul_pow, hP_sq]; ring
      _ = π1 ^ (2 * n + 2) * W ^ 2 := by rw [h2P_eq, mul_pow, ← pow_mul]; ring
  rcases isCycUnit_p_div_one_sub_zeta_pow hp with ⟨hpu_ne, _, hpu_inv⟩
  have hpi_ne : π1 ≠ 0 := by
    dsimp only [π1]
    rw [sub_ne_zero, ne_comm, ← zpow_one (zeta p), ne_eq, zeta_zpow_eq_one_iff hp.pos]
    exact fun hd => hp.not_dvd_one (Int.natCast_dvd_natCast.mp hd)
  have h4_div : IsIntegral ℤ ((4 : ℂ) / π1) := by
    have heq : (4 : ℂ) / π1 = -(((p : ℂ) / π1 ^ (p - 1))⁻¹ * W ^ 2 * π1) := by
      have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      have hpm1 : p - 1 = 2 * n := by omega
      rw [hpm1, inv_div]
      have hpow : π1 ^ (2 * n + 2) = π1 ^ (2 * n) * π1 ^ 2 := by rw [← pow_add]
      rw [hpow] at hsq2
      field_simp [hpi_ne, hpC]
      linear_combination -hsq2
    rw [heq]
    exact ((hpu_inv.mul (hW_int.pow 2)).mul hpi_int).neg
  have h4pow : IsIntegral ℤ ((((4 : ℤ) ^ (p - 1) : ℤ) : ℂ) / (p : ℂ)) := by
    rcases isCycUnit_p_div_one_sub_zeta_pow hp with ⟨_, _, hinv⟩
    have heq : (((4 : ℤ) ^ (p - 1) : ℤ) : ℂ) / (p : ℂ) =
        ((4 : ℂ) / π1) ^ (p - 1) * ((p : ℂ) / π1 ^ (p - 1))⁻¹ := by
      rw [div_pow, inv_div]
      push_cast
      have hpow_ne : π1 ^ (p - 1) ≠ 0 := pow_ne_zero _ hpi_ne
      have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      field_simp [hpow_ne, hpC]
    rw [heq]
    exact (h4_div.pow (p - 1)).mul hinv
  have hdvd : (p : ℤ) ∣ (4 : ℤ) ^ (p - 1) :=
    int_dvd_of_isIntegral_div (Nat.cast_ne_zero.mpr hp.ne_zero) h4pow
  have hdvdN : p ∣ 2 ^ (2 * (p - 1)) := by
    have : (4 : ℤ) ^ (p - 1) = ((2 ^ (2 * (p - 1)) : ℕ) : ℤ) := by
      push_cast; rw [pow_mul]; norm_num
    rw [this] at hdvd
    exact Int.natCast_dvd_natCast.mp hdvd
  exact hp2 (le_antisymm (Nat.le_of_dvd (by omega) (hp.dvd_of_dvd_pow hdvdN)) hp.two_le)

/-! ## Section 2. Binary quadratic forms, Dirichlet's class number formula, and Mordell -/

/-- The finite set of reduced positive definite binary quadratic forms `(a, b, c)` of
discriminant `b^2 - 4*a*c = -p`. -/
private noncomputable def reducedForms (p : ℕ) : Finset (ℤ × ℤ × ℤ) :=
  (Icc (1 : ℤ) p ×ˢ Icc (-(p : ℤ)) p ×ˢ Icc (1 : ℤ) p).filter
    (fun t : ℤ × ℤ × ℤ => t.2.1 ^ 2 - 4 * t.1 * t.2.2 = -(p : ℤ) ∧ |t.2.1| ≤ t.1 ∧
      t.1 ≤ t.2.2 ∧ ((|t.2.1| = t.1 ∨ t.1 = t.2.2) → 0 ≤ t.2.1))

/-- Positive definite integral binary quadratic form of discriminant `-p`. -/
private def IsForm (p : ℕ) (t : ℤ × ℤ × ℤ) : Prop :=
  0 < t.1 ∧ 0 < t.2.2 ∧ t.2.1 ^ 2 - 4 * t.1 * t.2.2 = -(p : ℤ)

/-- Reduced positive definite form of discriminant `-p`. -/
private def IsRedForm (p : ℕ) (t : ℤ × ℤ × ℤ) : Prop :=
  IsForm p t ∧ |t.2.1| ≤ t.1 ∧ t.1 ≤ t.2.2 ∧ ((|t.2.1| = t.1 ∨ t.1 = t.2.2) → 0 ≤ t.2.1)

private lemma mem_reducedForms_iff {p : ℕ} (hp : 3 < p) (t : ℤ × ℤ × ℤ) :
    t ∈ reducedForms p ↔ IsRedForm p t := by
  simp only [reducedForms, mem_filter, mem_product, mem_Icc, IsRedForm, IsForm]
  constructor
  · rintro ⟨⟨ha, hb, hc⟩, hd, hba, hac, hbd⟩
    exact ⟨⟨by omega, by omega, hd⟩, hba, hac, hbd⟩
  · rintro ⟨⟨ha, hc, hd⟩, hba, hac, hbd⟩
    have hb2 : t.2.1 ^ 2 ≤ t.1 ^ 2 := sq_le_sq.mpr (by rwa [abs_of_pos ha])
    have h3a : 3 * t.1 ^ 2 ≤ (p : ℤ) := by nlinarith
    have hap : t.1 ≤ (p : ℤ) := by nlinarith
    have hbp : -(p : ℤ) ≤ t.2.1 ∧ t.2.1 ≤ (p : ℤ) := by
      have := abs_le.mp hba; constructor <;> linarith
    have hcp : t.2.2 ≤ (p : ℤ) := by
      have h4c : 4 * t.2.2 ≤ 4 * t.1 * t.2.2 := by nlinarith
      nlinarith
    exact ⟨⟨⟨by omega, hap⟩, hbp, ⟨by omega, hcp⟩⟩, hd, hba, hac, hbd⟩

private def qeval (t : ℤ × ℤ × ℤ) (x y : ℤ) : ℤ :=
  t.1 * x ^ 2 + t.2.1 * x * y + t.2.2 * y ^ 2

private lemma four_mul_a_mul_qeval {p : ℕ} {t : ℤ × ℤ × ℤ} (ht : IsForm p t) (x y : ℤ) :
    4 * t.1 * qeval t x y = (2 * t.1 * x + t.2.1 * y) ^ 2 + (p : ℤ) * y ^ 2 := by
  dsimp only [qeval]
  linear_combination -(y ^ 2) * ht.2.2

private lemma qeval_pos {p : ℕ} (hp : 0 < p) {t : ℤ × ℤ × ℤ} (ht : IsForm p t)
    {x y : ℤ} (hxy : x ≠ 0 ∨ y ≠ 0) : 0 < qeval t x y := by
  have h4 := four_mul_a_mul_qeval ht x y
  have ha := ht.1
  rcases hxy with hx | hy
  · by_cases hy0 : y = 0
    · subst hy0
      have : 0 < x ^ 2 := sq_pos_of_ne_zero hx
      dsimp only [qeval]; nlinarith
    · have : 0 < y ^ 2 := sq_pos_of_ne_zero hy0
      have : 0 ≤ (2 * t.1 * x + t.2.1 * y) ^ 2 := sq_nonneg _
      have : 0 < (p : ℤ) * y ^ 2 := mul_pos (Nat.cast_pos.mpr hp) ‹0 < y ^ 2›
      nlinarith
  · have : 0 < y ^ 2 := sq_pos_of_ne_zero hy
    have : 0 ≤ (2 * t.1 * x + t.2.1 * y) ^ 2 := sq_nonneg _
    have : 0 < (p : ℤ) * y ^ 2 := mul_pos (Nat.cast_pos.mpr hp) ‹0 < y ^ 2›
    nlinarith

/-- Right action of a `2 x 2` integer matrix `(α, β, γ, δ)` on a binary quadratic form. -/
private def IsSL2 (M : ℤ × ℤ × ℤ × ℤ) : Prop :=
  M.1 * M.2.2.2 - M.2.1 * M.2.2.1 = 1

private def sl2Mul (M N : ℤ × ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ × ℤ :=
  (M.1 * N.1 + M.2.1 * N.2.2.1, M.1 * N.2.1 + M.2.1 * N.2.2.2,
   M.2.2.1 * N.1 + M.2.2.2 * N.2.2.1, M.2.2.1 * N.2.1 + M.2.2.2 * N.2.2.2)

private def sl2Inv (M : ℤ × ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ × ℤ :=
  (M.2.2.2, -M.2.1, -M.2.2.1, M.1)

private lemma isSL2_one : IsSL2 (1, 0, 0, 1) := by simp [IsSL2]

private lemma isSL2_mul {M N : ℤ × ℤ × ℤ × ℤ} (hM : IsSL2 M) (hN : IsSL2 N) :
    IsSL2 (sl2Mul M N) := by
  dsimp only [IsSL2, sl2Mul] at *
  linear_combination (M.1 * M.2.2.2 - M.2.1 * M.2.2.1) * hN + hM

private lemma isSL2_inv {M : ℤ × ℤ × ℤ × ℤ} (hM : IsSL2 M) : IsSL2 (sl2Inv M) := by
  dsimp only [IsSL2, sl2Inv] at *; linarith

private def qact (t : ℤ × ℤ × ℤ) (M : ℤ × ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  (qeval t M.1 M.2.2.1,
   2 * t.1 * M.1 * M.2.1 + t.2.1 * (M.1 * M.2.2.2 + M.2.1 * M.2.2.1) +
     2 * t.2.2 * M.2.2.1 * M.2.2.2,
   qeval t M.2.1 M.2.2.2)

private lemma qeval_qact (t : ℤ × ℤ × ℤ) (M : ℤ × ℤ × ℤ × ℤ) (x y : ℤ) :
    qeval (qact t M) x y = qeval t (M.1 * x + M.2.1 * y) (M.2.2.1 * x + M.2.2.2 * y) := by
  dsimp only [qeval, qact]; ring

private lemma qact_one (t : ℤ × ℤ × ℤ) : qact t (1, 0, 0, 1) = t := by
  rcases t with ⟨a, b, c⟩; ext <;> simp [qact, qeval]

private lemma qact_mul (t : ℤ × ℤ × ℤ) (M N : ℤ × ℤ × ℤ × ℤ) :
    qact (qact t M) N = qact t (sl2Mul M N) := by
  ext <;> simp only [qact, qeval, sl2Mul] <;> ring

private lemma qact_inv_cancel {t : ℤ × ℤ × ℤ} {M : ℤ × ℤ × ℤ × ℤ} (hM : IsSL2 M) :
    qact (qact t M) (sl2Inv M) = t := by
  rw [qact_mul]
  have h1 : sl2Mul M (sl2Inv M) = (1, 0, 0, 1) := by
    dsimp only [sl2Mul, sl2Inv, IsSL2] at *
    refine Prod.ext (by linarith) (Prod.ext (by ring) (Prod.ext (by ring) (by linarith)))
  rw [h1, qact_one]

private lemma isForm_qact {p : ℕ} (hp : 0 < p) {t : ℤ × ℤ × ℤ} (ht : IsForm p t)
    {M : ℤ × ℤ × ℤ × ℤ} (hM : IsSL2 M) : IsForm p (qact t M) := by
  have h1 : M.1 ≠ 0 ∨ M.2.2.1 ≠ 0 := by
    by_cases h0 : M.1 = 0
    · right; intro h2; dsimp [IsSL2] at hM; rw [h0, h2] at hM; norm_num at hM
    · exact Or.inl h0
  have h2 : M.2.1 ≠ 0 ∨ M.2.2.2 ≠ 0 := by
    by_cases h0 : M.2.1 = 0
    · right; intro h3; dsimp [IsSL2] at hM; rw [h0, h3] at hM; norm_num at hM
    · exact Or.inl h0
  refine ⟨qeval_pos hp ht h1, qeval_pos hp ht h2, ?_⟩
  have hdisc : (qact t M).2.1 ^ 2 - 4 * (qact t M).1 * (qact t M).2.2 =
      (M.1 * M.2.2.2 - M.2.1 * M.2.2.1) ^ 2 * (t.2.1 ^ 2 - 4 * t.1 * t.2.2) := by
    dsimp only [qact, qeval]; ring
  rw [hdisc, hM, one_pow, one_mul, ht.2.2]

/-- Every positive definite form of discriminant `-p` is `SL_2(ℤ)`-equivalent to a reduced form. -/
private lemma exists_reduced_qact {p : ℕ} (hp : 0 < p) :
    ∀ a : ℕ, ∀ t : ℤ × ℤ × ℤ, IsForm p t → t.1.natAbs = a →
      ∃ M : ℤ × ℤ × ℤ × ℤ, IsSL2 M ∧ IsRedForm p (qact t M) := by
  intro a
  induction a using Nat.strong_induction_on with
  | h a ih =>
    intro t ht hta
    have ha_pos : 0 < t.1 := ht.1
    have h2a : (0 : ℤ) < 2 * t.1 := by linarith
    set r0 := (t.2.1 + t.1 - 1) % (2 * t.1)
    set k := -((t.2.1 + t.1 - 1) / (2 * t.1))
    have hdiv := Int.mul_ediv_add_emod (t.2.1 + t.1 - 1) (2 * t.1)
    have hr0_ge : 0 ≤ r0 := Int.emod_nonneg _ h2a.ne'
    have hr0_lt : r0 < 2 * t.1 := Int.emod_lt_of_pos _ h2a
    set T : ℤ × ℤ × ℤ × ℤ := (1, k, 0, 1)
    have hT : IsSL2 T := by dsimp [IsSL2, T]; ring
    set t1 := qact t T
    have ht1 : IsForm p t1 := isForm_qact hp ht hT
    have ht1_a : t1.1 = t.1 := by dsimp [t1, qact, qeval, T]; ring
    have ht1_b : t1.2.1 = t.2.1 + 2 * t.1 * k := by dsimp [t1, qact, T]; ring
    have hb_gt : -t1.1 < t1.2.1 := by rw [ht1_a, ht1_b]; linarith
    have hb_le : t1.2.1 ≤ t1.1 := by rw [ht1_a, ht1_b]; linarith
    have habs : |t1.2.1| ≤ t1.1 := abs_le.mpr ⟨by linarith, hb_le⟩
    by_cases hlt : t1.2.2 < t1.1
    · set S : ℤ × ℤ × ℤ × ℤ := (0, -1, 1, 0)
      have hS : IsSL2 S := by simp [IsSL2, S]
      set t2 := qact t1 S
      have ht2 : IsForm p t2 := isForm_qact hp ht1 hS
      have ht2_a : t2.1 = t1.2.2 := by dsimp [t2, qact, qeval, S]; ring
      have hlt_nat : t2.1.natAbs < a := by
        have := ht1.2.1; rw [ht2_a]; rw [ht1_a] at hlt; omega
      rcases ih t2.1.natAbs hlt_nat t2 ht2 rfl with ⟨M2, hM2, hred⟩
      refine ⟨sl2Mul (sl2Mul T S) M2, isSL2_mul (isSL2_mul hT hS) hM2, ?_⟩
      rwa [← qact_mul, ← qact_mul]
    · have hac : t1.1 ≤ t1.2.2 := not_lt.mp hlt
      by_cases heq_neg : t1.1 = t1.2.2 ∧ t1.2.1 < 0
      · set S : ℤ × ℤ × ℤ × ℤ := (0, -1, 1, 0)
        have hS : IsSL2 S := by simp [IsSL2, S]
        refine ⟨sl2Mul T S, isSL2_mul hT hS, ?_⟩
        rw [← qact_mul]
        have haS : (qact t1 S).1 = t1.2.2 := by dsimp [qact, qeval, S]; ring
        have hbS : (qact t1 S).2.1 = -t1.2.1 := by dsimp [qact, S]; ring
        have hcS : (qact t1 S).2.2 = t1.1 := by dsimp [qact, qeval, S]; ring
        refine ⟨isForm_qact hp ht1 hS, ?_, ?_, ?_⟩
        · rw [haS, hbS, abs_neg, ← heq_neg.1]; exact habs
        · rw [haS, hcS, heq_neg.1]
        · intro _; rw [hbS]; linarith [heq_neg.2]
      · refine ⟨T, hT, ht1, habs, hac, ?_⟩
        rintro (h1 | h2)
        · by_cases hnn : 0 ≤ t1.2.1
          · exact hnn
          · rw [abs_of_neg (not_le.mp hnn)] at h1; linarith
        · by_cases hnn : 0 ≤ t1.2.1
          · exact hnn
          · exact (heq_neg ⟨h2, not_le.mp hnn⟩).elim

/-- Successive minima of a reduced form of prime discriminant `-p` (`p > 3`). -/
private lemma reduced_not_all_eq {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) {t : ℤ × ℤ × ℤ}
    (ht : IsRedForm p t) : ¬ (|t.2.1| = t.1 ∧ t.1 = t.2.2) := by
  rintro ⟨h1, h2⟩
  have hdisc := ht.1.2.2
  have hb2 : t.2.1 ^ 2 = t.1 ^ 2 := by rw [← sq_abs, h1]
  rw [hb2, ← h2] at hdisc
  have h3p : (p : ℤ) = 3 * t.1 ^ 2 := by linarith
  have hdvd : 3 ∣ p := Int.natCast_dvd_natCast.mp ⟨t.1 ^ 2, h3p⟩
  rcases hp.eq_one_or_self_of_dvd 3 hdvd with h | h <;> omega

private lemma reduced_min_le {t : ℤ × ℤ × ℤ} (ha : 0 < t.1) (hba : |t.2.1| ≤ t.1)
    (hac : t.1 ≤ t.2.2) {x y : ℤ} (hxy : x ≠ 0 ∨ y ≠ 0) :
    t.1 ≤ qeval t x y := by
  have habs_xy : |t.2.1 * x * y| ≤ t.1 * |x| * |y| := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hba (abs_nonneg x)) (abs_nonneg y)
  have hlow : t.1 * (|x| ^ 2 - |x| * |y| + |y| ^ 2) ≤ qeval t x y := by
    have hx2 : |x| ^ 2 = x ^ 2 := sq_abs x
    have hy2 : |y| ^ 2 = y ^ 2 := sq_abs y
    have hcy : t.1 * y ^ 2 ≤ t.2.2 * y ^ 2 := mul_le_mul_of_nonneg_right hac (sq_nonneg y)
    have hneg : -(t.1 * |x| * |y|) ≤ t.2.1 * x * y := (abs_le.mp habs_xy).1
    dsimp only [qeval]
    nlinarith
  by_cases hle : |x| ≤ |y|
  · have hy1 : 1 ≤ |y| := by
      rcases hxy with hx | hy
      · have := Int.one_le_abs hx; omega
      · exact Int.one_le_abs hy
    have hq : 1 ≤ |x| ^ 2 - |x| * |y| + |y| ^ 2 := by
      have : 0 ≤ |x| ^ 2 := sq_nonneg |x|
      have : 0 ≤ (|y| - |x|) * |y| := mul_nonneg (by linarith) (abs_nonneg y)
      have : 1 ≤ |y| ^ 2 := by nlinarith
      by_cases hx0 : |x| = 0
      · nlinarith
      · have hx1 : 1 ≤ |x| := by have := abs_nonneg x; omega
        nlinarith
    nlinarith
  · have hx1 : 1 ≤ |x| := by have := abs_nonneg y; omega
    have hq : 1 ≤ |x| ^ 2 - |x| * |y| + |y| ^ 2 := by
      have : 0 ≤ (|x| - |y|) * |x| := mul_nonneg (by linarith) (abs_nonneg x)
      by_cases hy0 : |y| = 0
      · nlinarith
      · have hy1 : 1 ≤ |y| := by have := abs_nonneg y; omega
        nlinarith
    nlinarith

private lemma reduced_eq_a_cases {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) {t : ℤ × ℤ × ℤ}
    (ht : IsRedForm p t) {x y : ℤ} (hxy : x ≠ 0 ∨ y ≠ 0) (heq : qeval t x y = t.1) :
    y = 0 ∧ x ^ 2 = 1 ∨ (t.1 = t.2.2 ∧ x = 0 ∧ y ^ 2 = 1) := by
  rcases ht with ⟨⟨ha, hc, hdisc⟩, hba, hac, hbd⟩
  have hnot_both : ¬ (|t.2.1| = t.1 ∧ t.1 = t.2.2) :=
    reduced_not_all_eq hp hp3 ⟨⟨ha, hc, hdisc⟩, hba, hac, hbd⟩
  by_cases hy0 : y = 0
  · left
    refine ⟨hy0, ?_⟩
    subst hy0; dsimp only [qeval] at heq; nlinarith
  by_cases hx0 : x = 0
  · right
    subst hx0
    dsimp only [qeval] at heq
    have hy1 : 1 ≤ y ^ 2 := by have := Int.one_le_abs hy0; rw [← sq_abs]; nlinarith
    have hcy : t.2.2 ≤ t.2.2 * y ^ 2 := by nlinarith
    have hca : t.1 = t.2.2 := by linarith
    exact ⟨hca, rfl, by nlinarith⟩
  exfalso
  have hx1 : 1 ≤ |x| := Int.one_le_abs hx0
  have hy1 : 1 ≤ |y| := Int.one_le_abs hy0
  have habs_xy : -(t.1 * |x| * |y|) ≤ t.2.1 * x * y := by
    have : |t.2.1 * x * y| ≤ t.1 * |x| * |y| := by
      rw [abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hba (abs_nonneg x))
        (abs_nonneg y)
    exact (abs_le.mp this).1
  have hx2 : |x| ^ 2 = x ^ 2 := sq_abs x
  have hy2 : |y| ^ 2 = y ^ 2 := sq_abs y
  have hcy : t.1 * |y| ^ 2 ≤ t.2.2 * y ^ 2 := by
    rw [hy2]; exact mul_le_mul_of_nonneg_right hac (sq_nonneg y)
  have hdiff : (|x| - |y|) ^ 2 + |x| * |y| = |x| ^ 2 - |x| * |y| + |y| ^ 2 := by ring
  have h1 : |x| = 1 ∧ |y| = 1 := by
    have hle1 : |x| ^ 2 - |x| * |y| + |y| ^ 2 ≤ 1 := by
      dsimp only [qeval] at heq; nlinarith
    have hxy1 : |x| * |y| ≤ 1 := by nlinarith [sq_nonneg (|x| - |y|)]
    have hxy_ge : 1 ≤ |x| * |y| := mul_le_mul hx1 hy1 (by omega) (by omega)
    have hxy_eq : |x| * |y| = 1 := le_antisymm hxy1 hxy_ge
    constructor <;> nlinarith
  have hx21 : x ^ 2 = 1 := by rw [← hx2, h1.1]; ring
  have hy21 : y ^ 2 = 1 := by rw [← hy2, h1.2]; ring
  have hxy_abs : |x * y| = 1 := by rw [abs_mul, h1.1, h1.2, mul_one]
  have hbeq : |t.2.1| = t.1 := by
    have : |t.2.1 * x * y| = |t.2.1| := by rw [mul_assoc, abs_mul, hxy_abs, mul_one]
    have hneg2 : -|t.2.1| ≤ t.2.1 * x * y := by rw [← this]; exact neg_abs_le _
    dsimp only [qeval] at heq
    rw [hx21, hy21] at heq
    linarith
  have hceq : t.1 = t.2.2 := by
    dsimp only [qeval] at heq
    rw [hx21, hy21] at heq
    rw [h1.1, h1.2] at habs_xy
    linarith
  exact hnot_both ⟨hbeq, hceq⟩

private lemma reduced_c_le_of_y_ne {t : ℤ × ℤ × ℤ} (ha : 0 < t.1) (hba : |t.2.1| ≤ t.1)
    (hac : t.1 ≤ t.2.2) {x y : ℤ} (hy : y ≠ 0) :
    t.2.2 ≤ qeval t x y := by
  have hy1 : 1 ≤ |y| := Int.one_le_abs hy
  have habs_xy : -(t.1 * |x| * |y|) ≤ t.2.1 * x * y := by
    have : |t.2.1 * x * y| ≤ t.1 * |x| * |y| := by
      rw [abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hba (abs_nonneg x))
        (abs_nonneg y)
    exact (abs_le.mp this).1
  have hx2 : |x| ^ 2 = x ^ 2 := sq_abs x
  have hy2 : |y| ^ 2 = y ^ 2 := sq_abs y
  by_cases hxy : |y| ≤ |x|
  · have hq : 0 ≤ |x| * (|x| - |y|) := mul_nonneg (abs_nonneg x) (by linarith)
    have hcy : t.2.2 ≤ t.2.2 * y ^ 2 := by
      have hc0 : 0 < t.2.2 := lt_of_lt_of_le ha hac
      have hy2_1 : 1 ≤ y ^ 2 := by rw [← hy2]; nlinarith
      nlinarith
    dsimp only [qeval]; nlinarith
  · have hlt : |x| + 1 ≤ |y| := by omega
    have hy2_ge : 2 ≤ |y| ∨ |x| = 0 := by have := abs_nonneg x; omega
    rcases hy2_ge with hy2' | hx0
    · have hsub : t.2.2 * (|y| ^ 2 - 1) - t.1 * (|x| * |y| - |x| ^ 2) ≥ 0 := by
        have h2 : |x| * (|y| - |x|) ≤ |y| ^ 2 - 1 := by
          by_cases hx1 : 1 ≤ |x|
          · have : 0 ≤ (|y| - 1 - |x|) * (|x| - 1) := mul_nonneg (by omega) (by omega)
            nlinarith
          · have hx0 : |x| = 0 := by have := abs_nonneg x; omega
            rw [hx0]; nlinarith
        have h3 : 0 ≤ |x| * (|y| - |x|) := mul_nonneg (abs_nonneg x) (by omega)
        have h4 : t.1 * (|x| * (|y| - |x|)) ≤ t.2.2 * (|y| ^ 2 - 1) :=
          le_trans (mul_le_mul_of_nonneg_right hac h3)
            (mul_le_mul_of_nonneg_left h2 (lt_of_lt_of_le ha hac).le)
        linarith
      dsimp only [qeval]; nlinarith
    · have hx0' : x = 0 := abs_eq_zero.mp hx0
      subst hx0'
      have hc0 : 0 < t.2.2 := lt_of_lt_of_le ha hac
      have hy21 : 1 ≤ y ^ 2 := by rw [← hy2]; nlinarith
      dsimp only [qeval]; nlinarith

/-- Uniqueness of reduced forms and triviality of stabilizers (`M = ±I`) for prime `p > 3`. -/
private lemma reduced_qact_unique {p : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    {t t' : ℤ × ℤ × ℤ} (ht : IsRedForm p t) (ht' : IsRedForm p t')
    {M : ℤ × ℤ × ℤ × ℤ} (hM : IsSL2 M) (heq : qact t M = t') :
    t = t' ∧ (M = (1, 0, 0, 1) ∨ M = (-1, 0, 0, -1)) := by
  have h1nz : M.1 ≠ 0 ∨ M.2.2.1 ≠ 0 := by
    by_cases h0 : M.1 = 0
    · right; intro h2; dsimp [IsSL2] at hM; rw [h0, h2] at hM; norm_num at hM
    · exact Or.inl h0
  have ha_le : t.1 ≤ t'.1 := by
    rw [← heq]; exact reduced_min_le ht.1.1 ht.2.1 ht.2.2.1 h1nz
  have hMinv := isSL2_inv hM
  have heq' : qact t' (sl2Inv M) = t := by rw [← heq, qact_inv_cancel hM]
  have h1nz' : (sl2Inv M).1 ≠ 0 ∨ (sl2Inv M).2.2.1 ≠ 0 := by
    by_cases h0 : (sl2Inv M).1 = 0
    · right; intro h2; dsimp [IsSL2] at hMinv; rw [h0, h2] at hMinv; norm_num at hMinv
    · exact Or.inl h0
  have ha_ge : t'.1 ≤ t.1 := by
    rw [← heq']; exact reduced_min_le ht'.1.1 ht'.2.1 ht'.2.2.1 h1nz'
  have ha_eq : t.1 = t'.1 := le_antisymm ha_le ha_ge
  have hq1 : qeval t M.1 M.2.2.1 = t.1 := by
    have := congr_arg Prod.fst heq; dsimp only [qact] at this; linarith
  rcases reduced_eq_a_cases hp hp3 ht h1nz hq1 with ⟨hγ0, hα2⟩ | ⟨hac_eq, hα0, hγ2⟩
  · -- Case `M = (α, β, 0, α)` with `α = ±1`.
    have hαδ : M.1 * M.2.2.2 = 1 := by dsimp [IsSL2] at hM; rw [hγ0] at hM; linarith
    have hδ_eq : M.2.2.2 = M.1 := by
      rcases sq_eq_one_iff.mp hα2 with h1 | h1 <;> (rw [h1] at hαδ ⊢; linarith)
    have hb_rel : t'.2.1 = t.2.1 + 2 * t.1 * (M.1 * M.2.1) := by
      have := congr_arg (fun u => u.2.1) heq
      dsimp only [qact] at this
      rw [← this, hγ0, hδ_eq]
      linear_combination t.2.1 * hα2
    set k := M.1 * M.2.1
    have hba1 := abs_le.mp ht.2.1
    have hba2 := abs_le.mp ht'.2.1
    rw [← ha_eq, hb_rel] at hba2
    have ha_pos := ht.1.1
    have hk_bound : -1 ≤ k ∧ k ≤ 1 := by constructor <;> nlinarith
    have hk0 : k = 0 := by
      by_cases hk1 : k = 1
      · exfalso
        rw [hk1] at hb_rel hba2
        have hbt : t.2.1 = -t.1 := by linarith
        have := ht.2.2.2 (Or.inl (by rw [hbt, abs_neg, abs_of_pos ha_pos]))
        linarith
      · by_cases hkm1 : k = -1
        · exfalso
          rw [hkm1] at hb_rel hba2
          have hbt : t.2.1 = t.1 := by linarith
          have hbt' : t'.2.1 = -t.1 := by linarith
          have := ht'.2.2.2 (Or.inl (by rw [hbt', ← ha_eq, abs_neg, abs_of_pos ha_pos]))
          linarith
        · omega
    have hβ0 : M.2.1 = 0 := by
      have : M.1 ^ 2 * M.2.1 = 0 := by linear_combination M.1 * hk0
      rwa [hα2, one_mul] at this
    have hM_pm : M = (1, 0, 0, 1) ∨ M = (-1, 0, 0, -1) := by
      rcases M with ⟨α, β, γ, δ⟩
      dsimp only at hα2 hβ0 hγ0 hδ_eq
      rcases sq_eq_one_iff.mp hα2 with rfl | rfl
      · left; simp [hβ0, hγ0, hδ_eq]
      · right; simp [hβ0, hγ0, hδ_eq]
    refine ⟨?_, hM_pm⟩
    rw [← heq]
    rcases hM_pm with rfl | rfl <;> (rcases t with ⟨a, b, c⟩; ext <;> simp [qact, qeval])
  · -- Case `t.1 = t.2.2`, `M.1 = 0`, `M.2.2.1 = ±1`.
    have hβγ : -(M.2.1 * M.2.2.1) = 1 := by dsimp [IsSL2] at hM; rw [hα0] at hM; linarith
    have hβ_eq : M.2.1 = -M.2.2.1 := by
      rcases sq_eq_one_iff.mp hγ2 with h1 | h1 <;> (rw [h1] at hβγ ⊢; linarith)
    have hb_ge0 : 0 ≤ t.2.1 := ht.2.2.2 (Or.inr hac_eq)
    have hb_lt : t.2.1 < t.1 := by
      refine lt_of_le_of_ne (abs_le.mp ht.2.1).2 fun h => ?_
      exact reduced_not_all_eq hp hp3 ht ⟨by rw [abs_of_nonneg hb_ge0, h], hac_eq⟩
    have hc_eq : t'.2.2 = t.1 * (1 - M.2.2.1 * M.2.2.2 + M.2.2.2 ^ 2) +
        (t.1 - t.2.1) * (M.2.2.1 * M.2.2.2) := by
      have := congr_arg (fun u => u.2.2) heq
      dsimp only [qact, qeval] at this
      rw [← this, hβ_eq, ← hac_eq]
      have : (-M.2.2.1) ^ 2 = 1 := by rw [neg_sq, hγ2]
      rw [this]; ring
    have hb_rel : t'.2.1 = -t.2.1 + 2 * t.1 * (M.2.2.1 * M.2.2.2) := by
      have := congr_arg (fun u => u.2.1) heq
      dsimp only [qact] at this
      rw [← this, hα0, hβ_eq, ← hac_eq]
      linear_combination (-t.2.1) * (by linarith : M.2.2.1 ^ 2 - 1 = 0)
    set k := M.2.2.1 * M.2.2.2
    have hba2 := abs_le.mp ht'.2.1
    rw [← ha_eq, hb_rel] at hba2
    have ha_pos := ht.1.1
    have hk01 : k = 0 ∨ k = 1 := by
      have h1 : 2 * t.1 * k ≤ t.1 + t.2.1 := by linarith
      have h2 : -t.1 + t.2.1 ≤ 2 * t.1 * k := by linarith
      have hlt2 : k < 2 := by nlinarith
      have hgt1 : -1 < k := by nlinarith
      omega
    exfalso
    rcases hk01 with hk0 | hk1
    · have hδ0 : M.2.2.2 = 0 := by
        have : M.2.2.1 ^ 2 * M.2.2.2 = 0 := by linear_combination M.2.2.1 * hk0
        rwa [hγ2, one_mul] at this
      rw [hk0, mul_zero, add_zero] at hb_rel
      have hct' : t'.1 = t'.2.2 := by
        rw [← ha_eq, hc_eq]; dsimp only [k]; rw [hδ0]; ring
      have hb'_ge0 : 0 ≤ t'.2.1 := ht'.2.2.2 (Or.inr hct')
      have hb0 : t.2.1 = 0 := by linarith
      have hdisc := ht.1.2.2
      rw [hb0, ← hac_eq] at hdisc
      have h2dvd : 2 ∣ p := Int.natCast_dvd_natCast.mp ⟨2 * t.1 ^ 2, by push_cast; linarith⟩
      rcases hp.eq_one_or_self_of_dvd 2 h2dvd with h | h <;> omega
    · rw [hk1] at hb_rel hba2
      have : t.1 ≤ t.2.1 := by linarith
      linarith

/-! ### Representation numbers `R_p(m) = 2 * ∑_{d | m} (d / p)` -/

private noncomputable def repSet (t : ℤ × ℤ × ℤ) (m : ℕ) : Finset (ℤ × ℤ) :=
  (Icc (-(m : ℤ)) m ×ˢ Icc (-(m : ℤ)) m).filter (fun xy => qeval t xy.1 xy.2 = (m : ℤ))

private lemma mem_repSet_iff_reduced {p m : ℕ} (hp : 3 < p) (hm : 0 < m) {t : ℤ × ℤ × ℤ}
    (ht : IsRedForm p t) (xy : ℤ × ℤ) :
    xy ∈ repSet t m ↔ qeval t xy.1 xy.2 = (m : ℤ) := by
  simp only [repSet, mem_filter, mem_product, mem_Icc]
  refine ⟨fun h => h.2, fun heq => ⟨?_, heq⟩⟩
  rcases ht with ⟨⟨ha, hc, hdisc⟩, hba, hac, _⟩
  have h4a : 4 * t.1 * (m : ℤ) = (2 * t.1 * xy.1 + t.2.1 * xy.2) ^ 2 + (p : ℤ) * xy.2 ^ 2 := by
    rw [← heq]; dsimp only [qeval]; linear_combination -(xy.2 ^ 2) * hdisc
  have hb2 : t.2.1 ^ 2 ≤ t.1 ^ 2 := sq_le_sq.mpr (by rwa [abs_of_pos ha])
  have h3a2 : 3 * t.1 ^ 2 ≤ (p : ℤ) := by nlinarith
  have hy2 : xy.2 ^ 2 ≤ (m : ℤ) ^ 2 := by
    have hpy : (p : ℤ) * xy.2 ^ 2 ≤ 4 * t.1 * (m : ℤ) := by
      nlinarith [sq_nonneg (2 * t.1 * xy.1 + t.2.1 * xy.2)]
    have h3ay : 3 * t.1 * xy.2 ^ 2 ≤ 4 * (m : ℤ) := by
      have : 3 * t.1 ^ 2 * xy.2 ^ 2 ≤ 4 * t.1 * (m : ℤ) :=
        le_trans (mul_le_mul_of_nonneg_right h3a2 (sq_nonneg xy.2)) hpy
      nlinarith
    have h3y : 3 * xy.2 ^ 2 ≤ 4 * (m : ℤ) := by nlinarith [sq_nonneg xy.2]
    by_cases hm1 : m = 1
    · subst hm1; nlinarith
    · have : (2 : ℤ) ≤ (m : ℤ) := by omega
      nlinarith
  have hx2 : xy.1 ^ 2 ≤ (m : ℤ) ^ 2 := by
    have h2ax : (2 * t.1 * xy.1 + t.2.1 * xy.2) ^ 2 ≤ 4 * t.1 * (m : ℤ) := by
      nlinarith [sq_nonneg xy.2]
    have habs_xy : -(t.1 * |xy.1| * |xy.2|) ≤ t.2.1 * xy.1 * xy.2 := by
      have : |t.2.1 * xy.1 * xy.2| ≤ t.1 * |xy.1| * |xy.2| := by
        rw [abs_mul, abs_mul]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hba (abs_nonneg _))
          (abs_nonneg _)
      exact (abs_le.mp this).1
    have hlow : |xy.1| ^ 2 - |xy.1| * |xy.2| + |xy.2| ^ 2 ≤ (m : ℤ) := by
      have hx2' : |xy.1| ^ 2 = xy.1 ^ 2 := sq_abs _
      have hy2' : |xy.2| ^ 2 = xy.2 ^ 2 := sq_abs _
      have hcy : t.1 * |xy.2| ^ 2 ≤ t.2.2 * xy.2 ^ 2 := by
        rw [hy2']; exact mul_le_mul_of_nonneg_right hac (sq_nonneg _)
      dsimp only [qeval] at heq; nlinarith
    have h4x : 3 * |xy.1| ^ 2 ≤ 4 * (m : ℤ) := by
      nlinarith [sq_nonneg (|xy.1| - 2 * |xy.2|)]
    rw [← sq_abs]
    by_cases hm1 : m = 1
    · subst hm1; nlinarith
    · have : (2 : ℤ) ≤ (m : ℤ) := by omega
      nlinarith
  have hy_abs : |xy.2| ≤ (m : ℤ) := abs_le_of_sq_le_sq hy2 (Nat.cast_nonneg m)
  have hx_abs : |xy.1| ≤ (m : ℤ) := abs_le_of_sq_le_sq hx2 (Nat.cast_nonneg m)
  exact ⟨abs_le.mp hx_abs, abs_le.mp hy_abs⟩

/-- Primitive representations `qeval t x y = m` with `gcd(x, y) = 1` and canonical sign
(`0 < x` or `x = 0 ∧ 0 < y`), in exact bijection with `{b ∈ [0, 2m) : b^2 ≡ -p (mod 4m)}`. -/
private noncomputable def primRepSet (t : ℤ × ℤ × ℤ) (m : ℕ) : Finset (ℤ × ℤ) :=
  (repSet t m).filter (fun xy => Int.gcd xy.1 xy.2 = 1 ∧ (0 < xy.1 ∨ xy.1 = 0 ∧ 0 < xy.2))

private def rootCount (p m : ℕ) : ℕ :=
  ((Ico 0 (2 * m)).filter (fun b : ℕ => (4 * (m : ℤ)) ∣ (b : ℤ) ^ 2 + (p : ℤ))).card

private lemma sum_primRep_eq_rootCount {p m : ℕ} (hp : p.Prime) (hp3 : 3 < p) (hm : 0 < m) :
    ∑ t ∈ reducedForms p, (primRepSet t m).card = rootCount p m := by
  have hmZ : (0 : ℤ) < (m : ℤ) := Nat.cast_pos.mpr hm
  have h2mZ : (0 : ℤ) < 2 * (m : ℤ) := by linarith
  let complete : ℤ × ℤ → ℤ × ℤ × ℤ × ℤ := fun xy =>
    (xy.1, -Int.gcdB xy.1 xy.2, xy.2, Int.gcdA xy.1 xy.2)
  have hcomp_sl2 : ∀ xy : ℤ × ℤ, Int.gcd xy.1 xy.2 = 1 → IsSL2 (complete xy) := by
    intro xy hgcd
    have hbez := Int.gcd_eq_gcd_ab xy.1 xy.2
    rw [hgcd, Nat.cast_one] at hbez
    dsimp only [IsSL2, complete]
    linarith
  let fwd : (Σ _ : ℤ × ℤ × ℤ, ℤ × ℤ) → ℕ := fun s =>
    ((qact s.1 (complete s.2)).2.1 % (2 * (m : ℤ))).toNat
  rw [← card_sigma]
  dsimp only [rootCount]
  refine card_bij (fun s _ => fwd s) (fun s hs => ?_) (fun s1 hs1 s2 hs2 heq => ?_)
    (fun b hb => ?_)
  · rcases s with ⟨t, xy⟩
    simp only [mem_sigma, primRepSet, mem_filter] at hs
    rcases hs with ⟨ht_mem, hxy_rep, hgcd, _⟩
    have ht := (mem_reducedForms_iff hp3 t).mp ht_mem
    have hq : qeval t xy.1 xy.2 = (m : ℤ) :=
      (mem_repSet_iff_reduced hp3 hm ht xy).mp hxy_rep
    set t' := qact t (complete xy)
    have ht' : IsForm p t' := isForm_qact hp.pos ht.1 (hcomp_sl2 xy hgcd)
    have ht'1 : t'.1 = (m : ℤ) := hq
    set r := t'.2.1 % (2 * (m : ℤ))
    have hr0 : 0 ≤ r := Int.emod_nonneg _ h2mZ.ne'
    have hrlt : r < 2 * (m : ℤ) := Int.emod_lt_of_pos _ h2mZ
    have hrZ : ((r.toNat : ℕ) : ℤ) = r := Int.toNat_of_nonneg hr0
    have hrltN : r.toNat < 2 * m := by
      have : ((r.toNat : ℕ) : ℤ) < ((2 * m : ℕ) : ℤ) := by push_cast; linarith
      exact_mod_cast this
    simp only [mem_filter, mem_Ico, fwd]
    refine ⟨⟨Nat.zero_le _, hrltN⟩, ?_⟩
    change 4 * (m : ℤ) ∣ ((r.toNat : ℕ) : ℤ) ^ 2 + (p : ℤ)
    rw [hrZ]
    set q := t'.2.1 / (2 * (m : ℤ))
    have hbq : t'.2.1 = 2 * (m : ℤ) * q + r := (Int.mul_ediv_add_emod _ _).symm
    refine ⟨t'.2.2 - q * r - (m : ℤ) * q ^ 2, ?_⟩
    have hdisc := ht'.2.2
    rw [ht'1, hbq] at hdisc
    linarith
  · rcases s1 with ⟨t1, xy1⟩
    rcases s2 with ⟨t2, xy2⟩
    simp only [mem_sigma, primRepSet, mem_filter] at hs1 hs2
    rcases hs1 with ⟨ht1_m, hrep1, hgcd1, hsgn1⟩
    rcases hs2 with ⟨ht2_m, hrep2, hgcd2, hsgn2⟩
    have ht1 := (mem_reducedForms_iff hp3 t1).mp ht1_m
    have ht2 := (mem_reducedForms_iff hp3 t2).mp ht2_m
    have hq1 : qeval t1 xy1.1 xy1.2 = (m : ℤ) := (mem_repSet_iff_reduced hp3 hm ht1 xy1).mp hrep1
    have hq2 : qeval t2 xy2.1 xy2.2 = (m : ℤ) := (mem_repSet_iff_reduced hp3 hm ht2 xy2).mp hrep2
    set M1 := complete xy1
    set M2 := complete xy2
    have hM1 := hcomp_sl2 xy1 hgcd1
    have hM2 := hcomp_sl2 xy2 hgcd2
    have hdvd : 2 * (m : ℤ) ∣ (qact t2 M2).2.1 - (qact t1 M1).2.1 := by
      have h01 := Int.emod_nonneg (qact t1 M1).2.1 h2mZ.ne'
      have h02 := Int.emod_nonneg (qact t2 M2).2.1 h2mZ.ne'
      have heqZ : (((fwd ⟨t1, xy1⟩ : ℕ) : ℤ)) = (((fwd ⟨t2, xy2⟩ : ℕ) : ℤ)) :=
        congr_arg Nat.cast heq
      dsimp only [fwd] at heqZ
      rw [Int.toNat_of_nonneg h01, Int.toNat_of_nonneg h02] at heqZ
      refine ⟨(qact t2 M2).2.1 / (2 * (m : ℤ)) - (qact t1 M1).2.1 / (2 * (m : ℤ)), ?_⟩
      have d1 := Int.mul_ediv_add_emod (qact t1 M1).2.1 (2 * (m : ℤ))
      have d2 := Int.mul_ediv_add_emod (qact t2 M2).2.1 (2 * (m : ℤ))
      linarith
    rcases hdvd with ⟨k, hk⟩
    set T : ℤ × ℤ × ℤ × ℤ := (1, k, 0, 1)
    have hT : IsSL2 T := by dsimp [IsSL2, T]; ring
    have hform_eq : qact (qact t1 M1) T = qact t2 M2 := by
      have hf1 := isForm_qact hp.pos (isForm_qact hp.pos ht1.1 hM1) hT
      have hf2 := isForm_qact hp.pos ht2.1 hM2
      have ha : (qact (qact t1 M1) T).1 = (qact t2 M2).1 := by
        have h1 : (qact (qact t1 M1) T).1 = (qact t1 M1).1 := by dsimp [qact, qeval, T]; ring
        rw [h1]; exact hq1.trans hq2.symm
      have hb : (qact (qact t1 M1) T).2.1 = (qact t2 M2).2.1 := by
        have h1 : (qact (qact t1 M1) T).2.1 = (qact t1 M1).2.1 + 2 * (qact t1 M1).1 * k := by
          dsimp [qact, T]; ring
        have h1a : (qact t1 M1).1 = (m : ℤ) := hq1
        rw [h1, h1a]; linarith
      have hc : (qact (qact t1 M1) T).2.2 = (qact t2 M2).2.2 := by
        have hd1 := hf1.2.2
        have hd2 := hf2.2.2
        rw [ha, hb] at hd1
        have ha2 : (qact t2 M2).1 = (m : ℤ) := hq2
        rw [ha2] at hd1 hd2
        have : 4 * (m : ℤ) * ((qact (qact t1 M1) T).2.2 - (qact t2 M2).2.2) = 0 := by linarith
        exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (by positivity))
      exact Prod.ext ha (Prod.ext hb hc)
    set U := sl2Mul (sl2Mul M1 T) (sl2Inv M2)
    have hU : IsSL2 U := isSL2_mul (isSL2_mul hM1 hT) (isSL2_inv hM2)
    have hUt : qact t1 U = t2 := by
      dsimp only [U]
      rw [← qact_mul, ← qact_mul, hform_eq, qact_inv_cancel hM2]
    rcases reduced_qact_unique hp hp3 ht1 ht2 hU hUt with ⟨ht_eq, hU_pm⟩
    subst ht_eq
    have hUM : sl2Mul U M2 = sl2Mul M1 T := by
      set A := sl2Mul M1 T
      change sl2Mul (sl2Mul A (sl2Inv M2)) M2 = A
      dsimp only [sl2Mul, sl2Inv]
      dsimp only [IsSL2] at hM2
      refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
      · linear_combination A.1 * hM2
      · linear_combination A.2.1 * hM2
      · linear_combination A.2.2.1 * hM2
      · linear_combination A.2.2.2 * hM2
    have hcol : xy1.1 = (sl2Mul U M2).1 ∧ xy1.2 = (sl2Mul U M2).2.2.1 := by
      rw [hUM]; simp [sl2Mul, T, M1, complete]
    rcases hU_pm with hU1 | hUm1
    · rw [hU1] at hcol
      simp only [sl2Mul, one_mul, zero_mul, add_zero, zero_add, M2, complete] at hcol
      exact Sigma.ext rfl (heq_of_eq (Prod.ext hcol.1 hcol.2))
    · exfalso
      rw [hUm1] at hcol
      simp only [sl2Mul, neg_one_mul, zero_mul, add_zero, zero_add, M2, complete] at hcol
      rcases hsgn1 with hx1 | ⟨hx1, hy1⟩ <;> rcases hsgn2 with hx2 | ⟨hx2, hy2⟩ <;> linarith
  · simp only [mem_filter, mem_Ico] at hb
    rcases hb with ⟨⟨_, hblt⟩, c, hc⟩
    have hc_pos : 0 < c := by
      have : 0 < (b : ℤ) ^ 2 + (p : ℤ) := by positivity
      nlinarith
    set t0 : ℤ × ℤ × ℤ := ((m : ℤ), (b : ℤ), c)
    have ht0 : IsForm p t0 := ⟨hmZ, hc_pos, by dsimp [t0]; linarith⟩
    rcases exists_reduced_qact hp.pos t0.1.natAbs t0 ht0 rfl with ⟨M, hM, hred⟩
    set t := qact t0 M
    set N := sl2Inv M
    have hN := isSL2_inv hM
    have htN : qact t N = t0 := qact_inv_cancel hM
    have hgcdN : Int.gcd N.1 N.2.2.1 = 1 := by
      apply Int.isCoprime_iff_gcd_eq_one.mp
      exact ⟨N.2.2.2, -N.2.1, by dsimp [IsSL2] at hN; linarith⟩
    have hnz : N.1 ≠ 0 ∨ N.2.2.1 ≠ 0 := by
      by_cases h0 : N.1 = 0
      · right; intro h2; rw [h0, h2] at hgcdN; simp at hgcdN
      · exact Or.inl h0
    set sgn : ℤ := if 0 < N.1 ∨ N.1 = 0 ∧ 0 < N.2.2.1 then 1 else -1
    have hsgn2 : sgn ^ 2 = 1 := by dsimp [sgn]; split_ifs <;> norm_num
    set xy : ℤ × ℤ := (sgn * N.1, sgn * N.2.2.1)
    have hxy_sgn : 0 < xy.1 ∨ xy.1 = 0 ∧ 0 < xy.2 := by
      dsimp only [xy, sgn]
      split_ifs with hpos
      · simpa using hpos
      · simp only [neg_one_mul]
        by_cases h10 : N.1 = 0
        · right
          have h2nz : N.2.2.1 ≠ 0 := hnz.resolve_left (not_not.mpr h10)
          have h2lt : N.2.2.1 < 0 := by
            by_contra hge; exact hpos (Or.inr ⟨h10, lt_of_le_of_ne (not_lt.mp hge) h2nz.symm⟩)
          exact ⟨by simp [h10], by linarith⟩
        · left
          have h1lt : N.1 < 0 := by
            by_contra hge; exact hpos (Or.inl (lt_of_le_of_ne (not_lt.mp hge) (Ne.symm h10)))
          linarith
    have hxy_gcd : Int.gcd xy.1 xy.2 = 1 := by
      dsimp only [xy, sgn]; split_ifs <;> simpa using hgcdN
    have hxy_q : qeval t xy.1 xy.2 = (m : ℤ) := by
      have : qeval t xy.1 xy.2 = sgn ^ 2 * qeval t N.1 N.2.2.1 := by dsimp [qeval, xy]; ring
      rw [this, hsgn2, one_mul]
      exact congr_arg Prod.fst htN
    refine ⟨⟨t, xy⟩, ?_, ?_⟩
    · simp only [mem_sigma, primRepSet, mem_filter]
      exact ⟨(mem_reducedForms_iff hp3 t).mpr hred,
        (mem_repSet_iff_reduced hp3 hm hred xy).mpr hxy_q, hxy_gcd, hxy_sgn⟩
    · -- `(qact t (complete xy)).2.1 ≡ b (mod 2*m)`.
      set N' : ℤ × ℤ × ℤ × ℤ := (sgn * N.1, sgn * N.2.1, sgn * N.2.2.1, sgn * N.2.2.2)
      have hN' : IsSL2 N' := by
        dsimp only [IsSL2, N']
        calc sgn * N.1 * (sgn * N.2.2.2) - sgn * N.2.1 * (sgn * N.2.2.1)
            = sgn ^ 2 * (N.1 * N.2.2.2 - N.2.1 * N.2.2.1) := by ring
          _ = 1 := by rw [hsgn2, one_mul]; exact hN
      have htN' : qact t N' = t0 := by
        have hsame : qact t N' = qact t N := by
          refine Prod.ext ?_ (Prod.ext ?_ ?_)
          · calc (qact t N').1 = sgn ^ 2 * (qact t N).1 := by dsimp [qact, qeval, N']; ring
              _ = (qact t N).1 := by rw [hsgn2, one_mul]
          · calc (qact t N').2.1 = sgn ^ 2 * (qact t N).2.1 := by dsimp [qact, N']; ring
              _ = (qact t N).2.1 := by rw [hsgn2, one_mul]
          · calc (qact t N').2.2 = sgn ^ 2 * (qact t N).2.2 := by dsimp [qact, qeval, N']; ring
              _ = (qact t N).2.2 := by rw [hsgn2, one_mul]
        exact hsame.trans htN
      set C := complete xy
      have hC := hcomp_sl2 xy hxy_gcd
      set W := sl2Mul (sl2Inv N') C
      have hW1 : W.1 = 1 ∧ W.2.2.1 = 0 ∧ W.2.2.2 = 1 := by
        have h1 : W.1 = 1 := by
          dsimp only [W, sl2Mul, sl2Inv, N', C, complete, xy]
          dsimp only [IsSL2, N'] at hN'; linarith
        have h3 : W.2.2.1 = 0 := by
          dsimp only [W, sl2Mul, sl2Inv, N', C, complete, xy]; ring
        have hWsl := isSL2_mul (isSL2_inv hN') hC
        dsimp only [IsSL2] at hWsl
        rw [h1, h3] at hWsl
        exact ⟨h1, h3, by linarith⟩
      have hrel : qact t C = qact t0 W := by
        have hNW : sl2Mul N' W = C := by
          change sl2Mul N' (sl2Mul (sl2Inv N') C) = C
          dsimp only [sl2Mul, sl2Inv]
          dsimp only [IsSL2] at hN'
          refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
          · linear_combination C.1 * hN'
          · linear_combination C.2.1 * hN'
          · linear_combination C.2.2.1 * hN'
          · linear_combination C.2.2.2 * hN'
        exact (congr_arg (qact t) hNW.symm).trans ((qact_mul t N' W).symm.trans
          (congr_arg (fun u => qact u W) htN'))
      have hb_mod : (qact t C).2.1 % (2 * (m : ℤ)) = (b : ℤ) := by
        have hbW : (qact t0 W).2.1 = (b : ℤ) + (2 * (m : ℤ)) * W.2.1 := by
          dsimp only [qact, t0]
          rw [hW1.1, hW1.2.1, hW1.2.2]; ring
        rw [hrel, hbW, Int.add_mul_emod_self_left,
          Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hblt)]
      dsimp only [fwd]
      rw [hb_mod]; omega

/-- Decomposing representations by `g = gcd(x, y)` gives `2 * ∑_{g^2 | m} rootCount p (m/g^2)`. -/
private lemma sum_repSet_eq_two_mul_sum_sq {p m : ℕ} (hp : p.Prime) (hp3 : 3 < p) (hm : 0 < m) :
    ∑ t ∈ reducedForms p, (repSet t m).card =
      2 * ∑ g ∈ (Icc 1 m).filter (fun g => g ^ 2 ∣ m), rootCount p (m / g ^ 2) := by
  have hper_form : ∀ t ∈ reducedForms p, (repSet t m).card =
      2 * ∑ g ∈ (Icc 1 m).filter (fun g => g ^ 2 ∣ m), (primRepSet t (m / g ^ 2)).card := by
    intro t ht_mem
    have ht := (mem_reducedForms_iff hp3 t).mp ht_mem
    set Gs := (Icc 1 m).filter (fun g => g ^ 2 ∣ m)
    have h2 : 2 * ∑ g ∈ Gs, (primRepSet t (m / g ^ 2)).card =
        (Finset.univ (α := Bool) ×ˢ Gs.sigma (fun g => primRepSet t (m / g ^ 2))).card := by
      rw [card_product, card_sigma]
      have hb : (Finset.univ (α := Bool)).card = 2 := by simp
      rw [hb]
    rw [h2]
    symm
    refine card_bij
      (fun u _ =>
        let s : ℤ := if u.1 then 1 else -1
        (s * (u.2.1 : ℤ) * u.2.2.1, s * (u.2.1 : ℤ) * u.2.2.2))
      (fun u hu => ?_) (fun u1 hu1 u2 hu2 heq => ?_) (fun xy hxy => ?_)
    · rcases u with ⟨fl, g, x0, y0⟩
      simp only [mem_product, mem_univ, true_and, mem_sigma, Gs, mem_filter, mem_Icc,
        primRepSet] at hu
      rcases hu with ⟨⟨⟨hg1, _⟩, hgdvd⟩, hrep0, _, _⟩
      have hm0 : 0 < m / g ^ 2 := Nat.div_pos (Nat.le_of_dvd hm hgdvd) (by positivity)
      have hq0 := (mem_repSet_iff_reduced hp3 hm0 ht (x0, y0)).mp hrep0
      rw [mem_repSet_iff_reduced hp3 hm ht]
      set s : ℤ := if fl then 1 else -1
      have hs2 : s ^ 2 = 1 := by cases fl <;> norm_num [s]
      have hsc : qeval t (s * (g : ℤ) * x0) (s * (g : ℤ) * y0) =
          s ^ 2 * (g : ℤ) ^ 2 * qeval t x0 y0 := by dsimp [qeval]; ring
      rw [hsc, hs2, one_mul, hq0]
      exact_mod_cast Nat.mul_div_cancel' hgdvd
    · rcases u1 with ⟨fl1, g1, x1, y1⟩
      rcases u2 with ⟨fl2, g2, x2, y2⟩
      simp only [mem_product, mem_univ, true_and, mem_sigma, Gs, mem_filter, mem_Icc,
        primRepSet] at hu1 hu2
      rcases hu1 with ⟨⟨⟨hg1, _⟩, _⟩, _, hgcd1, hsgn1⟩
      rcases hu2 with ⟨⟨⟨hg2, _⟩, _⟩, _, hgcd2, hsgn2⟩
      simp only [Prod.mk.injEq] at heq
      set s1 : ℤ := if fl1 then 1 else -1
      set s2 : ℤ := if fl2 then 1 else -1
      have hgcd_eq : g1 = g2 := by
        have h1 : Int.gcd (s1 * (g1 : ℤ) * x1) (s1 * (g1 : ℤ) * y1) = g1 := by
          rw [Int.gcd_mul_left, hgcd1, mul_one]
          cases fl1 <;> simp [s1]
        have h2 : Int.gcd (s2 * (g2 : ℤ) * x2) (s2 * (g2 : ℤ) * y2) = g2 := by
          rw [Int.gcd_mul_left, hgcd2, mul_one]
          cases fl2 <;> simp [s2]
        rw [← h1, heq.1, heq.2, h2]
      subst hgcd_eq
      have hgZ : (g1 : ℤ) ≠ 0 := by positivity
      have hx_eq : s1 * x1 = s2 * x2 :=
        mul_left_cancel₀ hgZ (by linear_combination heq.1)
      have hy_eq : s1 * y1 = s2 * y2 :=
        mul_left_cancel₀ hgZ (by linear_combination heq.2)
      have hfl : fl1 = fl2 := by
        by_contra hne
        have hs_neg : s2 = -s1 := by cases fl1 <;> cases fl2 <;> simp_all [s1, s2]
        rw [hs_neg] at hx_eq hy_eq
        have hs1_ne : s1 ≠ 0 := by cases fl1 <;> simp [s1]
        have hx' : x1 = -x2 := mul_left_cancel₀ hs1_ne (by linarith)
        have hy' : y1 = -y2 := mul_left_cancel₀ hs1_ne (by linarith)
        rcases hsgn1 with h1 | ⟨h1, h2⟩ <;> rcases hsgn2 with h3 | ⟨h3, h4⟩ <;> linarith
      subst hfl
      have hs1_ne : s1 ≠ 0 := by cases fl1 <;> simp [s1]
      have hx' : x1 = x2 := mul_left_cancel₀ hs1_ne hx_eq
      have hy' : y1 = y2 := mul_left_cancel₀ hs1_ne hy_eq
      subst hx'; subst hy'; rfl
    · have hq := (mem_repSet_iff_reduced hp3 hm ht xy).mp hxy
      set g := Int.gcd xy.1 xy.2
      have hg_pos : 0 < g := by
        apply Nat.pos_of_ne_zero; intro h0
        have hx0 : xy.1 = 0 := Int.gcd_eq_zero_iff.mp h0 |>.1
        have hy0 : xy.2 = 0 := Int.gcd_eq_zero_iff.mp h0 |>.2
        rw [hx0, hy0] at hq; simp [qeval] at hq; omega
      set x' := xy.1 / (g : ℤ)
      set y' := xy.2 / (g : ℤ)
      have hx_eq : xy.1 = (g : ℤ) * x' := (Int.mul_ediv_cancel' (Int.gcd_dvd_left _ _)).symm
      have hy_eq : xy.2 = (g : ℤ) * y' := (Int.mul_ediv_cancel' (Int.gcd_dvd_right _ _)).symm
      have hgcd' : Int.gcd x' y' = 1 := by
        have := Int.gcd_mul_left (g : ℤ) x' y'
        rw [← hx_eq, ← hy_eq, Int.natAbs_natCast] at this
        change g = g * Int.gcd x' y' at this
        nlinarith
      have hq_sc : (g : ℤ) ^ 2 * qeval t x' y' = (m : ℤ) := by
        rw [← hq, hx_eq, hy_eq]; dsimp [qeval]; ring
      have hnz' : x' ≠ 0 ∨ y' ≠ 0 := by
        by_cases hx0 : x' = 0
        · right; intro hy0; rw [hx0, hy0] at hgcd'; simp at hgcd'
        · exact Or.inl hx0
      have hq'_pos : 0 < qeval t x' y' := qeval_pos hp.pos ht.1 hnz'
      have hgdvd : g ^ 2 ∣ m :=
        Int.natCast_dvd_natCast.mp ⟨qeval t x' y', by push_cast; linarith⟩
      have hgle : g ≤ m := le_trans (by nlinarith) (Nat.le_of_dvd hm hgdvd)
      set fl : Bool := if 0 < x' ∨ x' = 0 ∧ 0 < y' then true else false
      set s : ℤ := if fl then 1 else -1
      have hs2 : s ^ 2 = 1 := by cases fl <;> norm_num [s]
      set x0 := s * x'
      set y0 := s * y'
      have hsgn0 : 0 < x0 ∨ x0 = 0 ∧ 0 < y0 := by
        by_cases hpos : 0 < x' ∨ x' = 0 ∧ 0 < y'
        · have hs1 : s = 1 := by simp [s, fl, hpos]
          simpa [x0, y0, hs1] using hpos
        · have hsm1 : s = -1 := by simp [s, fl, hpos]
          simp only [x0, y0, hsm1, neg_one_mul]
          by_cases h10 : x' = 0
          · right
            have h2nz : y' ≠ 0 := hnz'.resolve_left (not_not.mpr h10)
            have h2lt : y' < 0 := by
              by_contra hge; exact hpos (Or.inr ⟨h10, lt_of_le_of_ne (not_lt.mp hge) h2nz.symm⟩)
            exact ⟨by simp [h10], by linarith⟩
          · left
            have h1lt : x' < 0 := by
              by_contra hge; exact hpos (Or.inl (lt_of_le_of_ne (not_lt.mp hge) (Ne.symm h10)))
            linarith
      have hgcd0 : Int.gcd x0 y0 = 1 := by
        by_cases hfl : fl = true
        · have hs1 : s = 1 := by simp [s, hfl]
          simpa [x0, y0, hs1] using hgcd'
        · have hsm1 : s = -1 := by simp [s, hfl]
          simpa [x0, y0, hsm1] using hgcd'
      have hq0 : qeval t x0 y0 = ((m / g ^ 2 : ℕ) : ℤ) := by
        have h1 : qeval t x0 y0 = s ^ 2 * qeval t x' y' := by dsimp [qeval, x0, y0]; ring
        rw [h1, hs2, one_mul]
        have h2 : (g : ℤ) ^ 2 * ((m / g ^ 2 : ℕ) : ℤ) = (m : ℤ) := by
          exact_mod_cast Nat.mul_div_cancel' hgdvd
        exact mul_left_cancel₀ (pow_ne_zero 2 (by positivity : (g : ℤ) ≠ 0)) (hq_sc.trans h2.symm)
      have hm0 : 0 < m / g ^ 2 := Nat.div_pos (Nat.le_of_dvd hm hgdvd) (by positivity)
      refine ⟨(fl, ⟨g, (x0, y0)⟩), ?_, ?_⟩
      · simp only [mem_product, mem_univ, true_and, mem_sigma, Gs, mem_filter, mem_Icc,
          primRepSet]
        exact ⟨⟨⟨hg_pos, hgle⟩, hgdvd⟩, (mem_repSet_iff_reduced hp3 hm0 ht _).mpr hq0,
          hgcd0, hsgn0⟩
      · dsimp only [x0, y0]
        have hx1 : s * (g : ℤ) * (s * x') = (g : ℤ) * x' := by
          calc s * (g : ℤ) * (s * x') = s ^ 2 * ((g : ℤ) * x') := by ring
            _ = (g : ℤ) * x' := by rw [hs2, one_mul]
        have hy1 : s * (g : ℤ) * (s * y') = (g : ℤ) * y' := by
          calc s * (g : ℤ) * (s * y') = s ^ 2 * ((g : ℤ) * y') := by ring
            _ = (g : ℤ) * y' := by rw [hs2, one_mul]
        exact Prod.ext (hx1.trans hx_eq.symm) (hy1.trans hy_eq.symm)
  rw [sum_congr rfl hper_form, ← mul_sum, sum_comm]
  congr 1
  refine sum_congr rfl fun g hg => ?_
  simp only [mem_filter, mem_Icc] at hg
  have hg_pos : 0 < g := hg.1.1
  have hm0 : 0 < m / g ^ 2 := Nat.div_pos (Nat.le_of_dvd hm hg.2) (pow_pos hg_pos 2)
  exact sum_primRep_eq_rootCount hp hp3 hm0

/-- Multiplicativity of `rootCount p` on coprime positive integers (by CRT). -/
private lemma rootCount_mul_coprime {p m1 m2 : ℕ} (hp3 : p % 4 = 3) (hm1 : 0 < m1)
    (hm2 : 0 < m2) (hcop : Nat.Coprime m1 m2) :
    rootCount p (m1 * m2) = rootCount p m1 * rootCount p m2 := by
  have hodd_count : ∀ m : ℕ, 0 < m → rootCount p m =
      ((Ico 0 m).filter fun u : ℕ =>
        (m : ℤ) ∣ (u : ℤ) ^ 2 + (u : ℤ) + ((p + 1) / 4 : ℕ)).card := by
    intro m hm
    dsimp only [rootCount]
    symm
    refine card_bij (fun u _ => 2 * u + 1) (fun u hu => ?_) (fun u1 _ u2 _ h => by omega)
      (fun b hb => ?_)
    · simp only [mem_filter, mem_Ico] at hu ⊢
      rcases hu with ⟨⟨_, hult⟩, k, hk⟩
      refine ⟨⟨by omega, by omega⟩, k, ?_⟩
      have hp4 : (p : ℤ) = 4 * (((p + 1) / 4 : ℕ) : ℤ) - 1 := by omega
      push_cast; linarith
    · simp only [mem_filter, mem_Ico] at hb
      rcases hb with ⟨⟨_, hblt⟩, k, hk⟩
      have hb_odd : b % 2 = 1 := by
        by_contra hev
        have hbZ : (b : ℤ) = 2 * ((b / 2 : ℕ) : ℤ) := by omega
        have hsqb : (b : ℤ) ^ 2 = 4 * ((b / 2 : ℕ) : ℤ) ^ 2 := by rw [hbZ]; ring
        have h4 : (p : ℤ) = 4 * ((m : ℤ) * k - ((b / 2 : ℕ) : ℤ) ^ 2) := by
          linear_combination hk - hsqb
        omega
      refine ⟨b / 2, ?_, by omega⟩
      simp only [mem_filter, mem_Ico]
      refine ⟨⟨Nat.zero_le _, by omega⟩, k, ?_⟩
      have hbZ : (b : ℤ) = 2 * ((b / 2 : ℕ) : ℤ) + 1 := by omega
      have hp4 : (p : ℤ) = 4 * (((p + 1) / 4 : ℕ) : ℤ) - 1 := by omega
      rw [hbZ, hp4] at hk
      linarith
  rw [hodd_count _ (mul_pos hm1 hm2), hodd_count _ hm1, hodd_count _ hm2, ← card_product]
  set c : ℤ := (((p + 1) / 4 : ℕ) : ℤ)
  refine card_bij (fun u _ => (u % m1, u % m2)) (fun u hu => ?_) (fun u1 hu1 u2 hu2 heq => ?_)
    (fun uv huv => ?_)
  · simp only [mem_filter, mem_Ico, mem_product] at hu ⊢
    rcases hu with ⟨_, hd⟩
    have hd1 : (m1 : ℤ) ∣ (u : ℤ) ^ 2 + (u : ℤ) + c := dvd_trans ⟨m2, by push_cast; ring⟩ hd
    have hd2 : (m2 : ℤ) ∣ (u : ℤ) ^ 2 + (u : ℤ) + c := dvd_trans ⟨m1, by push_cast; ring⟩ hd
    have hrem : ∀ (m : ℕ), (m : ℤ) ∣ (u : ℤ) ^ 2 + (u : ℤ) + c →
        (m : ℤ) ∣ ((u % m : ℕ) : ℤ) ^ 2 + ((u % m : ℕ) : ℤ) + c := by
      intro m hdm
      rcases hdm with ⟨k, hk⟩
      set q : ℤ := ((u / m : ℕ) : ℤ)
      set r : ℤ := ((u % m : ℕ) : ℤ)
      have huqr : (u : ℤ) = (m : ℤ) * q + r := by
        dsimp only [q, r]; exact_mod_cast (Nat.div_add_mod u m).symm
      refine ⟨k - (m : ℤ) * q ^ 2 - 2 * q * r - q, ?_⟩
      rw [huqr] at hk; linarith
    exact ⟨⟨⟨Nat.zero_le _, Nat.mod_lt u hm1⟩, hrem m1 hd1⟩,
      ⟨Nat.zero_le _, Nat.mod_lt u hm2⟩, hrem m2 hd2⟩
  · simp only [mem_filter, mem_Ico, Prod.mk.injEq] at hu1 hu2 heq
    have hd1 : (m1 : ℤ) ∣ (u1 : ℤ) - (u2 : ℤ) := by
      refine ⟨((u1 / m1 : ℕ) : ℤ) - ((u2 / m1 : ℕ) : ℤ), ?_⟩
      have e1 : (u1 : ℤ) = (m1 : ℤ) * ((u1 / m1 : ℕ) : ℤ) + ((u1 % m1 : ℕ) : ℤ) := by
        exact_mod_cast (Nat.div_add_mod u1 m1).symm
      have e2 : (u2 : ℤ) = (m1 : ℤ) * ((u2 / m1 : ℕ) : ℤ) + ((u2 % m1 : ℕ) : ℤ) := by
        exact_mod_cast (Nat.div_add_mod u2 m1).symm
      rw [heq.1] at e1; linarith
    have hd2 : (m2 : ℤ) ∣ (u1 : ℤ) - (u2 : ℤ) := by
      refine ⟨((u1 / m2 : ℕ) : ℤ) - ((u2 / m2 : ℕ) : ℤ), ?_⟩
      have e1 : (u1 : ℤ) = (m2 : ℤ) * ((u1 / m2 : ℕ) : ℤ) + ((u1 % m2 : ℕ) : ℤ) := by
        exact_mod_cast (Nat.div_add_mod u1 m2).symm
      have e2 : (u2 : ℤ) = (m2 : ℤ) * ((u2 / m2 : ℕ) : ℤ) + ((u2 % m2 : ℕ) : ℤ) := by
        exact_mod_cast (Nat.div_add_mod u2 m2).symm
      rw [heq.2] at e1; linarith
    have hd12 : ((m1 * m2 : ℕ) : ℤ) ∣ (u1 : ℤ) - (u2 : ℤ) := by
      rw [Nat.cast_mul]
      exact (Nat.isCoprime_iff_coprime.mpr hcop).mul_dvd hd1 hd2
    rcases hd12 with ⟨k, hk⟩
    have hk0 : k = 0 := by
      have : (u1 : ℤ) < ((m1 * m2 : ℕ) : ℤ) := by exact_mod_cast hu1.1.2
      have : (u2 : ℤ) < ((m1 * m2 : ℕ) : ℤ) := by exact_mod_cast hu2.1.2
      nlinarith
    rw [hk0, mul_zero] at hk; omega
  · rcases uv with ⟨u1, u2⟩
    simp only [mem_product, mem_filter, mem_Ico] at huv
    rcases huv with ⟨⟨⟨_, hu1⟩, hd1⟩, ⟨_, hu2⟩, hd2⟩
    rcases Nat.chineseRemainder hcop u1 u2 with ⟨u0, hu01, hu02⟩
    set u := u0 % (m1 * m2)
    have hum1 : u % m1 = u1 := by
      dsimp only [u]; rw [Nat.mod_mul_right_mod, hu01, Nat.mod_eq_of_lt hu1]
    have hum2 : u % m2 = u2 := by
      dsimp only [u]; rw [Nat.mod_mul_left_mod, hu02, Nat.mod_eq_of_lt hu2]
    refine ⟨u, ?_, Prod.ext hum1 hum2⟩
    simp only [mem_filter, mem_Ico]
    refine ⟨⟨Nat.zero_le _, Nat.mod_lt _ (mul_pos hm1 hm2)⟩, ?_⟩
    have hlift : ∀ (m r : ℕ), u % m = r → (m : ℤ) ∣ (r : ℤ) ^ 2 + (r : ℤ) + c →
        (m : ℤ) ∣ (u : ℤ) ^ 2 + (u : ℤ) + c := by
      intro m r hmr hdr
      rcases hdr with ⟨k, hk⟩
      set q : ℤ := ((u / m : ℕ) : ℤ)
      have huqr : (u : ℤ) = (m : ℤ) * q + (r : ℤ) := by
        dsimp only [q]; rw [← hmr]; exact_mod_cast (Nat.div_add_mod u m).symm
      refine ⟨k + (m : ℤ) * q ^ 2 + 2 * q * (r : ℤ) + q, ?_⟩
      rw [huqr]; linarith
    rw [Nat.cast_mul]
    exact (Nat.isCoprime_iff_coprime.mpr hcop).mul_dvd (hlift m1 u1 hum1 hd1)
      (hlift m2 u2 hum2 hd2)

/-- Hensel lifting for `u^2 + u + c ≡ 0 (mod q^j)` when `q ≠ p` (including `q = 2`!). -/
private lemma rootCount_prime_pow {p q j : ℕ} (hp : p.Prime) (hp3 : p % 4 = 3)
    (hq : q.Prime) (hj : 1 ≤ j) :
    rootCount p (q ^ j) =
      if q = p then (if j = 1 then 1 else 0) else (1 + jacobiSym (q : ℤ) p).toNat := by
  set c : ℤ := (((p + 1) / 4 : ℕ) : ℤ)
  have hp4 : 4 * c - 1 = (p : ℤ) := by omega
  have hodd_count : ∀ m : ℕ, 0 < m → rootCount p m =
      ((Ico 0 m).filter (fun u : ℕ => (m : ℤ) ∣ (u : ℤ) ^ 2 + (u : ℤ) + c)).card := by
    intro m hm
    dsimp only [rootCount]
    symm
    refine card_bij (fun u _ => 2 * u + 1) (fun u hu => ?_) (fun _ _ _ _ h => by omega)
      (fun b hb => ?_)
    · simp only [mem_filter, mem_Ico] at hu ⊢
      rcases hu with ⟨⟨_, hult⟩, k, hk⟩
      exact ⟨⟨by omega, by omega⟩, k, by push_cast; linarith⟩
    · simp only [mem_filter, mem_Ico] at hb
      rcases hb with ⟨⟨_, hblt⟩, k, hk⟩
      have hbo : b % 2 = 1 := by
        by_contra hev
        have hbZ : (b : ℤ) = 2 * ((b / 2 : ℕ) : ℤ) := by omega
        have hsqb : (b : ℤ) ^ 2 = 4 * ((b / 2 : ℕ) : ℤ) ^ 2 := by rw [hbZ]; ring
        have h4 : (p : ℤ) = 4 * ((m : ℤ) * k - ((b / 2 : ℕ) : ℤ) ^ 2) := by
          linear_combination hk - hsqb
        omega
      refine ⟨b / 2, ?_, by omega⟩
      simp only [mem_filter, mem_Ico]
      have hbZ : (b : ℤ) = 2 * ((b / 2 : ℕ) : ℤ) + 1 := by omega
      rw [hbZ] at hk
      exact ⟨⟨Nat.zero_le _, by omega⟩, k, by linarith⟩
  by_cases hqp : q = p
  · rw [hqp, if_pos rfl]
    by_cases hj1 : j = 1
    · subst hj1
      rw [if_pos rfl, pow_one, hodd_count p hp.pos]
      have huniq : (Ico 0 p).filter (fun u : ℕ => (p : ℤ) ∣ (u : ℤ) ^ 2 + (u : ℤ) + c) =
          {(p - 1) / 2} := by
        ext u
        simp only [mem_filter, mem_Ico, mem_singleton]
        constructor
        · rintro ⟨⟨_, hup⟩, k, hk⟩
          have h4 : (p : ℤ) ∣ (2 * (u : ℤ) + 1) ^ 2 := ⟨4 * k - 1, by linarith⟩
          have hd : p ∣ 2 * u + 1 := by
            have := hp.dvd_of_dvd_pow (n := 2) (Int.natCast_dvd_natCast.mp (by exact_mod_cast h4))
            exact this
          have : 2 * u + 1 = p := by
            rcases hd with ⟨r, hr⟩
            have : r = 1 := by nlinarith
            rw [this, mul_one] at hr; exact hr
          omega
        · rintro rfl
          refine ⟨⟨Nat.zero_le _, by omega⟩, ?_⟩
          have hu : 2 * (((p - 1) / 2 : ℕ) : ℤ) + 1 = (p : ℤ) := by omega
          have h4 : 4 * ((((p - 1) / 2 : ℕ) : ℤ) ^ 2 + ((p - 1) / 2 : ℕ) + c) =
              (p : ℤ) * ((p : ℤ) + 1) := by nlinarith
          have hcp : IsCoprime (p : ℤ) 4 := by
            have h2 : IsCoprime (p : ℤ) 2 :=
              Nat.isCoprime_iff_coprime.mpr (hp.coprime_iff_not_dvd.mpr fun hd => by
                have := Nat.le_of_dvd (Nat.succ_pos 1) hd; omega)
            rw [show (4 : ℤ) = 2 * 2 by norm_num]
            exact h2.mul_right h2
          exact hcp.dvd_of_dvd_mul_left ⟨(p : ℤ) + 1, by linarith⟩
      rw [huniq, card_singleton]
    · rw [if_neg hj1, hodd_count _ (pow_pos hp.pos j), card_eq_zero, filter_eq_empty_iff]
      intro u _ ⟨k, hk⟩
      have hge2 : 2 ≤ j := by omega
      have hp2_dvd : (p : ℤ) ^ 2 ∣ 4 * ((u : ℤ) ^ 2 + (u : ℤ) + c) :=
        dvd_mul_of_dvd_right
          (dvd_trans (pow_dvd_pow (p : ℤ) hge2) ⟨k, by push_cast at hk; exact hk⟩) 4
      have hsq : 4 * ((u : ℤ) ^ 2 + (u : ℤ) + c) = (2 * (u : ℤ) + 1) ^ 2 + (p : ℤ) := by
        have h1 : 4 * ((u : ℤ) ^ 2 + (u : ℤ) + c) - (2 * (u : ℤ) + 1) ^ 2 = 4 * c - 1 := by ring
        linarith
      rw [hsq] at hp2_dvd
      have hpdvd : (p : ℤ) ∣ (2 * (u : ℤ) + 1) ^ 2 := by
        have : (p : ℤ) ∣ (2 * (u : ℤ) + 1) ^ 2 + (p : ℤ) :=
          dvd_trans (dvd_pow_self _ two_ne_zero) hp2_dvd
        exact (dvd_add_left (dvd_refl _)).mp this
      have hp1 : p ∣ 2 * u + 1 :=
        hp.dvd_of_dvd_pow (n := 2) (Int.natCast_dvd_natCast.mp (by exact_mod_cast hpdvd))
      have hp2_sq : (p : ℤ) ^ 2 ∣ (2 * (u : ℤ) + 1) ^ 2 :=
        pow_dvd_pow_of_dvd (by exact_mod_cast hp1) 2
      have hp2_p : (p : ℤ) ^ 2 ∣ (p : ℤ) := (dvd_add_right hp2_sq).mp hp2_dvd
      have hle_p : p * p ≤ p := by
        have hdN : p ^ 2 ∣ p := Int.natCast_dvd_natCast.mp (by exact_mod_cast hp2_p)
        simpa [sq] using Nat.le_of_dvd hp.pos hdN
      nlinarith [hp.two_le]
  · rw [if_neg hqp]
    have hstep : ∀ m ≥ 1,
        ((Ico 0 (q ^ (m + 1))).filter (fun u : ℕ => ((q ^ (m + 1) : ℕ) : ℤ) ∣
          (u : ℤ) ^ 2 + (u : ℤ) + c)).card =
        ((Ico 0 (q ^ m)).filter (fun u : ℕ => ((q ^ m : ℕ) : ℤ) ∣
          (u : ℤ) ^ 2 + (u : ℤ) + c)).card := by
      intro m hm1
      have hderiv : ∀ u : ℕ, ((q ^ m : ℕ) : ℤ) ∣ (u : ℤ) ^ 2 + (u : ℤ) + c →
          ¬ (q : ℤ) ∣ 2 * (u : ℤ) + 1 := by
        intro u hdu hd2
        by_cases hq2 : q = 2
        · subst hq2; omega
        · have hqd : (q : ℤ) ∣ 4 * ((u : ℤ) ^ 2 + (u : ℤ) + c) :=
            dvd_mul_of_dvd_right (dvd_trans (by push_cast; exact dvd_pow_self _ (by omega)) hdu) 4
          have hsq : 4 * ((u : ℤ) ^ 2 + (u : ℤ) + c) = (2 * (u : ℤ) + 1) ^ 2 + (p : ℤ) := by
            have h1 : 4 * ((u : ℤ) ^ 2 + (u : ℤ) + c) - (2 * (u : ℤ) + 1) ^ 2 = 4 * c - 1 := by
              ring
            linarith
          rw [hsq] at hqd
          have hqp' : (q : ℤ) ∣ (p : ℤ) :=
            (dvd_add_right (dvd_trans hd2 (dvd_pow_self _ two_ne_zero))).mp hqd
          rcases hp.eq_one_or_self_of_dvd q (Int.natCast_dvd_natCast.mp hqp') with h | h
          · exact hq.ne_one h
          · exact hqp h
      refine card_bij (fun u _ => u % q ^ m) (fun u hu => ?_) (fun u1 hu1 u2 hu2 heq => ?_)
        (fun u0 hu0 => ?_)
      · simp only [mem_filter, mem_Ico] at hu ⊢
        rcases hu with ⟨_, hd⟩
        have hdm : ((q ^ m : ℕ) : ℤ) ∣ (u : ℤ) ^ 2 + (u : ℤ) + c :=
          dvd_trans (by push_cast; exact pow_dvd_pow _ (Nat.le_succ m)) hd
        rcases hdm with ⟨k, hk⟩
        set s : ℤ := ((u / q ^ m : ℕ) : ℤ)
        set r : ℤ := ((u % q ^ m : ℕ) : ℤ)
        have hur : (u : ℤ) = ((q ^ m : ℕ) : ℤ) * s + r := by
          dsimp only [s, r]; exact_mod_cast (Nat.div_add_mod u (q ^ m)).symm
        exact ⟨⟨Nat.zero_le _, Nat.mod_lt u (pow_pos hq.pos m)⟩,
          k - ((q ^ m : ℕ) : ℤ) * s ^ 2 - 2 * s * r - s, by rw [hur] at hk; linarith⟩
      · simp only [mem_filter, mem_Ico] at hu1 hu2
        set r := u1 % q ^ m
        set t1 := u1 / q ^ m
        set t2 := u2 / q ^ m
        have h1 : (u1 : ℤ) = (r : ℤ) + (t1 : ℤ) * (q : ℤ) ^ m := by
          have e : (u1 : ℤ) = ((q ^ m : ℕ) : ℤ) * (t1 : ℤ) + (r : ℤ) := by
            dsimp only [r, t1]; exact_mod_cast (Nat.div_add_mod u1 (q ^ m)).symm
          push_cast at e; linarith
        have h2 : (u2 : ℤ) = (r : ℤ) + (t2 : ℤ) * (q : ℤ) ^ m := by
          have e : (u2 : ℤ) = ((q ^ m : ℕ) : ℤ) * (t2 : ℤ) + ((u2 % q ^ m : ℕ) : ℤ) := by
            dsimp only [t2]; exact_mod_cast (Nat.div_add_mod u2 (q ^ m)).symm
          rw [← heq] at e; push_cast at e; linarith
        have hsub : (q : ℤ) ^ (m + 1) ∣ ((u1 : ℤ) ^ 2 + (u1 : ℤ) + c) -
            ((u2 : ℤ) ^ 2 + (u2 : ℤ) + c) := by
          have hd1 : (q : ℤ) ^ (m + 1) ∣ (u1 : ℤ) ^ 2 + (u1 : ℤ) + c := by simpa using hu1.2
          have hd2 : (q : ℤ) ^ (m + 1) ∣ (u2 : ℤ) ^ 2 + (u2 : ℤ) + c := by simpa using hu2.2
          exact dvd_sub hd1 hd2
        have hfac : ((u1 : ℤ) ^ 2 + (u1 : ℤ) + c) - ((u2 : ℤ) ^ 2 + (u2 : ℤ) + c) =
            (q : ℤ) ^ m * ((t1 : ℤ) - (t2 : ℤ)) *
              (2 * (r : ℤ) + 1 + ((t1 : ℤ) + (t2 : ℤ)) * (q : ℤ) ^ m) := by
          rw [h1, h2]; ring
        rw [hfac, pow_succ] at hsub
        have hqd : (q : ℤ) ∣ ((t1 : ℤ) - (t2 : ℤ)) *
            (2 * (r : ℤ) + 1 + ((t1 : ℤ) + (t2 : ℤ)) * (q : ℤ) ^ m) := by
          rcases hsub with ⟨k, hk⟩
          refine ⟨k, mul_left_cancel₀ (pow_ne_zero m (Nat.cast_ne_zero.mpr hq.ne_zero)) ?_⟩
          linarith
        have hnd : ¬ (q : ℤ) ∣ 2 * (r : ℤ) + 1 + ((t1 : ℤ) + (t2 : ℤ)) * (q : ℤ) ^ m := by
          intro hd
          have hqm : (q : ℤ) ∣ ((t1 : ℤ) + (t2 : ℤ)) * (q : ℤ) ^ m :=
            dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _
          have hd' : (q : ℤ) ∣ 2 * (r : ℤ) + 1 := (dvd_add_left hqm).mp hd
          have hdu1 : ((q ^ m : ℕ) : ℤ) ∣ (u1 : ℤ) ^ 2 + (u1 : ℤ) + c :=
            dvd_trans (by push_cast; exact pow_dvd_pow _ (Nat.le_succ m)) hu1.2
          refine hderiv u1 hdu1 ?_
          rw [h1]
          have : 2 * ((r : ℤ) + (t1 : ℤ) * (q : ℤ) ^ m) + 1 =
              (2 * (r : ℤ) + 1) + 2 * (t1 : ℤ) * (q : ℤ) ^ m := by ring
          rw [this]
          exact dvd_add hd' (dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _)
        have hcp : IsCoprime (q : ℤ)
            (2 * (r : ℤ) + 1 + ((t1 : ℤ) + (t2 : ℤ)) * (q : ℤ) ^ m) :=
          (Nat.prime_iff_prime_int.mp hq).coprime_iff_not_dvd.mpr hnd
        have hqt : (q : ℤ) ∣ (t1 : ℤ) - (t2 : ℤ) := hcp.dvd_of_dvd_mul_right hqd
        have ht1_lt : t1 < q := Nat.div_lt_of_lt_mul (by rw [← pow_succ]; exact hu1.1.2)
        have ht2_lt : t2 < q := Nat.div_lt_of_lt_mul (by rw [← pow_succ]; exact hu2.1.2)
        rcases hqt with ⟨k, hk⟩
        have hk0 : k = 0 := by nlinarith
        rw [hk0, mul_zero] at hk
        have ht_eq : t1 = t2 := by omega
        have : (u1 : ℤ) = (u2 : ℤ) := by rw [h1, h2, ht_eq]
        exact_mod_cast this
      · simp only [mem_filter, mem_Ico] at hu0
        rcases hu0 with ⟨⟨_, hu0_lt⟩, w, hw⟩
        have hfq : Fact q.Prime := ⟨hq⟩
        have hd_ne : ((2 * (u0 : ℤ) + 1 : ℤ) : ZMod q) ≠ 0 := by
          rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
          exact hderiv u0 ⟨w, hw⟩
        set t : ℕ := (-(w : ZMod q) * ((2 * (u0 : ℤ) + 1 : ℤ) : ZMod q)⁻¹).val
        have ht_lt : t < q := ZMod.val_lt _
        set u := u0 + t * q ^ m
        refine ⟨u, ?_, ?_⟩
        · simp only [mem_filter, mem_Ico]
          refine ⟨⟨Nat.zero_le _, ?_⟩, ?_⟩
          · calc u0 + t * q ^ m < q ^ m + t * q ^ m := by omega
              _ = (t + 1) * q ^ m := by ring
              _ ≤ q * q ^ m := Nat.mul_le_mul_right _ ht_lt
              _ = q ^ (m + 1) := by rw [pow_succ']
          · have hexp : (u : ℤ) ^ 2 + (u : ℤ) + c =
                (q : ℤ) ^ m * (w + (t : ℤ) * (2 * (u0 : ℤ) + 1) +
                  (t : ℤ) ^ 2 * (q : ℤ) ^ m) := by
              have huZ : (u : ℤ) = (u0 : ℤ) + (t : ℤ) * (q : ℤ) ^ m := by push_cast [u]; rfl
              rw [huZ]; push_cast at hw; linear_combination hw
            have hqz : (q : ℤ) ∣ w + (t : ℤ) * (2 * (u0 : ℤ) + 1) := by
              rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
              have hval : (t : ZMod q) = -(w : ZMod q) * ((2 * (u0 : ℤ) + 1 : ℤ) : ZMod q)⁻¹ :=
                ZMod.natCast_zmod_val _
              have hinv := inv_mul_cancel₀ hd_ne
              calc (((w + (t : ℤ) * (2 * (u0 : ℤ) + 1) : ℤ) : ZMod q))
                  = (w : ZMod q) + (-(w : ZMod q)) *
                      (((2 * (u0 : ℤ) + 1 : ℤ) : ZMod q)⁻¹ *
                        ((2 * (u0 : ℤ) + 1 : ℤ) : ZMod q)) := by
                    rw [Int.cast_add, Int.cast_mul, Int.cast_natCast, hval, mul_assoc]
                _ = 0 := by rw [hinv, mul_one, add_neg_cancel]
            have hqz' : (q : ℤ) ∣ w + (t : ℤ) * (2 * (u0 : ℤ) + 1) +
                (t : ℤ) ^ 2 * (q : ℤ) ^ m :=
              dvd_add hqz (dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _)
            rcases hqz' with ⟨s, hs⟩
            exact ⟨s, by push_cast; rw [hexp, hs, pow_succ]; ring⟩
        · rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hu0_lt]
    have hred : rootCount p (q ^ j) = rootCount p q := by
      rw [hodd_count _ (pow_pos hq.pos j), hodd_count _ hq.pos]
      obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
      clear hj
      induction k with
      | zero => simp
      | succ k ih => exact (hstep (k + 1) (Nat.le_add_left 1 k)).trans ih
    rw [hred, hodd_count q hq.pos]
    by_cases hq2 : q = 2
    · subst hq2
      have h2eq : Ico 0 2 = {0, 1} := by
        ext u; simp only [mem_Ico, mem_insert, mem_singleton]; omega
      rw [h2eq]
      have hjac2 : jacobiSym ((2 : ℕ) : ℤ) p = if p % 8 = 7 then 1 else -1 := by
        rw [Nat.cast_ofNat, jacobiSym.at_two (hp.odd_of_ne_two (by omega)),
          ZMod.χ₈_nat_eq_if_mod_eight]
        split_ifs <;> omega
      rw [hjac2]
      by_cases hp7 : p % 8 = 7
      · rw [if_pos hp7]
        have hc2 : (2 : ℤ) ∣ c := ⟨c / 2, by omega⟩
        have hfilt :
            ({0, 1} : Finset ℕ).filter (fun u : ℕ => (2 : ℤ) ∣ (u : ℤ) ^ 2 + (u : ℤ) + c) =
              {0, 1} := by
          rw [filter_eq_self]
          intro u hu
          simp only [mem_insert, mem_singleton] at hu
          rcases hu with rfl | rfl
          · simpa using hc2
          · exact ⟨1 + c / 2, by omega⟩
        simp [hfilt]
      · rw [if_neg hp7]
        have hnc2 : ¬ (2 : ℤ) ∣ c := by omega
        have hfilt :
            ({0, 1} : Finset ℕ).filter (fun u : ℕ => (2 : ℤ) ∣ (u : ℤ) ^ 2 + (u : ℤ) + c) =
              ∅ := by
          rw [filter_eq_empty_iff]
          intro u hu
          simp only [mem_insert, mem_singleton] at hu
          rcases hu with rfl | rfl
          · simpa using hnc2
          · rintro ⟨k, hk⟩; apply hnc2; exact ⟨k - 1, by omega⟩
        simp [hfilt]
    · -- Odd prime `q ≠ p`: `(2*u + 1)^2 ≡ -p (mod q)` has `1 + (-p / q) = 1 + (q / p)` solutions.
      have hfq : Fact q.Prime := ⟨hq⟩
      have hq_odd : Odd q := hq.odd_of_ne_two hq2
      have hqr : jacobiSym (-(p : ℤ)) q = jacobiSym (q : ℤ) p := by
        rw [neg_eq_neg_one_mul, jacobiSym.mul_left, jacobiSym.at_neg_one hq_odd,
          jacobiSym.quadratic_reciprocity (hp.odd_of_ne_two (by omega)) hq_odd,
          ZMod.χ₄_nat_eq_if_mod_four]
        have hp_half : Odd (p / 2) := ⟨p / 4, by omega⟩
        rcases hq_odd with ⟨m, rfl⟩
        have hm_cases : m % 2 = 0 ∨ m % 2 = 1 := by omega
        have h0 : (2 * m + 1) % 2 ≠ 0 := by omega
        rw [if_neg h0]
        rcases hm_cases with hm0 | hm1
        · have h1 : (2 * m + 1) % 4 = 1 := by omega
          have hev : Even (p / 2 * ((2 * m + 1) / 2)) :=
            ⟨p / 2 * (m / 2), by
              have hhalf : (2 * m + 1) / 2 = 2 * (m / 2) := by omega
              rw [hhalf]; ring⟩
          rw [if_pos h1, (hev.neg_one_pow : (-1 : ℤ) ^ _ = 1)]; simp
        · have h1 : (2 * m + 1) % 4 ≠ 1 := by omega
          have hod : Odd (p / 2 * ((2 * m + 1) / 2)) := hp_half.mul ⟨m / 2, by omega⟩
          rw [if_neg h1, (hod.neg_one_pow : (-1 : ℤ) ^ _ = -1)]; simp
      have h2ne : (2 : ZMod q) ≠ 0 := by
        change ((2 : ℕ) : ZMod q) ≠ 0
        rw [Ne, ZMod.natCast_eq_zero_iff]
        exact fun hd => hq2 (le_antisymm (Nat.le_of_dvd (by omega) hd) hq.two_le)
      have hcard_zmod :
          ((Ico 0 q).filter (fun u : ℕ => (q : ℤ) ∣ (u : ℤ) ^ 2 + (u : ℤ) + c)).card =
            (Finset.univ.filter (fun z : ZMod q => z ^ 2 = -(p : ZMod q))).card := by
        refine card_bij (fun u _ => 2 * (u : ZMod q) + 1) (fun u hu => ?_)
          (fun u1 hu1 u2 hu2 heq => ?_) (fun z hz => ?_)
        · simp only [mem_filter, mem_Ico, mem_univ, true_and] at hu ⊢
          have h4 : (q : ℤ) ∣ (2 * (u : ℤ) + 1) ^ 2 + (p : ℤ) := by
            rcases hu.2 with ⟨k, hk⟩; exact ⟨4 * k, by linarith⟩
          have hz : (((2 * (u : ℤ) + 1) ^ 2 + (p : ℤ) : ℤ) : ZMod q) = 0 :=
            (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h4
          push_cast at hz
          linear_combination hz
        · simp only [mem_filter, mem_Ico] at hu1 hu2
          have hu : (u1 : ZMod q) = (u2 : ZMod q) :=
            mul_left_cancel₀ h2ne (add_right_cancel heq)
          have hm := (ZMod.natCast_eq_natCast_iff' u1 u2 q).mp hu
          rwa [Nat.mod_eq_of_lt hu1.1.2, Nat.mod_eq_of_lt hu2.1.2] at hm
        · simp only [mem_filter, mem_univ, true_and] at hz
          set u := ((z - 1) * (2 : ZMod q)⁻¹).val
          have huz : 2 * (u : ZMod q) + 1 = z := by
            simp only [u, ZMod.natCast_zmod_val]
            rw [mul_comm (z - 1), ← mul_assoc, mul_inv_cancel₀ h2ne, one_mul, sub_add_cancel]
          refine ⟨u, ?_, huz⟩
          simp only [mem_filter, mem_Ico]
          refine ⟨⟨Nat.zero_le _, ZMod.val_lt _⟩, ?_⟩
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          apply mul_left_cancel₀ (mul_ne_zero h2ne h2ne)
          rw [mul_zero]
          have h4 : (2 : ZMod q) * 2 * (((u : ℤ) ^ 2 + (u : ℤ) + c : ℤ) : ZMod q) =
              (2 * (u : ZMod q) + 1) ^ 2 + (p : ZMod q) := by
            have hp4' : ((4 * c - 1 : ℤ) : ZMod q) = ((p : ℤ) : ZMod q) :=
              congr_arg Int.cast hp4
            push_cast at hp4' ⊢
            linear_combination hp4'
          rw [h4, huz, hz, neg_add_cancel]
      rw [hcard_zmod, ← hqr]
      have hnqp : (-(p : ZMod q)) ≠ 0 := by
        rw [neg_ne_zero, Ne, ZMod.natCast_eq_zero_iff]
        exact fun hd => hqp ((hp.eq_one_or_self_of_dvd q hd).resolve_left hq.ne_one)
      rcases jacobiSym_eq_one_or_neg_one hq
        (show ¬ (q : ℤ) ∣ -(p : ℤ) by rwa [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_neg,
          Int.cast_natCast]) with h1 | hm1
      · rw [h1]
        rw [← jacobiSym.legendreSym.to_jacobiSym] at h1
        rcases (legendreSym.eq_one_iff q (by simpa using hnqp)).mp h1 with ⟨r, hr⟩
        have hr2 : r ^ 2 = -(p : ZMod q) := by simpa [sq] using hr.symm
        have hr0 : r ≠ 0 := fun h0 => hnqp (by rw [← hr2, h0]; simp)
        have hr_neg : r ≠ -r := fun h => h2ne (by
          have : (2 : ZMod q) * r = 0 := by linear_combination h
          exact (mul_eq_zero.mp this).resolve_right hr0)
        have hset : Finset.univ.filter (fun z : ZMod q => z ^ 2 = -(p : ZMod q)) = {r, -r} := by
          ext z
          simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, ← hr2,
            sq_eq_sq_iff_eq_or_eq_neg]
        rw [hset, card_pair hr_neg]; rfl
      · rw [hm1]
        rw [← jacobiSym.legendreSym.to_jacobiSym] at hm1
        have hnsq := (legendreSym.eq_neg_one_iff q).mp hm1
        have hset : Finset.univ.filter (fun z : ZMod q => z ^ 2 = -(p : ZMod q)) = ∅ := by
          rw [filter_eq_empty_iff]
          intro z _ hz
          exact hnsq ⟨z, by simpa [sq] using hz.symm⟩
        rw [hset]; simp

private lemma rootCount_one {p : ℕ} (hp3 : p % 4 = 3) : rootCount p 1 = 1 := by
  dsimp only [rootCount]
  have hset : (Ico 0 (2 * 1)).filter (fun b : ℕ => (4 * (1 : ℤ)) ∣ (b : ℤ) ^ 2 + (p : ℤ)) =
      {1} := by
    ext b
    simp only [mem_filter, mem_Ico, mem_singleton]
    constructor
    · rintro ⟨⟨_, hb⟩, hd⟩
      have : b = 0 ∨ b = 1 := by omega
      rcases this with rfl | rfl
      · exfalso; omega
      · rfl
    · rintro rfl
      exact ⟨⟨by omega, by omega⟩, ((p + 1) / 4 : ℕ), by omega⟩
  change ((Ico 0 (2 * 1)).filter (fun b : ℕ => (4 * (1 : ℤ)) ∣ (b : ℤ) ^ 2 + (p : ℤ))).card = 1
  rw [hset, card_singleton]

/-- Exact identity `∑_{g^2 | m} rootCount p (m / g^2) = ∑_{d | m} (d / p)` for every `m ≥ 1`. -/
private lemma sum_sq_rootCount_eq_sum_divisors {p : ℕ} (hp : p.Prime) (hp3 : p % 4 = 3) :
    ∀ m : ℕ, 0 < m →
      ((∑ g ∈ (Icc 1 m).filter (fun g => g ^ 2 ∣ m), rootCount p (m / g ^ 2) : ℕ) : ℤ) =
        ∑ d ∈ m.divisors, jacobiSym (d : ℤ) p := by
  let F : ℕ → ℤ := fun m =>
    ((∑ g ∈ (Icc 1 m).filter (fun g => g ^ 2 ∣ m), rootCount p (m / g ^ 2) : ℕ) : ℤ)
  let G : ℕ → ℤ := fun m => ∑ d ∈ m.divisors, jacobiSym (d : ℤ) p
  have hF_mul : ∀ a b : ℕ, 0 < a → 0 < b → Nat.Coprime a b → F (a * b) = F a * F b := by
    intro a b ha hb hcop
    dsimp only [F]
    rw [← Nat.cast_mul, Nat.cast_inj, sum_mul_sum, ← sum_product']
    set Sa := (Icc 1 a).filter (fun g => g ^ 2 ∣ a)
    set Sb := (Icc 1 b).filter (fun g => g ^ 2 ∣ b)
    set Sab := (Icc 1 (a * b)).filter (fun g => g ^ 2 ∣ a * b)
    symm
    refine sum_bij (fun uv _ => uv.1 * uv.2) (fun uv huv => ?_) (fun u hu v hv heq => ?_)
      (fun g hg => ?_) (fun uv huv => ?_)
    · rcases uv with ⟨g1, g2⟩
      simp only [mem_product, Sa, Sb, Sab, mem_filter, mem_Icc] at huv ⊢
      refine ⟨⟨Nat.mul_pos huv.1.1.1 huv.2.1.1, Nat.mul_le_mul huv.1.1.2 huv.2.1.2⟩, ?_⟩
      rw [mul_pow]
      exact Nat.mul_dvd_mul huv.1.2 huv.2.2
    · rcases u with ⟨g1, g2⟩; rcases v with ⟨h1, h2⟩
      simp only [mem_product, Sa, Sb, mem_filter, mem_Icc] at hu hv
      have hg1a : g1 ∣ a := dvd_trans (dvd_pow_self g1 two_ne_zero) hu.1.2
      have hh1a : h1 ∣ a := dvd_trans (dvd_pow_self h1 two_ne_zero) hv.1.2
      have hg2b : g2 ∣ b := dvd_trans (dvd_pow_self g2 two_ne_zero) hu.2.2
      have hh2b : h2 ∣ b := dvd_trans (dvd_pow_self h2 two_ne_zero) hv.2.2
      have he1 : g1 = h1 := Nat.dvd_antisymm
        ((hcop.coprime_dvd_left hg1a |>.coprime_dvd_right hh2b).dvd_of_dvd_mul_right
          ⟨g2, heq.symm⟩)
        ((hcop.coprime_dvd_left hh1a |>.coprime_dvd_right hg2b).dvd_of_dvd_mul_right ⟨h2, heq⟩)
      subst he1
      exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left (by omega) heq)
    · simp only [Sab, mem_filter, mem_Icc] at hg
      set g1 := Nat.gcd g a
      set g2 := Nat.gcd g b
      have hg_eq : g1 * g2 = g := by
        have h1 : g ∣ a * b := dvd_trans (dvd_pow_self g two_ne_zero) hg.2
        simpa [g1, g2, Nat.gcd_eq_left h1] using (hcop.gcd_mul g).symm
      have hg1_pos : 0 < g1 := Nat.gcd_pos_of_pos_right g ha
      have hg2_pos : 0 < g2 := Nat.gcd_pos_of_pos_right g hb
      have h12 : g1 ^ 2 * g2 ^ 2 ∣ a * b := by
        rw [← mul_pow, hg_eq]; exact hg.2
      have hg1_sq : g1 ^ 2 ∣ a :=
        ((hcop.pow 2 2).coprime_dvd_left
          (pow_dvd_pow_of_dvd (Nat.gcd_dvd_right g a) 2)).dvd_of_dvd_mul_right
          (dvd_trans (by rcases h12 with ⟨w, hw⟩; exact ⟨g2 ^ 2 * w, by rw [hw]; ring⟩)
            (Nat.mul_dvd_mul_left a (dvd_pow_self b two_ne_zero)))
      have hg2_sq : g2 ^ 2 ∣ b :=
        ((hcop.pow 2 2).symm.coprime_dvd_left
          (pow_dvd_pow_of_dvd (Nat.gcd_dvd_right g b) 2)).dvd_of_dvd_mul_left
          (dvd_trans (by rcases h12 with ⟨w, hw⟩; exact ⟨g1 ^ 2 * w, by rw [hw]; ring⟩)
            (Nat.mul_dvd_mul_right (dvd_pow_self a two_ne_zero) b))
      refine ⟨(g1, g2), ?_, hg_eq⟩
      simp only [mem_product, Sa, Sb, mem_filter, mem_Icc]
      exact ⟨⟨⟨hg1_pos, Nat.le_of_dvd ha (Nat.gcd_dvd_right g a)⟩, hg1_sq⟩,
        ⟨hg2_pos, Nat.le_of_dvd hb (Nat.gcd_dvd_right g b)⟩, hg2_sq⟩
    · rcases uv with ⟨g1, g2⟩
      simp only [mem_product, Sa, Sb, mem_filter, mem_Icc] at huv
      have hdiv : a * b / (g1 * g2) ^ 2 = (a / g1 ^ 2) * (b / g2 ^ 2) := by
        rw [mul_pow, Nat.mul_div_mul_comm huv.1.2 huv.2.2]
      rw [hdiv]
      exact (rootCount_mul_coprime hp3
        (Nat.div_pos (Nat.le_of_dvd ha huv.1.2) (pow_pos huv.1.1.1 2))
        (Nat.div_pos (Nat.le_of_dvd hb huv.2.2) (pow_pos huv.2.1.1 2))
        (hcop.coprime_dvd_left (Nat.div_dvd_of_dvd huv.1.2) |>.coprime_dvd_right
          (Nat.div_dvd_of_dvd huv.2.2))).symm
  have hG_mul : ∀ a b : ℕ, 0 < a → 0 < b → Nat.Coprime a b → G (a * b) = G a * G b := by
    intro a b ha hb hcop
    dsimp only [G]
    rw [sum_mul_sum, ← sum_product']
    symm
    refine sum_bij (fun uv _ => uv.1 * uv.2)
      (fun uv huv => by
        rw [mem_product, Nat.mem_divisors, Nat.mem_divisors] at huv
        exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul huv.1.1 huv.2.1, (mul_pos ha hb).ne'⟩)
      (fun u hu v hv heq => by
        rw [mem_product] at hu hv
        have hu1 := Nat.dvd_of_mem_divisors hu.1
        have hu2 := Nat.dvd_of_mem_divisors hu.2
        have hv1 := Nat.dvd_of_mem_divisors hv.1
        have hv2 := Nat.dvd_of_mem_divisors hv.2
        have h1 : u.1 = v.1 := Nat.dvd_antisymm
          ((hcop.coprime_dvd_left hu1 |>.coprime_dvd_right hv2).dvd_of_dvd_mul_right
            ⟨u.2, heq.symm⟩)
          ((hcop.coprime_dvd_left hv1 |>.coprime_dvd_right hu2).dvd_of_dvd_mul_right ⟨v.2, heq⟩)
        have h1p : 0 < u.1 := Nat.pos_of_mem_divisors hu.1
        exact Prod.ext h1 (Nat.eq_of_mul_eq_mul_left h1p (h1 ▸ heq)))
      (fun d hd => by
        have hda := Nat.dvd_of_mem_divisors hd
        refine ⟨(Nat.gcd d a, Nat.gcd d b), mem_product.mpr
          ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right d a, ha.ne'⟩,
           Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right d b, hb.ne'⟩⟩, ?_⟩
        simpa [Nat.gcd_eq_left hda] using (hcop.gcd_mul d).symm)
      (fun uv _ => by rw [Nat.cast_mul, jacobiSym.mul_left])
  have hpp : ∀ q k : ℕ, q.Prime → F (q ^ k) = G (q ^ k) := by
    intro q k hq
    dsimp only [F, G]
    rw [Nat.divisors_prime_pow hq, sum_map]
    simp only [Function.Embedding.coeFn_mk, Nat.cast_pow, jacobiSym.pow_left]
    have hlhs : ∑ g ∈ (Icc 1 (q ^ k)).filter (fun g => g ^ 2 ∣ q ^ k), rootCount p (q ^ k / g ^ 2) =
        ∑ i ∈ range (k / 2 + 1), rootCount p (q ^ (k - 2 * i)) := by
      symm
      refine sum_bij (fun i _ => q ^ i) (fun i hi => ?_)
        (fun i1 _ i2 _ h => Nat.pow_right_injective hq.two_le h) (fun g hg => ?_) (fun i hi => ?_)
      · have hik : 2 * i ≤ k := by have := mem_range.mp hi; omega
        simp only [mem_filter, mem_Icc]
        exact ⟨⟨Nat.one_le_pow i q hq.pos, Nat.pow_le_pow_right hq.pos (by omega)⟩,
          by rw [← pow_mul, mul_comm]; exact pow_dvd_pow q hik⟩
      · simp only [mem_filter, mem_Icc] at hg
        have hgk : g ∣ q ^ k := dvd_trans (dvd_pow_self g two_ne_zero) hg.2
        rcases (Nat.dvd_prime_pow hq).mp hgk with ⟨i, _, rfl⟩
        rw [← pow_mul] at hg
        have h2i : i * 2 ≤ k := (Nat.pow_dvd_pow_iff_le_right hq.one_lt).mp hg.2
        exact ⟨i, mem_range.mpr (by omega), rfl⟩
      · have hik : 2 * i ≤ k := by have := mem_range.mp hi; omega
        rw [← pow_mul, mul_comm i 2, Nat.pow_div hik hq.pos]
    rw [hlhs]
    by_cases hqp : q = p
    · subst hqp
      have hrhs : ∑ j ∈ range (k + 1), jacobiSym (q : ℤ) q ^ j = 1 := by
        rw [sum_eq_single 0]
        · simp
        · intro j _ hj0
          rw [(jacobiSym_prime_eq_zero_iff hp (q : ℤ)).mpr (dvd_refl _), zero_pow hj0]
        · simp
      rw [hrhs, sum_eq_single (k / 2)]
      · by_cases hev : k % 2 = 0
        · have : k - 2 * (k / 2) = 0 := by omega
          rw [this, pow_zero, rootCount_one hp3]; simp
        · have : k - 2 * (k / 2) = 1 := by omega
          rw [this, rootCount_prime_pow hp hp3 hp (le_refl 1)]; simp
      · intro i hi hne
        have hilt : i < k / 2 := by have := mem_range.mp hi; omega
        have hge2 : 2 ≤ k - 2 * i := by omega
        rw [rootCount_prime_pow hp hp3 hp (by omega), if_pos rfl, if_neg (by omega)]
      · simp
    · have hnd : ¬ (p : ℤ) ∣ (q : ℤ) := fun hd =>
        hqp ((hq.eq_one_or_self_of_dvd p (Int.natCast_dvd_natCast.mp hd)).resolve_left
          hp.ne_one).symm
      rcases jacobiSym_eq_one_or_neg_one hp hnd with h1 | hm1
      · rw [h1]
        have hrhs : ∑ j ∈ range (k + 1), (1 : ℤ) ^ j = (k : ℤ) + 1 := by simp
        rw [hrhs]
        by_cases hev : k % 2 = 0
        · rw [sum_range_succ]
          have hsub0 : k - 2 * (k / 2) = 0 := by omega
          rw [hsub0, pow_zero, rootCount_one hp3]
          have hrest : ∀ i ∈ range (k / 2), rootCount p (q ^ (k - 2 * i)) = 2 := by
            intro i hi
            have := mem_range.mp hi
            rw [rootCount_prime_pow hp hp3 hq (by omega), if_neg hqp, h1]; rfl
          rw [sum_congr rfl hrest, sum_const, card_range, smul_eq_mul]
          push_cast; omega
        · have hall : ∀ i ∈ range (k / 2 + 1), rootCount p (q ^ (k - 2 * i)) = 2 := by
            intro i hi
            have := mem_range.mp hi
            rw [rootCount_prime_pow hp hp3 hq (by omega), if_neg hqp, h1]; rfl
          rw [sum_congr rfl hall, sum_const, card_range, smul_eq_mul]
          push_cast; omega
      · rw [hm1]
        have hrhs : ∀ m : ℕ, ∑ j ∈ range (m + 1), (-1 : ℤ) ^ j = if m % 2 = 0 then 1 else 0 := by
          intro m
          induction m with
          | zero => simp
          | succ k ih =>
            rw [sum_range_succ, ih]
            by_cases hk2 : k % 2 = 0
            · have hod : Odd (k + 1) := ⟨k / 2, by omega⟩
              have h1 : (k + 1) % 2 ≠ 0 := by omega
              rw [if_pos hk2, if_neg h1, (hod.neg_one_pow : (-1 : ℤ) ^ (k + 1) = -1)]; ring
            · have hev : Even (k + 1) := ⟨(k + 1) / 2, by omega⟩
              have h1 : (k + 1) % 2 = 0 := by omega
              rw [if_neg hk2, if_pos h1, (hev.neg_one_pow : (-1 : ℤ) ^ (k + 1) = 1)]; ring
        rw [hrhs k]
        by_cases hev : k % 2 = 0
        · rw [if_pos hev, sum_range_succ]
          have hsub0 : k - 2 * (k / 2) = 0 := by omega
          rw [hsub0, pow_zero, rootCount_one hp3]
          have hrest : ∀ i ∈ range (k / 2), rootCount p (q ^ (k - 2 * i)) = 0 := by
            intro i hi
            have := mem_range.mp hi
            rw [rootCount_prime_pow hp hp3 hq (by omega), if_neg hqp, hm1]; simp
          rw [sum_congr rfl hrest, sum_const_zero, zero_add, Nat.cast_one]
        · rw [if_neg hev]
          have hall : ∀ i ∈ range (k / 2 + 1), rootCount p (q ^ (k - 2 * i)) = 0 := by
            intro i hi
            have := mem_range.mp hi
            rw [rootCount_prime_pow hp hp3 hq (by omega), if_neg hqp, hm1]; simp
          rw [sum_congr rfl hall, sum_const_zero, Nat.cast_zero]
  intro m hm
  change F m = G m
  induction m using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one =>
    dsimp only [F, G]
    have h1 : (Icc 1 1).filter (fun g => g ^ 2 ∣ 1) = {1} := by
      ext g; simp only [mem_filter, mem_Icc, mem_singleton]
      exact ⟨fun h => by omega, fun h => by subst h; simp⟩
    rw [h1, sum_singleton, show 1 / 1 ^ 2 = 1 by norm_num, rootCount_one hp3]; simp
  | prime_pow q k hq hk => exact hpp q k hq
  | coprime a b ha hb hcop iha ihb =>
    have ha0 : 0 < a := by omega
    have hb0 : 0 < b := by omega
    rw [hF_mul a b ha0 hb0 hcop, hG_mul a b ha0 hb0 hcop, iha ha0, ihb hb0]

/-! ### Ellipse lattice-point asymptotic, Fourier sine series, and Dirichlet's formula -/

private lemma card_int_in_interval {A B : ℝ} (hAB : A ≤ B) :
    |(((Icc ⌈A⌉ ⌊B⌋).card : ℕ) : ℝ) - (B - A)| ≤ 2 := by
  have h1 : A ≤ (⌈A⌉ : ℝ) := Int.le_ceil A
  have h2 : (⌈A⌉ : ℝ) < A + 1 := Int.ceil_lt_add_one A
  have h3 : (⌊B⌋ : ℝ) ≤ B := Int.floor_le B
  have h4 : B - 1 < (⌊B⌋ : ℝ) := Int.sub_one_lt_floor B
  by_cases hle : ⌈A⌉ ≤ ⌊B⌋
  · have hc : (((Icc ⌈A⌉ ⌊B⌋).card : ℕ) : ℝ) = (⌊B⌋ : ℝ) - (⌈A⌉ : ℝ) + 1 := by
      rw [Int.card_Icc]
      have hnn : 0 ≤ ⌊B⌋ + 1 - ⌈A⌉ := by omega
      have hZ : (((⌊B⌋ + 1 - ⌈A⌉).toNat : ℕ) : ℤ) = ⌊B⌋ + 1 - ⌈A⌉ := Int.toNat_of_nonneg hnn
      have hR : (((⌊B⌋ + 1 - ⌈A⌉).toNat : ℕ) : ℝ) = ((⌊B⌋ + 1 - ⌈A⌉ : ℤ) : ℝ) := by
        exact_mod_cast hZ
      rw [hR]; push_cast; ring
    rw [hc, abs_le]; constructor <;> linarith
  · have hc : (Icc ⌈A⌉ ⌊B⌋).card = 0 := by
      rw [card_eq_zero, Icc_eq_empty_iff]; exact hle
    have hlt : (⌊B⌋ : ℝ) + 1 ≤ (⌈A⌉ : ℝ) := by exact_mod_cast (show ⌊B⌋ + 1 ≤ ⌈A⌉ by omega)
    rw [hc, Nat.cast_zero, abs_le]; constructor <;> linarith

/-- Riemann sum of the concave/monotone-split function `sqrt(1 - u^2)` over integer multiples
`y * δ ∈ [-1, 1]`. -/
private lemma riemann_sum_sqrt_one_sub_sq {δ : ℝ} (hδ : 0 < δ) :
    |δ * ∑ y ∈ Icc (-⌊1 / δ⌋) ⌊1 / δ⌋, Real.sqrt (1 - ((y : ℝ) * δ) ^ 2) - Real.pi / 2| ≤
      4 * δ := by
  set M : ℕ := (⌊1 / δ⌋).toNat
  have hM_nn : 0 ≤ ⌊1 / δ⌋ := Int.floor_nonneg.mpr (by positivity)
  have hMZ : (M : ℤ) = ⌊1 / δ⌋ := Int.toNat_of_nonneg hM_nn
  have hMδ_le : (M : ℝ) * δ ≤ 1 := by
    have : (M : ℝ) ≤ 1 / δ := by
      rw [show (M : ℝ) = (⌊1 / δ⌋ : ℝ) by exact_mod_cast hMZ]; exact Int.floor_le _
    exact (le_div_iff₀ hδ).mp this
  have hMδ_gt : 1 < ((M : ℝ) + 1) * δ := by
    have : 1 / δ < (M : ℝ) + 1 := by
      rw [show (M : ℝ) = (⌊1 / δ⌋ : ℝ) by exact_mod_cast hMZ]
      exact Int.lt_floor_add_one _
    exact (div_lt_iff₀ hδ).mp this
  let f : ℝ → ℝ := fun u => Real.sqrt (1 - u ^ 2)
  have hf_anti : ∀ u v : ℝ, 0 ≤ u → u ≤ v → f v ≤ f u := fun u v hu huv =>
    Real.sqrt_le_sqrt (by nlinarith)
  have hf_int : Continuous f :=
    Continuous.sqrt (continuous_const.sub (continuous_pow 2))
  have hquarter : ∫ u in (0 : ℝ)..1, f u = Real.pi / 4 := by
    have hfull : ∫ u in (-1 : ℝ)..1, f u = Real.pi / 2 := integral_sqrt_one_sub_sq
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hf_int.intervalIntegrable (μ := MeasureTheory.volume) (-1) 0)
      (hf_int.intervalIntegrable (μ := MeasureTheory.volume) 0 1)
    have heven : ∫ u in (-1 : ℝ)..0, f u = ∫ u in (0 : ℝ)..1, f u := by
      have := intervalIntegral.integral_comp_neg f (a := (0 : ℝ)) (b := 1)
      simpa [f] using this.symm
    linarith
  have hpos_low : δ * ∑ k ∈ Icc 1 M, f ((k : ℝ) * δ) ≤ ∫ u in (0 : ℝ)..1, f u := by
    have hstep : ∀ k ∈ Icc 1 M, δ * f ((k : ℝ) * δ) ≤
        ∫ u in (((k - 1 : ℕ) : ℝ) * δ)..((k : ℝ) * δ), f u := by
      intro k hk
      have hk1 : 1 ≤ k := (mem_Icc.mp hk).1
      have hsub : ((k : ℝ) * δ) - (((k - 1 : ℕ) : ℝ) * δ) = δ := by
        rw [Nat.cast_sub hk1]; ring
      have hle : (((k - 1 : ℕ) : ℝ) * δ) ≤ (k : ℝ) * δ := by linarith
      have := intervalIntegral.integral_mono_on hle (intervalIntegrable_const)
        (hf_int.intervalIntegrable (μ := MeasureTheory.volume) _ _) fun u hu =>
          hf_anti u ((k : ℝ) * δ) (le_trans (by positivity) hu.1) hu.2
      rw [intervalIntegral.integral_const, hsub, smul_eq_mul] at this
      exact this
    have hsum_int : ∀ m : ℕ, ∑ k ∈ Icc 1 m, ∫ u in (((k - 1 : ℕ) : ℝ) * δ)..((k : ℝ) * δ), f u =
        ∫ u in (0 : ℝ)..((m : ℝ) * δ), f u := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        have hsp : Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := by
          ext k; simp only [mem_Icc, mem_insert]; omega
        rw [hsp, sum_insert (by simp), add_comm, ih]
        simpa using intervalIntegral.integral_add_adjacent_intervals
          (hf_int.intervalIntegrable (μ := MeasureTheory.volume) 0 ((m : ℝ) * δ))
          (hf_int.intervalIntegrable (μ := MeasureTheory.volume)
            ((m : ℝ) * δ) (((m + 1 : ℕ) : ℝ) * δ))
    have htail : 0 ≤ ∫ u in ((M : ℝ) * δ)..1, f u :=
      intervalIntegral.integral_nonneg hMδ_le fun u _ => Real.sqrt_nonneg _
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hf_int.intervalIntegrable (μ := MeasureTheory.volume) 0 ((M : ℝ) * δ))
      (hf_int.intervalIntegrable (μ := MeasureTheory.volume) ((M : ℝ) * δ) 1)
    calc δ * ∑ k ∈ Icc 1 M, f ((k : ℝ) * δ)
        = ∑ k ∈ Icc 1 M, δ * f ((k : ℝ) * δ) := mul_sum _ _ _
      _ ≤ ∑ k ∈ Icc 1 M, ∫ u in (((k - 1 : ℕ) : ℝ) * δ)..((k : ℝ) * δ), f u :=
          sum_le_sum hstep
      _ = ∫ u in (0 : ℝ)..((M : ℝ) * δ), f u := hsum_int M
      _ ≤ ∫ u in (0 : ℝ)..1, f u := by linarith
  have hpos_high : ∫ u in (0 : ℝ)..1, f u ≤ δ * ∑ k ∈ range (M + 1), f ((k : ℝ) * δ) := by
    have hstep : ∀ k ∈ range M,
        ∫ u in ((k : ℝ) * δ)..(((k + 1 : ℕ) : ℝ) * δ), f u ≤ δ * f ((k : ℝ) * δ) := by
      intro k _
      have hsub : (((k + 1 : ℕ) : ℝ) * δ) - ((k : ℝ) * δ) = δ := by push_cast; ring
      have hle : ((k : ℝ) * δ) ≤ (((k + 1 : ℕ) : ℝ) * δ) := by linarith
      have := intervalIntegral.integral_mono_on hle
        (hf_int.intervalIntegrable (μ := MeasureTheory.volume) _ _)
        (intervalIntegrable_const) fun u hu =>
          hf_anti ((k : ℝ) * δ) u (by positivity) hu.1
      rw [intervalIntegral.integral_const, hsub, smul_eq_mul] at this
      exact this
    have hsum_int : ∀ m : ℕ, ∑ k ∈ range m, ∫ u in ((k : ℝ) * δ)..(((k + 1 : ℕ) : ℝ) * δ), f u =
        ∫ u in (0 : ℝ)..((m : ℝ) * δ), f u := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [sum_range_succ, ih]
        exact intervalIntegral.integral_add_adjacent_intervals
          (hf_int.intervalIntegrable (μ := MeasureTheory.volume) 0 ((m : ℝ) * δ))
          (hf_int.intervalIntegrable (μ := MeasureTheory.volume)
            ((m : ℝ) * δ) (((m + 1 : ℕ) : ℝ) * δ))
    have htail : ∫ u in ((M : ℝ) * δ)..1, f u ≤ δ * f ((M : ℝ) * δ) := by
      have := intervalIntegral.integral_mono_on hMδ_le
        (hf_int.intervalIntegrable (μ := MeasureTheory.volume) _ _)
        (intervalIntegrable_const) fun u hu =>
          hf_anti ((M : ℝ) * δ) u (by positivity) hu.1
      rw [intervalIntegral.integral_const, smul_eq_mul] at this
      have hlen : 1 - (M : ℝ) * δ ≤ δ := by linarith
      exact le_trans this (mul_le_mul_of_nonneg_right hlen (Real.sqrt_nonneg _))
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hf_int.intervalIntegrable (μ := MeasureTheory.volume) 0 ((M : ℝ) * δ))
      (hf_int.intervalIntegrable (μ := MeasureTheory.volume) ((M : ℝ) * δ) 1)
    rw [sum_range_succ, mul_add, mul_sum]
    linarith [sum_le_sum hstep, hsum_int M]
  have hrange_eq : ∑ k ∈ range (M + 1), f ((k : ℝ) * δ) =
      1 + ∑ k ∈ Icc 1 M, f ((k : ℝ) * δ) := by
    have hsp : range (M + 1) = insert 0 (Icc 1 M) := by
      ext k; simp only [mem_range, mem_insert, mem_Icc]; omega
    rw [hsp, sum_insert (by simp)]
    simp [f]
  have hsym : ∑ y ∈ Icc (-(M : ℤ)) (M : ℤ), f ((y : ℝ) * δ) =
      1 + 2 * ∑ k ∈ Icc 1 M, f ((k : ℝ) * δ) := by
    have hpart : Icc (-(M : ℤ)) (M : ℤ) =
        insert (0 : ℤ) (Icc (-(M : ℤ)) (-1) ∪ Icc 1 (M : ℤ)) := by
      ext y; simp only [mem_Icc, mem_insert, mem_union]; omega
    have hn0 : (0 : ℤ) ∉ Icc (-(M : ℤ)) (-1) ∪ Icc 1 (M : ℤ) := by simp
    have hdis : Disjoint (Icc (-(M : ℤ)) (-1)) (Icc (1 : ℤ) (M : ℤ)) := by
      rw [disjoint_left]; intro y h1 h2; simp only [mem_Icc] at h1 h2; omega
    have hpos_cast : ∑ y ∈ Icc (1 : ℤ) (M : ℤ), f ((y : ℝ) * δ) =
        ∑ k ∈ Icc 1 M, f ((k : ℝ) * δ) := by
      symm
      refine sum_bij (fun k _ => (k : ℤ)) (fun k hk => by rw [mem_Icc] at hk ⊢; omega)
        (fun _ _ _ _ h => Int.ofNat.inj h)
        (fun y hy => ⟨y.toNat, by rw [mem_Icc] at hy ⊢; omega,
          Int.toNat_of_nonneg (by rw [mem_Icc] at hy; omega)⟩)
        (fun _ _ => by simp)
    have hneg_cast : ∑ y ∈ Icc (-(M : ℤ)) (-1), f ((y : ℝ) * δ) =
        ∑ y ∈ Icc (1 : ℤ) (M : ℤ), f ((y : ℝ) * δ) := by
      refine sum_bij (fun y _ => -y) (fun y hy => by rw [mem_Icc] at hy ⊢; omega)
        (fun _ _ _ _ h => neg_inj.mp h)
        (fun y hy => ⟨-y, by rw [mem_Icc] at hy ⊢; omega, neg_neg y⟩)
        (fun y _ => by simp [f])
    rw [hpart, sum_insert hn0, sum_union hdis, hneg_cast, hpos_cast]
    have hf0 : f (((0 : ℤ) : ℝ) * δ) = 1 := by simp [f]
    rw [hf0]; ring
  rw [← hMZ]
  change |δ * ∑ y ∈ Icc (-(M : ℤ)) (M : ℤ), f ((y : ℝ) * δ) - Real.pi / 2| ≤ 4 * δ
  rw [hsym]
  rw [hrange_eq, mul_add, mul_one] at hpos_high
  rw [mul_add, mul_one, mul_left_comm]
  rw [abs_le]
  constructor <;> linarith

/-- For every reduced form `t` of discriminant `-p` (`p > 3`),
`N⁻¹ * ∑_{m=1}^N #(repSet t m) → 2 * π / sqrt(p)` as `N → ∞`. -/
private lemma tendsto_sum_repSet_div {p : ℕ} (hp3 : 3 < p) {t : ℤ × ℤ × ℤ}
    (ht : IsRedForm p t) :
    Tendsto (fun N : ℕ => ((∑ m ∈ Icc 1 N, (repSet t m).card : ℕ) : ℝ) / (N : ℝ))
      atTop (𝓝 (2 * Real.pi / Real.sqrt (p : ℝ))) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hsp_pos : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr hp_pos
  have ha_pos : (0 : ℝ) < (t.1 : ℝ) := Int.cast_pos.mpr ht.1.1
  have hbound : ∀ N : ℕ, 1 ≤ N →
      |((∑ m ∈ Icc 1 N, (repSet t m).card : ℕ) : ℝ) / (N : ℝ) -
        2 * Real.pi / Real.sqrt (p : ℝ)| ≤
        (16 * Real.sqrt (t.1 : ℝ) + 12) / Real.sqrt (N : ℝ) := by
    intro N hN
    have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    set δ : ℝ := Real.sqrt ((p : ℝ) / (4 * (t.1 : ℝ) * (N : ℝ)))
    have hδ_pos : 0 < δ := Real.sqrt_pos.mpr (by positivity)
    have h1δ : 1 / δ = Real.sqrt (4 * (t.1 : ℝ) * (N : ℝ) / (p : ℝ)) := by
      dsimp only [δ]
      rw [one_div, ← Real.sqrt_inv, inv_div]
    set Y : ℤ := ⌊1 / δ⌋
    have hY_nn : 0 ≤ Y := Int.floor_nonneg.mpr (by positivity)
    set ell : Finset (ℤ × ℤ) :=
      (Icc (-Y) Y).biUnion (fun y =>
        let L := Real.sqrt (4 * (t.1 : ℝ) * (N : ℝ) - (p : ℝ) * (y : ℝ) ^ 2)
        (Icc ⌈(-(t.2.1 : ℝ) * (y : ℝ) - L) / (2 * (t.1 : ℝ))⌉
             ⌊(-(t.2.1 : ℝ) * (y : ℝ) + L) / (2 * (t.1 : ℝ))⌋).map
          ⟨fun x => (x, y), fun _ _ h => (Prod.mk.inj h).1⟩)
    have hmem_ell : ∀ xy : ℤ × ℤ, xy ∈ ell ↔ qeval t xy.1 xy.2 ≤ (N : ℤ) := by
      intro ⟨x, y⟩
      simp only [ell, mem_biUnion, mem_Icc, Finset.mem_map]
      have h4Z := four_mul_a_mul_qeval ht.1 x y
      have h4R : 4 * (t.1 : ℝ) * (qeval t x y : ℝ) =
          (2 * (t.1 : ℝ) * (x : ℝ) + (t.2.1 : ℝ) * (y : ℝ)) ^ 2 + (p : ℝ) * (y : ℝ) ^ 2 := by
        exact_mod_cast h4Z
      constructor
      · rintro ⟨y', hy', x', hx', hpair⟩
        rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
        have hy_abs : |(y' : ℝ)| ≤ 1 / δ := by
          have : (-(Y : ℝ)) ≤ (y' : ℝ) ∧ (y' : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hy'
          have hYle : (Y : ℝ) ≤ 1 / δ := Int.floor_le _
          exact abs_le.mpr ⟨by linarith, by linarith⟩
        have hpy : (p : ℝ) * (y' : ℝ) ^ 2 ≤ 4 * (t.1 : ℝ) * (N : ℝ) := by
          have hsq : (y' : ℝ) ^ 2 ≤ (1 / δ) ^ 2 := by
            rw [← sq_abs (y' : ℝ)]
            exact pow_le_pow_left₀ (abs_nonneg _) hy_abs 2
          rw [h1δ, Real.sq_sqrt (by positivity)] at hsq
          exact (le_div_iff₀' hp_pos).mp hsq
        set L := Real.sqrt (4 * (t.1 : ℝ) * (N : ℝ) - (p : ℝ) * (y' : ℝ) ^ 2)
        have hx1 : (-(t.2.1 : ℝ) * (y' : ℝ) - L) / (2 * (t.1 : ℝ)) ≤ (x' : ℝ) :=
          le_trans (Int.le_ceil _) (by exact_mod_cast hx'.1)
        have hx2 : (x' : ℝ) ≤ (-(t.2.1 : ℝ) * (y' : ℝ) + L) / (2 * (t.1 : ℝ)) :=
          le_trans (by exact_mod_cast hx'.2) (Int.floor_le _)
        have h2a : (0 : ℝ) < 2 * (t.1 : ℝ) := by linarith
        have hl1 : -L ≤ 2 * (t.1 : ℝ) * (x' : ℝ) + (t.2.1 : ℝ) * (y' : ℝ) := by
          have := (div_le_iff₀ h2a).mp hx1; linarith
        have hl2 : 2 * (t.1 : ℝ) * (x' : ℝ) + (t.2.1 : ℝ) * (y' : ℝ) ≤ L := by
          have := (le_div_iff₀ h2a).mp hx2; linarith
        have hsq_le : (2 * (t.1 : ℝ) * (x' : ℝ) + (t.2.1 : ℝ) * (y' : ℝ)) ^ 2 ≤ L ^ 2 :=
          sq_le_sq.mpr (by rw [abs_of_nonneg (Real.sqrt_nonneg _)]; exact abs_le.mpr ⟨hl1, hl2⟩)
        rw [Real.sq_sqrt (by linarith)] at hsq_le
        have h4R' : 4 * (t.1 : ℝ) * (qeval t x' y' : ℝ) =
            (2 * (t.1 : ℝ) * (x' : ℝ) + (t.2.1 : ℝ) * (y' : ℝ)) ^ 2 +
              (p : ℝ) * (y' : ℝ) ^ 2 := by
          exact_mod_cast four_mul_a_mul_qeval ht.1 x' y'
        have hsum_le : (2 * (t.1 : ℝ) * (x' : ℝ) + (t.2.1 : ℝ) * (y' : ℝ)) ^ 2 +
            (p : ℝ) * (y' : ℝ) ^ 2 ≤ 4 * (t.1 : ℝ) * (N : ℝ) := by linarith
        have hqR : (qeval t x' y' : ℝ) ≤ (N : ℝ) :=
          le_of_mul_le_mul_left (by linarith) (by positivity : (0 : ℝ) < 4 * (t.1 : ℝ))
        exact_mod_cast hqR
      · intro hqle
        have hqR : (qeval t x y : ℝ) ≤ (N : ℝ) := by exact_mod_cast hqle
        have hpy : (p : ℝ) * (y : ℝ) ^ 2 ≤ 4 * (t.1 : ℝ) * (N : ℝ) := by
          nlinarith [sq_nonneg (2 * (t.1 : ℝ) * (x : ℝ) + (t.2.1 : ℝ) * (y : ℝ))]
        have hy_le : |(y : ℝ)| ≤ 1 / δ := by
          rw [h1δ, ← Real.sqrt_sq_eq_abs]
          exact Real.sqrt_le_sqrt ((le_div_iff₀' hp_pos).mpr hpy)
        have hyY : -Y ≤ y ∧ y ≤ Y := by
          have h1 : y ≤ Y := Int.le_floor.mpr (abs_le.mp hy_le).2
          have h2 : -y ≤ Y := by
            have : ((-y : ℤ) : ℝ) ≤ 1 / δ := by push_cast; linarith [(abs_le.mp hy_le).1]
            exact Int.le_floor.mpr this
          omega
        set L := Real.sqrt (4 * (t.1 : ℝ) * (N : ℝ) - (p : ℝ) * (y : ℝ) ^ 2)
        have hsq_le : (2 * (t.1 : ℝ) * (x : ℝ) + (t.2.1 : ℝ) * (y : ℝ)) ^ 2 ≤ L ^ 2 := by
          have hsub_nn : 0 ≤ 4 * (t.1 : ℝ) * (N : ℝ) - (p : ℝ) * (y : ℝ) ^ 2 := by nlinarith
          have hL2 : L ^ 2 = 4 * (t.1 : ℝ) * (N : ℝ) - (p : ℝ) * (y : ℝ) ^ 2 :=
            Real.sq_sqrt hsub_nn
          nlinarith
        have habs_x : |2 * (t.1 : ℝ) * (x : ℝ) + (t.2.1 : ℝ) * (y : ℝ)| ≤ L :=
          abs_le_of_sq_le_sq hsq_le (Real.sqrt_nonneg _)
        have h2a : (0 : ℝ) < 2 * (t.1 : ℝ) := by linarith
        refine ⟨y, hyY, x, ⟨Int.ceil_le.mpr ?_, Int.le_floor.mpr ?_⟩, rfl⟩
        · rw [div_le_iff₀ h2a]; linarith [(abs_le.mp habs_x).1]
        · rw [le_div_iff₀ h2a]; linarith [(abs_le.mp habs_x).2]
    have h00 : ((0 : ℤ), (0 : ℤ)) ∈ ell := (hmem_ell (0, 0)).mpr (by simp [qeval])
    have hcard_rep : ∑ m ∈ Icc 1 N, (repSet t m).card + 1 = ell.card := by
      have hdis : Set.PairwiseDisjoint (↑(Icc 1 N)) (repSet t) := by
        intro m1 hm1 m2 hm2 hne
        rw [Function.onFun, disjoint_left]
        intro xy h1 h2
        simp only [mem_coe, mem_Icc] at hm1 hm2
        have e1 := (mem_repSet_iff_reduced hp3 hm1.1 ht xy).mp h1
        have e2 := (mem_repSet_iff_reduced hp3 hm2.1 ht xy).mp h2
        exact hne (by omega)
      rw [← card_biUnion hdis]
      have heq_set : ell = insert ((0 : ℤ), (0 : ℤ)) ((Icc 1 N).biUnion (repSet t)) := by
        ext ⟨x, y⟩
        simp only [hmem_ell, mem_insert, mem_biUnion, mem_Icc, Prod.mk.injEq]
        constructor
        · intro hle
          by_cases h0 : x = 0 ∧ y = 0
          · exact Or.inl h0
          · right
            have hnz : x ≠ 0 ∨ y ≠ 0 := by
              by_cases hx0 : x = 0
              · exact Or.inr fun hy0 => h0 ⟨hx0, hy0⟩
              · exact Or.inl hx0
            have hpos := qeval_pos (by omega) ht.1 hnz
            set m := (qeval t x y).toNat
            have hmZ : (m : ℤ) = qeval t x y := Int.toNat_of_nonneg hpos.le
            exact ⟨m, ⟨by omega, by omega⟩,
              (mem_repSet_iff_reduced hp3 (by omega) ht (x, y)).mpr hmZ.symm⟩
        · rintro (⟨rfl, rfl⟩ | ⟨m, hm, hmem⟩)
          · simp [qeval]
          · have hqm := (mem_repSet_iff_reduced hp3 hm.1 ht (x, y)).mp hmem
            have hleZ : (m : ℤ) ≤ (N : ℤ) := Int.ofNat_le.mpr hm.2
            linarith
      have hnot0 : ((0 : ℤ), (0 : ℤ)) ∉ (Icc 1 N).biUnion (repSet t) := by
        simp only [mem_biUnion, mem_Icc, not_exists, not_and]
        intro m hm hmem
        have := (mem_repSet_iff_reduced hp3 hm.1 ht (0, 0)).mp hmem
        simp [qeval] at this; omega
      rw [heq_set, card_insert_of_notMem hnot0]
    have hell_sum : (ell.card : ℝ) = ∑ y ∈ Icc (-Y) Y,
        (let L := Real.sqrt (4 * (t.1 : ℝ) * (N : ℝ) - (p : ℝ) * (y : ℝ) ^ 2)
         (((Icc ⌈(-(t.2.1 : ℝ) * (y : ℝ) - L) / (2 * (t.1 : ℝ))⌉
                ⌊(-(t.2.1 : ℝ) * (y : ℝ) + L) / (2 * (t.1 : ℝ))⌋).card : ℕ) : ℝ)) := by
      have hpd : Set.PairwiseDisjoint (↑(Icc (-Y) Y)) (fun y : ℤ =>
          let L := Real.sqrt (4 * (t.1 : ℝ) * (N : ℝ) - (p : ℝ) * (y : ℝ) ^ 2)
          (Icc ⌈(-(t.2.1 : ℝ) * (y : ℝ) - L) / (2 * (t.1 : ℝ))⌉
               ⌊(-(t.2.1 : ℝ) * (y : ℝ) + L) / (2 * (t.1 : ℝ))⌋).map
            ⟨fun x => (x, y), fun _ _ h => (Prod.mk.inj h).1⟩) := by
        intro y1 _ y2 _ hne
        rw [Function.onFun, disjoint_left]
        intro xy h1 h2
        simp only [Finset.mem_map] at h1 h2
        rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, heq⟩
        exact hne (Prod.mk.inj heq).2.symm
      dsimp only [ell]
      rw [card_biUnion hpd, Nat.cast_sum]
      refine sum_congr rfl fun y _ => by simp
    set S_riem : ℝ := ∑ y ∈ Icc (-Y) Y,
      Real.sqrt (4 * (t.1 : ℝ) * (N : ℝ) - (p : ℝ) * (y : ℝ) ^ 2) / (t.1 : ℝ)
    have herr1 : |(ell.card : ℝ) - S_riem| ≤ 2 * (2 * (Y : ℝ) + 1) := by
      rw [hell_sum]
      dsimp only [S_riem]
      rw [← sum_sub_distrib]
      refine le_trans (abs_sum_le_sum_abs _ _) ?_
      have hterm : ∀ y ∈ Icc (-Y) Y,
          |(let L := Real.sqrt (4 * (t.1 : ℝ) * (N : ℝ) - (p : ℝ) * (y : ℝ) ^ 2)
            (((Icc ⌈(-(t.2.1 : ℝ) * (y : ℝ) - L) / (2 * (t.1 : ℝ))⌉
                   ⌊(-(t.2.1 : ℝ) * (y : ℝ) + L) / (2 * (t.1 : ℝ))⌋).card : ℕ) : ℝ)) -
            Real.sqrt (4 * (t.1 : ℝ) * (N : ℝ) - (p : ℝ) * (y : ℝ) ^ 2) / (t.1 : ℝ)| ≤ 2 := by
        intro y _
        set L := Real.sqrt (4 * (t.1 : ℝ) * (N : ℝ) - (p : ℝ) * (y : ℝ) ^ 2)
        have hL : 0 ≤ L := Real.sqrt_nonneg _
        have hdiff : (-(t.2.1 : ℝ) * (y : ℝ) + L) / (2 * (t.1 : ℝ)) -
            (-(t.2.1 : ℝ) * (y : ℝ) - L) / (2 * (t.1 : ℝ)) = L / (t.1 : ℝ) := by
          field_simp [ha_pos.ne']; ring
        rw [← hdiff]
        exact card_int_in_interval (by linarith [div_nonneg hL ha_pos.le])
      refine le_trans (sum_le_sum hterm) ?_
      rw [sum_const, Int.card_Icc, nsmul_eq_mul]
      have : (((Y + 1 - -Y).toNat : ℕ) : ℝ) = 2 * (Y : ℝ) + 1 := by
        have h1 : ((Y + 1 - -Y).toNat : ℤ) = 2 * Y + 1 := by omega
        exact_mod_cast h1
      rw [this]; linarith
    have hSriem_eq : S_riem / (N : ℝ) = (4 / Real.sqrt (p : ℝ)) *
        (δ * ∑ y ∈ Icc (-Y) Y, Real.sqrt (1 - ((y : ℝ) * δ) ^ 2)) := by
      dsimp only [S_riem]
      rw [sum_div, mul_sum, mul_sum]
      refine sum_congr rfl fun y _ => ?_
      have hfac : 4 * (t.1 : ℝ) * (N : ℝ) - (p : ℝ) * (y : ℝ) ^ 2 =
          (4 * (t.1 : ℝ) * (N : ℝ)) * (1 - ((y : ℝ) * δ) ^ 2) := by
        dsimp only [δ]
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        field_simp [ha_pos.ne', hNR.ne']
      have hU : Real.sqrt (4 * (t.1 : ℝ) * (N : ℝ) - (p : ℝ) * (y : ℝ) ^ 2) =
          Real.sqrt (4 * (t.1 : ℝ) * (N : ℝ)) * Real.sqrt (1 - ((y : ℝ) * δ) ^ 2) := by
        rw [hfac, Real.sqrt_mul (by positivity)]
      rw [hU]
      set U := Real.sqrt (1 - ((y : ℝ) * δ) ^ 2)
      have hδ_eq : δ = Real.sqrt (p : ℝ) / Real.sqrt (4 * (t.1 : ℝ) * (N : ℝ)) :=
        Real.sqrt_div hp_pos.le _
      rw [hδ_eq]
      set R := Real.sqrt (4 * (t.1 : ℝ) * (N : ℝ))
      have hR_ne : R ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      have hR2 : R ^ 2 = 4 * (t.1 : ℝ) * (N : ℝ) := Real.sq_sqrt (by positivity)
      field_simp [ha_pos.ne', hNR.ne', hsp_pos.ne', hR_ne]
      linear_combination U * hR2
    have herr2 : |S_riem / (N : ℝ) - 2 * Real.pi / Real.sqrt (p : ℝ)| ≤
        8 / Real.sqrt ((t.1 : ℝ) * (N : ℝ)) := by
      have h1 : S_riem / (N : ℝ) - 2 * Real.pi / Real.sqrt (p : ℝ) =
          (4 / Real.sqrt (p : ℝ)) *
            (δ * ∑ y ∈ Icc (-Y) Y, Real.sqrt (1 - ((y : ℝ) * δ) ^ 2) - Real.pi / 2) := by
        rw [hSriem_eq]; field_simp [hsp_pos.ne']; ring
      rw [h1, abs_mul, abs_of_pos (by positivity)]
      refine le_trans (mul_le_mul_of_nonneg_left (riemann_sum_sqrt_one_sub_sq hδ_pos)
        (by positivity)) ?_
      have heq : (4 / Real.sqrt (p : ℝ)) * (4 * δ) = 8 / Real.sqrt ((t.1 : ℝ) * (N : ℝ)) := by
        dsimp only [δ]
        rw [Real.sqrt_div hp_pos.le,
          show 4 * (t.1 : ℝ) * (N : ℝ) = (2 : ℝ) ^ 2 * ((t.1 : ℝ) * (N : ℝ)) by ring,
          Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
        field_simp [hsp_pos.ne']; ring
      linarith
    have hrep_eq : ((∑ m ∈ Icc 1 N, (repSet t m).card : ℕ) : ℝ) = (ell.card : ℝ) - 1 := by
      have : ((∑ m ∈ Icc 1 N, (repSet t m).card : ℕ) : ℝ) + 1 = (ell.card : ℝ) := by
        exact_mod_cast hcard_rep
      linarith
    have htri : |((∑ m ∈ Icc 1 N, (repSet t m).card : ℕ) : ℝ) / (N : ℝ) -
        2 * Real.pi / Real.sqrt (p : ℝ)| ≤
        (|(ell.card : ℝ) - S_riem| + 1) / (N : ℝ) +
          |S_riem / (N : ℝ) - 2 * Real.pi / Real.sqrt (p : ℝ)| := by
      rw [hrep_eq]
      have hsp : ((ell.card : ℝ) - 1) / (N : ℝ) - 2 * Real.pi / Real.sqrt (p : ℝ) =
          ((ell.card : ℝ) - S_riem) / (N : ℝ) - 1 / (N : ℝ) +
            (S_riem / (N : ℝ) - 2 * Real.pi / Real.sqrt (p : ℝ)) := by
        field_simp [hNR.ne']; ring
      rw [hsp]
      refine le_trans (abs_add_le _ _) ?_
      refine add_le_add ?_ (le_refl _)
      have hns : |((ell.card : ℝ) - S_riem) / (N : ℝ) - 1 / (N : ℝ)| ≤
          |((ell.card : ℝ) - S_riem) / (N : ℝ)| + |1 / (N : ℝ)| := by
        have := norm_sub_le (((ell.card : ℝ) - S_riem) / (N : ℝ)) (1 / (N : ℝ))
        rwa [Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs] at this
      refine le_trans hns ?_
      rw [abs_div, abs_div, abs_of_pos hNR, abs_one, add_div]
    refine le_trans htri ?_
    have hY_bound : (Y : ℝ) ≤ 2 * Real.sqrt (t.1 : ℝ) * Real.sqrt (N : ℝ) := by
      have hle : (Y : ℝ) ≤ 1 / δ := Int.floor_le _
      rw [h1δ] at hle
      refine le_trans hle ?_
      have hdiv_le : 4 * (t.1 : ℝ) * (N : ℝ) / (p : ℝ) ≤ 4 * (t.1 : ℝ) * (N : ℝ) :=
        div_le_self (by positivity) (by exact_mod_cast (show 1 ≤ p by omega))
      refine le_trans (Real.sqrt_le_sqrt hdiv_le) ?_
      rw [show 4 * (t.1 : ℝ) * (N : ℝ) = (2 : ℝ) ^ 2 * (t.1 : ℝ) * (N : ℝ) by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    have hsqN : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNR
    have h1_le : (|(ell.card : ℝ) - S_riem| + 1) / (N : ℝ) ≤
        (8 * Real.sqrt (t.1 : ℝ) + 3) / Real.sqrt (N : ℝ) := by
      have hnum : |(ell.card : ℝ) - S_riem| + 1 ≤
          8 * Real.sqrt (t.1 : ℝ) * Real.sqrt (N : ℝ) + 3 := by linarith
      refine le_trans (div_le_div_of_nonneg_right hnum hNR.le) ?_
      rw [div_le_div_iff₀ hNR hsqN]
      have hsq2 : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) := Real.mul_self_sqrt hNR.le
      have h1N : (1 : ℝ) ≤ Real.sqrt (N : ℝ) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hN)
      nlinarith [Real.sqrt_nonneg (t.1 : ℝ)]
    have h2_le : 8 / Real.sqrt ((t.1 : ℝ) * (N : ℝ)) ≤ 8 / Real.sqrt (N : ℝ) := by
      rw [Real.sqrt_mul ha_pos.le]
      apply div_le_div_of_nonneg_left (by positivity) hsqN
      have h1a : (1 : ℝ) ≤ Real.sqrt (t.1 : ℝ) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast ht.1.1)
      nlinarith
    have hsum_le : (8 * Real.sqrt (t.1 : ℝ) + 3) / Real.sqrt (N : ℝ) + 8 / Real.sqrt (N : ℝ) ≤
        (16 * Real.sqrt (t.1 : ℝ) + 12) / Real.sqrt (N : ℝ) := by
      rw [← add_div]
      apply div_le_div_of_nonneg_right _ hsqN.le
      linarith [Real.sqrt_nonneg (t.1 : ℝ)]
    linarith
  have hzero : Tendsto (fun N : ℕ => (16 * Real.sqrt (t.1 : ℝ) + 12) / Real.sqrt (N : ℝ))
      atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  refine squeeze_zero' (eventually_ge_atTop 1 |>.mono fun N _ => norm_nonneg _)
    (eventually_ge_atTop 1 |>.mono fun N hN => by simpa [Real.norm_eq_abs] using hbound N hN)
    hzero

/-- Elementary Fourier sine series: for `θ ∈ (0, 1)`,
`∑_{d=1}^K sin(2 * π * θ * d) / d → π * (1 / 2 - θ)` as `K → ∞`. -/
private lemma tendsto_sum_sin_div {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    Tendsto (fun K : ℕ => ∑ d ∈ Icc 1 K, Real.sin (2 * Real.pi * θ * (d : ℝ)) / (d : ℝ))
      atTop (𝓝 (Real.pi * (1 / 2 - θ))) := by
  set α : ℝ := 2 * Real.pi * θ
  have hα0 : 0 < α := by dsimp [α]; nlinarith [Real.pi_pos]
  have hα2 : α < 2 * Real.pi := by dsimp [α]; nlinarith [Real.pi_pos]
  have hsin_pos : 0 < Real.sin (α / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hkernel : ∀ (K : ℕ) (x : ℝ),
      2 * Real.sin (x / 2) * (1 / 2 + ∑ d ∈ Icc 1 K, Real.cos ((d : ℝ) * x)) =
        Real.sin (((K : ℝ) + 1 / 2) * x) := by
    intro K x
    induction K with
    | zero => simp [div_eq_mul_inv, mul_comm]
    | succ K ih =>
      have hsp : Icc 1 (K + 1) = insert (K + 1) (Icc 1 K) := by
        ext d; simp only [mem_Icc, mem_insert]; omega
      have hsplit_sum : 2 * Real.sin (x / 2) *
          (1 / 2 + (Real.cos (((K + 1 : ℕ) : ℝ) * x) + ∑ d ∈ Icc 1 K, Real.cos ((d : ℝ) * x))) =
          2 * Real.sin (x / 2) * (1 / 2 + ∑ d ∈ Icc 1 K, Real.cos ((d : ℝ) * x)) +
            2 * Real.sin (x / 2) * Real.cos (((K + 1 : ℕ) : ℝ) * x) := by ring
      rw [hsp, sum_insert (by simp), hsplit_sum, ih]
      have hprod : 2 * Real.sin (x / 2) * Real.cos (((K + 1 : ℕ) : ℝ) * x) =
          Real.sin ((((K + 1 : ℕ) : ℝ) + 1 / 2) * x) - Real.sin (((K : ℝ) + 1 / 2) * x) := by
        have h1 : (((K + 1 : ℕ) : ℝ) + 1 / 2) * x = ((K + 1 : ℕ) : ℝ) * x + x / 2 := by
          push_cast; ring
        have h2 : ((K : ℝ) + 1 / 2) * x = ((K + 1 : ℕ) : ℝ) * x - x / 2 := by
          push_cast; ring
        rw [h1, h2, Real.sin_add, Real.sin_sub]
        ring
      linarith
  set s0 : ℝ := Real.sin (α / 2)
  have hsin_ge : ∀ x ∈ Set.uIcc α Real.pi, s0 ≤ Real.sin (x / 2) := by
    intro x hx
    rw [Set.mem_uIcc] at hx
    rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith)
        (by linarith)
    · have hsub1 : Real.sin (Real.pi - x / 2) = Real.sin (x / 2) := Real.sin_pi_sub (x / 2)
      have hsub2 : Real.sin (Real.pi - α / 2) = s0 := Real.sin_pi_sub (α / 2)
      rw [← hsub1, ← hsub2]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith)
        (by linarith)
  have hsin_ne : ∀ x ∈ Set.uIcc α Real.pi, 2 * Real.sin (x / 2) ≠ 0 := fun x hx =>
    (mul_pos two_pos (lt_of_lt_of_le hsin_pos (hsin_ge x hx))).ne'
  have hsum_int : ∀ K : ℕ,
      (∑ d ∈ Icc 1 K, Real.sin (2 * Real.pi * θ * (d : ℝ)) / (d : ℝ)) -
        Real.pi * (1 / 2 - θ) =
        -(∫ x in α..Real.pi, Real.sin (((K : ℝ) + 1 / 2) * x) / (2 * Real.sin (x / 2))) := by
    intro K
    have hcos_int : ∀ d ∈ Icc 1 K,
        ∫ x in α..Real.pi, Real.cos ((d : ℝ) * x) = -Real.sin (α * (d : ℝ)) / (d : ℝ) := by
      intro d hd
      have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (mem_Icc.mp hd).1; omega)
      have hcomp := intervalIntegral.integral_comp_mul_left (fun u => Real.cos u) hd0
        (a := α) (b := Real.pi)
      rw [integral_cos, smul_eq_mul] at hcomp
      have hsin_pi : Real.sin ((d : ℝ) * Real.pi) = 0 := Real.sin_nat_mul_pi d
      rw [hcomp, hsin_pi, zero_sub, mul_comm (d : ℝ) α]
      ring
    have hrew : ∫ x in α..Real.pi, Real.sin (((K : ℝ) + 1 / 2) * x) / (2 * Real.sin (x / 2)) =
        ∫ x in α..Real.pi, (1 / 2 + ∑ d ∈ Icc 1 K, Real.cos ((d : ℝ) * x)) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [← hkernel K x, mul_div_cancel_left₀ _ (hsin_ne x hx)]
    have hint_sum : IntervalIntegrable (fun x => ∑ d ∈ Icc 1 K, Real.cos ((d : ℝ) * x))
        MeasureTheory.volume α Real.pi :=
      (continuous_finsetSum _ fun d _ =>
        Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
    have hint_each : ∫ x in α..Real.pi, ∑ d ∈ Icc 1 K, Real.cos ((d : ℝ) * x) =
        ∑ d ∈ Icc 1 K, ∫ x in α..Real.pi, Real.cos ((d : ℝ) * x) :=
      intervalIntegral.integral_finsetSum fun d _ =>
        (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
    rw [hrew, intervalIntegral.integral_add intervalIntegrable_const hint_sum,
      intervalIntegral.integral_const, smul_eq_mul, hint_each, sum_congr rfl hcos_int]
    have hsum_neg : ∑ d ∈ Icc 1 K, -Real.sin (α * (d : ℝ)) / (d : ℝ) =
        -(∑ d ∈ Icc 1 K, Real.sin (2 * Real.pi * θ * (d : ℝ)) / (d : ℝ)) := by
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun d _ => by dsimp only [α]; rw [neg_div]
    rw [hsum_neg]
    dsimp only [α]; ring
  have hrem_bound : ∀ K : ℕ,
      |∫ x in α..Real.pi, Real.sin (((K : ℝ) + 1 / 2) * x) / (2 * Real.sin (x / 2))| ≤
        (1 + Real.pi / s0) / (((K : ℝ) + 1 / 2) * s0) := by
    intro K
    set ω : ℝ := (K : ℝ) + 1 / 2
    have hω : 0 < ω := by dsimp [ω]; positivity
    let u : ℝ → ℝ := fun x => (2 * Real.sin (x / 2))⁻¹
    let u' : ℝ → ℝ := fun x => -(Real.cos (x / 2)) / (4 * Real.sin (x / 2) ^ 2)
    let v : ℝ → ℝ := fun x => -Real.cos (ω * x) / ω
    have hderiv : ∀ x ∈ Set.uIcc α Real.pi,
        HasDerivAt (fun t => u t * v t)
          (Real.sin (ω * x) / (2 * Real.sin (x / 2)) + u' x * v x) x := by
      intro x hx
      have hne := hsin_ne x hx
      have hs : HasDerivAt (fun t => 2 * Real.sin (t / 2)) (Real.cos (x / 2)) x := by
        have h1 : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) x := by
          simpa using (hasDerivAt_id x).div_const (2 : ℝ)
        have h2 := ((Real.hasDerivAt_sin (x / 2)).comp x h1).const_mul 2
        exact h2.congr_deriv (by ring)
      have hu : HasDerivAt u (u' x) x :=
        (hs.inv hne).congr_deriv (by dsimp only [u']; ring)
      have hv : HasDerivAt v (Real.sin (ω * x)) x := by
        have h1 : HasDerivAt (fun t : ℝ => ω * t) ω x := by
          simpa using (hasDerivAt_id x).const_mul ω
        have h2 := (((Real.hasDerivAt_cos (ω * x)).comp x h1).neg).div_const ω
        exact h2.congr_deriv (by field_simp [hω.ne'])
      exact (hu.mul hv).congr_deriv (by dsimp only [u]; ring)
    have hint1 : IntervalIntegrable (fun x => Real.sin (ω * x) / (2 * Real.sin (x / 2)))
        MeasureTheory.volume α Real.pi := by
      apply ContinuousOn.intervalIntegrable
      exact (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn.div
        (continuous_const.mul (Real.continuous_sin.comp
          (continuous_id.div_const 2))).continuousOn hsin_ne
    have hint2 : IntervalIntegrable (fun x => u' x * v x) MeasureTheory.volume α Real.pi := by
      apply ContinuousOn.intervalIntegrable
      refine ContinuousOn.mul ?_
        (((Real.continuous_cos.comp (continuous_const.mul continuous_id)).neg.div_const
          ω).continuousOn)
      refine (Real.continuous_cos.comp (continuous_id.div_const 2)).neg.continuousOn.div
        (continuous_const.mul ((Real.continuous_sin.comp (continuous_id.div_const 2)).pow
          2)).continuousOn fun x hx => ?_
      have := lt_of_lt_of_le hsin_pos (hsin_ge x hx)
      positivity
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hint1.add hint2)
    rw [intervalIntegral.integral_add hint1 hint2] at hftc
    have hibp : ∫ x in α..Real.pi, Real.sin (ω * x) / (2 * Real.sin (x / 2)) =
        u Real.pi * v Real.pi - u α * v α - ∫ x in α..Real.pi, u' x * v x := by linarith
    rw [hibp]
    have huv_bound : ∀ x ∈ Set.uIcc α Real.pi, |u x * v x| ≤ 1 / (2 * ω * s0) := by
      intro x hx
      have hsx := hsin_ge x hx
      have hsx_pos : 0 < Real.sin (x / 2) := lt_of_lt_of_le hsin_pos hsx
      dsimp only [u, v]
      rw [abs_mul, abs_inv, abs_div, abs_neg, abs_of_pos (by positivity : 0 < 2 * Real.sin (x / 2)),
        abs_of_pos hω]
      calc (2 * Real.sin (x / 2))⁻¹ * (|Real.cos (ω * x)| / ω)
          ≤ (2 * s0)⁻¹ * (1 / ω) :=
            mul_le_mul (inv_anti₀ (by positivity) (by linarith))
              (div_le_div_of_nonneg_right (Real.abs_cos_le_one _) hω.le)
              (by positivity) (by positivity)
        _ = 1 / (2 * ω * s0) := by field_simp [hω.ne', hsin_pos.ne']
    have hu'v_bound : ∀ x ∈ Set.uIoc α Real.pi, ‖u' x * v x‖ ≤ 1 / (4 * ω * s0 ^ 2) := by
      intro x hx
      have hx' : x ∈ Set.uIcc α Real.pi := Set.uIoc_subset_uIcc hx
      have hsx := hsin_ge x hx'
      have hsx_pos : 0 < Real.sin (x / 2) := lt_of_lt_of_le hsin_pos hsx
      rw [Real.norm_eq_abs]
      dsimp only [u', v]
      have h4sin_pos : 0 < 4 * Real.sin (x / 2) ^ 2 := by positivity
      rw [abs_mul, abs_div, abs_div, abs_neg, abs_neg, abs_of_pos h4sin_pos, abs_of_pos hω]
      have hsq_ge : 4 * s0 ^ 2 ≤ 4 * Real.sin (x / 2) ^ 2 := by nlinarith
      calc |Real.cos (x / 2)| / (4 * Real.sin (x / 2) ^ 2) * (|Real.cos (ω * x)| / ω)
          ≤ (1 / (4 * s0 ^ 2)) * (1 / ω) :=
            mul_le_mul (div_le_div₀ zero_le_one (Real.abs_cos_le_one _) (by positivity) hsq_ge)
              (div_le_div_of_nonneg_right (Real.abs_cos_le_one _) hω.le)
              (by positivity) (by positivity)
        _ = 1 / (4 * ω * s0 ^ 2) := by field_simp [hω.ne', hsin_pos.ne']
    have hint_le : |∫ x in α..Real.pi, u' x * v x| ≤
        (1 / (4 * ω * s0 ^ 2)) * |Real.pi - α| := by
      simpa [Real.norm_eq_abs] using
        intervalIntegral.norm_integral_le_of_norm_le_const hu'v_bound
    have hlen : |Real.pi - α| ≤ Real.pi := by
      rw [abs_le]; constructor <;> linarith [Real.pi_pos]
    have h1 := huv_bound Real.pi Set.right_mem_uIcc
    have h2 := huv_bound α Set.left_mem_uIcc
    have htri : |u Real.pi * v Real.pi - u α * v α - ∫ x in α..Real.pi, u' x * v x| ≤
        |u Real.pi * v Real.pi| + |u α * v α| + |∫ x in α..Real.pi, u' x * v x| := by
      have t1 : |u Real.pi * v Real.pi - u α * v α - ∫ x in α..Real.pi, u' x * v x| ≤
          |u Real.pi * v Real.pi - u α * v α| + |∫ x in α..Real.pi, u' x * v x| := by
        simpa [Real.norm_eq_abs] using
          norm_sub_le (u Real.pi * v Real.pi - u α * v α) (∫ x in α..Real.pi, u' x * v x)
      have t2 : |u Real.pi * v Real.pi - u α * v α| ≤
          |u Real.pi * v Real.pi| + |u α * v α| := by
        simpa [Real.norm_eq_abs] using norm_sub_le (u Real.pi * v Real.pi) (u α * v α)
      linarith
    have h3 : |∫ x in α..Real.pi, u' x * v x| ≤ Real.pi / (ω * s0 ^ 2) := by
      calc |∫ x in α..Real.pi, u' x * v x|
          ≤ (1 / (4 * ω * s0 ^ 2)) * Real.pi :=
            le_trans hint_le (mul_le_mul_of_nonneg_left hlen (by positivity))
        _ ≤ Real.pi / (ω * s0 ^ 2) := by
            rw [one_div_mul_eq_div]
            exact div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by nlinarith)
    have hcomb : 1 / (2 * ω * s0) + 1 / (2 * ω * s0) + Real.pi / (ω * s0 ^ 2) =
        (1 + Real.pi / s0) / (ω * s0) := by
      field_simp [hω.ne', hsin_pos.ne']; ring
    linarith
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  have hzero : Tendsto (fun K : ℕ => (1 + Real.pi / s0) / (((K : ℝ) + 1 / 2) * s0))
      atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_mul_const hsin_pos)
  refine squeeze_zero (fun _ => norm_nonneg _) (fun K => ?_) hzero
  rw [Real.norm_eq_abs, hsum_int K, abs_neg]
  exact hrem_bound K

/-- Finite Gauss-sum evaluation `∑_{d=1}^K (d/p)/d → (π / sqrt(p)) * (-p⁻¹ ∑_{a=1}^{p-1} a (a/p))`
for prime `p = 3 (mod 4)`. -/
private lemma tendsto_L_one_chi {p : ℕ} (hp : p.Prime) (hp3 : p % 4 = 3) :
    Tendsto (fun K : ℕ => ∑ d ∈ Icc 1 K, (jacobiSym (d : ℤ) p : ℝ) / (d : ℝ))
      atTop (𝓝 ((Real.pi / Real.sqrt (p : ℝ)) *
        (-(∑ a ∈ Icc 1 (p - 1), (a : ℝ) * (jacobiSym (a : ℤ) p : ℝ)) / (p : ℝ)))) := by
  have hp2 : p ≠ 2 := by omega
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hsp_pos : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr hp_pos
  have hchi_sin : ∀ d : ℕ, (jacobiSym (d : ℤ) p : ℝ) =
      (1 / Real.sqrt (p : ℝ)) *
        ∑ a ∈ Icc 1 (p - 1), (jacobiSym (a : ℤ) p : ℝ) *
          Real.sin (2 * Real.pi * ((a : ℝ) / (p : ℝ)) * (d : ℝ)) := by
    intro d
    have hgs := gauss_shift hp hp2 (d : ℤ)
    rw [tau_eq_I_mul_sqrt hp hp3] at hgs
    have him := congr_arg Complex.im hgs
    have hrhs : ((jacobiSym (d : ℤ) p : ℂ) * (Complex.I * (Real.sqrt (p : ℝ) : ℂ))).im =
        (jacobiSym (d : ℤ) p : ℝ) * Real.sqrt (p : ℝ) := by
      have hc : (jacobiSym (d : ℤ) p : ℂ) = ((jacobiSym (d : ℤ) p : ℝ) : ℂ) := by norm_cast
      rw [hc, Complex.im_ofReal_mul]; simp
    have hlhs : (∑ a ∈ Icc 1 (p - 1), (jacobiSym (a : ℤ) p : ℂ) *
        zeta p ^ ((a : ℤ) * (d : ℤ))).im =
        ∑ a ∈ Icc 1 (p - 1), (jacobiSym (a : ℤ) p : ℝ) *
          Real.sin (2 * Real.pi * ((a : ℝ) / (p : ℝ)) * (d : ℝ)) := by
      rw [Complex.im_sum]
      refine sum_congr rfl fun a _ => ?_
      have hexp : zeta p ^ ((a : ℤ) * (d : ℤ)) =
          Complex.exp (((2 * Real.pi * ((a : ℝ) / (p : ℝ)) * (d : ℝ) : ℝ) : ℂ) * Complex.I) := by
        rw [zeta, ← Complex.exp_int_mul]; congr 1; push_cast; ring
      have hca : (jacobiSym (a : ℤ) p : ℂ) = ((jacobiSym (a : ℤ) p : ℝ) : ℂ) := by norm_cast
      rw [hexp, hca, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
    rw [hlhs, hrhs] at him
    apply mul_right_cancel₀ hsp_pos.ne'
    rw [← him, one_div, mul_right_comm, inv_mul_cancel₀ hsp_pos.ne', one_mul]
  have hsum_eq : ∀ K : ℕ, ∑ d ∈ Icc 1 K, (jacobiSym (d : ℤ) p : ℝ) / (d : ℝ) =
      (1 / Real.sqrt (p : ℝ)) * ∑ a ∈ Icc 1 (p - 1), (jacobiSym (a : ℤ) p : ℝ) *
        ∑ d ∈ Icc 1 K, Real.sin (2 * Real.pi * ((a : ℝ) / (p : ℝ)) * (d : ℝ)) / (d : ℝ) := by
    intro K
    calc ∑ d ∈ Icc 1 K, (jacobiSym (d : ℤ) p : ℝ) / (d : ℝ)
        = ∑ d ∈ Icc 1 K, (1 / Real.sqrt (p : ℝ)) *
            ∑ a ∈ Icc 1 (p - 1), (jacobiSym (a : ℤ) p : ℝ) *
              (Real.sin (2 * Real.pi * ((a : ℝ) / (p : ℝ)) * (d : ℝ)) / (d : ℝ)) := by
          refine sum_congr rfl fun d _ => ?_
          rw [hchi_sin d, mul_div_assoc, sum_div]
          congr 1; refine sum_congr rfl fun a _ => mul_div_assoc _ _ _
      _ = _ := by
          rw [← mul_sum, sum_comm]
          congr 1
          refine sum_congr rfl fun a _ => (mul_sum _ _ _).symm
  have htend : Tendsto (fun K : ℕ =>
      (1 / Real.sqrt (p : ℝ)) * ∑ a ∈ Icc 1 (p - 1), (jacobiSym (a : ℤ) p : ℝ) *
        ∑ d ∈ Icc 1 K, Real.sin (2 * Real.pi * ((a : ℝ) / (p : ℝ)) * (d : ℝ)) / (d : ℝ))
      atTop (𝓝 ((1 / Real.sqrt (p : ℝ)) * ∑ a ∈ Icc 1 (p - 1),
        (jacobiSym (a : ℤ) p : ℝ) * (Real.pi * (1 / 2 - (a : ℝ) / (p : ℝ))))) := by
    refine Tendsto.const_mul _ (tendsto_finsetSum _ fun a ha => Tendsto.const_mul _ ?_)
    rw [mem_Icc] at ha
    exact tendsto_sum_sin_div (div_pos (Nat.cast_pos.mpr ha.1) hp_pos)
      ((div_lt_one hp_pos).mpr (by exact_mod_cast (show a < p by omega)))
  have hlim_eq : (1 / Real.sqrt (p : ℝ)) * ∑ a ∈ Icc 1 (p - 1),
      (jacobiSym (a : ℤ) p : ℝ) * (Real.pi * (1 / 2 - (a : ℝ) / (p : ℝ))) =
      (Real.pi / Real.sqrt (p : ℝ)) *
        (-(∑ a ∈ Icc 1 (p - 1), (a : ℝ) * (jacobiSym (a : ℤ) p : ℝ)) / (p : ℝ)) := by
    have hsum0 : ∑ a ∈ Icc 1 (p - 1), (jacobiSym (a : ℤ) p : ℝ) = 0 := by
      exact_mod_cast sum_jacobiSym_Icc hp hp2
    have hexp : ∑ a ∈ Icc 1 (p - 1),
        (jacobiSym (a : ℤ) p : ℝ) * (Real.pi * (1 / 2 - (a : ℝ) / (p : ℝ))) =
        (Real.pi / 2) * (∑ a ∈ Icc 1 (p - 1), (jacobiSym (a : ℤ) p : ℝ)) -
          Real.pi * ((∑ a ∈ Icc 1 (p - 1), (a : ℝ) * (jacobiSym (a : ℤ) p : ℝ)) / (p : ℝ)) := by
      rw [sum_div, mul_sum, mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun a _ => by ring
    rw [hexp, hsum0, mul_zero, zero_sub]; ring
  rw [← hlim_eq]
  exact htend.congr fun K => (hsum_eq K).symm

/-- Boundedness of consecutive character sums `|∑_{d=A+1}^B (d / p)| ≤ p`. -/
private lemma abs_sum_jacobiSym_Ioc_le {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (A B : ℕ) :
    |∑ d ∈ Ioc A B, jacobiSym (d : ℤ) p| ≤ (p : ℤ) := by
  have hfull : ∀ s : ℕ, ∑ d ∈ Ioc s (s + p), jacobiSym (d : ℤ) p = 0 := by
    intro s
    have h1 : ∑ d ∈ Ioc s (s + p), jacobiSym (d : ℤ) p =
        ∑ r ∈ range p, jacobiSym (r : ℤ) p := by
      refine sum_bij (fun d _ => d % p) (fun d _ => mem_range.mpr (Nat.mod_lt d hp.pos))
        (fun d1 hd1 d2 hd2 heq => ?_) (fun r hr => ?_) (fun d _ => ?_)
      · rw [mem_Ioc] at hd1 hd2
        have hd : (p : ℤ) ∣ (d1 : ℤ) - (d2 : ℤ) := by
          refine ⟨((d1 / p : ℕ) : ℤ) - ((d2 / p : ℕ) : ℤ), ?_⟩
          have e1 : (d1 : ℤ) = (p : ℤ) * ((d1 / p : ℕ) : ℤ) + ((d1 % p : ℕ) : ℤ) := by
            exact_mod_cast (Nat.div_add_mod d1 p).symm
          have e2 : (d2 : ℤ) = (p : ℤ) * ((d2 / p : ℕ) : ℤ) + ((d2 % p : ℕ) : ℤ) := by
            exact_mod_cast (Nat.div_add_mod d2 p).symm
          rw [heq] at e1; linarith
        rcases hd with ⟨k, hk⟩
        have hk0 : k = 0 := by nlinarith
        rw [hk0, mul_zero] at hk; omega
      · rw [mem_range] at hr
        set k := (s + p - r) / p
        have hdm : p * k + (s + p - r) % p = s + p - r := Nat.div_add_mod (s + p - r) p
        have hltm : (s + p - r) % p < p := Nat.mod_lt (s + p - r) hp.pos
        have hpk : p * k = k * p := mul_comm p k
        have hd : s < k * p + r ∧ k * p + r ≤ s + p := by omega
        refine ⟨k * p + r, mem_Ioc.mpr hd, ?_⟩
        rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
      · rw [Int.natCast_emod, jacobiSym.mod_left]
    rw [h1]
    have hsp : range p = insert 0 (Icc 1 (p - 1)) := by
      ext r; simp only [mem_range, mem_insert, mem_Icc]; have := hp.pos; omega
    rw [hsp, sum_insert (by simp), Nat.cast_zero,
      (jacobiSym_prime_eq_zero_iff hp 0).mpr (dvd_zero _), zero_add, sum_jacobiSym_Icc hp hp2]
  have hind : ∀ L : ℕ, |∑ d ∈ Ioc A (A + L), jacobiSym (d : ℤ) p| ≤ (p : ℤ) := by
    intro L
    induction L using Nat.strong_induction_on with
    | h L ih =>
      by_cases hLp : L ≤ p
      · refine le_trans (abs_sum_le_sum_abs _ _) ?_
        have hle1 : ∀ d ∈ Ioc A (A + L), |jacobiSym (d : ℤ) p| ≤ 1 := by
          intro d _
          by_cases hd : (p : ℤ) ∣ (d : ℤ)
          · rw [(jacobiSym_prime_eq_zero_iff hp _).mpr hd]; simp
          · rcases jacobiSym_eq_one_or_neg_one hp hd with h1 | h1 <;> simp [h1]
        refine le_trans (sum_le_sum hle1) ?_
        simp; omega
      · set L' := L - p
        have hsplit : Ioc A (A + L) = Ioc A (A + L') ∪ Ioc (A + L') (A + L' + p) := by
          ext d; simp only [mem_Ioc, mem_union]; omega
        have hdis : Disjoint (Ioc A (A + L')) (Ioc (A + L') (A + L' + p)) := by
          rw [disjoint_left]; intro d h1 h2; simp only [mem_Ioc] at h1 h2; omega
        rw [hsplit, sum_union hdis, hfull (A + L'), add_zero]
        exact ih L' (by have := hp.pos; omega)
  by_cases hAB : A ≤ B
  · simpa [Nat.add_sub_of_le hAB] using hind (B - A)
  · rw [Ioc_eq_empty (by omega), sum_empty, abs_zero]; positivity

/-- Dirichlet's class number formula for prime `p = 3 (mod 4)` with `p > 3`:
`p * #(reducedForms p) = -∑_{a=1}^{p-1} a * (a / p)`. -/
private lemma dirichlet_class_number {p : ℕ} (hp : p.Prime) (hp3 : p % 4 = 3) (hgt : 3 < p) :
    (p : ℤ) * ((reducedForms p).card : ℤ) =
      -(∑ a ∈ Icc 1 (p - 1), (a : ℤ) * jacobiSym (a : ℤ) p) := by
  have hp2 : p ≠ 2 := by omega
  have hlim1 : Tendsto
      (fun N : ℕ => ((∑ m ∈ Icc 1 N, ∑ t ∈ reducedForms p, (repSet t m).card : ℕ) : ℝ) / (N : ℝ))
      atTop (𝓝 (((reducedForms p).card : ℝ) * (2 * Real.pi / Real.sqrt (p : ℝ)))) := by
    have hswap : ∀ N : ℕ,
        ((∑ m ∈ Icc 1 N, ∑ t ∈ reducedForms p, (repSet t m).card : ℕ) : ℝ) / (N : ℝ) =
          ∑ t ∈ reducedForms p, ((∑ m ∈ Icc 1 N, (repSet t m).card : ℕ) : ℝ) / (N : ℝ) := by
      intro N; rw [sum_comm, Nat.cast_sum, sum_div]
    have hconst : ((reducedForms p).card : ℝ) * (2 * Real.pi / Real.sqrt (p : ℝ)) =
        ∑ _t ∈ reducedForms p, (2 * Real.pi / Real.sqrt (p : ℝ)) := by
      rw [sum_const, nsmul_eq_mul]
    rw [hconst]
    exact (tendsto_finsetSum _ fun t ht =>
      tendsto_sum_repSet_div hgt ((mem_reducedForms_iff hgt t).mp ht)).congr
      fun N => (hswap N).symm
  set Lval : ℝ := (Real.pi / Real.sqrt (p : ℝ)) *
    (-(∑ a ∈ Icc 1 (p - 1), (a : ℝ) * (jacobiSym (a : ℤ) p : ℝ)) / (p : ℝ))
  have hhyp : Tendsto
      (fun N : ℕ => ((∑ m ∈ Icc 1 N, ∑ d ∈ m.divisors, jacobiSym (d : ℤ) p : ℤ) : ℝ) / (N : ℝ))
      atTop (𝓝 Lval) := by
    have hdiff : ∀ N : ℕ, 1 ≤ N →
        |((∑ m ∈ Icc 1 N, ∑ d ∈ m.divisors, jacobiSym (d : ℤ) p : ℤ) : ℝ) / (N : ℝ) -
          ∑ d ∈ Icc 1 (Nat.sqrt N), (jacobiSym (d : ℤ) p : ℝ) / (d : ℝ)| ≤
          ((p : ℝ) + 1) / Real.sqrt (N : ℝ) := by
      intro N hN
      set K := Nat.sqrt N
      have hK_pos : 0 < K := Nat.sqrt_pos.mpr (by omega)
      have hK2 : K * K ≤ N := Nat.sqrt_le N
      have hK1 : N < (K + 1) * (K + 1) := Nat.lt_succ_sqrt N
      have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
      have hsplitZ : ∑ m ∈ Icc 1 N, ∑ d ∈ m.divisors, jacobiSym (d : ℤ) p =
          (∑ d ∈ Icc 1 K, jacobiSym (d : ℤ) p * ((N / d : ℕ) : ℤ)) +
            (∑ q ∈ Icc 1 K, ∑ d ∈ Ioc K (N / q), jacobiSym (d : ℤ) p) := by
        set S := (Icc 1 N).sigma (fun m => m.divisors)
        have hpart : S = S.filter (fun s => s.2 ≤ K) ∪ S.filter (fun s => K < s.2) := by
          ext s; simp only [mem_union, mem_filter]; constructor
          · intro hs; by_cases h : s.2 ≤ K <;> [exact Or.inl ⟨hs, h⟩; exact Or.inr ⟨hs, by omega⟩]
          · rintro (⟨hs, _⟩ | ⟨hs, _⟩) <;> exact hs
        have hdis : Disjoint (S.filter (fun s => s.2 ≤ K)) (S.filter (fun s => K < s.2)) := by
          rw [disjoint_left]; intro s h1 h2; simp only [mem_filter] at h1 h2; omega
        have hsig : ∑ m ∈ Icc 1 N, ∑ d ∈ m.divisors, jacobiSym (d : ℤ) p =
            ∑ s ∈ S, jacobiSym (s.2 : ℤ) p :=
          sum_sigma' (Icc 1 N) (fun m => m.divisors) (fun _ d => jacobiSym (d : ℤ) p)
        rw [hsig, hpart, sum_union hdis]
        congr 1
        · have h1 : ∑ d ∈ Icc 1 K, jacobiSym (d : ℤ) p * ((N / d : ℕ) : ℤ) =
              ∑ s ∈ (Icc 1 K).sigma (fun d => Icc 1 (N / d)), jacobiSym (s.1 : ℤ) p := by
            rw [← sum_sigma' (Icc 1 K) (fun d => Icc 1 (N / d)) (fun d _ => jacobiSym (d : ℤ) p)]
            refine sum_congr rfl fun d _ => by simp [mul_comm]
          rw [h1]
          symm
          refine sum_bij (fun s _ => ⟨s.1 * s.2, s.1⟩) (fun s hs => ?_)
            (fun s1 hs1 s2 hs2 heq => ?_) (fun t ht => ?_) (fun _ _ => rfl)
          · rcases s with ⟨d, q⟩
            simp only [mem_sigma, mem_Icc, mem_filter, S, Nat.mem_divisors] at hs ⊢
            have hle : d * q ≤ N :=
              le_trans (Nat.mul_le_mul_left d hs.2.2) (Nat.mul_div_le N d)
            have hN0 : d * q ≠ 0 := (Nat.mul_pos hs.1.1 hs.2.1).ne'
            exact ⟨⟨⟨Nat.mul_pos hs.1.1 hs.2.1, hle⟩, ⟨q, rfl⟩, hN0⟩, hs.1.2⟩
          · rcases s1 with ⟨d1, q1⟩; rcases s2 with ⟨d2, q2⟩
            simp only [mem_sigma, mem_Icc, Sigma.mk.injEq] at hs1 hs2 heq
            rcases heq with ⟨hm, rfl⟩
            exact Sigma.ext rfl (heq_of_eq (Nat.eq_of_mul_eq_mul_left hs1.1.1 hm))
          · rcases t with ⟨m, d⟩
            simp only [mem_filter, S, mem_sigma, mem_Icc, Nat.mem_divisors] at ht
            rcases ht with ⟨⟨hm, hdvd, _⟩, hdK⟩
            have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdvd hm.1
            refine ⟨⟨d, m / d⟩, ?_, Sigma.ext (Nat.mul_div_cancel' hdvd) (heq_of_eq rfl)⟩
            simp only [mem_sigma, mem_Icc]
            exact ⟨⟨hd_pos, hdK⟩, Nat.div_pos (Nat.le_of_dvd hm.1 hdvd) hd_pos,
              Nat.div_le_div_right hm.2⟩
        · have h2sig : ∑ q ∈ Icc 1 K, ∑ d ∈ Ioc K (N / q), jacobiSym (d : ℤ) p =
              ∑ s ∈ (Icc 1 K).sigma (fun q => Ioc K (N / q)), jacobiSym (s.2 : ℤ) p :=
            sum_sigma' (Icc 1 K) (fun q => Ioc K (N / q)) (fun _ d => jacobiSym (d : ℤ) p)
          rw [h2sig]
          symm
          refine sum_bij (fun s _ => ⟨s.1 * s.2, s.2⟩) (fun s hs => ?_)
            (fun s1 hs1 s2 hs2 heq => ?_) (fun t ht => ?_) (fun _ _ => rfl)
          · rcases s with ⟨q, d⟩
            simp only [mem_sigma, mem_Icc, mem_Ioc, mem_filter, S, Nat.mem_divisors] at hs ⊢
            have hle : q * d ≤ N :=
              le_trans (Nat.mul_le_mul_left q hs.2.2) (Nat.mul_div_le N q)
            have hd0 : 0 < d := by omega
            exact ⟨⟨⟨Nat.mul_pos hs.1.1 hd0, hle⟩, ⟨q, mul_comm q d⟩,
              (Nat.mul_pos hs.1.1 hd0).ne'⟩, hs.2.1⟩
          · rcases s1 with ⟨q1, d1⟩; rcases s2 with ⟨q2, d2⟩
            simp only [mem_sigma, mem_Icc, mem_Ioc, Sigma.mk.injEq] at hs1 hs2 heq
            rcases heq with ⟨hm, rfl⟩
            exact Sigma.ext (Nat.eq_of_mul_eq_mul_right (by omega) hm) (heq_of_eq rfl)
          · rcases t with ⟨m, d⟩
            simp only [mem_filter, S, mem_sigma, mem_Icc, Nat.mem_divisors] at ht
            rcases ht with ⟨⟨hm, hdvd, _⟩, hdK⟩
            set q := m / d
            have hqm : q * d = m := Nat.div_mul_cancel hdvd
            have hq_pos : 0 < q := Nat.div_pos (Nat.le_of_dvd hm.1 hdvd) (by omega)
            have hqK : q ≤ K := by
              by_contra hgt'
              have : (K + 1) * (K + 1) ≤ q * d := Nat.mul_le_mul (by omega) (by omega)
              omega
            have hdNq : d ≤ N / q :=
              (Nat.le_div_iff_mul_le hq_pos).mpr (by rw [mul_comm, hqm]; exact hm.2)
            exact ⟨⟨q, d⟩, mem_sigma.mpr ⟨mem_Icc.mpr ⟨hq_pos, hqK⟩, mem_Ioc.mpr ⟨hdK, hdNq⟩⟩,
              Sigma.ext hqm (heq_of_eq rfl)⟩
      rw [hsplitZ]
      push_cast
      rw [add_div, add_sub_right_comm]
      refine le_trans (abs_add_le _ _) ?_
      have he1 : |(∑ d ∈ Icc 1 K, (jacobiSym (d : ℤ) p : ℝ) * ((N / d : ℕ) : ℝ)) / (N : ℝ) -
          ∑ d ∈ Icc 1 K, (jacobiSym (d : ℤ) p : ℝ) / (d : ℝ)| ≤ (K : ℝ) / (N : ℝ) := by
        rw [sum_div, ← sum_sub_distrib]
        refine le_trans (abs_sum_le_sum_abs _ _) ?_
        have hterm : ∀ d ∈ Icc 1 K,
            |(jacobiSym (d : ℤ) p : ℝ) * ((N / d : ℕ) : ℝ) / (N : ℝ) -
              (jacobiSym (d : ℤ) p : ℝ) / (d : ℝ)| ≤ 1 / (N : ℝ) := by
          intro d hd
          have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (mem_Icc.mp hd).1
          have hfac : (jacobiSym (d : ℤ) p : ℝ) * ((N / d : ℕ) : ℝ) / (N : ℝ) -
              (jacobiSym (d : ℤ) p : ℝ) / (d : ℝ) =
              (jacobiSym (d : ℤ) p : ℝ) * (((N / d : ℕ) : ℝ) - (N : ℝ) / (d : ℝ)) / (N : ℝ) := by
            field_simp [hNR.ne', hd_pos.ne']
          rw [hfac, abs_div, abs_mul, abs_of_pos hNR]
          have hj_le : |(jacobiSym (d : ℤ) p : ℝ)| ≤ 1 := by
            have : |jacobiSym (d : ℤ) p| ≤ 1 := by
              by_cases hpd : (p : ℤ) ∣ (d : ℤ)
              · rw [(jacobiSym_prime_eq_zero_iff hp _).mpr hpd]; simp
              · rcases jacobiSym_eq_one_or_neg_one hp hpd with h1 | h1 <;> simp [h1]
            exact_mod_cast this
          have hfl_le : |((N / d : ℕ) : ℝ) - (N : ℝ) / (d : ℝ)| ≤ 1 := by
            have h1 : ((N / d : ℕ) : ℝ) * (d : ℝ) ≤ (N : ℝ) := by
              exact_mod_cast (mul_comm d (N / d) ▸ Nat.mul_div_le N d)
            have h2 : (N : ℝ) < (((N / d : ℕ) : ℝ) + 1) * (d : ℝ) := by
              have : N < (N / d + 1) * d := by
                have := Nat.div_add_mod N d
                have := Nat.mod_lt N (mem_Icc.mp hd).1
                nlinarith
              exact_mod_cast this
            rw [abs_le]
            constructor
            · have := (div_lt_iff₀ hd_pos).mpr h2; linarith
            · have := (le_div_iff₀ hd_pos).mpr h1; linarith
          exact div_le_div_of_nonneg_right
            (le_trans (mul_le_mul hj_le hfl_le (abs_nonneg _) zero_le_one) (by norm_num))
            hNR.le
        refine le_trans (sum_le_sum hterm) ?_
        simp [div_eq_mul_inv]
      have he2 : |(∑ q ∈ Icc 1 K, ∑ d ∈ Ioc K (N / q), (jacobiSym (d : ℤ) p : ℝ)) / (N : ℝ)| ≤
          (p : ℝ) * (K : ℝ) / (N : ℝ) := by
        rw [abs_div, abs_of_pos hNR]
        apply div_le_div_of_nonneg_right _ hNR.le
        refine le_trans (abs_sum_le_sum_abs _ _) ?_
        have hqle : ∀ q ∈ Icc 1 K,
            |∑ d ∈ Ioc K (N / q), (jacobiSym (d : ℤ) p : ℝ)| ≤ (p : ℝ) := fun q _ => by
          exact_mod_cast abs_sum_jacobiSym_Ioc_le hp hp2 K (N / q)
        refine le_trans (sum_le_sum hqle) ?_
        simp [mul_comm]
      have hKN : (K : ℝ) / (N : ℝ) ≤ 1 / Real.sqrt (N : ℝ) := by
        have hsqN : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNR
        have hKle : (K : ℝ) ≤ Real.sqrt (N : ℝ) :=
          Real.le_sqrt_of_sq_le (by exact_mod_cast (by simpa [sq] using hK2))
        rw [div_le_div_iff₀ hNR hsqN, one_mul]
        calc (K : ℝ) * Real.sqrt (N : ℝ) ≤ Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) :=
              mul_le_mul_of_nonneg_right hKle hsqN.le
          _ = (N : ℝ) := Real.mul_self_sqrt hNR.le
      calc |(∑ d ∈ Icc 1 K, (jacobiSym (d : ℤ) p : ℝ) * ((N / d : ℕ) : ℝ)) / (N : ℝ) -
              ∑ d ∈ Icc 1 K, (jacobiSym (d : ℤ) p : ℝ) / (d : ℝ)| +
            |(∑ q ∈ Icc 1 K, ∑ d ∈ Ioc K (N / q), (jacobiSym (d : ℤ) p : ℝ)) / (N : ℝ)|
          ≤ (K : ℝ) / (N : ℝ) + (p : ℝ) * (K : ℝ) / (N : ℝ) := add_le_add he1 he2
        _ = ((p : ℝ) + 1) * ((K : ℝ) / (N : ℝ)) := by ring
        _ ≤ ((p : ℝ) + 1) * (1 / Real.sqrt (N : ℝ)) :=
            mul_le_mul_of_nonneg_left hKN (by positivity)
        _ = ((p : ℝ) + 1) / Real.sqrt (N : ℝ) := mul_one_div _ _
    have hsub_zero : Tendsto
        (fun N : ℕ =>
          ((∑ m ∈ Icc 1 N, ∑ d ∈ m.divisors, jacobiSym (d : ℤ) p : ℤ) : ℝ) / (N : ℝ) -
            ∑ d ∈ Icc 1 (Nat.sqrt N), (jacobiSym (d : ℤ) p : ℝ) / (d : ℝ))
        atTop (𝓝 0) := by
      refine squeeze_zero_norm' (eventually_ge_atTop 1 |>.mono fun N hN => by
        simpa [Real.norm_eq_abs] using hdiff N hN) ?_
      exact tendsto_const_nhds.div_atTop
        (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    have hsqrt_top : Tendsto Nat.sqrt atTop atTop :=
      tendsto_atTop.mpr fun B => eventually_ge_atTop (B * B) |>.mono fun N hN =>
        Nat.le_sqrt.mpr hN
    have hmain := (tendsto_L_one_chi hp hp3).comp hsqrt_top
    simpa [Function.comp_def] using hsub_zero.add hmain
  have hlim2 : Tendsto
      (fun N : ℕ => ((∑ m ∈ Icc 1 N, ∑ t ∈ reducedForms p, (repSet t m).card : ℕ) : ℝ) / (N : ℝ))
      atTop (𝓝 (2 * Lval)) := by
    refine (hhyp.const_mul 2).congr fun N => ?_
    rw [← mul_div_assoc]
    congr 1
    have hZ : ((∑ m ∈ Icc 1 N, ∑ t ∈ reducedForms p, (repSet t m).card : ℕ) : ℤ) =
        2 * ∑ m ∈ Icc 1 N, ∑ d ∈ m.divisors, jacobiSym (d : ℤ) p := by
      rw [Nat.cast_sum, mul_sum]
      refine sum_congr rfl fun m hm => ?_
      have hm1 := (mem_Icc.mp hm).1
      rw [sum_repSet_eq_two_mul_sum_sq hp hgt hm1, Nat.cast_mul, Nat.cast_ofNat,
        sum_sq_rootCount_eq_sum_divisors hp hp3 m hm1]
    exact_mod_cast hZ.symm
  have heqR : ((reducedForms p).card : ℝ) * (2 * Real.pi / Real.sqrt (p : ℝ)) = 2 * Lval :=
    tendsto_nhds_unique hlim1 hlim2
  dsimp only [Lval] at heqR
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hfac_ne : 2 * Real.pi / Real.sqrt (p : ℝ) ≠ 0 :=
    div_ne_zero (mul_ne_zero two_ne_zero Real.pi_pos.ne') (Real.sqrt_pos.mpr hp_pos).ne'
  have hdiv : ((reducedForms p).card : ℝ) =
      -(∑ a ∈ Icc 1 (p - 1), (a : ℝ) * (jacobiSym (a : ℤ) p : ℝ)) / (p : ℝ) :=
    mul_left_cancel₀ hfac_ne (by linear_combination heqR)
  have hmulR : (p : ℝ) * ((reducedForms p).card : ℝ) =
      -(∑ a ∈ Icc 1 (p - 1), (a : ℝ) * (jacobiSym (a : ℤ) p : ℝ)) := by
    rw [hdiv, mul_div_cancel₀ _ hp_pos.ne']
  exact_mod_cast hmulR

/-- Dirichlet's half-interval identity, oddness of `h(-p)`, and Mordell's congruence
`((p - 1)/2)! ≡ (-1)^((h(-p) + 1)/2) (mod p)` for prime `p = 3 (mod 4)`, `p > 3`. -/
private lemma two_sub_jacobiTwo_mul_classNum {p : ℕ} (hp : p.Prime) (hp3 : p % 4 = 3)
    (hgt : 3 < p) :
    (2 - jacobiSym 2 p) * ((reducedForms p).card : ℤ) =
      ∑ r ∈ Icc 1 ((p - 1) / 2), jacobiSym (r : ℤ) p := by
  set n := (p - 1) / 2
  have hpn : p = 2 * n + 1 := by omega
  have hneg : ∀ r : ℕ, jacobiSym (((p - r : ℕ) : ℤ)) p =
      if r ≤ p then -jacobiSym (r : ℤ) p else jacobiSym (((p - r : ℕ) : ℤ)) p := by
    intro r
    split_ifs with hr
    · have hsub : ((p - r : ℕ) : ℤ) = (p : ℤ) + (-1) * (r : ℤ) := by omega
      rw [hsub, jacobiSym_mod_add_p,
        jacobiSym.mul_left, jacobiSym_neg_one_prime hp (by omega),
        (show Odd n from ⟨p / 4, by omega⟩).neg_one_pow, neg_one_mul]
    · rfl
  set Sa : ℤ := ∑ a ∈ Icc 1 (p - 1), (a : ℤ) * jacobiSym (a : ℤ) p
  set Sr : ℤ := ∑ r ∈ Icc 1 n, jacobiSym (r : ℤ) p
  set Kr : ℤ := ∑ r ∈ Icc 1 n, (r : ℤ) * jacobiSym (r : ℤ) p
  have hsp1 : Sa = 2 * Kr - (p : ℤ) * Sr := by
    have hunion : Icc 1 (p - 1) = Icc 1 n ∪ Icc (n + 1) (p - 1) := by
      ext a; simp only [mem_Icc, mem_union]; omega
    have hdis : Disjoint (Icc 1 n) (Icc (n + 1) (p - 1)) := by
      rw [disjoint_left]; intro a h1 h2; simp only [mem_Icc] at h1 h2; omega
    have h2 : ∑ a ∈ Icc (n + 1) (p - 1), (a : ℤ) * jacobiSym (a : ℤ) p =
        ∑ r ∈ Icc 1 n, ((p : ℤ) - (r : ℤ)) * (-jacobiSym (r : ℤ) p) := by
      refine sum_bij (fun a _ => p - a) (fun a ha => by rw [mem_Icc] at ha ⊢; omega)
        (fun a ha b hb h => by rw [mem_Icc] at ha hb; omega)
        (fun r hr => ⟨p - r, by rw [mem_Icc] at hr ⊢; omega, by rw [mem_Icc] at hr; omega⟩)
        (fun a ha => ?_)
      rw [mem_Icc] at ha
      have ha_eq : a = p - (p - a) := by omega
      conv_lhs => rw [ha_eq]
      rw [hneg (p - a), if_pos (by omega), Nat.cast_sub (by omega)]
    dsimp only [Sa, Kr, Sr]
    rw [hunion, sum_union hdis, h2, ← sum_add_distrib, mul_sum, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun r _ => by ring
  have hsp2 : Sa = jacobiSym 2 p * (4 * Kr - (p : ℤ) * Sr) := by
    set Ev := (Icc 1 (p - 1)).filter Even
    set Od := (Icc 1 (p - 1)).filter Odd
    have hunion : Icc 1 (p - 1) = Ev ∪ Od := by
      ext a; simp only [Ev, Od, mem_union, mem_filter]
      exact ⟨fun ha => (Nat.even_or_odd a).imp (fun h => ⟨ha, h⟩) (fun h => ⟨ha, h⟩),
        fun h => h.elim And.left And.left⟩
    have hdis : Disjoint Ev Od := by
      rw [disjoint_left]; intro a h1 h2
      simp only [Ev, Od, mem_filter] at h1 h2
      exact (Nat.not_even_iff_odd.mpr h2.2) h1.2
    have hev : ∑ a ∈ Ev, (a : ℤ) * jacobiSym (a : ℤ) p =
        ∑ r ∈ Icc 1 n, (2 * (r : ℤ)) * (jacobiSym 2 p * jacobiSym (r : ℤ) p) := by
      symm
      refine sum_bij (fun r _ => 2 * r)
        (fun r hr => mem_filter.mpr ⟨by rw [mem_Icc] at hr ⊢; omega, ⟨r, by ring⟩⟩)
        (fun _ _ _ _ h => by omega)
        (fun a ha => by
          rcases mem_filter.mp ha with ⟨ha1, k, rfl⟩
          rw [mem_Icc] at ha1
          exact ⟨k, mem_Icc.mpr ⟨by omega, by omega⟩, by ring⟩)
        (fun r _ => by rw [Nat.cast_mul, Nat.cast_ofNat, jacobiSym.mul_left])
    have hod : ∑ a ∈ Od, (a : ℤ) * jacobiSym (a : ℤ) p =
        ∑ r ∈ Icc 1 n, ((p : ℤ) - 2 * (r : ℤ)) * (-(jacobiSym 2 p * jacobiSym (r : ℤ) p)) := by
      symm
      refine sum_bij (fun r _ => p - 2 * r)
        (fun r hr => mem_filter.mpr ⟨by rw [mem_Icc] at hr ⊢; omega,
          ⟨n - r, by rw [mem_Icc] at hr; omega⟩⟩)
        (fun r1 hr1 r2 hr2 h => by rw [mem_Icc] at hr1 hr2; omega)
        (fun a ha => by
          rcases mem_filter.mp ha with ⟨ha1, k, rfl⟩
          rw [mem_Icc] at ha1
          exact ⟨n - k, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
        (fun r hr => by
          rw [mem_Icc] at hr
          rw [hneg (2 * r), if_pos (by omega), Nat.cast_sub (by omega), Nat.cast_mul,
            Nat.cast_ofNat, jacobiSym.mul_left])
    dsimp only [Sa, Kr, Sr]
    rw [hunion, sum_union hdis, hev, hod, ← sum_add_distrib, mul_sub, mul_sum, mul_sum,
      mul_sum, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun r _ => by ring
  have hj2sq : jacobiSym 2 p ^ 2 = 1 :=
    jacobiSym_sq_one hp fun hd => by
      have : p ≤ 2 := Nat.le_of_dvd (by omega) (Int.natCast_dvd_natCast.mp hd); omega
  have hdir : (p : ℤ) * ((reducedForms p).card : ℤ) = -Sa := dirichlet_class_number hp hp3 hgt
  have hmul_p : (p : ℤ) * ((2 - jacobiSym 2 p) * ((reducedForms p).card : ℤ)) = (p : ℤ) * Sr := by
    linear_combination (2 - jacobiSym 2 p) * hdir - 2 * hsp1 + jacobiSym 2 p * hsp2 +
      ((p : ℤ) * Sr - 4 * Kr) * (-hj2sq)
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp.ne_zero) hmul_p

private lemma sum_qr_sub_sum_nqr_dvd {p : ℕ} (hp : p.Prime) (hp3 : p % 4 = 3) (hgt : 3 < p) :
    (p : ℤ) ∣ 4 * (∑ r ∈ Icc 1 ((p - 1) / 2), (r : ℤ) * jacobiSym (r : ℤ) p) := by
  set n := (p - 1) / 2
  have hdir := dirichlet_class_number hp hp3 hgt
  have hhalf := two_sub_jacobiTwo_mul_classNum hp hp3 hgt
  have hSa : ∑ a ∈ Icc 1 (p - 1), (a : ℤ) * jacobiSym (a : ℤ) p =
      2 * (∑ r ∈ Icc 1 n, (r : ℤ) * jacobiSym (r : ℤ) p) -
        (p : ℤ) * (∑ r ∈ Icc 1 n, jacobiSym (r : ℤ) p) := by
    have hunion : Icc 1 (p - 1) = Icc 1 n ∪ Icc (n + 1) (p - 1) := by
      ext a; simp only [mem_Icc, mem_union]; omega
    have hdis : Disjoint (Icc 1 n) (Icc (n + 1) (p - 1)) := by
      rw [disjoint_left]; intro a h1 h2; simp only [mem_Icc] at h1 h2; omega
    rw [hunion, sum_union hdis]
    have h2 : ∑ a ∈ Icc (n + 1) (p - 1), (a : ℤ) * jacobiSym (a : ℤ) p =
        ∑ r ∈ Icc 1 n, ((p : ℤ) - (r : ℤ)) * (-jacobiSym (r : ℤ) p) := by
      refine sum_bij (fun a _ => p - a) (fun a ha => by rw [mem_Icc] at ha ⊢; omega)
        (fun a ha b hb h => by rw [mem_Icc] at ha hb; omega)
        (fun r hr => ⟨p - r, by rw [mem_Icc] at hr ⊢; omega, by rw [mem_Icc] at hr; omega⟩)
        (fun a ha => ?_)
      rw [mem_Icc] at ha
      have hsub : (a : ℤ) = (p : ℤ) + (-1) * ((p - a : ℕ) : ℤ) := by omega
      have hj : jacobiSym (a : ℤ) p = -jacobiSym (((p - a : ℕ) : ℤ)) p := by
        conv_lhs => rw [hsub]
        rw [jacobiSym_mod_add_p, jacobiSym.mul_left,
          jacobiSym_neg_one_prime hp (by omega),
          (show Odd n from ⟨p / 4, by omega⟩).neg_one_pow, neg_one_mul]
      rw [hj, Nat.cast_sub (by omega)]; ring
    rw [h2, ← sum_add_distrib, mul_sum, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun r _ => by ring
  refine ⟨2 * (∑ r ∈ Icc 1 n, jacobiSym (r : ℤ) p - (reducedForms p).card), ?_⟩
  linear_combination 2 * hdir - 2 * hSa

private lemma mordell_congruence {p : ℕ} (hp : p.Prime) (hp3 : p % 4 = 3) (hgt : 3 < p) :
    (((p - 1) / 2).factorial : ZMod p) =
      (-1 : ZMod p) ^ (((reducedForms p).card + 1) / 2) := by
  have hf : Fact p.Prime := ⟨hp⟩
  set n := (p - 1) / 2
  have hpn : p = 2 * n + 1 := by omega
  have hn_odd : Odd n := ⟨p / 4, by omega⟩
  set Qp := (Icc 1 n).filter (fun r : ℕ => jacobiSym (r : ℤ) p = 1)
  set Qm := (Icc 1 n).filter (fun r : ℕ => jacobiSym (r : ℤ) p = -1)
  have hpart : Icc 1 n = Qp ∪ Qm := by
    ext r; simp only [Qp, Qm, mem_union, mem_filter, mem_Icc]
    constructor
    · intro hr
      have hnd : ¬ (p : ℤ) ∣ (r : ℤ) := fun hd =>
        Nat.not_dvd_of_pos_of_lt hr.1 (by omega) (Int.natCast_dvd_natCast.mp hd)
      exact (jacobiSym_eq_one_or_neg_one hp hnd).imp (fun h => ⟨hr, h⟩) (fun h => ⟨hr, h⟩)
    · rintro (⟨hr, _⟩ | ⟨hr, _⟩) <;> exact hr
  have hdis : Disjoint Qp Qm := by
    rw [disjoint_left]; intro r h1 h2; simp only [Qp, Qm, mem_filter] at h1 h2; omega
  set QR := (Icc 1 (p - 1)).filter (fun a : ℕ => jacobiSym (a : ℤ) p = 1)
  have hQR_eq : QR = Qp ∪ Qm.image (fun r => p - r) := by
    ext a; simp only [QR, Qp, Qm, mem_union, mem_filter, mem_image, mem_Icc]
    have hneg_j : ∀ b : ℕ, 1 ≤ b → b ≤ p - 1 →
        jacobiSym (((p - b : ℕ) : ℤ)) p = -jacobiSym (b : ℤ) p := by
      intro b _ hb2
      have hsub : ((p - b : ℕ) : ℤ) = (p : ℤ) + (-1) * (b : ℤ) := by omega
      rw [hsub, jacobiSym_mod_add_p, jacobiSym.mul_left,
        jacobiSym_neg_one_prime hp (by omega), hn_odd.neg_one_pow, neg_one_mul]
    constructor
    · rintro ⟨ha, hj⟩
      by_cases han : a ≤ n
      · exact Or.inl ⟨⟨ha.1, han⟩, hj⟩
      · right
        refine ⟨p - a, ⟨⟨by omega, by omega⟩, ?_⟩, by omega⟩
        rw [hneg_j a ha.1 ha.2, hj]
    · rintro (⟨ha, hj⟩ | ⟨r, ⟨hr, hj⟩, rfl⟩)
      · exact ⟨⟨ha.1, by omega⟩, hj⟩
      · refine ⟨⟨by omega, by omega⟩, ?_⟩
        rw [hneg_j r hr.1 (by omega), hj, neg_neg]
  have hQR_dis : Disjoint Qp (Qm.image fun r => p - r) := by
    rw [disjoint_left]; intro a h1 h2
    simp only [Qp, Qm, mem_filter, mem_image, mem_Icc] at h1 h2
    rcases h2 with ⟨r, hr, rfl⟩; omega
  have hQm_inj : Set.InjOn (fun r => p - r) ↑Qm := by
    intro r1 h1 r2 h2 heq
    simp only [Qm, mem_coe, mem_filter, mem_Icc] at h1 h2
    dsimp only at heq; omega
  have hQR_card : QR.card = n := by
    rw [hQR_eq, card_union_of_disjoint hQR_dis, card_image_of_injOn hQm_inj,
      ← card_union_of_disjoint hdis, ← hpart]
    simp
  have hQR_prod : ∏ a ∈ QR, (a : ZMod p) = 1 := by
    set P1 : Polynomial (ZMod p) := ∏ a ∈ QR, (Polynomial.X - Polynomial.C (a : ZMod p))
    set P2 : Polynomial (ZMod p) := Polynomial.X ^ n - 1
    have hP1m : P1.Monic := Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _
    have hP2m : P2.Monic := Polynomial.monic_X_pow_sub_C 1 (by omega)
    have hdeg1 : P1.natDegree = n := by
      rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _]
      have h1 : ∀ a ∈ QR, (Polynomial.X - Polynomial.C (a : ZMod p)).natDegree = 1 :=
        fun a _ => Polynomial.natDegree_X_sub_C _
      rw [sum_congr rfl h1, sum_const, hQR_card, smul_eq_mul, mul_one]
    have hdeg2 : P2.natDegree = n := Polynomial.natDegree_X_pow_sub_C
    have hinjZ : Set.InjOn (fun a : ℕ => (a : ZMod p)) ↑QR := by
      intro a1 h1 a2 h2 heq
      simp only [QR, mem_coe, mem_filter, mem_Icc] at h1 h2
      have hm := (ZMod.natCast_eq_natCast_iff' a1 a2 p).mp heq
      rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hm
    have hdvd : P1 ∣ P2 := by
      have himg : P1 = ∏ z ∈ QR.image (fun a : ℕ => (a : ZMod p)),
          (Polynomial.X - Polynomial.C z) :=
        (prod_image (f := fun z : ZMod p => Polynomial.X - Polynomial.C z) hinjZ).symm
      rw [himg]
      refine Finset.prod_dvd_of_coprime (fun u _ v _ huv => ?_) (fun z hz => ?_)
      · have hsub : u - v ≠ 0 := sub_ne_zero.mpr huv
        refine ⟨-Polynomial.C (u - v)⁻¹, Polynomial.C (u - v)⁻¹, ?_⟩
        have hmul : Polynomial.C (u - v)⁻¹ * Polynomial.C (u - v) = 1 := by
          rw [← map_mul, inv_mul_cancel₀ hsub, map_one]
        calc -Polynomial.C (u - v)⁻¹ * (Polynomial.X - Polynomial.C u) +
                Polynomial.C (u - v)⁻¹ * (Polynomial.X - Polynomial.C v)
            = Polynomial.C (u - v)⁻¹ * (Polynomial.C u - Polynomial.C v) := by ring
          _ = 1 := by rw [← map_sub, hmul]
      · rcases mem_image.mp hz with ⟨a, ha, rfl⟩
        rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
        simp only [P2, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
          Polynomial.eval_one]
        have heul := jacobiSym_euler hp (by omega) (a : ℤ)
        rw [(mem_filter.mp ha).2] at heul
        simpa [n] using sub_eq_zero.mpr heul.symm
    have hP_eq : P1 = P2 := by
      rcases hdvd with ⟨R, hR⟩
      have hR0 : R ≠ 0 := fun h => by simp [h, hP2m.ne_zero] at hR
      have hdegR : R.natDegree = 0 := by
        have := Polynomial.natDegree_mul hP1m.ne_zero hR0
        rw [← hR, hdeg1, hdeg2] at this; omega
      rw [Polynomial.eq_C_of_natDegree_eq_zero hdegR] at hR
      have hlc := congr_arg Polynomial.leadingCoeff hR
      rw [hP2m.leadingCoeff, Polynomial.leadingCoeff_mul, hP1m.leadingCoeff, one_mul,
        Polynomial.leadingCoeff_C] at hlc
      rw [hR, ← hlc, map_one, mul_one]
    have hev0 := congr_arg (Polynomial.eval (0 : ZMod p)) hP_eq
    simp only [P1, P2, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_one, zero_sub,
      zero_pow (by omega : n ≠ 0)] at hev0
    have hneg_prod : ∏ a ∈ QR, -(a : ZMod p) = (-1 : ZMod p) ^ n * ∏ a ∈ QR, (a : ZMod p) := by
      conv_lhs => arg 2; ext a; rw [neg_eq_neg_one_mul]
      rw [prod_mul_distrib, prod_const, hQR_card]
    rw [hneg_prod, hn_odd.neg_one_pow, neg_one_mul] at hev0
    exact neg_inj.mp hev0
  have hfac_eq : (n.factorial : ZMod p) = (-1 : ZMod p) ^ Qm.card := by
    have hfac_prod : (n.factorial : ZMod p) = ∏ r ∈ Icc 1 n, (r : ZMod p) := by
      have : ∀ m : ℕ, m.factorial = ∏ r ∈ Icc 1 m, r := by
        intro m; induction m with
        | zero => simp
        | succ m ih =>
          have hsp : Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := by
            ext r; simp only [mem_Icc, mem_insert]; omega
          rw [Nat.factorial_succ, ih, hsp, prod_insert (by simp)]
      rw [this n, Nat.cast_prod]
    rw [hQR_eq, prod_union hQR_dis, prod_image hQm_inj] at hQR_prod
    have hpm_prod : ∏ r ∈ Qm, ((p - r : ℕ) : ZMod p) =
        (-1 : ZMod p) ^ Qm.card * ∏ r ∈ Qm, (r : ZMod p) := by
      have hterm : ∀ r ∈ Qm, ((p - r : ℕ) : ZMod p) = (-1 : ZMod p) * (r : ZMod p) := by
        intro r hr
        have hrle : r ≤ p := by have := (mem_Icc.mp (mem_filter.mp hr).1).2; omega
        rw [Nat.cast_sub hrle, ZMod.natCast_self, zero_sub, neg_one_mul]
      rw [prod_congr rfl hterm, prod_mul_distrib, prod_const]
    rw [hpm_prod, ← mul_assoc, mul_comm (∏ r ∈ Qp, _), mul_assoc,
      ← prod_union hdis, ← hpart, ← hfac_prod] at hQR_prod
    have hpm_sq : ((-1 : ZMod p) ^ Qm.card) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
    calc (n.factorial : ZMod p)
        = ((-1 : ZMod p) ^ Qm.card) ^ 2 * (n.factorial : ZMod p) := by rw [hpm_sq, one_mul]
      _ = (-1 : ZMod p) ^ Qm.card * ((-1 : ZMod p) ^ Qm.card * (n.factorial : ZMod p)) := by ring
      _ = (-1 : ZMod p) ^ Qm.card := by rw [hQR_prod, mul_one]
  have hcard_sum : Qp.card + Qm.card = n := by
    rw [← card_union_of_disjoint hdis, ← hpart]; simp
  have hSr_eq : ∑ r ∈ Icc 1 n, jacobiSym (r : ℤ) p = (n : ℤ) - 2 * (Qm.card : ℤ) := by
    rw [hpart, sum_union hdis]
    have h1 : ∑ r ∈ Qp, jacobiSym (r : ℤ) p = (Qp.card : ℤ) := by
      rw [sum_congr rfl fun r hr => (mem_filter.mp hr).2, sum_const, nsmul_eq_mul, mul_one]
    have h2 : ∑ r ∈ Qm, jacobiSym (r : ℤ) p = -(Qm.card : ℤ) := by
      rw [sum_congr rfl fun r hr => (mem_filter.mp hr).2, sum_const, nsmul_eq_mul, mul_neg_one]
    rw [h1, h2]; omega
  have hhalf := two_sub_jacobiTwo_mul_classNum hp hp3 hgt
  rw [hSr_eq] at hhalf
  set hp_num := (reducedForms p).card
  have hpar : Qm.card % 2 = ((hp_num + 1) / 2) % 2 := by
    have hmod8 : p % 8 = 3 ∨ p % 8 = 7 := by omega
    have hj2 : jacobiSym 2 p = if p % 8 = 7 then 1 else -1 := by
      rw [jacobiSym.at_two (hp.odd_of_ne_two (by omega)), ZMod.χ₈_nat_eq_if_mod_eight]
      split_ifs <;> omega
    rw [hj2] at hhalf
    rcases hmod8 with h3 | h7
    · rw [if_neg (by omega)] at hhalf
      omega
    · rw [if_pos h7] at hhalf
      omega
  rw [hfac_eq]
  have hpow_mod : ∀ k : ℕ, (-1 : ZMod p) ^ k = (-1 : ZMod p) ^ (k % 2) := fun k => by
    conv_lhs => rw [← Nat.div_add_mod k 2]
    rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul]
  rw [hpow_mod Qm.card, hpow_mod ((hp_num + 1) / 2), hpar]

/-! ## Section 3. Euler-criterion congruences modulo `p` for `det M_p` and `det M_p^+` -/

private def mpMat (p n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
  Matrix.of fun i j => if i.val = 0 then 1 else jacobiSym ((i : ℤ) - (j : ℤ)) p

private def mppMat (p n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
  Matrix.of fun i j => if i.val = 0 then 1 else jacobiSym ((i : ℤ) + (j : ℤ)) p

private noncomputable def deltaP (p : ℕ) : ℤ :=
  if p % 4 = 1 then (-1 : ℤ) ^ ((p - 1) / 4) else (-1 : ℤ) ^ (((reducedForms p).card - 1) / 2)

private lemma classNum_pos {p : ℕ} (hp3 : p % 4 = 3) (hgt : 3 < p) :
    1 ≤ (reducedForms p).card := by
  set c : ℕ := (p + 1) / 4
  have h4 : 4 * (c : ℤ) = (p : ℤ) + 1 := by omega
  have hmem : ((1 : ℤ), (1 : ℤ), (c : ℤ)) ∈ reducedForms p := by
    rw [mem_reducedForms_iff hgt]
    dsimp only [IsRedForm, IsForm]
    refine ⟨⟨one_pos, by omega, by omega⟩, by norm_num, by omega, fun _ => by norm_num⟩
  exact Finset.card_pos.mpr ⟨_, hmem⟩

private lemma classNum_odd {p : ℕ} (hp : p.Prime) (hp3 : p % 4 = 3) (hgt : 3 < p) :
    Odd (reducedForms p).card := by
  have hhalf := two_sub_jacobiTwo_mul_classNum hp hp3 hgt
  set n := (p - 1) / 2
  have hn_odd : Odd n := ⟨p / 4, by omega⟩
  have hSr_odd : (∑ r ∈ Icc 1 n, jacobiSym (r : ℤ) p) % 2 = 1 := by
    have hcongr : ∑ r ∈ Icc 1 n, (jacobiSym (r : ℤ) p % 2) = (n : ℤ) := by
      have h1 : ∀ r ∈ Icc 1 n, jacobiSym (r : ℤ) p % 2 = 1 := by
        intro r hr
        rw [mem_Icc] at hr
        have hnd : ¬ (p : ℤ) ∣ (r : ℤ) := fun hd =>
          Nat.not_dvd_of_pos_of_lt hr.1 (by omega) (Int.natCast_dvd_natCast.mp hd)
        rcases jacobiSym_eq_one_or_neg_one hp hnd with h | h <;> rw [h] <;> norm_num
      rw [sum_congr rfl h1]; simp
    have hmod_sum : ∀ s : Finset ℕ,
        (∑ r ∈ s, jacobiSym (r : ℤ) p) % 2 = (∑ r ∈ s, (jacobiSym (r : ℤ) p % 2)) % 2 := by
      intro s; induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih => rw [sum_insert ha, sum_insert ha, Int.add_emod, ih]; omega
    rw [hmod_sum, hcongr]
    rcases hn_odd with ⟨k, hk⟩; omega
  have hj2 : jacobiSym 2 p = 1 ∨ jacobiSym 2 p = -1 :=
    jacobiSym_eq_one_or_neg_one hp fun hd => by
      have := Nat.le_of_dvd (Nat.succ_pos 1) (Int.natCast_dvd_natCast.mp hd); omega
  refine ⟨((reducedForms p).card - 1) / 2, ?_⟩
  rcases hj2 with h | h <;> (rw [h] at hhalf; omega)

/-- Superfactorial product cancellation `∏_{k=1}^n C(n, k) * n! * (∏_{m<n} m!)^2 = (n!)^n`. -/
private lemma prod_choose_mul_superfac (n : ℕ) :
    (∏ k ∈ range n, n.choose (k + 1)) * n.factorial *
      (∏ m ∈ range n, m.factorial) ^ 2 = n.factorial ^ n := by
  have h1 : ∏ m ∈ range n, m.factorial = ∏ k ∈ range n, (n - 1 - k).factorial := by
    symm
    refine prod_bij (fun k _ => n - 1 - k)
      (fun k hk => mem_range.mpr (by have := mem_range.mp hk; omega))
      (fun k1 h1 k2 h2 heq => by rw [mem_range] at h1 h2; omega)
      (fun m hm => ⟨n - 1 - m, mem_range.mpr (by have := mem_range.mp hm; omega),
        by have := mem_range.mp hm; omega⟩)
      (fun _ _ => rfl)
  have h2 : ∀ q : ℕ, q.factorial * ∏ r ∈ range q, r.factorial =
      ∏ k ∈ range q, (k + 1).factorial := by
    intro q; induction q with
    | zero => simp
    | succ m ih =>
      rw [prod_range_succ, prod_range_succ (fun k => (k + 1).factorial) m,
        show (m + 1).factorial * ((∏ x ∈ range m, x.factorial) * m.factorial) =
          (m.factorial * ∏ x ∈ range m, x.factorial) * (m + 1).factorial by ring, ih]
  calc (∏ k ∈ range n, n.choose (k + 1)) * n.factorial * (∏ m ∈ range n, m.factorial) ^ 2
      = (∏ k ∈ range n, n.choose (k + 1)) *
          (n.factorial * ∏ m ∈ range n, m.factorial) *
          (∏ k ∈ range n, (n - 1 - k).factorial) := by rw [← h1, sq]; ring
    _ = ∏ k ∈ range n, (n.choose (k + 1) * (k + 1).factorial * (n - 1 - k).factorial) := by
          rw [h2 n, ← prod_mul_distrib, ← prod_mul_distrib]
    _ = ∏ _k ∈ range n, n.factorial := by
          refine prod_congr rfl fun k hk => ?_
          have hlt : k + 1 ≤ n := by have := mem_range.mp hk; omega
          have hsub : n - 1 - k = n - (k + 1) := by omega
          rw [hsub]
          exact Nat.choose_mul_factorial_mul_factorial hlt
    _ = n.factorial ^ n := by simp

private lemma prod_Ioi_consec {R : Type*} [CommRing R] (m : ℕ) :
    ∏ i : Fin m, ∏ j ∈ Ioi i, ((j.val : R) - (i.val : R)) =
      ((∏ k ∈ range m, k.factorial : ℕ) : R) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.prod_univ_castSucc, prod_range_succ, Nat.cast_mul]
    have hlast : ∏ j ∈ Ioi (Fin.last m), ((j.val : R) - ((Fin.last m).val : R)) = 1 := by
      convert prod_empty
      ext j; simp [Fin.le_last]
    rw [hlast, mul_one]
    have hstep : ∀ i : Fin m,
        ∏ j ∈ Ioi i.castSucc, ((j.val : R) - (i.castSucc.val : R)) =
          (∏ j ∈ Ioi i, ((j.val : R) - (i.val : R))) * (((m - i.val : ℕ) : R)) := by
      intro i
      have hset : Ioi i.castSucc = insert (Fin.last m) ((Ioi i).map Fin.castSuccEmb) := by
        ext j
        simp only [mem_Ioi, mem_insert, Finset.mem_map, Fin.castSuccEmb_apply]
        refine Fin.lastCases ?_ (fun j0 => ?_) j
        · simp [Fin.castSucc_lt_last]
        · simp [Fin.castSucc_lt_castSucc_iff, (Fin.castSucc_lt_last j0).ne]
      have hnot : Fin.last m ∉ (Ioi i).map Fin.castSuccEmb := by simp
      rw [hset, prod_insert hnot, prod_map, mul_comm]
      congr 1
      simp [Nat.cast_sub (Nat.le_of_lt i.isLt)]
    rw [prod_congr rfl fun i _ => hstep i, prod_mul_distrib, ih]
    congr 1
    have hfac : ∏ i : Fin m, ((m - i.val : ℕ) : R) = ((m.factorial : ℕ) : R) := by
      rw [← Nat.cast_prod]
      congr 1
      have hsum : ∏ i : Fin m, (m - i.val) = ∏ k ∈ Icc 1 m, k := by
        rw [Fin.prod_univ_eq_prod_range (fun i => m - i) m]
        refine prod_bij (fun i _ => m - i)
          (fun i hi => mem_Icc.mpr ⟨by have := mem_range.mp hi; omega, by omega⟩)
          (fun i1 h1 i2 h2 heq => by rw [mem_range] at h1 h2; omega)
          (fun k hk => ⟨m - k, mem_range.mpr (by rw [mem_Icc] at hk; omega),
            by rw [mem_Icc] at hk; omega⟩)
          (fun _ _ => rfl)
      rw [hsum]
      clear ih hlast hstep hsum
      induction m with
      | zero => simp
      | succ r ihr =>
        have hsp : Icc 1 (r + 1) = insert (r + 1) (Icc 1 r) := by
          ext k; simp only [mem_Icc, mem_insert]; omega
        rw [hsp, prod_insert (by simp), Nat.factorial_succ, ihr]
    exact hfac

/-- Universal binomial determinant:
`det [if i=0 then 1 else (i + s*j)^n]_{0≤i,j≤n} = (-1)^(n*(n-1)/2) * s^(n*(n+1)/2) * (n!)^n`. -/
private lemma det_firstRowOnes_pow {R : Type*} [CommRing R] (n : ℕ) (s : R) :
    (Matrix.of fun i j : Fin (n + 1) =>
      if i.val = 0 then (1 : R) else ((i.val : R) + s * (j.val : R)) ^ n).det =
      (-1 : R) ^ (n * (n - 1) / 2) * s ^ (n * (n + 1) / 2) * (n.factorial : R) ^ n := by
  let L : Matrix (Fin (n + 1)) (Fin (n + 1)) R := Matrix.of fun i k =>
    if i.val = 0 then (if k.val = 0 then 1 else 0)
    else (n.choose k.val : R) * (i.val : R) ^ (n - k.val)
  let V : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
    (Matrix.vandermonde fun j : Fin (n + 1) => s * (j.val : R)).transpose
  have hfac : (Matrix.of fun i j : Fin (n + 1) =>
      if i.val = 0 then (1 : R) else ((i.val : R) + s * (j.val : R)) ^ n) = L * V := by
    ext i j
    simp only [Matrix.of_apply, Matrix.mul_apply, L, V, Matrix.transpose_apply,
      Matrix.vandermonde_apply]
    by_cases hi0 : i.val = 0
    · simp only [hi0, ↓reduceIte]
      rw [sum_eq_single 0]
      · simp
      · intro k _ hk0
        have hkv : k.val ≠ 0 := fun h => hk0 (Fin.ext h)
        simp [hkv]
      · simp
    · simp only [hi0, ↓reduceIte]
      rw [add_comm, add_pow, Fin.sum_univ_eq_sum_range
        (fun k => (n.choose k : R) * (i.val : R) ^ (n - k) * (s * (j.val : R)) ^ k)]
      refine sum_congr rfl fun k _ => by ring
  rw [hfac, Matrix.det_mul]
  have hV : V.det = s ^ (n * (n + 1) / 2) *
      ((∏ k ∈ range (n + 1), k.factorial : ℕ) : R) := by
    dsimp only [V]
    rw [Matrix.det_transpose, Matrix.det_vandermonde]
    have hfactor_s : ∀ i : Fin (n + 1),
        ∏ j ∈ Ioi i, (s * (j.val : R) - s * (i.val : R)) =
          s ^ (n - i.val) * ∏ j ∈ Ioi i, ((j.val : R) - (i.val : R)) := by
      intro i
      have h1 : ∀ j ∈ Ioi i, s * (j.val : R) - s * (i.val : R) =
          s * ((j.val : R) - (i.val : R)) := fun _ _ => by ring
      have hc : (Ioi i).card = n - i.val := by simp
      rw [prod_congr rfl h1, prod_mul_distrib, prod_const, hc]
    rw [prod_congr rfl fun i _ => hfactor_s i, prod_mul_distrib, prod_Ioi_consec (n + 1)]
    congr 1
    rw [Finset.prod_pow_eq_pow_sum]
    congr 1
    have hsum_tri : ∀ m : ℕ, ∑ i : Fin (m + 1), (m - i.val) = m * (m + 1) / 2 := by
      intro m
      induction m with
      | zero => simp
      | succ r ihr =>
        rw [Fin.sum_univ_succ]
        simp only [Fin.val_zero, tsub_zero, Fin.val_succ, Nat.succ_sub_succ_eq_sub]
        rw [ihr]
        have h2 : 2 * (r * (r + 1) / 2) = r * (r + 1) := by
          rw [mul_comm r (r + 1)]
          exact Nat.mul_div_cancel' (Nat.even_mul_pred_self (r + 1)).two_dvd
        have h2' : 2 * ((r + 1) * (r + 2) / 2) = (r + 1) * (r + 2) := by
          rw [mul_comm (r + 1) (r + 2)]
          exact Nat.mul_div_cancel' (Nat.even_mul_pred_self (r + 2)).two_dvd
        have : 2 * (r + 1 + r * (r + 1) / 2) = 2 * ((r + 1) * (r + 2) / 2) := by linarith
        exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2) this
    exact hsum_tri n
  have hrev_sign : ∀ (m : ℕ) (M : Matrix (Fin m) (Fin m) R),
      (Matrix.of fun i k : Fin m => M i k.rev).det =
        (-1 : R) ^ (m * (m - 1) / 2) * M.det := by
    intro m M
    let revPerm : Equiv.Perm (Fin m) :=
      { toFun := Fin.rev, invFun := Fin.rev, left_inv := Fin.rev_rev, right_inv := Fin.rev_rev }
    have hsub : (Matrix.of fun i k : Fin m => M i k.rev) = M.submatrix id revPerm := rfl
    rw [hsub, Matrix.det_permute' revPerm M]
    let revOf : ∀ k : ℕ, Equiv.Perm (Fin k) := fun k =>
      { toFun := Fin.rev, invFun := Fin.rev, left_inv := Fin.rev_rev, right_inv := Fin.rev_rev }
    have hsign_rev : ∀ k : ℕ,
        ((Equiv.Perm.sign (revOf k) : ℤ) : R) = (-1 : R) ^ (k * (k - 1) / 2) := by
      intro k
      induction k using Nat.strong_induction_on with
      | h k ih =>
        rcases k with _ | _ | e
        · have : revOf 0 = 1 := Subsingleton.elim _ _; simp [this]
        · have : revOf 1 = 1 := Subsingleton.elim _ _; simp [this]
        · let emb : Fin e ⊕ Fin 2 ≃ Fin (e + 2) :=
            { toFun := fun s => match s with
                | Sum.inl t => t.castSucc.succ
                | Sum.inr a => if a.val = 0 then 0 else Fin.last (e + 1)
              invFun := fun i => Fin.cases (Sum.inr 0)
                (fun j => Fin.lastCases (Sum.inr 1) (fun t => Sum.inl t) j) i
              left_inv := fun s => by
                rcases s with t | ⟨_ | ⟨_ | q⟩, hq⟩
                · simp
                · rfl
                · have hl : (Fin.last (e + 1) : Fin (e + 2)) = (Fin.last e).succ := rfl
                  dsimp only
                  rw [if_neg (Nat.succ_ne_zero 0), hl, Fin.cases_succ, Fin.lastCases_last]
                  exact congr_arg Sum.inr rfl
                · omega
              right_inv := fun i => by
                refine Fin.cases rfl (fun j => ?_) i
                refine Fin.lastCases ?_ (fun t => by simp) j
                have hl : (Fin.last (e + 1) : Fin (e + 2)) = (Fin.last e).succ := rfl
                dsimp only; rw [hl, Fin.cases_succ, Fin.lastCases_last]; rfl }
          let inner : Equiv.Perm (Fin (e + 2)) := emb.permCongr (Equiv.Perm.sumCongr (revOf e) 1)
          have hne0l : (0 : Fin (e + 2)) ≠ Fin.last (e + 1) := by simp [Fin.ext_iff]
          have hperm_eq : revOf (e + 2) = Equiv.swap 0 (Fin.last (e + 1)) * inner := by
            ext i
            simp only [revOf, Equiv.Perm.mul_apply, inner, Equiv.permCongr_apply, emb,
              Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
            refine Fin.cases (by simp [Fin.rev_zero]) (fun j => ?_) i
            refine Fin.lastCases ?_ (fun t => ?_) j
            · change (Fin.last (e + 1)).rev.val = _
              rw [Fin.rev_last, Fin.cases_succ, Fin.lastCases_last]
              simp [Equiv.swap_apply_right]
            · rw [Fin.cases_succ, Fin.lastCases_castSucc]
              change t.castSucc.succ.rev.val =
                (Equiv.swap (0 : Fin (e + 2)) (Fin.last (e + 1)) t.rev.castSucc.succ).val
              have h1 : t.rev.castSucc.succ ≠ 0 := Fin.succ_ne_zero _
              have h2 : t.rev.castSucc.succ ≠ Fin.last (e + 1) := fun h => by
                have hv : t.rev.val + 1 = e + 1 := congr_arg Fin.val h
                have := t.rev.isLt; omega
              rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
              simp only [Fin.val_rev, Fin.val_succ, Fin.val_castSucc]
              have := t.isLt; omega
          have hsign_mul : ((Equiv.Perm.sign (revOf (e + 2)) : ℤ) : R) =
              -((Equiv.Perm.sign (revOf e) : ℤ) : R) := by
            rw [hperm_eq, map_mul, Equiv.Perm.sign_swap hne0l, Equiv.Perm.sign_permCongr,
              Equiv.Perm.sign_sumCongr, map_one, mul_one, Units.val_mul, Units.val_neg,
              Units.val_one, Int.cast_mul, Int.cast_neg, Int.cast_one, neg_one_mul]
          have htri : (e + 2) * (e + 1) / 2 = e * (e - 1) / 2 + (2 * e + 1) := by
            have h1 : 2 * (e * (e - 1) / 2) = e * (e - 1) :=
              Nat.mul_div_cancel' (Nat.even_mul_pred_self e).two_dvd
            have h2 : 2 * ((e + 2) * (e + 1) / 2) = (e + 2) * (e + 1) :=
              Nat.mul_div_cancel' (Nat.even_mul_pred_self (e + 2)).two_dvd
            rcases e with _ | e0
            · simp
            · have he1 : e0 + 1 - 1 = e0 := rfl
              rw [he1] at h1 ⊢
              have : 2 * ((e0 + 1 + 2) * (e0 + 1 + 1) / 2) =
                  2 * ((e0 + 1) * e0 / 2 + (2 * (e0 + 1) + 1)) := by linarith
              omega
          rw [hsign_mul, ih e (by omega), show e + 2 - 1 = e + 1 by omega, htri,
            pow_add, pow_add, pow_mul]
          simp
    rw [hsign_rev m]
  have hL : L.det = (-1 : R) ^ (n * (n - 1) / 2) *
      ((∏ k ∈ range n, n.choose (k + 1) : ℕ) : R) *
      ((∏ k ∈ range n, k.factorial : ℕ) : R) := by
    rw [Matrix.det_succ_row_zero]
    rw [sum_eq_single 0]
    · simp only [Fin.val_zero, pow_zero, one_mul, L, Matrix.of_apply, ↓reduceIte,
        Fin.succAbove_zero]
      have hsub_eq : (Matrix.of fun i k : Fin n =>
          (n.choose k.succ.val : R) * (i.succ.val : R) ^ (n - k.succ.val)) =
          (Matrix.of fun i k : Fin n => (i.succ.val : R) ^ (n - 1 - k.val)) *
            Matrix.diagonal (fun k : Fin n => (n.choose (k.val + 1) : R)) := by
        ext i k
        simp only [Matrix.of_apply, Matrix.mul_diagonal, Fin.val_succ]
        have hsub : n - (k.val + 1) = n - 1 - k.val := by omega
        rw [hsub, mul_comm]
      have hsub_L : L.submatrix Fin.succ Fin.succ =
          Matrix.of fun i k : Fin n =>
            (n.choose k.succ.val : R) * (i.succ.val : R) ^ (n - k.succ.val) := by
        ext i k; simp [L, Fin.succ_ne_zero]
      rw [hsub_L, hsub_eq, Matrix.det_mul, Matrix.det_diagonal]
      have hdiag : ∏ k : Fin n, (n.choose (k.val + 1) : R) =
          ((∏ k ∈ range n, n.choose (k + 1) : ℕ) : R) := by
        rw [Nat.cast_prod, Fin.prod_univ_eq_prod_range (fun k => (n.choose (k + 1) : R))]
      have hvand : (Matrix.of fun i k : Fin n => (i.succ.val : R) ^ (n - 1 - k.val)) =
          Matrix.of fun i k : Fin n =>
            (Matrix.vandermonde fun i : Fin n => (i.succ.val : R)) i k.rev := by
        ext i k; simp only [Matrix.of_apply, Matrix.vandermonde_apply, Fin.val_rev]
        congr 1; omega
      have hvand_det : (Matrix.vandermonde fun i : Fin n => (i.succ.val : R)).det =
          ((∏ k ∈ range n, k.factorial : ℕ) : R) := by
        rw [Matrix.det_vandermonde]
        have hshift : ∀ i : Fin n, ∀ j ∈ Ioi i,
            (j.succ.val : R) - (i.succ.val : R) = (j.val : R) - (i.val : R) := by
          intro i j _; simp
        rw [prod_congr rfl fun i _ => prod_congr rfl (hshift i), prod_Ioi_consec n]
      rw [hdiag, hvand, hrev_sign, hvand_det]
      ring
    · intro k _ hk0
      have hkv : k.val ≠ 0 := fun h => hk0 (Fin.ext h)
      simp only [L, Matrix.of_apply, Fin.val_zero, ↓reduceIte, if_neg hkv, mul_zero, zero_mul]
    · simp
  rw [hL, hV]
  have hsuper : ((∏ k ∈ range n, n.choose (k + 1) : ℕ) : R) *
      ((∏ k ∈ range n, k.factorial : ℕ) : R) *
      ((∏ k ∈ range (n + 1), k.factorial : ℕ) : R) = (n.factorial : R) ^ n := by
    rw [prod_range_succ (fun k => k.factorial) n]
    have hN := congr_arg (Nat.cast : ℕ → R) (prod_choose_mul_superfac n)
    simp only [Nat.cast_mul, Nat.cast_pow] at hN ⊢
    linear_combination hN
  calc (-1 : R) ^ (n * (n - 1) / 2) * ((∏ k ∈ range n, n.choose (k + 1) : ℕ) : R) *
          ((∏ k ∈ range n, k.factorial : ℕ) : R) *
          (s ^ (n * (n + 1) / 2) * ((∏ k ∈ range (n + 1), k.factorial : ℕ) : R))
      = (-1 : R) ^ (n * (n - 1) / 2) * s ^ (n * (n + 1) / 2) *
          (((∏ k ∈ range n, n.choose (k + 1) : ℕ) : R) *
            ((∏ k ∈ range n, k.factorial : ℕ) : R) *
            ((∏ k ∈ range (n + 1), k.factorial : ℕ) : R)) := by ring
    _ = (-1 : R) ^ (n * (n - 1) / 2) * s ^ (n * (n + 1) / 2) * (n.factorial : R) ^ n := by
        rw [hsuper]

private lemma mpMat_det_mod_p {p : ℕ} (hp : p.Prime) (hgt : 3 < p) :
    (((mpMat p ((p - 1) / 2)).det : ℤ) : ZMod p) = (deltaP p : ZMod p) := by
  have hf : Fact p.Prime := ⟨hp⟩
  set n := (p - 1) / 2
  have hp2 : p ≠ 2 := by omega
  have hpn : p = 2 * n + 1 := by rcases hp.odd_of_ne_two hp2 with ⟨k, rfl⟩; omega
  have hmap : (((mpMat p n).det : ℤ) : ZMod p) =
      (Matrix.of fun i j : Fin (n + 1) =>
        if i.val = 0 then (1 : ZMod p)
        else ((i.val : ZMod p) + (-1) * (j.val : ZMod p)) ^ n).det := by
    change (Int.castRingHom (ZMod p)) (mpMat p n).det = _
    rw [RingHom.map_det]
    congr 1; ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, eq_intCast, mpMat, Matrix.of_apply]
    split_ifs with hi
    · simp
    · rw [jacobiSym_euler hp hp2]
      congr 1; push_cast; ring
  have hpow_neg : (-1 : ZMod p) ^ (n * (n - 1) / 2) * (-1 : ZMod p) ^ (n * (n + 1) / 2) =
      (-1 : ZMod p) ^ n := by
    rw [← pow_add]
    have hsum : n * (n - 1) / 2 + n * (n + 1) / 2 = n * n := by
      have h1 : 2 * (n * (n - 1) / 2) = n * (n - 1) :=
        Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
      have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := by
        rw [mul_comm n (n + 1)]
        exact Nat.mul_div_cancel' (Nat.even_mul_pred_self (n + 1)).two_dvd
      rcases n with _ | k
      · simp
      · simp only [Nat.add_sub_cancel] at h1 ⊢
        have : 2 * ((k + 1) * k / 2 + (k + 1) * (k + 1 + 1) / 2) = 2 * ((k + 1) * (k + 1)) := by
          linarith
        omega
    rw [hsum]
    rcases Nat.even_or_odd n with hev | hod
    · rw [(hev.mul_left n).neg_one_pow, hev.neg_one_pow]
    · rw [(hod.mul hod).neg_one_pow, hod.neg_one_pow]
  rw [hmap, det_firstRowOnes_pow n (-1 : ZMod p), hpow_neg]
  have hwil_half : (-1 : ZMod p) ^ n * (n.factorial : ZMod p) ^ 2 = -1 := by
    have hwil : ((p - 1).factorial : ZMod p) = -1 := ZMod.wilsons_lemma p
    have hsplit : ((p - 1).factorial : ZMod p) =
        (∏ r ∈ Icc 1 n, (r : ZMod p)) * (∏ r ∈ Icc (n + 1) (2 * n), (r : ZMod p)) := by
      have hfac : ∀ m : ℕ, (m.factorial : ZMod p) = ∏ r ∈ Icc 1 m, (r : ZMod p) := by
        intro m; induction m with
        | zero => simp
        | succ m ih =>
          have hsp : Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := by
            ext r; simp only [mem_Icc, mem_insert]; omega
          rw [Nat.factorial_succ, Nat.cast_mul, ih, hsp, prod_insert (by simp)]
      have hpm : p - 1 = 2 * n := by omega
      have hunion : Icc 1 (2 * n) = Icc 1 n ∪ Icc (n + 1) (2 * n) := by
        ext r; simp only [mem_Icc, mem_union]; omega
      have hdis : Disjoint (Icc 1 n) (Icc (n + 1) (2 * n)) := by
        rw [disjoint_left]; intro r h1 h2; simp only [mem_Icc] at h1 h2; omega
      rw [hpm, hfac (2 * n), hunion, prod_union hdis]
    have h1 : ∏ r ∈ Icc 1 n, (r : ZMod p) = (n.factorial : ZMod p) := by
      clear hwil hsplit
      induction n with
      | zero => simp
      | succ m ih =>
        have hsp : Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := by
          ext r; simp only [mem_Icc, mem_insert]; omega
        rw [hsp, prod_insert (by simp), ih, Nat.factorial_succ, Nat.cast_mul]
    have h2 : ∏ r ∈ Icc (n + 1) (2 * n), (r : ZMod p) =
        (-1 : ZMod p) ^ n * ∏ r ∈ Icc 1 n, (r : ZMod p) := by
      have hbij : ∏ r ∈ Icc (n + 1) (2 * n), (r : ZMod p) =
          ∏ k ∈ Icc 1 n, (-1 : ZMod p) * (k : ZMod p) := by
        refine prod_bij (fun r _ => p - r) (fun r hr => by rw [mem_Icc] at hr ⊢; omega)
          (fun r1 h1 r2 h2 heq => by rw [mem_Icc] at h1 h2; omega)
          (fun k hk => ⟨p - k, by rw [mem_Icc] at hk ⊢; omega, by rw [mem_Icc] at hk; omega⟩)
          (fun r hr => ?_)
        rw [mem_Icc] at hr
        rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub, neg_one_mul, neg_neg]
      have hc : ∏ _k ∈ Icc 1 n, (-1 : ZMod p) = (-1 : ZMod p) ^ n := by simp
      rw [hbij, prod_mul_distrib, hc]
    rw [hsplit, h2, h1] at hwil
    linear_combination hwil
  dsimp only [deltaP]
  have hmod4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
  rcases hmod4 with h1 | h3
  · rw [if_pos h1]
    set q := (p - 1) / 4
    have hnq : n = 2 * q := by omega
    have hev : Even n := ⟨q, by omega⟩
    rw [hev.neg_one_pow, one_mul] at hwil_half ⊢
    conv_lhs => rw [hnq, pow_mul]
    rw [← hnq, hwil_half]; push_cast; rfl
  · have hne1 : p % 4 ≠ 1 := by omega
    rw [if_neg hne1]
    set q := (p - 3) / 4
    have hnq : n = 2 * q + 1 := by omega
    have hod : Odd n := ⟨q, hnq⟩
    rw [hod.neg_one_pow, neg_one_mul] at hwil_half ⊢
    have hsq1 : (n.factorial : ZMod p) ^ 2 = 1 := neg_inj.mp hwil_half
    have hfn : (n.factorial : ZMod p) ^ n = (n.factorial : ZMod p) := by
      conv_lhs => rw [hnq, pow_succ, pow_mul]
      rw [← hnq, hsq1, one_pow, one_mul]
    rw [hfn, mordell_congruence hp h3 hgt]
    have hcpos := classNum_pos h3 hgt
    have hcodd := classNum_odd hp h3 hgt
    have hstep : ((reducedForms p).card + 1) / 2 = ((reducedForms p).card - 1) / 2 + 1 := by
      rcases hcodd with ⟨m, hm⟩; omega
    rw [hstep, pow_succ]
    push_cast; ring

private lemma mppMat_det_mod_p {p : ℕ} (hp : p.Prime) (hgt : 3 < p) :
    (((mppMat p ((p - 1) / 2)).det : ℤ) : ZMod p) =
      (2 : ZMod p) ^ ((p - 1) / 2) * (deltaP p : ZMod p) := by
  set n := (p - 1) / 2
  have hp2 : p ≠ 2 := by omega
  have hmap : (((mppMat p n).det : ℤ) : ZMod p) =
      (Matrix.of fun i j : Fin (n + 1) =>
        if i.val = 0 then (1 : ZMod p) else ((i.val : ZMod p) + 1 * (j.val : ZMod p)) ^ n).det := by
    change (Int.castRingHom (ZMod p)) (mppMat p n).det = _
    rw [RingHom.map_det]
    congr 1; ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, eq_intCast, mppMat, Matrix.of_apply]
    split_ifs with hi
    · simp
    · rw [jacobiSym_euler hp hp2]
      congr 1; push_cast; ring
  have hmp : (((mpMat p n).det : ℤ) : ZMod p) =
      (-1 : ZMod p) ^ (n * (n - 1) / 2) * (-1 : ZMod p) ^ (n * (n + 1) / 2) *
        (n.factorial : ZMod p) ^ n := by
    rw [← det_firstRowOnes_pow n (-1 : ZMod p)]
    change (Int.castRingHom (ZMod p)) (mpMat p n).det = _
    rw [RingHom.map_det]
    congr 1; ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, eq_intCast, mpMat, Matrix.of_apply]
    split_ifs with hi
    · simp
    · rw [jacobiSym_euler hp hp2]; congr 1; push_cast; ring
  have h2_pow : (2 : ZMod p) ^ n = (-1 : ZMod p) ^ (n * (n + 1) / 2) := by
    have heul := jacobiSym_euler hp hp2 2
    rw [jacobiSym_two_prime hp hp2] at heul
    simpa [n] using heul.symm
  have hsq : ((-1 : ZMod p) ^ (n * (n + 1) / 2)) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul]; simp
  rw [hmap, det_firstRowOnes_pow n (1 : ZMod p), one_pow, mul_one, ← mpMat_det_mod_p hp hgt,
    hmp, h2_pow]
  calc (-1 : ZMod p) ^ (n * (n - 1) / 2) * (n.factorial : ZMod p) ^ n
      = ((-1 : ZMod p) ^ (n * (n + 1) / 2)) ^ 2 *
          ((-1 : ZMod p) ^ (n * (n - 1) / 2) * (n.factorial : ZMod p) ^ n) := by
        rw [hsq, one_mul]
    _ = _ := by ring

/-! ## Section 4. Lagrange interpolation, Cauchy determinant, and Newton-Laurent moments -/

private noncomputable def lagDiag {m : ℕ} (u : Fin m → ℂ) (k : Fin m) : ℂ :=
  (∏ j ∈ univ.erase k, (u k - u j))⁻¹

private noncomputable def lagPoly {m : ℕ} (u : Fin m → ℂ) (k : Fin m) : Polynomial ℂ :=
  ∏ j ∈ univ.erase k, (Polynomial.X - Polynomial.C (u j))

private noncomputable def lagInvMat {m : ℕ} (u : Fin m → ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun j k => (lagPoly u k).coeff j.val

private lemma lagDiag_ne_zero {m : ℕ} {u : Fin m → ℂ} (hu : Function.Injective u) (k : Fin m) :
    lagDiag u k ≠ 0 :=
  inv_ne_zero (prod_ne_zero_iff.mpr fun _ hj =>
    sub_ne_zero.mpr fun h => (mem_erase.mp hj).1 (hu h).symm)

private lemma lagPoly_monic {m : ℕ} (u : Fin m → ℂ) (k : Fin m) : (lagPoly u k).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _

private lemma lagPoly_natDegree {m : ℕ} (u : Fin m → ℂ) (k : Fin m) :
    (lagPoly u k).natDegree = m - 1 := by
  dsimp only [lagPoly]
  rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _]
  have h1 : ∀ j ∈ univ.erase k, (Polynomial.X - Polynomial.C (u j)).natDegree = 1 :=
    fun _ _ => Polynomial.natDegree_X_sub_C _
  rw [sum_congr rfl h1, sum_const, card_erase_of_mem (mem_univ k), card_fin, smul_eq_mul, mul_one]

private lemma lagPoly_eval {m : ℕ} {u : Fin m → ℂ} (_hu : Function.Injective u) (k r : Fin m) :
    (lagPoly u k).eval (u r) = if r = k then (lagDiag u k)⁻¹ else 0 := by
  dsimp only [lagPoly, lagDiag]
  rw [Polynomial.eval_prod, inv_inv]
  by_cases hrk : r = k
  · subst hrk; rw [if_pos rfl]
    refine prod_congr rfl fun j _ => by simp
  · rw [if_neg hrk]
    refine prod_eq_zero (mem_erase.mpr ⟨hrk, mem_univ r⟩) (by simp)

private lemma lagInvMat_mul_vandermonde_diag {m : ℕ} {u : Fin m → ℂ} (hu : Function.Injective u)
    (hsym : (Matrix.vandermonde u).transpose = Matrix.vandermonde u) :
    Matrix.diagonal (lagDiag u) * (Matrix.vandermonde u).transpose * lagInvMat u = 1 := by
  rw [hsym]; ext r k
  rw [Matrix.mul_assoc, Matrix.diagonal_mul]
  simp only [Matrix.mul_apply,
    Matrix.vandermonde_apply, lagInvMat, Matrix.of_apply, Matrix.one_apply]
  have hev : ∑ j : Fin m, u r ^ j.val * (lagPoly u k).coeff j.val = (lagPoly u k).eval (u r) := by
    rcases m with _ | d
    · exact Fin.elim0 r
    · rw [Fin.sum_univ_eq_sum_range (fun j => u r ^ j * (lagPoly u k).coeff j),
        Polynomial.eval_eq_sum_range' (lt_of_le_of_lt
          (by rw [lagPoly_natDegree]; omega) (Nat.lt_succ_self d))]
      refine sum_congr rfl fun j _ => mul_comm _ _
  rw [hev, lagPoly_eval hu k r]
  by_cases hrk : r = k
  · subst hrk
    rw [if_pos rfl, if_pos rfl, mul_inv_cancel₀ (lagDiag_ne_zero hu r)]
  · rw [if_neg hrk, if_neg hrk, mul_zero]

private lemma vandermonde_diag_mul_lagInvMat {m : ℕ} {u : Fin m → ℂ} (hu : Function.Injective u)
    (hsym : (Matrix.vandermonde u).transpose = Matrix.vandermonde u) :
    Matrix.vandermonde u * Matrix.diagonal (lagDiag u) * (lagInvMat u).transpose = 1 := by
  have h := congr_arg Matrix.transpose (lagInvMat_mul_vandermonde_diag hu hsym)
  simp only [Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.transpose_transpose,
    Matrix.transpose_one] at h
  exact mul_eq_one_comm.mp (by simpa [Matrix.mul_assoc] using h)

private lemma mul_eq_one_comm_matrix {m : ℕ} {A B : Matrix (Fin m) (Fin m) ℂ} (h : A * B = 1) :
    B * A = 1 :=
  mul_eq_one_comm.mp h

private lemma prod_X_sub_coeff_sub_one {ι : Type*} (s : Finset ι) (f : ι → ℂ) (hs : s.Nonempty) :
    (∏ j ∈ s, (Polynomial.X - Polynomial.C (f j))).coeff (s.card - 1) = -(∑ j ∈ s, f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (not_nonempty_empty hs).elim
  | @insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha, card_insert_of_notMem ha, Nat.add_sub_cancel]
    rcases s.eq_empty_or_nonempty with rfl | hne
    · simp
    · set P := ∏ j ∈ s, (Polynomial.X - Polynomial.C (f j))
      have hPm : P.Monic := Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _
      have hdeg : P.natDegree = s.card := by
        dsimp only [P]
        rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _]
        have h1 : ∀ j ∈ s, (Polynomial.X - Polynomial.C (f j)).natDegree = 1 :=
          fun _ _ => Polynomial.natDegree_X_sub_C _
        rw [sum_congr rfl h1, sum_const, smul_eq_mul, mul_one]
      have hlead : P.coeff s.card = 1 := by
        simpa [Polynomial.leadingCoeff, hdeg] using hPm.leadingCoeff
      have hpos : 1 ≤ s.card := Finset.card_pos.mpr hne
      have hsub : s.card = (s.card - 1) + 1 := by omega
      calc ((Polynomial.X - Polynomial.C (f a)) * P).coeff s.card
          = (Polynomial.X * P).coeff ((s.card - 1) + 1) - f a * P.coeff s.card := by
            rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul, ← hsub]
        _ = P.coeff (s.card - 1) - f a * 1 := by rw [Polynomial.coeff_X_mul, hlead]
        _ = -(f a + ∑ j ∈ s, f j) := by rw [ih hne]; ring

private lemma lagInvMat_last {n : ℕ} (u : Fin (n + 1) → ℂ) (k : Fin (n + 1)) :
    lagInvMat u (Fin.last n) k = 1 := by
  simp only [lagInvMat, Matrix.of_apply, Fin.val_last]
  have hm := lagPoly_monic u k
  have hd : (lagPoly u k).natDegree = n := by rw [lagPoly_natDegree]; omega
  simpa [Polynomial.leadingCoeff, hd] using hm.leadingCoeff

private lemma lagInvMat_penult {n : ℕ} (hn : 1 ≤ n) (u : Fin (n + 1) → ℂ) (k : Fin (n + 1)) :
    lagInvMat u ⟨n - 1, by omega⟩ k = u k - ∑ j : Fin (n + 1), u j := by
  simp only [lagInvMat, Matrix.of_apply, lagPoly]
  have hc : (univ.erase k).card = n := by rw [card_erase_of_mem (mem_univ k), card_fin]; omega
  have hne : (univ.erase k).Nonempty := Finset.card_pos.mp (by omega)
  rw [show n - 1 = (univ.erase k).card - 1 by omega, prod_X_sub_coeff_sub_one _ u hne]
  have hsum : u k + ∑ j ∈ univ.erase k, u j = ∑ j : Fin (n + 1), u j :=
    add_sum_erase univ u (mem_univ k)
  linear_combination -hsum

private lemma lagInvMat_zero {n : ℕ} {u : Fin (n + 1) → ℂ} (hu0 : ∀ j, u j ≠ 0)
    (k : Fin (n + 1)) :
    lagInvMat u 0 k = (-1 : ℂ) ^ n * (∏ j : Fin (n + 1), u j) * (u k)⁻¹ := by
  dsimp only [lagInvMat, Matrix.of_apply, Fin.val_zero, lagPoly]
  rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]
  have hc : ∏ _j ∈ univ.erase k, (-1 : ℂ) = (-1 : ℂ) ^ n := by
    rw [prod_const, card_erase_of_mem (mem_univ k), card_fin]; simp
  have hterm : ∀ j ∈ univ.erase k, (0 : ℂ) - u j = (-1 : ℂ) * u j := fun _ _ => by ring
  have hprod : u k * ∏ j ∈ univ.erase k, u j = ∏ j : Fin (n + 1), u j :=
    mul_prod_erase univ u (mem_univ k)
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  rw [prod_congr rfl hterm, prod_mul_distrib, hc, ← hprod]
  have hk := hu0 k
  field_simp [hk]

/-- Two polynomials over `ℂ` of degree `< m` agreeing at `m` distinct points are equal. -/
private lemma poly_eq_of_eval_eq {m : ℕ} {u : Fin m → ℂ} (hu : Function.Injective u)
    {P Q : Polynomial ℂ} (hP : ∀ k : Fin m, P.eval (u k) = Q.eval (u k))
    (hdP : P = 0 ∨ P.natDegree < m) (hdQ : Q = 0 ∨ Q.natDegree < m) : P = Q := by
  by_contra hne
  have hsub : P - Q ≠ 0 := sub_ne_zero.mpr hne
  have hroots : m ≤ (P - Q).roots.card := by
    have hsub_card : (univ.image u).val ⊆ (P - Q).roots := by
      rw [Multiset.subset_iff]
      intro z hz
      rcases mem_image.mp (Finset.mem_def.mpr hz) with ⟨k, _, rfl⟩
      rw [Polynomial.mem_roots hsub, Polynomial.IsRoot.def, Polynomial.eval_sub, hP k, sub_self]
    calc m = (univ.image u).card := by rw [card_image_of_injective _ hu, card_fin]
      _ ≤ (P - Q).roots.card := Multiset.card_le_card
          ((Multiset.le_iff_subset (univ.image u).nodup).mpr hsub_card)
  have hlt : (P - Q).natDegree < m := by
    rcases hdP with rfl | h1
    · rcases hdQ with rfl | h2
      · exact (hsub (by simp)).elim
      · simpa using h2
    · rcases hdQ with rfl | h2
      · simpa using h1
      · exact lt_of_le_of_lt (Polynomial.natDegree_sub_le P Q) (max_lt h1 h2)
  exact not_lt_of_ge (le_trans hroots (Polynomial.card_roots' (P - Q))) hlt

private lemma poly_eq_sum_lagPoly {m : ℕ} {u : Fin m → ℂ} (hu : Function.Injective u)
    {P : Polynomial ℂ} (hdP : P = 0 ∨ P.natDegree < m) :
    P = ∑ k : Fin m, Polynomial.C (P.eval (u k) * lagDiag u k) * lagPoly u k := by
  refine poly_eq_of_eval_eq hu (fun r => ?_) hdP ?_
  · rw [Polynomial.eval_finsetSum, sum_eq_single r]
    · simp only [Polynomial.eval_mul, Polynomial.eval_C, lagPoly_eval hu r r, ↓reduceIte]
      rw [mul_assoc, mul_inv_cancel₀ (lagDiag_ne_zero hu r), mul_one]
    · intro k _ hkr
      simp [lagPoly_eval hu k r, Ne.symm hkr]
    · simp
  · by_cases h0 : (∑ k : Fin m, Polynomial.C (P.eval (u k) * lagDiag u k) * lagPoly u k) = 0
    · exact Or.inl h0
    · right
      rcases m with _ | d
      · simp at h0
      · refine lt_of_le_of_lt (Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ => ?_)
          (Nat.lt_succ_self d)
        refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
        rw [lagPoly_natDegree]; omega

private lemma lagrange_interp_pow {m : ℕ} {u : Fin m → ℂ} (hu : Function.Injective u)
    {z : ℂ} (hz : ∀ k, z ≠ u k) (i : Fin m) :
    z ^ i.val = ∑ k : Fin m,
      u k ^ i.val * lagDiag u k * ((∏ r : Fin m, (z - u r)) / (z - u k)) := by
  have hpoly := congr_arg (Polynomial.eval z)
    (poly_eq_sum_lagPoly hu (P := Polynomial.X ^ i.val)
      (Or.inr (by rw [Polynomial.natDegree_X_pow]; exact i.isLt)))
  simp only [Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_finsetSum,
    Polynomial.eval_mul, Polynomial.eval_C] at hpoly
  refine hpoly.trans (sum_congr rfl fun k _ => ?_)
  congr 1
  dsimp only [lagPoly]
  rw [Polynomial.eval_prod]
  have hprod : (z - u k) * ∏ j ∈ univ.erase k, (z - u j) = ∏ r : Fin m, (z - u r) :=
    mul_prod_erase univ (fun r => z - u r) (mem_univ k)
  rw [← hprod, mul_div_cancel_left₀ _ (sub_ne_zero.mpr (hz k))]
  exact prod_congr rfl fun j _ => by simp

/-- Degree-zero monic partial-fraction expansion and sum of residues. -/
private lemma partial_fraction_monic {m : ℕ} (a : Fin m → ℂ) {b : Fin m → ℂ}
    (hb : Function.Injective b) {T : ℂ} (hT : ∀ s, T ≠ b s) :
    (∏ k : Fin m, (T - a k)) / (∏ k : Fin m, (T - b k)) =
      1 + ∑ s : Fin m, ((∏ k : Fin m, (b s - a k)) * lagDiag b s) / (T - b s) := by
  set PA : Polynomial ℂ := ∏ k : Fin m, (Polynomial.X - Polynomial.C (a k))
  set PB : Polynomial ℂ := ∏ k : Fin m, (Polynomial.X - Polynomial.C (b k))
  have hPAm : PA.Monic := Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _
  have hPBm : PB.Monic := Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _
  have hdA : PA.natDegree = m := by
    dsimp only [PA]
    rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _]
    simp
  have hdB : PB.natDegree = m := by
    dsimp only [PB]
    rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _]
    simp
  have hdeg_diff : PA - PB = 0 ∨ (PA - PB).natDegree < m := by
    by_cases h0 : PA - PB = 0
    · exact Or.inl h0
    · right
      refine lt_of_le_of_ne ((Polynomial.natDegree_sub_le PA PB).trans (by rw [hdA, hdB, max_self]))
        fun heq => h0 (Polynomial.leadingCoeff_eq_zero.mp ?_)
      rw [Polynomial.leadingCoeff, heq, Polynomial.coeff_sub]
      have cA : PA.coeff m = 1 := by simpa [Polynomial.leadingCoeff, hdA] using hPAm.leadingCoeff
      have cB : PB.coeff m = 1 := by simpa [Polynomial.leadingCoeff, hdB] using hPBm.leadingCoeff
      rw [cA, cB, sub_self]
  have hlag := congr_arg (Polynomial.eval T) (poly_eq_sum_lagPoly hb hdeg_diff)
  have hPB_T : ∏ k : Fin m, (T - b k) ≠ 0 :=
    prod_ne_zero_iff.mpr fun k _ => sub_ne_zero.mpr (hT k)
  have hPA_ev : ∀ z : ℂ, PA.eval z = ∏ k : Fin m, (z - a k) := fun z => by
    simp [PA, Polynomial.eval_prod]
  have hPB_ev : ∀ z : ℂ, PB.eval z = ∏ k : Fin m, (z - b k) := fun z => by
    simp [PB, Polynomial.eval_prod]
  have hPB_zero : ∀ s : Fin m, PB.eval (b s) = 0 := fun s => by
    rw [hPB_ev]; exact prod_eq_zero (mem_univ s) (sub_self _)
  simp only [Polynomial.eval_sub, hPA_ev, hPB_ev,
    Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C] at hlag
  have hzero_b : ∀ s : Fin m, ∏ k : Fin m, (b s - b k) = 0 := fun s =>
    prod_eq_zero (mem_univ s) (sub_self _)
  simp only [hzero_b, sub_zero] at hlag
  rw [div_eq_iff hPB_T, add_mul, one_mul, sum_mul]
  have hrhs : ∑ s : Fin m, (∏ k : Fin m, (b s - a k)) * lagDiag b s / (T - b s) *
      ∏ k : Fin m, (T - b k) =
      ∑ s : Fin m, (∏ k : Fin m, (b s - a k)) * lagDiag b s * (lagPoly b s).eval T := by
    refine sum_congr rfl fun s _ => ?_
    have hmul : (T - b s) * (lagPoly b s).eval T = ∏ k : Fin m, (T - b k) := by
      dsimp only [lagPoly]; rw [Polynomial.eval_prod]
      convert mul_prod_erase univ (fun k => T - b k) (mem_univ s) using 2
      simp
    have hTs : T - b s ≠ 0 := sub_ne_zero.mpr (hT s)
    rw [← hmul]; field_simp [hTs]
  rw [hrhs, ← hlag]; ring

private lemma sum_residues_monic {m : ℕ} (a : Fin m → ℂ) {b : Fin m → ℂ}
    (hb : Function.Injective b) :
    ∑ s : Fin m, (∏ k : Fin m, (b s - a k)) * lagDiag b s =
      ∑ k : Fin m, (b k - a k) := by
  rcases m with _ | d
  · simp
  set PA : Polynomial ℂ := ∏ k : Fin (d + 1), (Polynomial.X - Polynomial.C (a k))
  set PB : Polynomial ℂ := ∏ k : Fin (d + 1), (Polynomial.X - Polynomial.C (b k))
  have hPAm : PA.Monic := Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _
  have hPBm : PB.Monic := Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _
  have hdA : PA.natDegree = d + 1 := by
    dsimp only [PA]
    rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _]
    simp
  have hdB : PB.natDegree = d + 1 := by
    dsimp only [PB]
    rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _]
    simp
  have hdeg_diff : PA - PB = 0 ∨ (PA - PB).natDegree < d + 1 := by
    by_cases h0 : PA - PB = 0
    · exact Or.inl h0
    · right
      refine lt_of_le_of_ne ((Polynomial.natDegree_sub_le PA PB).trans (by rw [hdA, hdB, max_self]))
        fun heq => h0 (Polynomial.leadingCoeff_eq_zero.mp ?_)
      rw [Polynomial.leadingCoeff, heq, Polynomial.coeff_sub]
      have cA : PA.coeff (d + 1) = 1 := by
        simpa [Polynomial.leadingCoeff, hdA] using hPAm.leadingCoeff
      have cB : PB.coeff (d + 1) = 1 := by
        simpa [Polynomial.leadingCoeff, hdB] using hPBm.leadingCoeff
      rw [cA, cB, sub_self]
  have hc := congr_arg (fun P : Polynomial ℂ => P.coeff d) (poly_eq_sum_lagPoly hb hdeg_diff)
  have hcA : PA.coeff d = -(∑ k : Fin (d + 1), a k) := by
    simpa [PA] using prod_X_sub_coeff_sub_one (univ : Finset (Fin (d + 1))) a univ_nonempty
  have hcB : PB.coeff d = -(∑ k : Fin (d + 1), b k) := by
    simpa [PB] using prod_X_sub_coeff_sub_one (univ : Finset (Fin (d + 1))) b univ_nonempty
  rw [Polynomial.coeff_sub, hcA, hcB, Polynomial.finsetSum_coeff] at hc
  have hrhs : ∑ s : Fin (d + 1),
      (Polynomial.C ((PA - PB).eval (b s) * lagDiag b s) * lagPoly b s).coeff d =
      ∑ s : Fin (d + 1), (∏ k : Fin (d + 1), (b s - a k)) * lagDiag b s := by
    refine sum_congr rfl fun s _ => ?_
    rw [Polynomial.coeff_C_mul]
    have hlead : (lagPoly b s).coeff d = 1 := by
      have := lagInvMat_last b s; simpa [lagInvMat] using this
    have hPB0 : PB.eval (b s) = 0 := by
      simp only [PB, Polynomial.eval_prod]; exact prod_eq_zero (mem_univ s) (by simp)
    have hPA0 : PA.eval (b s) = ∏ k : Fin (d + 1), (b s - a k) := by
      simp [PA, Polynomial.eval_prod]
    rw [hlead, mul_one, Polynomial.eval_sub, hPA0, hPB0, sub_zero]
  rw [hrhs] at hc
  rw [← hc, sum_sub_distrib]; ring

/-- Cauchy's determinant identity over `ℂ`. -/
private lemma det_cauchy : ∀ (m : ℕ) (a b : Fin m → ℂ), (∀ i j, a i ≠ b j) →
    (Matrix.of fun i j : Fin m => (a i - b j)⁻¹).det =
      (∏ i : Fin m, ∏ j ∈ Ioi i, ((a j - a i) * (b i - b j))) /
        (∏ i : Fin m, ∏ j : Fin m, (a i - b j)) := by
  intro m
  induction m with
  | zero => intro _ _ _; simp
  | succ m ih =>
    intro a b hab
    have hne : ∀ i j, a i - b j ≠ 0 := fun i j => sub_ne_zero.mpr (hab i j)
    by_cases ha0 : ∃ i : Fin m, a i.succ = a 0
    · rcases ha0 with ⟨i, hi⟩
      have hdet0 : (Matrix.of fun r s : Fin (m + 1) => (a r - b s)⁻¹).det = 0 :=
        Matrix.det_zero_of_row_eq (Fin.succ_ne_zero i) (by ext s; simp [hi])
      have hnum0 : ∏ r : Fin (m + 1), ∏ s ∈ Ioi r, ((a s - a r) * (b r - b s)) = 0 :=
        prod_eq_zero (mem_univ 0) (prod_eq_zero (mem_Ioi.mpr (Fin.succ_pos i)) (by simp [hi]))
      rw [hdet0, hnum0, zero_div]
    let M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := Matrix.of fun i j => (a i - b j)⁻¹
    let E : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := Matrix.of fun i k =>
      if i = k then 1
      else if k = 0 then -((a 0 - b 0) / (a i - b 0))
      else 0
    have hE_det : E.det = 1 := by
      refine Matrix.det_of_isLowerTriangular E (fun i k (hik : i < k) => ?_) |>.trans ?_
      · have hne_ik : i ≠ k := hik.ne
        have hk0 : k ≠ 0 := (lt_of_le_of_lt (Fin.zero_le i) hik).ne'
        simp [E, hne_ik, hk0]
      · simp [E]
    have hEM_det : (E * M).det = (a 0 - b 0)⁻¹ *
        (∏ i : Fin m, ((a 0 - a i.succ) / (a i.succ - b 0))) *
        (∏ j : Fin m, ((b j.succ - b 0) / (a 0 - b j.succ))) *
        (Matrix.of fun i j : Fin m => (a i.succ - b j.succ)⁻¹).det := by
      rw [Matrix.det_succ_column_zero, sum_eq_single 0]
      · have h00 : (E * M) 0 0 = (a 0 - b 0)⁻¹ := by
          simp only [Matrix.mul_apply, E, M, Matrix.of_apply]
          rw [sum_eq_single 0] <;> simp +contextual [Ne.symm]
        have hsub : (E * M).submatrix Fin.succ Fin.succ =
            Matrix.diagonal (fun i : Fin m => (a 0 - a i.succ) / (a i.succ - b 0)) *
              (Matrix.of fun i j : Fin m => (a i.succ - b j.succ)⁻¹) *
              Matrix.diagonal (fun j : Fin m => (b j.succ - b 0) / (a 0 - b j.succ)) := by
          ext i j
          rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
          simp only [Matrix.submatrix_apply, Matrix.mul_apply, E, M, Matrix.of_apply]
          have hpair : ∑ k : Fin (m + 1),
              (if i.succ = k then (1 : ℂ)
               else if k = 0 then -((a 0 - b 0) / (a i.succ - b 0)) else 0) *
                (a k - b j.succ)⁻¹ =
              (a i.succ - b j.succ)⁻¹ -
                ((a 0 - b 0) / (a i.succ - b 0)) * (a 0 - b j.succ)⁻¹ := by
            rw [Fin.sum_univ_succ]
            simp only [Fin.succ_ne_zero, ↓reduceIte, Fin.succ_inj]
            rw [sum_eq_single i]
            · simp; ring
            · intro k _ hki; simp [hki.symm]
            · simp
          rw [hpair]
          have h1 := hne i.succ j.succ
          have h2 := hne i.succ 0
          have h3 := hne 0 j.succ
          field_simp [h1, h2, h3]
          ring
        simp only [Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero, h00, hsub,
          Matrix.det_mul, Matrix.det_diagonal]
        ring
      · intro i _ hi0
        have hval : (E * M) i 0 = 0 := by
          simp only [Matrix.mul_apply, E, M, Matrix.of_apply]
          rw [Fin.sum_univ_succ]
          obtain ⟨i0, rfl⟩ := Fin.eq_succ_of_ne_zero hi0
          simp only [Fin.succ_ne_zero, ↓reduceIte, Fin.succ_inj]
          rw [sum_eq_single i0]
          · simp only [↓reduceIte, one_mul]
            have h1 := hne 0 0; have h2 := hne i0.succ 0
            field_simp [h1, h2]; ring
          · intro k _ hk; simp [hk.symm]
          · simp
        simp [hval]
      · simp
    have hM_eq : M.det = (E * M).det := by rw [Matrix.det_mul, hE_det, one_mul]
    change M.det = _
    rw [hM_eq, hEM_det, ih (fun i => a i.succ) (fun j => b j.succ) (fun i j => hab i.succ j.succ)]
    have hnum : ∏ i : Fin (m + 1), ∏ j ∈ Ioi i, ((a j - a i) * (b i - b j)) =
        (∏ i : Fin m, (a i.succ - a 0)) * (∏ j : Fin m, (b 0 - b j.succ)) *
          (∏ i : Fin m, ∏ j ∈ Ioi i, ((a j.succ - a i.succ) * (b i.succ - b j.succ))) := by
      rw [Fin.prod_univ_succ]
      have h0 : ∏ j ∈ Ioi (0 : Fin (m + 1)), ((a j - a 0) * (b 0 - b j)) =
          (∏ i : Fin m, (a i.succ - a 0)) * (∏ j : Fin m, (b 0 - b j.succ)) := by
        have hset : Ioi (0 : Fin (m + 1)) = univ.map ⟨Fin.succ, fun _ _ => Fin.succ_inj.mp⟩ := by
          ext j; simp only [mem_Ioi, Finset.mem_map, mem_univ, true_and]
          change 0 < j ↔ ∃ a : Fin m, a.succ = j
          exact ⟨fun h => ⟨j.pred h.ne', Fin.succ_pred j h.ne'⟩,
            fun ⟨i, hi⟩ => hi ▸ Fin.succ_pos i⟩
        rw [hset, prod_map, prod_mul_distrib]; rfl
      have hrest : ∀ i : Fin m,
          ∏ j ∈ Ioi i.succ, ((a j - a i.succ) * (b i.succ - b j)) =
            ∏ j ∈ Ioi i, ((a j.succ - a i.succ) * (b i.succ - b j.succ)) := by
        intro i
        have hset : Ioi i.succ = (Ioi i).map ⟨Fin.succ, fun _ _ => Fin.succ_inj.mp⟩ := by
          ext j; simp only [mem_Ioi, Finset.mem_map]
          change i.succ < j ↔ ∃ a : Fin m, i < a ∧ a.succ = j
          refine Fin.cases ?_ (fun j0 => ?_) j
          · simp [Fin.not_lt.mpr (Fin.zero_le _), (Fin.succ_ne_zero _)]
          · simp [Fin.succ_lt_succ_iff, Fin.succ_inj]
        rw [hset, prod_map]; rfl
      rw [h0, prod_congr rfl fun i _ => hrest i]
    have hden : ∏ i : Fin (m + 1), ∏ j : Fin (m + 1), (a i - b j) =
        (a 0 - b 0) * (∏ j : Fin m, (a 0 - b j.succ)) * (∏ i : Fin m, (a i.succ - b 0)) *
          (∏ i : Fin m, ∏ j : Fin m, (a i.succ - b j.succ)) := by
      rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
      have h1 : ∏ i : Fin m, ∏ j : Fin (m + 1), (a i.succ - b j) =
          (∏ i : Fin m, (a i.succ - b 0)) *
            (∏ i : Fin m, ∏ j : Fin m, (a i.succ - b j.succ)) := by
        conv_lhs => arg 2; ext i; rw [Fin.prod_univ_succ]
        rw [prod_mul_distrib]
      rw [h1]; ring
    have hsign_cancel : (∏ i : Fin m, (a 0 - a i.succ)) * (∏ j : Fin m, (b j.succ - b 0)) =
        (∏ i : Fin m, (a i.succ - a 0)) * (∏ j : Fin m, (b 0 - b j.succ)) := by
      rw [← prod_mul_distrib, ← prod_mul_distrib]
      refine prod_congr rfl fun i _ => by ring
    rw [hnum, hden, prod_div_distrib, prod_div_distrib, ← hsign_cancel]
    have hd0 : a 0 - b 0 ≠ 0 := hne 0 0
    have hd1 : ∏ i : Fin m, (a i.succ - b 0) ≠ 0 := prod_ne_zero_iff.mpr fun i _ => hne _ _
    have hd2 : ∏ j : Fin m, (a 0 - b j.succ) ≠ 0 := prod_ne_zero_iff.mpr fun j _ => hne _ _
    have hd3 : ∏ i : Fin m, ∏ j : Fin m, (a i.succ - b j.succ) ≠ 0 :=
      prod_ne_zero_iff.mpr fun i _ => prod_ne_zero_iff.mpr fun j _ => hne _ _
    field_simp [hd0, hd1, hd2, hd3]

/-- First three Newton identities for `∏_{k ∈ s} (1 + r k * X)` (valid for EVERY finite set `s`,
including `|s| < 3`). -/
private lemma newton_coeffs_one_add {ι : Type*} (s : Finset ι) (r : ι → ℂ) :
    let P : Polynomial ℂ := ∏ k ∈ s, (1 + Polynomial.C (r k) * Polynomial.X)
    let p1 := ∑ k ∈ s, r k
    let p2 := ∑ k ∈ s, r k ^ 2
    let p3 := ∑ k ∈ s, r k ^ 3
    P.coeff 0 = 1 ∧ P.coeff 1 = p1 ∧
      2 * P.coeff 2 = p1 ^ 2 - p2 ∧
      6 * P.coeff 3 = p1 ^ 3 - 3 * p1 * p2 + 2 * p3 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Polynomial.coeff_one]
  | @insert a s ha ih =>
    rcases ih with ⟨h0, h1, h2, h3⟩
    set Q : Polynomial ℂ := ∏ k ∈ s, (1 + Polynomial.C (r k) * Polynomial.X)
    set q1 := ∑ k ∈ s, r k
    set q2 := ∑ k ∈ s, r k ^ 2
    set q3 := ∑ k ∈ s, r k ^ 3
    have hcoeff : ∀ m : ℕ, ((1 + Polynomial.C (r a) * Polynomial.X) * Q).coeff (m + 1) =
        Q.coeff (m + 1) + r a * Q.coeff m := fun m => by
      rw [add_mul, one_mul, mul_assoc, Polynomial.coeff_add, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_mul]
    simp only [prod_insert ha, sum_insert ha]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [add_mul, one_mul, mul_assoc, Polynomial.coeff_add, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_mul_zero, mul_zero, add_zero, h0]
    · rw [hcoeff 0, h1, h0]; ring
    · rw [hcoeff 1, h1]; linear_combination h2
    · rw [hcoeff 2]; linear_combination h3 + 3 * r a * h2

/-- Universal Newton-Laurent identities for `Φ(T) = ∏_k (1 + λ x_k T) / ∏_k (T - x_k)`. -/
private lemma phi_partial_fraction_and_moments {n : ℕ} (lam : ℂ) (hlam : lam ^ 2 = 1)
    (x : Fin n → ℂ) (hx0 : ∀ k, x k ≠ 0) (hx_inj : Function.Injective x)
    (hnondeg : ∀ r s, 1 + lam * x r * x s ≠ 0) :
    let L : ℂ := lam ^ n * ∏ k : Fin n, x k
    let g0 : ℂ := (-1 : ℂ) ^ n * ∏ k : Fin n, x k
    let A : Fin n → ℂ := fun s => (∏ k : Fin n, (1 + lam * x k * x s)) * lagDiag x s
    let p1 : ℂ := ∑ k : Fin n, (x k + lam * (x k)⁻¹)
    let p2 : ℂ := ∑ k : Fin n, (x k ^ 2 - (x k)⁻¹ ^ 2)
    let p3 : ℂ := ∑ k : Fin n, (x k ^ 3 + lam * (x k)⁻¹ ^ 3)
    let u1 : ℂ := lam * p1
    let u2 : ℂ := (u1 ^ 2 - p2) / 2
    (∀ r : Fin n, ∑ s : Fin n, (-g0 * A s * (x s)⁻¹) / (1 + lam * x r * x s) = 1) ∧
    (∀ r : Fin n, ∑ s : Fin n,
      (g0 * A s * (-(x s)⁻¹ ^ 3 + u1 * (x s)⁻¹ ^ 2 + (u2 - u1 ^ 2) * (x s)⁻¹)) /
        (1 + lam * x r * x s) = x r ^ 2) ∧
    (∑ s : Fin n, A s * (x s)⁻¹ = L - g0⁻¹) ∧
    (∑ s : Fin n, A s * (x s)⁻¹ ^ 2 = -(u1 * g0⁻¹)) ∧
    (∑ s : Fin n, A s = L * p1) ∧
    (∑ s : Fin n, A s * x s = L * (p1 ^ 2 + p2) / 2) ∧
    (∑ s : Fin n, A s * x s ^ 2 = L * (p1 ^ 3 + 3 * p1 * p2 + 2 * p3) / 6) := by
  have hlam0 : lam ≠ 0 := fun h => by simp [h] at hlam
  intro L g0 A p1 p2 p3 u1 u2
  have hL0 : L ≠ 0 := mul_ne_zero (pow_ne_zero n hlam0) (prod_ne_zero_iff.mpr fun k _ => hx0 k)
  have hg00 : g0 ≠ 0 := mul_ne_zero (pow_ne_zero n (by norm_num))
    (prod_ne_zero_iff.mpr fun k _ => hx0 k)
  have hPhi : ∀ T : ℂ, (∀ s, T ≠ x s) →
      (∏ k : Fin n, (1 + lam * x k * T)) / (∏ k : Fin n, (T - x k)) =
        L + ∑ s : Fin n, A s / (T - x s) := by
    intro T hT
    have hfac : ∀ Z : ℂ, ∏ k : Fin n, (1 + lam * x k * Z) =
        L * ∏ k : Fin n, (Z - (-lam * (x k)⁻¹)) := fun Z => by
      dsimp only [L]
      have h1 : lam ^ n * ∏ k : Fin n, x k = ∏ k : Fin n, (lam * x k) := by
        rw [prod_mul_distrib, prod_const, card_fin]
      rw [h1, ← prod_mul_distrib]
      refine prod_congr rfl fun k _ => ?_
      have hk := hx0 k
      rcases sq_eq_one_iff.mp hlam with hL1 | hL1 <;> (rw [hL1]; field_simp [hk]; ring)
    have hA_eq : ∀ s : Fin n, A s =
        L * ((∏ k : Fin n, (x s - (-lam * (x k)⁻¹))) * lagDiag x s) := fun s => by
      dsimp only [A]; rw [← mul_assoc, ← hfac (x s)]
    rw [hfac T, mul_div_assoc, partial_fraction_monic (fun k => -lam * (x k)⁻¹) hx_inj hT,
      mul_add, mul_one, mul_sum]
    congr 1
    refine sum_congr rfl fun s _ => by rw [← mul_div_assoc, ← hA_eq s]
  have hPQ : ∏ k : Fin n, (1 + Polynomial.C (lam * x k) * Polynomial.X) -
      Polynomial.C L * ∏ k : Fin n, (Polynomial.X - Polynomial.C (x k)) =
      ∑ s : Fin n, Polynomial.C (A s) * lagPoly x s := by
    set P : Polynomial ℂ := ∏ k : Fin n, (1 + Polynomial.C (lam * x k) * Polynomial.X)
    set Q : Polynomial ℂ := ∏ k : Fin n, (Polynomial.X - Polynomial.C (x k))
    have hdegP : P.natDegree ≤ n := by
      refine (Polynomial.natDegree_prod_le _ _).trans ?_
      have h1 : ∀ k : Fin n, (1 + Polynomial.C (lam * x k) * Polynomial.X).natDegree ≤ 1 :=
        fun k => (Polynomial.natDegree_add_le _ _).trans (by
          simp only [Polynomial.natDegree_one, zero_le, max_eq_right]
          exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp))
      refine (Finset.sum_le_card_nsmul univ
        (fun k : Fin n => (1 + Polynomial.C (lam * x k) * Polynomial.X).natDegree)
        1 fun k _ => h1 k).trans ?_
      simp
    have hPn : P.coeff n = L := by
      dsimp only [P, L]
      have hgen : ∀ (s : Finset (Fin n)),
          (∏ k ∈ s, (1 + Polynomial.C (lam * x k) * Polynomial.X)).coeff s.card =
            ∏ k ∈ s, (lam * x k) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          rw [prod_insert ha, prod_insert ha, card_insert_of_notMem ha]
          set Ps := ∏ k ∈ s, (1 + Polynomial.C (lam * x k) * Polynomial.X)
          have hds : Ps.natDegree ≤ s.card := by
            refine (Polynomial.natDegree_prod_le s
              (fun k => 1 + Polynomial.C (lam * x k) * Polynomial.X)).trans ?_
            refine (Finset.sum_le_card_nsmul s
              (fun k => (1 + Polynomial.C (lam * x k) * Polynomial.X).natDegree) 1 fun k _ =>
                (Polynomial.natDegree_add_le _ _).trans (by
                  simp only [Polynomial.natDegree_one, zero_le, max_eq_right]
                  exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp))).trans
              (by simp only [smul_eq_mul, mul_one]; exact le_rfl)
          have htop : Ps.coeff (s.card + 1) = 0 :=
            Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
          rw [add_mul, one_mul, mul_assoc, Polynomial.coeff_add, htop, zero_add,
            Polynomial.coeff_C_mul, Polynomial.coeff_X_mul, ih]
      simpa [prod_mul_distrib] using hgen univ
    have hQm : Q.Monic := Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _
    have hdQ : Q.natDegree = n := by
      dsimp only [Q]
      rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _]
      simp
    have hdeg_diff : P - Polynomial.C L * Q = 0 ∨ (P - Polynomial.C L * Q).natDegree < n := by
      by_cases h0 : P - Polynomial.C L * Q = 0
      · exact Or.inl h0
      · right
        have hle : (P - Polynomial.C L * Q).natDegree ≤ n :=
          (Polynomial.natDegree_sub_le _ _).trans (max_le hdegP
            ((Polynomial.natDegree_C_mul_le L Q).trans (by rw [hdQ])))
        refine lt_of_le_of_ne hle fun heq => h0 (Polynomial.leadingCoeff_eq_zero.mp ?_)
        have hQn : Q.coeff n = 1 := by simpa [Polynomial.leadingCoeff, hdQ] using hQm.leadingCoeff
        rw [Polynomial.leadingCoeff, heq, Polynomial.coeff_sub, hPn, Polynomial.coeff_C_mul,
          hQn, mul_one, sub_self]
    refine (poly_eq_sum_lagPoly hx_inj hdeg_diff).trans (sum_congr rfl fun s _ => ?_)
    congr 2
    have hQ0 : Q.eval (x s) = 0 := by
      simp only [Q, Polynomial.eval_prod]; exact prod_eq_zero (mem_univ s) (by simp)
    have hPev : P.eval (x s) = ∏ k : Fin n, (1 + lam * x k * x s) := by
      simp [P, Polynomial.eval_prod]
    simp [hPev, hQ0, A]
  set P0 : Polynomial ℂ := ∏ k : Fin n, (1 + Polynomial.C (lam * x k) * Polynomial.X)
  set Q0 : Polynomial ℂ := ∏ k : Fin n, (1 + Polynomial.C (-(x k)⁻¹) * Polynomial.X)
  have hQ_eq : ∏ k : Fin n, (Polynomial.X - Polynomial.C (x k)) = Polynomial.C g0 * Q0 := by
    dsimp only [g0, Q0]
    have hg : (-1 : ℂ) ^ n * ∏ k : Fin n, x k = ∏ k : Fin n, (-x k) := by
      have : ∏ k : Fin n, (-x k) = ∏ k : Fin n, ((-1 : ℂ) * x k) :=
        prod_congr rfl fun _ _ => by ring
      rw [this, prod_mul_distrib, prod_const, card_fin]
    rw [hg, map_prod, ← prod_mul_distrib]
    refine prod_congr rfl fun k _ => ?_
    rw [mul_add, mul_one, ← mul_assoc, ← map_mul]
    have hk := hx0 k
    have hmul : -x k * -(x k)⁻¹ = 1 := by field_simp [hk]
    rw [hmul, map_one, one_mul, map_neg]; ring
  have hlag_eq : ∀ s : Fin n,
      (1 + Polynomial.C (-(x s)⁻¹) * Polynomial.X) * lagPoly x s =
        Polynomial.C (-g0 * (x s)⁻¹) * Q0 := by
    intro s
    have hmul : (Polynomial.X - Polynomial.C (x s)) * lagPoly x s = Polynomial.C g0 * Q0 := by
      rw [← hQ_eq]; dsimp only [lagPoly]
      exact mul_prod_erase univ (fun k => Polynomial.X - Polynomial.C (x k)) (mem_univ s)
    have hlin : 1 + Polynomial.C (-(x s)⁻¹) * Polynomial.X =
        Polynomial.C (-(x s)⁻¹) * (Polynomial.X - Polynomial.C (x s)) := by
      rw [mul_sub, ← map_mul]
      have h1 : -(x s)⁻¹ * x s = -1 := by field_simp [hx0 s]
      rw [h1]; simp; ring
    rw [hlin, mul_assoc, hmul, ← mul_assoc, ← map_mul]; congr 2; ring
  have hlag_c : ∀ s : Fin n,
      (lagPoly x s).coeff 0 = -g0 * (x s)⁻¹ ∧
      (lagPoly x s).coeff 1 = -g0 * (x s)⁻¹ * (Q0.coeff 1 + (x s)⁻¹) ∧
      (lagPoly x s).coeff 2 =
        -g0 * (x s)⁻¹ * (Q0.coeff 2 + Q0.coeff 1 * (x s)⁻¹ + (x s)⁻¹ ^ 2) := by
    intro s
    have he := hlag_eq s
    have hQ00 : Q0.coeff 0 = 1 := (newton_coeffs_one_add univ fun k => -(x k)⁻¹).1
    have hc0 := congr_arg (fun R : Polynomial ℂ => R.coeff 0) he
    simp only [add_mul, one_mul, mul_assoc, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_mul_zero, mul_zero, add_zero, hQ00, mul_one] at hc0
    have hc1 := congr_arg (fun R : Polynomial ℂ => R.coeff 1) he
    simp only [add_mul, one_mul, mul_assoc, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      show (Polynomial.X * lagPoly x s).coeff 1 = (lagPoly x s).coeff 0 from
        Polynomial.coeff_X_mul _ 0] at hc1
    have hc2 := congr_arg (fun R : Polynomial ℂ => R.coeff 2) he
    simp only [add_mul, one_mul, mul_assoc, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      show (Polynomial.X * lagPoly x s).coeff 2 = (lagPoly x s).coeff 1 from
        Polynomial.coeff_X_mul _ 1] at hc2
    refine ⟨hc0, ?_, ?_⟩
    · rw [hc0] at hc1; linear_combination hc1
    · have h1' : (lagPoly x s).coeff 1 = -g0 * (x s)⁻¹ * (Q0.coeff 1 + (x s)⁻¹) := by
        rw [hc0] at hc1; linear_combination hc1
      rw [h1'] at hc2; linear_combination hc2
  rcases newton_coeffs_one_add (univ : Finset (Fin n)) (fun k => lam * x k) with
    ⟨hP0, hP1, hP2, _⟩
  rcases newton_coeffs_one_add (univ : Finset (Fin n)) (fun k => -(x k)⁻¹) with
    ⟨hQ0, hQ1, hQ2, _⟩
  set s1 := ∑ k : Fin n, x k
  set sm1 := ∑ k : Fin n, (x k)⁻¹
  set s2 := ∑ k : Fin n, x k ^ 2
  set sm2 := ∑ k : Fin n, (x k)⁻¹ ^ 2
  set s3 := ∑ k : Fin n, x k ^ 3
  set sm3 := ∑ k : Fin n, (x k)⁻¹ ^ 3
  have hp1_eq : p1 = s1 + lam * sm1 := by dsimp [p1, s1, sm1]; rw [sum_add_distrib, mul_sum]
  have hp2_eq : p2 = s2 - sm2 := by dsimp [p2, s2, sm2]; rw [sum_sub_distrib]
  have hp3_eq : p3 = s3 + lam * sm3 := by dsimp [p3, s3, sm3]; rw [sum_add_distrib, mul_sum]
  have hu1_eq : u1 = lam * s1 + sm1 := by
    dsimp [u1]; rw [hp1_eq]; linear_combination sm1 * hlam
  have hP1' : P0.coeff 1 = lam * s1 := hP1.trans (mul_sum _ _ _).symm
  have hQ1' : Q0.coeff 1 = -sm1 := by rw [hQ1, sum_neg_distrib]
  have hP2' : 2 * P0.coeff 2 = s1 ^ 2 - s2 := by
    have hsq1 : (∑ k : Fin n, lam * x k) ^ 2 = s1 ^ 2 := by
      rw [← mul_sum, mul_pow, hlam, one_mul]
    have hsq2 : ∑ k : Fin n, (lam * x k) ^ 2 = s2 :=
      sum_congr rfl fun k _ => by rw [mul_pow, hlam, one_mul]
    rw [hP2, hsq1, hsq2]
  have hQ2' : 2 * Q0.coeff 2 = sm1 ^ 2 - sm2 := by
    rw [hQ2, sum_neg_distrib, neg_sq]
    congr 1; exact sum_congr rfl fun k _ => neg_sq _
  have hcm1 : ∑ s : Fin n, A s * (x s)⁻¹ = L - g0⁻¹ := by
    have hc := congr_arg (fun R : Polynomial ℂ => R.coeff 0) hPQ
    change (P0 - Polynomial.C L * _).coeff 0 = _ at hc
    rw [hQ_eq, ← mul_assoc, ← map_mul, Polynomial.coeff_sub, hP0, Polynomial.coeff_C_mul,
      hQ0, mul_one, Polynomial.finsetSum_coeff] at hc
    have hr : ∑ s : Fin n, (Polynomial.C (A s) * lagPoly x s).coeff 0 =
        -g0 * ∑ s : Fin n, A s * (x s)⁻¹ := by
      rw [mul_sum]
      refine sum_congr rfl fun s _ => by
        rw [Polynomial.coeff_C_mul, (hlag_c s).1]; ring
    rw [hr] at hc
    apply mul_left_cancel₀ hg00
    have h1 : g0 * (L - g0⁻¹) = g0 * L - 1 := by rw [mul_sub, mul_inv_cancel₀ hg00]
    rw [h1]; linear_combination hc
  have hcm2 : ∑ s : Fin n, A s * (x s)⁻¹ ^ 2 = -(u1 * g0⁻¹) := by
    have hc := congr_arg (fun R : Polynomial ℂ => R.coeff 1) hPQ
    change (P0 - Polynomial.C L * _).coeff 1 = _ at hc
    rw [hQ_eq, ← mul_assoc, ← map_mul, Polynomial.coeff_sub, hP1', Polynomial.coeff_C_mul,
      hQ1', Polynomial.finsetSum_coeff] at hc
    have hr : ∑ s : Fin n, (Polynomial.C (A s) * lagPoly x s).coeff 1 =
        g0 * sm1 * (∑ s : Fin n, A s * (x s)⁻¹) - g0 * ∑ s : Fin n, A s * (x s)⁻¹ ^ 2 := by
      calc ∑ s : Fin n, (Polynomial.C (A s) * lagPoly x s).coeff 1
          = ∑ s : Fin n, ((g0 * sm1) * (A s * (x s)⁻¹) - g0 * (A s * (x s)⁻¹ ^ 2)) :=
            sum_congr rfl fun s _ => by rw [Polynomial.coeff_C_mul, (hlag_c s).2.1, hQ1']; ring
        _ = _ := by rw [sum_sub_distrib, ← mul_sum, ← mul_sum]
    rw [hr, hcm1] at hc
    rw [hu1_eq]
    apply mul_left_cancel₀ hg00
    have h1 : g0 * -((lam * s1 + sm1) * g0⁻¹) = -(lam * s1 + sm1) := by
      rw [mul_neg, ← mul_assoc, mul_comm g0, mul_assoc, mul_inv_cancel₀ hg00, mul_one]
    have h2 : g0 * sm1 * (L - g0⁻¹) = g0 * sm1 * L - sm1 := by
      rw [mul_sub, mul_right_comm g0 sm1 g0⁻¹, mul_inv_cancel₀ hg00, one_mul]
    rw [h2] at hc; rw [h1]
    linear_combination hc
  have hsys0 : ∀ r : Fin n,
      ∑ s : Fin n, (-g0 * A s * (x s)⁻¹) / (1 + lam * x r * x s) = 1 := by
    intro r
    set T := -lam * (x r)⁻¹
    have hT_ne : ∀ s : Fin n, T ≠ x s := fun s h => hnondeg r s (by
      have h1 : lam * x r * T = -1 := by
        dsimp only [T]; have hxr := hx0 r
        rcases sq_eq_one_iff.mp hlam with hL1 | hL1 <;> (rw [hL1]; field_simp [hxr])
      rw [h] at h1; linear_combination h1)
    have hT0 : T ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hlam0) (inv_ne_zero (hx0 r))
    have hP_T : ∏ k : Fin n, (1 + lam * x k * T) = 0 :=
      prod_eq_zero (mem_univ r) (by
        dsimp only [T]; have hxr := hx0 r
        rcases sq_eq_one_iff.mp hlam with hL1 | hL1 <;> (rw [hL1]; field_simp [hxr]; ring))
    have hphi_T := hPhi T hT_ne
    rw [hP_T, zero_div] at hphi_T
    have hcomb : g0⁻¹ + T * ∑ s : Fin n, (A s * (x s)⁻¹) / (T - x s) = 0 := by
      have h2 : ∑ s : Fin n, (A s / (T - x s) + A s * (x s)⁻¹) =
          T * ∑ s : Fin n, (A s * (x s)⁻¹) / (T - x s) := by
        rw [mul_sum]
        refine sum_congr rfl fun s _ => ?_
        have hsub : T - x s ≠ 0 := sub_ne_zero.mpr (hT_ne s)
        have hxs := hx0 s
        field_simp [hsub, hxs]; ring
      rw [sum_add_distrib] at h2
      linear_combination -hphi_T + hcm1 - h2
    have hrew : T * ∑ s : Fin n, (A s * (x s)⁻¹) / (T - x s) =
        -g0⁻¹ * ∑ s : Fin n, (-g0 * A s * (x s)⁻¹) / (1 + lam * x r * x s) := by
      rw [mul_sum, mul_sum]
      refine sum_congr rfl fun s _ => ?_
      have hden : T - x s = -(lam * (x r)⁻¹ * (1 + lam * x r * x s)) := by
        dsimp only [T]; have hxr := hx0 r
        rcases sq_eq_one_iff.mp hlam with hL1 | hL1 <;> (rw [hL1]; field_simp [hxr]; ring)
      rw [hden]
      dsimp only [T]
      have hxr := hx0 r; have hns := hnondeg r s
      field_simp [hxr, hns, hg00, hlam0]
    rw [hrew] at hcomb
    have hmul := congr_arg (fun z => g0 * z) hcomb
    rw [mul_add, mul_inv_cancel₀ hg00, ← mul_assoc, mul_neg, mul_inv_cancel₀ hg00,
      neg_one_mul, mul_zero] at hmul
    linear_combination -hmul
  have hsys1 : ∀ r : Fin n,
      ∑ s : Fin n, (-g0 * A s * (x s)⁻¹ ^ 2) / (1 + lam * x r * x s) = -lam * x r + u1 := by
    intro r
    set T := -lam * (x r)⁻¹
    have hT0 : T ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hlam0) (inv_ne_zero (hx0 r))
    have hxr := hx0 r
    have hTinv : T⁻¹ = -lam * x r := by
      rw [eq_comm, ← mul_eq_one_iff_eq_inv₀ hT0]
      dsimp only [T]
      rcases sq_eq_one_iff.mp hlam with hL1 | hL1 <;> (rw [hL1]; field_simp [hxr])
    calc ∑ s : Fin n, (-g0 * A s * (x s)⁻¹ ^ 2) / (1 + lam * x r * x s)
        = T⁻¹ * (∑ s : Fin n, (-g0 * A s * (x s)⁻¹) / (1 + lam * x r * x s)) -
            g0 * (∑ s : Fin n, A s * (x s)⁻¹ ^ 2) := by
          rw [mul_sum, mul_sum, ← sum_sub_distrib]
          refine sum_congr rfl fun s _ => ?_
          have h1 : 1 + lam * x r * x s = 1 - T⁻¹ * x s := by
            rw [hTinv]; ring
          have hns' : 1 - T⁻¹ * x s ≠ 0 := by rw [← h1]; exact hnondeg r s
          have hxs := hx0 s
          rw [h1, eq_sub_iff_add_eq, div_add' _ _ _ hns', ← mul_div_assoc,
            div_eq_div_iff hns' hns']
          field_simp [hxs, hT0]; ring
      _ = -lam * x r + u1 := by
          rw [hsys0 r, hcm2, hTinv, mul_one, mul_neg, mul_left_comm g0 u1,
            mul_inv_cancel₀ hg00, mul_one, sub_neg_eq_add]
  have hsys2 : ∀ r : Fin n,
      ∑ s : Fin n, (-g0 * A s * (x s)⁻¹ ^ 3) / (1 + lam * x r * x s) =
        x r ^ 2 - lam * u1 * x r + u2 := by
    intro r
    have hcm3 : ∑ s : Fin n, A s * (x s)⁻¹ ^ 3 = -(u2 * g0⁻¹) := by
      have hc := congr_arg (fun R : Polynomial ℂ => R.coeff 2) hPQ
      change (P0 - Polynomial.C L * _).coeff 2 = _ at hc
      rw [hQ_eq, ← mul_assoc, ← map_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
        Polynomial.finsetSum_coeff] at hc
      have hr : ∑ s : Fin n, (Polynomial.C (A s) * lagPoly x s).coeff 2 =
          -g0 * Q0.coeff 2 * (∑ s : Fin n, A s * (x s)⁻¹) +
            g0 * sm1 * (∑ s : Fin n, A s * (x s)⁻¹ ^ 2) -
            g0 * (∑ s : Fin n, A s * (x s)⁻¹ ^ 3) := by
        calc ∑ s : Fin n, (Polynomial.C (A s) * lagPoly x s).coeff 2
            = ∑ s : Fin n, ((-g0 * Q0.coeff 2) * (A s * (x s)⁻¹) +
                (g0 * sm1) * (A s * (x s)⁻¹ ^ 2) - g0 * (A s * (x s)⁻¹ ^ 3)) :=
              sum_congr rfl fun s _ => by rw [Polynomial.coeff_C_mul, (hlag_c s).2.2, hQ1']; ring
          _ = _ := by rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum]
      rw [hr, hcm1, hcm2] at hc
      have hu2_val : 2 * u2 = u1 ^ 2 - (s2 - sm2) := by dsimp [u2]; rw [hp2_eq]; ring
      have hu1_sq : u1 ^ 2 = s1 ^ 2 + 2 * lam * s1 * sm1 + sm1 ^ 2 := by
        rw [hu1_eq]; linear_combination s1 ^ 2 * hlam
      have hsu : sm1 * u1 = lam * s1 * sm1 + sm1 ^ 2 := by rw [hu1_eq]; ring
      have h1 : -g0 * Q0.coeff 2 * (L - g0⁻¹) = -g0 * Q0.coeff 2 * L + Q0.coeff 2 := by
        calc -g0 * Q0.coeff 2 * (L - g0⁻¹)
            = -g0 * Q0.coeff 2 * L + (g0 * g0⁻¹) * Q0.coeff 2 := by ring
          _ = _ := by rw [mul_inv_cancel₀ hg00, one_mul]
      have h2 : g0 * sm1 * -(u1 * g0⁻¹) = -(sm1 * u1) := by
        rw [mul_neg, show g0 * sm1 * (u1 * g0⁻¹) = (g0 * g0⁻¹) * (sm1 * u1) by ring,
          mul_inv_cancel₀ hg00, one_mul]
      have h3 : g0 * -(u2 * g0⁻¹) = -u2 := by
        rw [mul_neg, mul_left_comm g0 u2, mul_inv_cancel₀ hg00, mul_one]
      rw [h1, h2] at hc
      apply mul_left_cancel₀ hg00; rw [h3]
      linear_combination hc - (1 / 2) * hP2' + (1 / 2) * hQ2' + (1 / 2) * hu2_val +
        (1 / 2) * hu1_sq - hsu
    set T := -lam * (x r)⁻¹
    have hT0 : T ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hlam0) (inv_ne_zero (hx0 r))
    have hxr := hx0 r
    have hTinv : T⁻¹ = -lam * x r := by
      rw [eq_comm, ← mul_eq_one_iff_eq_inv₀ hT0]
      dsimp only [T]
      rcases sq_eq_one_iff.mp hlam with hL1 | hL1 <;> (rw [hL1]; field_simp [hxr])
    calc ∑ s : Fin n, (-g0 * A s * (x s)⁻¹ ^ 3) / (1 + lam * x r * x s)
        = T⁻¹ * (∑ s : Fin n, (-g0 * A s * (x s)⁻¹ ^ 2) / (1 + lam * x r * x s)) -
            g0 * (∑ s : Fin n, A s * (x s)⁻¹ ^ 3) := by
          rw [mul_sum, mul_sum, ← sum_sub_distrib]
          refine sum_congr rfl fun s _ => ?_
          have h1 : 1 + lam * x r * x s = 1 - T⁻¹ * x s := by rw [hTinv]; ring
          have hns' : 1 - T⁻¹ * x s ≠ 0 := by rw [← h1]; exact hnondeg r s
          have hxs := hx0 s
          rw [h1, eq_sub_iff_add_eq, div_add' _ _ _ hns', ← mul_div_assoc,
            div_eq_div_iff hns' hns']
          field_simp [hxs, hT0]; ring
      _ = x r ^ 2 - lam * u1 * x r + u2 := by
          rw [hsys1 r, hcm3, hTinv, mul_neg, mul_left_comm g0 u2, mul_inv_cancel₀ hg00, mul_one]
          linear_combination x r ^ 2 * hlam
  have hsys_comb : ∀ r : Fin n,
      ∑ s : Fin n,
        (g0 * A s * (-(x s)⁻¹ ^ 3 + u1 * (x s)⁻¹ ^ 2 + (u2 - u1 ^ 2) * (x s)⁻¹)) /
          (1 + lam * x r * x s) = x r ^ 2 := by
    intro r
    have hlin : ∑ s : Fin n,
        (g0 * A s * (-(x s)⁻¹ ^ 3 + u1 * (x s)⁻¹ ^ 2 + (u2 - u1 ^ 2) * (x s)⁻¹)) /
          (1 + lam * x r * x s) =
        (∑ s : Fin n, (-g0 * A s * (x s)⁻¹ ^ 3) / (1 + lam * x r * x s)) -
          u1 * (∑ s : Fin n, (-g0 * A s * (x s)⁻¹ ^ 2) / (1 + lam * x r * x s)) -
          (u2 - u1 ^ 2) * (∑ s : Fin n, (-g0 * A s * (x s)⁻¹) / (1 + lam * x r * x s)) := by
      rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
      refine sum_congr rfl fun s _ => by ring
    rw [hlin, hsys2 r, hsys1 r, hsys0 r]; ring
  set FU : Polynomial ℂ := ∏ k : Fin n, (1 + Polynomial.C (lam * (x k)⁻¹) * Polynomial.X)
  set GU : Polynomial ℂ := ∏ k : Fin n, (1 + Polynomial.C (-x k) * Polynomial.X)
  set GU_s : Fin n → Polynomial ℂ := fun s =>
    ∏ k ∈ univ.erase s, (1 + Polynomial.C (-x k) * Polynomial.X)
  have hFG : Polynomial.C L * (FU - GU) =
      ∑ s : Fin n, Polynomial.C (A s) * (Polynomial.X * GU_s s) := by
    apply Polynomial.funext
    intro U
    by_cases hU0 : U = 0
    · subst hU0
      simp [FU, GU, Polynomial.eval_prod, Polynomial.eval_finsetSum]
    · have hev := congr_arg (fun R : Polynomial ℂ => U ^ n * R.eval U⁻¹) hPQ
      have hUn : U ^ n = ∏ _k : Fin n, U := by simp
      have hF_side : U ^ n * P0.eval U⁻¹ = L * FU.eval U := by
        dsimp only [P0, FU, L]
        simp only [Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_one,
          Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        have h1 : lam ^ n * ∏ k : Fin n, x k = ∏ k : Fin n, (lam * x k) := by
          rw [prod_mul_distrib, prod_const, card_fin]
        rw [hUn, ← prod_mul_distrib, h1, ← prod_mul_distrib]
        refine prod_congr rfl fun k _ => ?_
        have hxk := hx0 k
        rcases sq_eq_one_iff.mp hlam with hL1 | hL1 <;> (rw [hL1]; field_simp [hU0, hxk]; ring)
      have hG_side : U ^ n * (L * (∏ k : Fin n, (Polynomial.X - Polynomial.C (x k))).eval U⁻¹) =
          L * GU.eval U := by
        rw [← mul_assoc, mul_comm (U ^ n) L, mul_assoc]
        congr 1
        simp only [GU, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_add,
          Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
        rw [hUn, ← prod_mul_distrib]
        refine prod_congr rfl fun k _ => by field_simp [hU0]; ring
      have hR_side : U ^ n * (∑ s : Fin n, Polynomial.C (A s) * lagPoly x s).eval U⁻¹ =
          ∑ s : Fin n, A s * (U * (GU_s s).eval U) := by
        rw [Polynomial.eval_finsetSum, mul_sum]
        refine sum_congr rfl fun s _ => ?_
        simp only [Polynomial.eval_mul, Polynomial.eval_C, lagPoly, GU_s, Polynomial.eval_prod,
          Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X]
        have hUs : U ^ n = U * ∏ _k ∈ univ.erase s, U := by
          rw [prod_const, card_erase_of_mem (mem_univ s), card_fin]
          cases n with
          | zero => exact Fin.elim0 s
          | succ d => simp [pow_succ']
        rw [show U ^ n * (A s * ∏ k ∈ univ.erase s, (U⁻¹ - x k)) =
            A s * (U ^ n * ∏ k ∈ univ.erase s, (U⁻¹ - x k)) by ring,
          hUs, mul_assoc U, ← prod_mul_distrib]
        congr 2
        refine prod_congr rfl fun k _ => by field_simp [hU0]; ring
      rw [Polynomial.eval_sub, mul_sub, Polynomial.eval_mul, Polynomial.eval_C,
        hF_side, hG_side, hR_side] at hev
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
        Polynomial.eval_finsetSum, Polynomial.eval_X]
      linear_combination hev
  rcases newton_coeffs_one_add (univ : Finset (Fin n)) (fun k => lam * (x k)⁻¹) with
    ⟨_, hF1, hF2, hF3⟩
  rcases newton_coeffs_one_add (univ : Finset (Fin n)) (fun k => -x k) with
    ⟨hG0, hG1, hG2, hG3⟩
  have hF1' : FU.coeff 1 = lam * sm1 := hF1.trans (mul_sum _ _ _).symm
  have hG1' : GU.coeff 1 = -s1 := by rw [hG1, sum_neg_distrib]
  have hF2' : 2 * FU.coeff 2 = sm1 ^ 2 - sm2 := by
    have h1 : (∑ k : Fin n, lam * (x k)⁻¹) ^ 2 = sm1 ^ 2 := by
      rw [← mul_sum, mul_pow, hlam, one_mul]
    have h2 : ∑ k : Fin n, (lam * (x k)⁻¹) ^ 2 = sm2 :=
      sum_congr rfl fun k _ => by rw [mul_pow, hlam, one_mul]
    rw [hF2, h1, h2]
  have hG2' : 2 * GU.coeff 2 = s1 ^ 2 - s2 := by
    rw [hG2, sum_neg_distrib, neg_sq]
    congr 1; exact sum_congr rfl fun k _ => neg_sq _
  have hF3' : 6 * FU.coeff 3 = lam * sm1 ^ 3 - 3 * lam * sm1 * sm2 + 2 * lam * sm3 := by
    have h1 : (∑ k : Fin n, lam * (x k)⁻¹) ^ 3 = lam * sm1 ^ 3 := by
      rw [← mul_sum, mul_pow]; linear_combination lam * sm1 ^ 3 * hlam
    have h2 : ∑ k : Fin n, (lam * (x k)⁻¹) ^ 2 = sm2 :=
      sum_congr rfl fun k _ => by rw [mul_pow, hlam, one_mul]
    have h3 : ∑ k : Fin n, (lam * (x k)⁻¹) ^ 3 = lam * sm3 := by
      rw [mul_sum]
      refine sum_congr rfl fun k _ => by
        rw [mul_pow]; linear_combination lam * (x k)⁻¹ ^ 3 * hlam
    rw [hF3, h1, h2, h3, ← mul_sum]; ring
  have hG3' : 6 * GU.coeff 3 = -s1 ^ 3 + 3 * s1 * s2 - 2 * s3 := by
    have h2 : ∑ k : Fin n, (-x k) ^ 2 = s2 := sum_congr rfl fun k _ => neg_sq _
    have h3 : ∑ k : Fin n, (-x k) ^ 3 = -s3 := by
      rw [← sum_neg_distrib]; exact sum_congr rfl fun k _ => by ring
    rw [hG3, sum_neg_distrib, h2, h3]; ring
  have hGUs_c : ∀ s : Fin n,
      (GU_s s).coeff 0 = 1 ∧ (GU_s s).coeff 1 = x s - s1 ∧
      (GU_s s).coeff 2 = x s ^ 2 - s1 * x s + GU.coeff 2 := by
    intro s
    have hmul : (1 + Polynomial.C (-x s) * Polynomial.X) * GU_s s = GU :=
      mul_prod_erase univ (fun k => 1 + Polynomial.C (-x k) * Polynomial.X) (mem_univ s)
    have c0 : (GU_s s).coeff 0 = 1 :=
      (newton_coeffs_one_add (univ.erase s) fun k => -x k).1
    have c1 := congr_arg (fun R : Polynomial ℂ => R.coeff 1) hmul
    simp only [add_mul, one_mul, mul_assoc, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      show (Polynomial.X * GU_s s).coeff 1 = (GU_s s).coeff 0 from Polynomial.coeff_X_mul _ 0,
      c0, mul_one, hG1'] at c1
    have c2 := congr_arg (fun R : Polynomial ℂ => R.coeff 2) hmul
    simp only [add_mul, one_mul, mul_assoc, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      show (Polynomial.X * GU_s s).coeff 2 = (GU_s s).coeff 1 from Polynomial.coeff_X_mul _ 1]
      at c2
    have c1' : (GU_s s).coeff 1 = x s - s1 := by linear_combination c1
    refine ⟨c0, c1', by rw [c1'] at c2; linear_combination c2⟩
  have hc0 : ∑ s : Fin n, A s = L * p1 := by
    have hc := congr_arg (fun R : Polynomial ℂ => R.coeff 1) hFG
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_sub, hF1', hG1',
      Polynomial.finsetSum_coeff,
      show ∀ s, (Polynomial.X * GU_s s).coeff 1 = (GU_s s).coeff 0 from
        fun s => Polynomial.coeff_X_mul _ 0,
      (fun s => (hGUs_c s).1), mul_one] at hc
    rw [← hc, hp1_eq]; ring
  have hc1 : ∑ s : Fin n, A s * x s = L * (p1 ^ 2 + p2) / 2 := by
    have hc := congr_arg (fun R : Polynomial ℂ => R.coeff 2) hFG
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_sub, Polynomial.finsetSum_coeff,
      show ∀ s, (Polynomial.X * GU_s s).coeff 2 = (GU_s s).coeff 1 from
        fun s => Polynomial.coeff_X_mul _ 1] at hc
    have hr : ∑ s : Fin n, A s * (GU_s s).coeff 1 =
        (∑ s : Fin n, A s * x s) - s1 * (∑ s : Fin n, A s) := by
      rw [mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun s _ => by rw [(hGUs_c s).2.1]; ring
    rw [hr, hc0] at hc
    have hp1_sq : p1 ^ 2 = s1 ^ 2 + 2 * lam * s1 * sm1 + sm1 ^ 2 := by
      rw [hp1_eq]; linear_combination sm1 ^ 2 * hlam
    rw [hp1_sq, hp2_eq]
    have hsp : s1 * p1 = s1 ^ 2 + lam * s1 * sm1 := by rw [hp1_eq]; ring
    linear_combination -hc + (L / 2) * hF2' - (L / 2) * hG2' + L * hsp
  have hc2 : ∑ s : Fin n, A s * x s ^ 2 = L * (p1 ^ 3 + 3 * p1 * p2 + 2 * p3) / 6 := by
    have hc := congr_arg (fun R : Polynomial ℂ => R.coeff 3) hFG
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_sub, Polynomial.finsetSum_coeff,
      show ∀ s, (Polynomial.X * GU_s s).coeff 3 = (GU_s s).coeff 2 from
        fun s => Polynomial.coeff_X_mul _ 2] at hc
    have hr : ∑ s : Fin n, A s * (GU_s s).coeff 2 =
        (∑ s : Fin n, A s * x s ^ 2) - s1 * (∑ s : Fin n, A s * x s) +
          GU.coeff 2 * (∑ s : Fin n, A s) := by
      rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun s _ => by rw [(hGUs_c s).2.2]; ring
    rw [hr, hc0, hc1] at hc
    have hp1_sq : p1 ^ 2 = s1 ^ 2 + 2 * lam * s1 * sm1 + sm1 ^ 2 := by
      rw [hp1_eq]; linear_combination sm1 ^ 2 * hlam
    have hp1_cu : p1 ^ 3 = s1 ^ 3 + 3 * lam * s1 ^ 2 * sm1 + 3 * s1 * sm1 ^ 2 +
        lam * sm1 ^ 3 := by
      rw [hp1_eq]; linear_combination (3 * s1 * sm1 ^ 2 + lam * sm1 ^ 3) * hlam
    have h1 : s1 * (L * (p1 ^ 2 + p2) / 2) =
        L * (s1 ^ 3 + 2 * lam * s1 ^ 2 * sm1 + s1 * sm1 ^ 2 + s1 * s2 - s1 * sm2) / 2 := by
      rw [hp1_sq, hp2_eq]; ring
    have h2 : p1 * p2 = s1 * s2 - s1 * sm2 + lam * sm1 * s2 - lam * sm1 * sm2 := by
      rw [hp1_eq, hp2_eq]; ring
    rw [h1, hp1_eq] at hc
    rw [hp1_cu, show 3 * p1 * p2 = 3 * (p1 * p2) by ring, h2, hp3_eq]
    have hG2v : GU.coeff 2 = (s1 ^ 2 - s2) / 2 := by linear_combination (1 / 2) * hG2'
    have hF3v : FU.coeff 3 = lam * (sm1 ^ 3 - 3 * sm1 * sm2 + 2 * sm3) / 6 := by
      linear_combination (1 / 6) * hF3'
    have hG3v : GU.coeff 3 = (-s1 ^ 3 + 3 * s1 * s2 - 2 * s3) / 6 := by
      linear_combination (1 / 6) * hG3'
    rw [hF3v, hG3v, hG2v] at hc; linear_combination -hc
  exact ⟨hsys0, hsys_comb, hcm1, hcm2, hc0, hc1, hc2⟩

/-! ## Section 5. Unified Toeplitz and Hankel factorizations; `det M_p` and `det M_p^+` -/

private noncomputable def cycNodes (p n : ℕ) (k : Fin (n + 1)) : ℂ :=
  zeta p ^ (2 * (k.val : ℤ))

private noncomputable def cycNodesBar (p n : ℕ) (k : Fin (n + 1)) : ℂ :=
  zeta p ^ (-(2 * (k.val : ℤ)))

private noncomputable def xNode (p n : ℕ) (r : Fin n) : ℂ :=
  (jacobiSym ((r.val + 1 : ℕ) : ℤ) p : ℂ) * zeta p ^ ((r.val + 1 : ℕ) : ℤ)

private lemma cycNodes_vsym (p n : ℕ) :
    (Matrix.vandermonde (cycNodes p n)).transpose = Matrix.vandermonde (cycNodes p n) := by
  ext i j; simp only [Matrix.transpose_apply, Matrix.vandermonde_apply, cycNodes,
    ← zpow_natCast, ← zpow_mul]; congr 1; ring

private lemma cycNodesBar_vsym (p n : ℕ) :
    (Matrix.vandermonde (cycNodesBar p n)).transpose = Matrix.vandermonde (cycNodesBar p n) := by
  ext i j; simp only [Matrix.transpose_apply, Matrix.vandermonde_apply, cycNodesBar,
    ← zpow_natCast, ← zpow_mul]; congr 1; ring

private lemma cycNodes_injective {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    Function.Injective (cycNodes p ((p - 1) / 2)) := by
  set n := (p - 1) / 2
  have hcop : IsCoprime (p : ℤ) 2 :=
    Nat.isCoprime_iff_coprime.mpr (hp.coprime_iff_not_dvd.mpr fun hd =>
      hp2 (le_antisymm (Nat.le_of_dvd (Nat.succ_pos 1) hd) hp.two_le))
  intro a b hab
  dsimp only [cycNodes] at hab
  rw [zeta_zpow_eq_iff hp.pos, show 2 * (a.val : ℤ) - 2 * (b.val : ℤ) =
    2 * ((a.val : ℤ) - (b.val : ℤ)) by ring] at hab
  rcases hcop.dvd_of_dvd_mul_left hab with ⟨k, hk⟩
  have ha : a.val < p := lt_of_lt_of_le a.isLt (by have := hp.two_le; omega)
  have hb : b.val < p := lt_of_lt_of_le b.isLt (by have := hp.two_le; omega)
  have h1 : -(p : ℤ) < (a.val : ℤ) - (b.val : ℤ) := by omega
  have h2 : (a.val : ℤ) - (b.val : ℤ) < (p : ℤ) := by omega
  have hk0 : k = 0 := by nlinarith
  rw [hk0, mul_zero] at hk
  exact Fin.ext (by omega)

private lemma cycNodesBar_injective {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    Function.Injective (cycNodesBar p ((p - 1) / 2)) := by
  intro a b hab
  apply cycNodes_injective hp hp2
  dsimp only [cycNodes, cycNodesBar] at hab ⊢
  exact inv_injective (by simpa [zpow_neg] using hab)

private lemma cycNodes_ne_bar {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (k : Fin ((p - 1) / 2 + 1)) (s : Fin ((p - 1) / 2)) :
    cycNodesBar p ((p - 1) / 2) s.succ ≠ cycNodes p ((p - 1) / 2) k := by
  have hcop : IsCoprime (p : ℤ) 2 :=
    Nat.isCoprime_iff_coprime.mpr (hp.coprime_iff_not_dvd.mpr fun hd =>
      hp2 (le_antisymm (Nat.le_of_dvd (Nat.succ_pos 1) hd) hp.two_le))
  intro heq
  dsimp only [cycNodes, cycNodesBar, Fin.val_succ] at heq
  rw [zeta_zpow_eq_iff hp.pos,
    show -(2 * ((s.val + 1 : ℕ) : ℤ)) - 2 * (k.val : ℤ) =
      -(2 * (((s.val + 1 : ℕ) : ℤ) + (k.val : ℤ))) by ring, dvd_neg] at heq
  rcases hcop.dvd_of_dvd_mul_left heq with ⟨q, hq⟩
  have hs := s.isLt; have hk := k.isLt
  have h1 : (0 : ℤ) < ((s.val + 1 : ℕ) : ℤ) + (k.val : ℤ) := by omega
  have h2 : ((s.val + 1 : ℕ) : ℤ) + (k.val : ℤ) < (p : ℤ) := by omega
  have hq1 : 1 ≤ q := by nlinarith
  nlinarith

private lemma xNode_ne_zero {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (r : Fin ((p - 1) / 2)) :
    xNode p ((p - 1) / 2) r ≠ 0 := by
  have _ := hp2
  refine mul_ne_zero ?_ (zpow_ne_zero _ (zeta_ne_zero p))
  rw [Int.cast_ne_zero, Ne, jacobiSym_prime_eq_zero_iff hp]
  intro hd
  exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos r.val) (by have := r.isLt; omega)
    (Int.natCast_dvd_natCast.mp hd)

private lemma xNode_sq {p : ℕ} (hp : p.Prime) (r : Fin ((p - 1) / 2)) :
    xNode p ((p - 1) / 2) r ^ 2 = cycNodes p ((p - 1) / 2) r.succ := by
  dsimp only [xNode, cycNodes, Fin.val_succ]
  have hnd : ¬ (p : ℤ) ∣ ((r.val + 1 : ℕ) : ℤ) := fun hd =>
    Nat.not_dvd_of_pos_of_lt (Nat.succ_pos r.val) (by have := r.isLt; omega)
      (Int.natCast_dvd_natCast.mp hd)
  have hsq : (jacobiSym ((r.val + 1 : ℕ) : ℤ) p : ℂ) ^ 2 = 1 := by
    exact_mod_cast jacobiSym_sq_one hp hnd
  rw [mul_pow, hsq, one_mul, ← zpow_natCast _ 2, ← zpow_mul]
  congr 1; push_cast; ring

private lemma xNode_injective {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    Function.Injective (xNode p ((p - 1) / 2)) := by
  intro r s hrs
  exact Fin.succ_inj.mp (cycNodes_injective hp hp2
    ((xNode_sq hp r).symm.trans ((congr_arg (· ^ 2) hrs).trans (xNode_sq hp s))))

private lemma one_add_lam_xNode_ne_zero {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (r s : Fin ((p - 1) / 2)) :
    1 + (-1 : ℂ) ^ ((p - 1) / 2) * xNode p ((p - 1) / 2) r * xNode p ((p - 1) / 2) s ≠ 0 := by
  intro h0
  have h1 : (-1 : ℂ) ^ ((p - 1) / 2) * xNode p ((p - 1) / 2) r * xNode p ((p - 1) / 2) s = -1 :=
    by linear_combination h0
  have hsq := congr_arg (· ^ 2) h1
  have hlam2 : ((-1 : ℂ) ^ ((p - 1) / 2)) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
  rw [mul_pow, mul_pow, hlam2, one_mul, neg_one_sq, xNode_sq hp r, xNode_sq hp s] at hsq
  dsimp only [cycNodes, Fin.val_succ] at hsq
  rw [← zpow_add₀ (zeta_ne_zero p), zeta_zpow_eq_one_iff hp.pos,
    show 2 * ((r.val + 1 : ℕ) : ℤ) + 2 * ((s.val + 1 : ℕ) : ℤ) =
      2 * (((r.val + 1 : ℕ) : ℤ) + ((s.val + 1 : ℕ) : ℤ)) by ring] at hsq
  have hcop : IsCoprime (p : ℤ) 2 :=
    Nat.isCoprime_iff_coprime.mpr (hp.coprime_iff_not_dvd.mpr fun hd =>
      hp2 (le_antisymm (Nat.le_of_dvd (Nat.succ_pos 1) hd) hp.two_le))
  rcases hcop.dvd_of_dvd_mul_left hsq with ⟨q, hq⟩
  have hr := r.isLt; have hs := s.isLt
  have h1 : (2 : ℤ) ≤ ((r.val + 1 : ℕ) : ℤ) + ((s.val + 1 : ℕ) : ℤ) := by omega
  have h2 : ((r.val + 1 : ℕ) : ℤ) + ((s.val + 1 : ℕ) : ℤ) < (p : ℤ) := by omega
  have hq1 : 1 ≤ q := by nlinarith
  nlinarith

/-- Key two-line cyclotomic product identity:
`(∏_{k=0}^n (ζ^{-2s} - ζ^{2k})) / lagDiag(cycNodesBar) s = -p * (ζ^{2s} - 1)` for `1 ≤ s ≤ n`. -/
private lemma prod_bar_sub_nodes_div_dR {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (s : Fin ((p - 1) / 2)) :
    let n := (p - 1) / 2
    (∏ k : Fin (n + 1), (cycNodesBar p n s.succ - cycNodes p n k)) *
      (lagDiag (cycNodesBar p n) s.succ)⁻¹ =
      -(p : ℂ) * (cycNodes p n s.succ - 1) := by
  intro n
  have hpn : p = 2 * n + 1 := by rcases hp.odd_of_ne_two hp2 with ⟨k, rfl⟩; omega
  have hcop : IsCoprime (p : ℤ) 2 :=
    Nat.isCoprime_iff_coprime.mpr (hp.coprime_iff_not_dvd.mpr fun hd =>
      hp2 (le_antisymm (Nat.le_of_dvd (Nat.succ_pos 1) hd) hp.two_le))
  set w := cycNodesBar p n s.succ
  have hw0 : w ≠ 0 := zpow_ne_zero _ (zeta_ne_zero p)
  have hwinv : w⁻¹ = cycNodes p n s.succ := by simp [w, cycNodesBar, cycNodes]
  have hfull : (∏ k : Fin n, (w - cycNodes p n k.succ)) *
      (∏ k ∈ univ.erase s, (w - cycNodesBar p n k.succ)) =
      (p : ℂ) * w⁻¹ / (w - 1) := by
    have hpoly : (Polynomial.X - 1) *
        (∏ k : Fin n, (Polynomial.X - Polynomial.C (cycNodes p n k.succ))) *
        (∏ k : Fin n, (Polynomial.X - Polynomial.C (cycNodesBar p n k.succ))) =
        Polynomial.X ^ p - 1 := by
      have hcyc := prod_X_sub_zeta_pow hp
      have hX : (Polynomial.X - 1) * ∑ j ∈ range p, (Polynomial.X : Polynomial ℂ) ^ j =
          Polynomial.X ^ p - 1 := by
        simpa [mul_comm] using geom_sum_mul (Polynomial.X : Polynomial ℂ) p
      rw [← hX, ← hcyc, mul_assoc]
      congr 1
      let g1 : Fin n → ℕ := fun k => ((2 * ((k.val + 1 : ℕ) : ℤ)) % (p : ℤ)).toNat
      let g2 : Fin n → ℕ := fun k => ((-(2 * ((k.val + 1 : ℕ) : ℤ))) % (p : ℤ)).toNat
      have hg1_mem : ∀ k : Fin n, g1 k ∈ Icc 1 (p - 1) := fun k => by
        have h0 := Int.emod_nonneg (2 * ((k.val + 1 : ℕ) : ℤ)) (Nat.cast_ne_zero.mpr hp.ne_zero)
        have hlt := Int.emod_lt_of_pos (2 * ((k.val + 1 : ℕ) : ℤ)) (Nat.cast_pos.mpr hp.pos)
        have hne : (2 * ((k.val + 1 : ℕ) : ℤ)) % (p : ℤ) ≠ 0 := fun h => by
          have hd := hcop.dvd_of_dvd_mul_left (Int.dvd_of_emod_eq_zero h)
          exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos k.val) (by have := k.isLt; omega)
            (Int.natCast_dvd_natCast.mp hd)
        rw [mem_Icc]; dsimp only [g1]; omega
      have hg2_mem : ∀ k : Fin n, g2 k ∈ Icc 1 (p - 1) := fun k => by
        have h0 := Int.emod_nonneg (-(2 * ((k.val + 1 : ℕ) : ℤ))) (Nat.cast_ne_zero.mpr hp.ne_zero)
        have hlt := Int.emod_lt_of_pos (-(2 * ((k.val + 1 : ℕ) : ℤ))) (Nat.cast_pos.mpr hp.pos)
        have hne : (-(2 * ((k.val + 1 : ℕ) : ℤ))) % (p : ℤ) ≠ 0 := fun h => by
          have hd := hcop.dvd_of_dvd_mul_left (dvd_neg.mp (Int.dvd_of_emod_eq_zero h))
          exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos k.val) (by have := k.isLt; omega)
            (Int.natCast_dvd_natCast.mp hd)
        rw [mem_Icc]; dsimp only [g2]; omega
      have hg1_zeta : ∀ k : Fin n, zeta p ^ g1 k = cycNodes p n k.succ := fun k => by
        have h0 := Int.emod_nonneg (2 * ((k.val + 1 : ℕ) : ℤ)) (Nat.cast_ne_zero.mpr hp.ne_zero)
        rw [← zpow_natCast, show (g1 k : ℤ) = _ from Int.toNat_of_nonneg h0]
        exact zeta_zpow_eq_of_emod_eq hp.pos (Int.emod_emod _ _)
      have hg2_zeta : ∀ k : Fin n, zeta p ^ g2 k = cycNodesBar p n k.succ := fun k => by
        have h0 := Int.emod_nonneg (-(2 * ((k.val + 1 : ℕ) : ℤ))) (Nat.cast_ne_zero.mpr hp.ne_zero)
        rw [← zpow_natCast, show (g2 k : ℤ) = _ from Int.toNat_of_nonneg h0]
        exact zeta_zpow_eq_of_emod_eq hp.pos (Int.emod_emod _ _)
      have hg1_inj : Function.Injective g1 := fun k1 k2 h =>
        Fin.succ_inj.mp (cycNodes_injective hp hp2
          ((hg1_zeta k1).symm.trans ((congr_arg (zeta p ^ ·) h).trans (hg1_zeta k2))))
      have hg2_inj : Function.Injective g2 := fun k1 k2 h =>
        Fin.succ_inj.mp (cycNodesBar_injective hp hp2
          ((hg2_zeta k1).symm.trans ((congr_arg (zeta p ^ ·) h).trans (hg2_zeta k2))))
      have hdis : Disjoint (univ.image g1) (univ.image g2) := by
        rw [disjoint_left]
        intro a h1 h2
        rcases mem_image.mp h1 with ⟨k1, _, rfl⟩
        rcases mem_image.mp h2 with ⟨k2, _, heq⟩
        exact cycNodes_ne_bar hp hp2 k1.succ k2
          ((hg2_zeta k2).symm.trans ((congr_arg (zeta p ^ ·) heq).trans (hg1_zeta k1)))
      have hunion : univ.image g1 ∪ univ.image g2 = Icc 1 (p - 1) := by
        apply eq_of_subset_of_card_le
        · rw [union_subset_iff]
          exact ⟨image_subset_iff.mpr fun k _ => hg1_mem k,
            image_subset_iff.mpr fun k _ => hg2_mem k⟩
        · rw [card_union_of_disjoint hdis, card_image_of_injective _ hg1_inj,
            card_image_of_injective _ hg2_inj, card_fin]
          simp; omega
      rw [← hunion, prod_union hdis, prod_image fun k1 _ k2 _ h => hg1_inj h,
        prod_image fun k1 _ k2 _ h => hg2_inj h]
      congr 1 <;> refine prod_congr rfl fun k _ => by simp [hg1_zeta, hg2_zeta]
    have hwp : w ^ p = 1 := by
      dsimp only [w, cycNodesBar]
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, zeta_pow_p hp.pos, one_zpow]
    have hrhs_fac : (Polynomial.X ^ p - 1 : Polynomial ℂ) =
        (Polynomial.X - Polynomial.C w) *
          ∑ j ∈ range p, Polynomial.C (w ^ (p - 1 - j)) * Polynomial.X ^ j := by
      have hsum : ∀ m : ℕ, (Polynomial.X - Polynomial.C w) *
          ∑ j ∈ range m, Polynomial.C (w ^ (m - 1 - j)) * Polynomial.X ^ j =
          Polynomial.X ^ m - Polynomial.C (w ^ m) := by
        intro m; induction m with
        | zero => simp
        | succ m ih =>
          rw [sum_range_succ']
          simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero, pow_zero, mul_one, mul_add]
          have hsub_idx : ∑ j ∈ range m, Polynomial.C (w ^ (m - (j + 1))) *
                Polynomial.X ^ (j + 1) =
              Polynomial.X * ∑ j ∈ range m, Polynomial.C (w ^ (m - 1 - j)) *
                Polynomial.X ^ j := by
            rw [mul_sum]
            refine sum_congr rfl fun j _ => by
              rw [show m - (j + 1) = m - 1 - j by omega, pow_succ]; ring
          rw [hsub_idx, ← mul_left_comm, ih]; simp [pow_succ, map_mul]; ring
      simpa [hwp] using (hsum p).symm
    have hlhs_fac : ∏ k : Fin n, (Polynomial.X - Polynomial.C (cycNodesBar p n k.succ)) =
        (Polynomial.X - Polynomial.C w) *
          ∏ k ∈ univ.erase s, (Polynomial.X - Polynomial.C (cycNodesBar p n k.succ)) :=
      (mul_prod_erase univ (fun k : Fin n =>
        Polynomial.X - Polynomial.C (cycNodesBar p n k.succ)) (mem_univ s)).symm
    rw [hlhs_fac, hrhs_fac] at hpoly
    have hquot : (Polynomial.X - 1) *
        (∏ k : Fin n, (Polynomial.X - Polynomial.C (cycNodes p n k.succ))) *
        (∏ k ∈ univ.erase s, (Polynomial.X - Polynomial.C (cycNodesBar p n k.succ))) =
        ∑ j ∈ range p, Polynomial.C (w ^ (p - 1 - j)) * Polynomial.X ^ j :=
      mul_left_cancel₀ (Polynomial.X_sub_C_ne_zero w) (by linear_combination hpoly)
    have hev := congr_arg (Polynomial.eval w) hquot
    have hsum_w : (∑ j ∈ range p, Polynomial.C (w ^ (p - 1 - j)) * Polynomial.X ^ j).eval w =
        (p : ℂ) * w⁻¹ := by
      rw [Polynomial.eval_finsetSum]
      have h1 : ∀ j ∈ range p,
          (Polynomial.C (w ^ (p - 1 - j)) * Polynomial.X ^ j).eval w = w⁻¹ := by
        intro j hj
        have hjp : j ≤ p - 1 := by have := mem_range.mp hj; omega
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
        rw [← pow_add, Nat.sub_add_cancel hjp]
        apply mul_left_cancel₀ hw0
        rw [← pow_succ', show p - 1 + 1 = p by have := hp.pos; omega, hwp, mul_inv_cancel₀ hw0]
      rw [sum_congr rfl h1, sum_const, card_range, nsmul_eq_mul]
    have hw1 : w - 1 ≠ 0 := sub_ne_zero.mpr (by
      simpa [cycNodes] using cycNodes_ne_bar hp hp2 0 s)
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one,
      Polynomial.eval_prod, Polynomial.eval_C, hsum_w] at hev
    rw [eq_div_iff hw1]
    linear_combination hev
  have h1 : ∏ k : Fin (n + 1), (w - cycNodes p n k) =
      (w - 1) * ∏ k : Fin n, (w - cycNodes p n k.succ) := by
    rw [Fin.prod_univ_succ]; simp [cycNodes]
  have h2 : (lagDiag (cycNodesBar p n) s.succ)⁻¹ =
      (w - 1) * ∏ k ∈ univ.erase s, (w - cycNodesBar p n k.succ) := by
    dsimp only [lagDiag]; rw [inv_inv]
    have herase : (univ : Finset (Fin (n + 1))).erase s.succ =
        insert 0 ((univ.erase s).map ⟨Fin.succ, fun _ _ => Fin.succ_inj.mp⟩) := by
      ext j; simp only [mem_erase, mem_univ, and_true, mem_insert, Finset.mem_map]
      change j ≠ s.succ ↔ j = 0 ∨ ∃ a : Fin n, a ≠ s ∧ a.succ = j
      refine Fin.cases ?_ (fun j0 => ?_) j
      · simp [(Fin.succ_ne_zero s).symm]
      · simp [Fin.succ_ne_zero, Fin.succ_inj]
    have h0n : (0 : Fin (n + 1)) ∉ (univ.erase s).map ⟨Fin.succ, fun _ _ => Fin.succ_inj.mp⟩ := by
      simp only [Finset.mem_map, not_exists, not_and]; exact fun x _ => Fin.succ_ne_zero x
    rw [herase, prod_insert h0n, prod_map]
    rw [show cycNodesBar p n 0 = 1 by simp [cycNodesBar]]; rfl
  have hw1 : w - 1 ≠ 0 := sub_ne_zero.mpr (by simpa [cycNodes] using cycNodes_ne_bar hp hp2 0 s)
  rw [h1, h2, show (w - 1) * (∏ k : Fin n, (w - cycNodes p n k.succ)) *
      ((w - 1) * ∏ k ∈ univ.erase s, (w - cycNodesBar p n k.succ)) =
      (w - 1) ^ 2 * ((∏ k : Fin n, (w - cycNodes p n k.succ)) *
        (∏ k ∈ univ.erase s, (w - cycNodesBar p n k.succ))) by ring, hfull, ← hwinv]
  field_simp [hw0, hw1]; ring

private lemma lagDiag_bar_div_lagDiag {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (s : Fin ((p - 1) / 2)) :
    let n := (p - 1) / 2
    (lagDiag (cycNodes p n) s.succ)⁻¹ =
      (-1 : ℂ) ^ n * zeta p ^ ((n : ℤ) * ((n : ℤ) + 1) - 3 * ((s.val + 1 : ℕ) : ℤ)) *
        (lagDiag (cycNodesBar p n) s.succ)⁻¹ := by
  intro n
  have hpn : p = 2 * n + 1 := by rcases hp.odd_of_ne_two hp2 with ⟨k, rfl⟩; omega
  dsimp only [lagDiag]; rw [inv_inv, inv_inv]
  have hterm : ∀ k ∈ (univ : Finset (Fin (n + 1))).erase s.succ,
      cycNodes p n s.succ - cycNodes p n k =
        (-1 : ℂ) * zeta p ^ (2 * ((s.val + 1 : ℕ) : ℤ) + 2 * (k.val : ℤ)) *
          (cycNodesBar p n s.succ - cycNodesBar p n k) := by
    intro k _
    dsimp only [cycNodes, cycNodesBar, Fin.val_succ]
    have h1 := zpow_ne_zero (2 * ((s.val + 1 : ℕ) : ℤ)) (zeta_ne_zero p)
    have h2 := zpow_ne_zero (2 * (k.val : ℤ)) (zeta_ne_zero p)
    rw [zpow_add₀ (zeta_ne_zero p), zpow_neg, zpow_neg]
    field_simp [h1, h2]; ring
  rw [prod_congr rfl hterm, prod_mul_distrib, prod_mul_distrib]
  congr 1
  have hc : ∏ _k ∈ (univ : Finset (Fin (n + 1))).erase s.succ, (-1 : ℂ) = (-1 : ℂ) ^ n := by
    rw [prod_const, card_erase_of_mem (mem_univ _), card_fin]; simp
  rw [hc]; congr 1
  have hzpow_prod : ∀ (S : Finset (Fin (n + 1))) (f : Fin (n + 1) → ℤ),
      ∏ k ∈ S, zeta p ^ f k = zeta p ^ (∑ k ∈ S, f k) := by
    intro S f
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a S ha ih => rw [prod_insert ha, sum_insert ha, zpow_add₀ (zeta_ne_zero p), ih]
  rw [hzpow_prod]
  apply (zeta_zpow_eq_iff hp.pos _ _).mpr
  have hsum_all : ∑ k : Fin (n + 1), (2 * (k.val : ℤ)) = (n : ℤ) * ((n : ℤ) + 1) := by
    clear hpn hterm hc hzpow_prod s hp hp2
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih]; push_cast; ring
  have herase_sum : ∑ k ∈ (univ : Finset (Fin (n + 1))).erase s.succ,
      (2 * ((s.val + 1 : ℕ) : ℤ) + 2 * (k.val : ℤ)) =
      (2 * (n : ℤ) - 2) * ((s.val + 1 : ℕ) : ℤ) + (n : ℤ) * ((n : ℤ) + 1) := by
    rw [sum_add_distrib, sum_const, card_erase_of_mem (mem_univ _), card_fin]
    have h2 : 2 * (s.succ.val : ℤ) + ∑ k ∈ univ.erase s.succ, (2 * (k.val : ℤ)) =
        (n : ℤ) * ((n : ℤ) + 1) :=
      (add_sum_erase univ (fun k : Fin (n + 1) => 2 * (k.val : ℤ)) (mem_univ s.succ)).trans
        hsum_all
    simp only [Nat.add_sub_cancel, Fin.val_succ, nsmul_eq_mul] at h2 ⊢
    linear_combination h2
  rw [herase_sum]
  refine ⟨((s.val + 1 : ℕ) : ℤ), ?_⟩
  have hpZ : (p : ℤ) = 2 * (n : ℤ) + 1 := by exact_mod_cast hpn
  rw [hpZ]; ring

private lemma prod_bar_sub_nodes_div_dL {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (s : Fin ((p - 1) / 2)) :
    let n := (p - 1) / 2
    (∏ k : Fin (n + 1), (cycNodesBar p n s.succ - cycNodes p n k)) *
      (lagDiag (cycNodes p n) s.succ)⁻¹ =
      -((-1 : ℂ) ^ n) * (p : ℂ) * zeta p ^ ((n : ℤ) * ((n : ℤ) + 1)) *
        (zeta p ^ (-((s.val + 1 : ℕ) : ℤ)) - zeta p ^ (-(3 * ((s.val + 1 : ℕ) : ℤ)))) := by
  intro n
  rw [lagDiag_bar_div_lagDiag hp hp2 s]
  have hdR := prod_bar_sub_nodes_div_dR hp hp2 s
  dsimp only [cycNodes, Fin.val_succ] at hdR
  set m : ℤ := ((s.val + 1 : ℕ) : ℤ)
  have h1 : zeta p ^ ((n : ℤ) * ((n : ℤ) + 1) - 3 * m) * (zeta p ^ (2 * m) - 1) =
      zeta p ^ ((n : ℤ) * ((n : ℤ) + 1)) * (zeta p ^ (-m) - zeta p ^ (-(3 * m))) := by
    have e1 : (n : ℤ) * ((n : ℤ) + 1) - 3 * m + 2 * m = (n : ℤ) * ((n : ℤ) + 1) + -m := by ring
    have e2 : (n : ℤ) * ((n : ℤ) + 1) - 3 * m = (n : ℤ) * ((n : ℤ) + 1) + -(3 * m) := by ring
    rw [mul_sub, mul_one, mul_sub, ← zpow_add₀ (zeta_ne_zero p), ← zpow_add₀ (zeta_ne_zero p),
      ← zpow_add₀ (zeta_ne_zero p), e1, e2]
  calc (∏ k : Fin (n + 1), (cycNodesBar p n s.succ - cycNodes p n k)) *
          ((-1 : ℂ) ^ n * zeta p ^ ((n : ℤ) * ((n : ℤ) + 1) - 3 * m) *
            (lagDiag (cycNodesBar p n) s.succ)⁻¹)
      = (-1 : ℂ) ^ n * zeta p ^ ((n : ℤ) * ((n : ℤ) + 1) - 3 * m) *
          ((∏ k : Fin (n + 1), (cycNodesBar p n s.succ - cycNodes p n k)) *
            (lagDiag (cycNodesBar p n) s.succ)⁻¹) := by ring
    _ = (-1 : ℂ) ^ n * zeta p ^ ((n : ℤ) * ((n : ℤ) + 1) - 3 * m) *
          (-(p : ℂ) * (zeta p ^ (2 * m) - 1)) := by
        rw [show (∏ k, (cycNodesBar p n s.succ - cycNodes p n k)) *
          (lagDiag (cycNodesBar p n) s.succ)⁻¹ = -(p : ℂ) * (zeta p ^ (2 * m) - 1) from hdR]
    _ = -((-1 : ℂ) ^ n) * (p : ℂ) *
          (zeta p ^ ((n : ℤ) * ((n : ℤ) + 1) - 3 * m) * (zeta p ^ (2 * m) - 1)) := by ring
    _ = _ := by rw [h1]; ring

/-- Gauss-sum expansion of `(m / p)` over `{1, ..., (p - 1)/2}`. -/
private lemma jacobiSym_half_gauss {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (m : ℤ) :
    let n := (p - 1) / 2
    let tau2 : ℂ := (jacobiSym 2 p : ℂ) * tau p
    (jacobiSym m p : ℂ) = tau2⁻¹ * ∑ r : Fin n,
      (jacobiSym ((r.val + 1 : ℕ) : ℤ) p : ℂ) *
        (zeta p ^ (2 * ((r.val + 1 : ℕ) : ℤ) * m) +
          (-1 : ℂ) ^ n * zeta p ^ (-(2 * ((r.val + 1 : ℕ) : ℤ) * m))) := by
  intro n tau2
  have hpn : p = 2 * n + 1 := by rcases hp.odd_of_ne_two hp2 with ⟨k, rfl⟩; omega
  have hj2_ne : (jacobiSym 2 p : ℂ) ≠ 0 := by
    rw [Int.cast_ne_zero, Ne, jacobiSym_prime_eq_zero_iff hp]
    exact fun hd => hp2 (le_antisymm
      (Nat.le_of_dvd (Nat.succ_pos 1) (Int.natCast_dvd_natCast.mp hd))
      hp.two_le)
  have htau2_ne : tau2 ≠ 0 := mul_ne_zero hj2_ne (tau_ne_zero hp hp2)
  have hgs := gauss_shift hp hp2 (2 * m)
  rw [jacobiSym.mul_left, Int.cast_mul, mul_comm (jacobiSym 2 p : ℂ), mul_assoc] at hgs
  have hunion : Icc 1 (p - 1) = Icc 1 n ∪ Icc (n + 1) (p - 1) := by
    ext a; simp only [mem_Icc, mem_union]; omega
  have hdis : Disjoint (Icc 1 n) (Icc (n + 1) (p - 1)) := by
    rw [disjoint_left]; intro a h1 h2; simp only [mem_Icc] at h1 h2; omega
  have h2sum : ∑ a ∈ Icc (n + 1) (p - 1), (jacobiSym (a : ℤ) p : ℂ) * zeta p ^ ((a : ℤ) * (2 * m)) =
      ∑ a ∈ Icc 1 n, (jacobiSym (a : ℤ) p : ℂ) *
        ((-1 : ℂ) ^ n * zeta p ^ (-(2 * (a : ℤ) * m))) := by
    refine sum_bij (fun a _ => p - a) (fun a ha => by rw [mem_Icc] at ha ⊢; omega)
      (fun a1 h1 a2 h2 h => by rw [mem_Icc] at h1 h2; omega)
      (fun r hr => ⟨p - r, by rw [mem_Icc] at hr ⊢; omega, by rw [mem_Icc] at hr; omega⟩)
      (fun a ha => ?_)
    rw [mem_Icc] at ha
    set r := p - a
    have har : (a : ℤ) = (p : ℤ) + (-1) * (r : ℤ) := by omega
    have hj : (jacobiSym (a : ℤ) p : ℂ) = (-1 : ℂ) ^ n * (jacobiSym (r : ℤ) p : ℂ) := by
      have : jacobiSym (a : ℤ) p = (-1 : ℤ) ^ n * jacobiSym (r : ℤ) p := by
        rw [har, jacobiSym_mod_add_p, jacobiSym.mul_left, jacobiSym_neg_one_prime hp hp2]
      exact_mod_cast this
    have hz : zeta p ^ ((a : ℤ) * (2 * m)) = zeta p ^ (-(2 * (r : ℤ) * m)) :=
      (zeta_zpow_eq_iff hp.pos _ _).mpr ⟨2 * m, by rw [har]; ring⟩
    rw [hj, hz]; ring
  rw [hunion, sum_union hdis, h2sum, ← sum_add_distrib] at hgs
  have hfin : ∑ a ∈ Icc 1 n,
      ((jacobiSym (a : ℤ) p : ℂ) * zeta p ^ ((a : ℤ) * (2 * m)) +
        (jacobiSym (a : ℤ) p : ℂ) * ((-1 : ℂ) ^ n * zeta p ^ (-(2 * (a : ℤ) * m)))) =
      ∑ r : Fin n, (jacobiSym ((r.val + 1 : ℕ) : ℤ) p : ℂ) *
        (zeta p ^ (2 * ((r.val + 1 : ℕ) : ℤ) * m) +
          (-1 : ℂ) ^ n * zeta p ^ (-(2 * ((r.val + 1 : ℕ) : ℤ) * m))) := by
    rw [Fin.sum_univ_eq_sum_range (fun k => (jacobiSym ((k + 1 : ℕ) : ℤ) p : ℂ) *
      (zeta p ^ (2 * ((k + 1 : ℕ) : ℤ) * m) +
        (-1 : ℂ) ^ n * zeta p ^ (-(2 * ((k + 1 : ℕ) : ℤ) * m))))]
    symm
    refine sum_bij (fun k _ => k + 1) (fun k hk => by rw [mem_range] at hk; rw [mem_Icc]; omega)
      (fun _ _ _ _ h => by omega)
      (fun a ha => ⟨a - 1, by rw [mem_Icc] at ha; rw [mem_range]; omega,
        by rw [mem_Icc] at ha; omega⟩)
      (fun k _ => by
        have e1 : 2 * ((k + 1 : ℕ) : ℤ) * m = ((k + 1 : ℕ) : ℤ) * (2 * m) := by ring
        rw [e1, mul_add])
  rw [hfin] at hgs
  change (jacobiSym m p : ℂ) = tau2⁻¹ * _
  rw [eq_comm, inv_mul_eq_iff_eq_mul₀ htau2_ne, mul_comm]
  exact hgs

/-- The core `(n + 1) x (n + 1)` Toeplitz Cauchy matrix `U` and Hankel block-Cauchy matrix `U^+`. -/
private noncomputable def uToep (p n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  let lam : ℂ := (-1 : ℂ) ^ n
  Matrix.of fun r s =>
    Fin.cases
      (Fin.cases 0 (fun s0 => lam * (xNode p n s0)⁻¹) s)
      (fun r0 => Fin.cases ((xNode p n r0)⁻¹)
        (fun s0 => ((xNode p n r0)⁻¹ + lam * (xNode p n s0)⁻¹) /
          (1 + lam * xNode p n r0 * xNode p n s0)) s)
      r

private noncomputable def uHank (p n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  let lam : ℂ := (-1 : ℂ) ^ n
  Matrix.of fun k l =>
    if k.val = 0 ∧ l.val = 0 then 0
    else (lam * (jacobiSym (l.val : ℤ) p : ℂ) * (cycNodes p n l - 1) -
          (jacobiSym (k.val : ℤ) p : ℂ) * (cycNodesBar p n k - 1)) /
         (cycNodesBar p n l - cycNodes p n k)

private lemma uToep_row_sub {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (r s : Fin ((p - 1) / 2)) :
    let n := (p - 1) / 2
    let lam : ℂ := (-1 : ℂ) ^ n
    uToep p n r.succ s.succ - (cycNodes p n r.succ)⁻¹ * uToep p n 0 s.succ =
      lam * (1 - (cycNodes p n r.succ)⁻¹) /
        (xNode p n s * (1 + lam * xNode p n r * xNode p n s)) := by
  intro n lam
  have hlam2 : lam ^ 2 = 1 := by dsimp [lam]; rw [← pow_mul, mul_comm, pow_mul]; simp
  have hxr := xNode_ne_zero hp hp2 r
  have hxs := xNode_ne_zero hp hp2 s
  have hden := one_add_lam_xNode_ne_zero hp hp2 r s
  have hsq := xNode_sq hp r
  simp only [uToep, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ]
  have hsq' : cycNodes p n r.succ = xNode p n r ^ 2 := hsq.symm
  rw [hsq']
  set xr : ℂ := xNode p n r
  set xs : ℂ := xNode p n s
  have hxr' : xr ≠ 0 := hxr
  have hxs' : xs ≠ 0 := hxs
  have hden' : 1 + lam * xr * xs ≠ 0 := hden
  change (xr⁻¹ + lam * xs⁻¹) / (1 + lam * xr * xs) - (xr ^ 2)⁻¹ * (lam * xs⁻¹) =
    lam * (1 - (xr ^ 2)⁻¹) / (xs * (1 + lam * xr * xs))
  rcases sq_eq_one_iff.mp hlam2 with hL1 | hL1
  · rw [hL1] at hden' ⊢; simp only [one_mul] at hden' ⊢
    field_simp [hxr', hxs', hden']; ring
  · rw [hL1] at hden' ⊢; simp only [neg_one_mul] at hden' ⊢
    have hden2 : 1 + -(xr * xs) ≠ 0 := by convert hden' using 1; ring
    field_simp [hxr', hxs', hden2]; ring

private lemma uHank_row_sub {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (k l : Fin ((p - 1) / 2)) :
    let n := (p - 1) / 2
    let lam : ℂ := (-1 : ℂ) ^ n
    uHank p n k.succ l.succ - (cycNodes p n k.succ)⁻¹ * uHank p n 0 l.succ =
      (cycNodesBar p n k.succ - 1) *
        (lam * (jacobiSym ((l.val + 1 : ℕ) : ℤ) p : ℂ) -
          (jacobiSym ((k.val + 1 : ℕ) : ℤ) p : ℂ)) /
        (cycNodesBar p n l.succ - cycNodes p n k.succ) := by
  intro n lam
  have hden : cycNodesBar p n l.succ - cycNodes p n k.succ ≠ 0 :=
    sub_ne_zero.mpr (cycNodes_ne_bar hp hp2 k.succ l)
  have hden0 : cycNodesBar p n l.succ - 1 ≠ 0 :=
    sub_ne_zero.mpr (by simpa [cycNodes] using cycNodes_ne_bar hp hp2 0 l)
  have hbar_k : cycNodesBar p n k.succ = (cycNodes p n k.succ)⁻¹ := by
    simp [cycNodesBar, cycNodes]
  have hbar_l : cycNodesBar p n l.succ = (cycNodes p n l.succ)⁻¹ := by
    simp [cycNodesBar, cycNodes]
  have hck : cycNodes p n k.succ ≠ 0 := zpow_ne_zero _ (zeta_ne_zero p)
  have hcl : cycNodes p n l.succ ≠ 0 := zpow_ne_zero _ (zeta_ne_zero p)
  have hc0 : cycNodes p n 0 = 1 := by simp [cycNodes]
  have hcb0 : cycNodesBar p n 0 = 1 := by simp [cycNodesBar]
  simp only [uHank, Matrix.of_apply, Fin.val_succ, Fin.val_zero, Nat.succ_ne_zero, and_false,
    ↓reduceIte, hc0, hcb0, sub_self, mul_zero, sub_zero, hbar_k, hbar_l]
  have hden' : (cycNodes p n l.succ)⁻¹ - cycNodes p n k.succ ≠ 0 := by rwa [← hbar_l]
  have hden0' : (cycNodes p n l.succ)⁻¹ - 1 ≠ 0 := by rwa [← hbar_l]
  have h1 : (cycNodes p n l.succ)⁻¹ - cycNodes p n k.succ =
      (1 - cycNodes p n l.succ * cycNodes p n k.succ) / cycNodes p n l.succ := by field_simp [hcl]
  have h2 : (cycNodes p n l.succ)⁻¹ - 1 = (1 - cycNodes p n l.succ) / cycNodes p n l.succ := by
    field_simp [hcl]
  have h3 : (cycNodes p n k.succ)⁻¹ - 1 = (1 - cycNodes p n k.succ) / cycNodes p n k.succ := by
    field_simp [hck]
  have hn1 : 1 - cycNodes p n l.succ * cycNodes p n k.succ ≠ 0 :=
    fun h => hden' (by rw [h1, h, zero_div])
  have hn2 : 1 - cycNodes p n l.succ ≠ 0 := fun h => hden0' (by rw [h2, h, zero_div])
  dsimp only [lam]; rw [h1, h2, h3]; field_simp [hn1, hn2, hck, hcl]; ring

/-- Unified Vsemirnov factorization `[(i - j) / p] = (τ_2 * ζ^(n*(n+1))) * V * D * U * D * V^T`
for ALL odd primes `p = 2*n + 1`. -/
private lemma toeplitz_factorization {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    let n := (p - 1) / 2
    let u := cycNodes p n
    let V := Matrix.vandermonde u
    let D := Matrix.diagonal (lagDiag u)
    let alpha1 : ℂ := (jacobiSym 2 p : ℂ) * tau p * zeta p ^ ((n : ℤ) * ((n : ℤ) + 1))
    (Matrix.of fun i j : Fin (n + 1) => (jacobiSym ((i : ℤ) - (j : ℤ)) p : ℂ)) =
      alpha1 • (V * D * uToep p n * (D * V.transpose)) := by
  intro n u V D alpha1
  have hu_inj := cycNodes_injective hp hp2
  set lam : ℂ := (-1 : ℂ) ^ n
  have hlam2 : lam ^ 2 = 1 := by dsimp [lam]; rw [← pow_mul, mul_comm, pow_mul]; simp
  set tau2 : ℂ := (jacobiSym 2 p : ℂ) * tau p
  have htau2_sq : tau2 ^ 2 = lam * (p : ℂ) := by
    dsimp only [tau2, lam]
    have hj2 : (jacobiSym 2 p : ℂ) ^ 2 = 1 := by
      exact_mod_cast jacobiSym_sq_one hp fun hd =>
        hp2 (le_antisymm (Nat.le_of_dvd (Nat.succ_pos 1) (Int.natCast_dvd_natCast.mp hd)) hp.two_le)
    rw [mul_pow, hj2, one_mul, tau_sq hp hp2]
  have htau2_ne : tau2 ≠ 0 := fun h => by
    rw [h, zero_pow two_ne_zero] at htau2_sq
    exact mul_ne_zero (pow_ne_zero n (by norm_num)) (Nat.cast_ne_zero.mpr hp.ne_zero) htau2_sq.symm
  have hinterp : ∀ (i : Fin (n + 1)) (m : Fin n),
      zeta p ^ (-(2 * ((m.val + 1 : ℕ) : ℤ) * (i.val : ℤ))) =
        ∑ r : Fin (n + 1), V i r * lagDiag u r *
          ((∏ t : Fin (n + 1), (cycNodesBar p n m.succ - u t)) /
            (cycNodesBar p n m.succ - u r)) := by
    intro i m
    have hpow : zeta p ^ (-(2 * ((m.val + 1 : ℕ) : ℤ) * (i.val : ℤ))) =
        (cycNodesBar p n m.succ) ^ i.val := by
      dsimp only [cycNodesBar, Fin.val_succ]
      rw [← zpow_natCast, ← zpow_mul]; congr 1
    rw [hpow, lagrange_interp_pow hu_inj (fun r => cycNodes_ne_bar hp hp2 r m) i]
    refine sum_congr rfl fun r _ => by
      rw [show u r ^ i.val = V i r from congr_fun (congr_fun (cycNodes_vsym p n) i) r]
  have hpos_pow : ∀ (i : Fin (n + 1)) (m : Fin n),
      zeta p ^ (2 * ((m.val + 1 : ℕ) : ℤ) * (i.val : ℤ)) =
        ∑ r : Fin (n + 1), V i r * lagDiag u r *
          (if r = m.succ then (lagDiag u m.succ)⁻¹ else 0) := by
    intro i m
    rw [sum_eq_single m.succ]
    · have hdm : lagDiag u m.succ ≠ 0 := lagDiag_ne_zero hu_inj m.succ
      have h1 : V i m.succ * lagDiag u m.succ * (lagDiag u m.succ)⁻¹ = V i m.succ := by
        rw [mul_assoc, mul_inv_cancel₀ hdm, mul_one]
      rw [if_pos rfl, h1]
      simp only [V, Matrix.vandermonde_apply, u, cycNodes, Fin.val_succ, ← zpow_natCast, ← zpow_mul]
      congr 1; ring
    · intro r _ hr; simp [hr]
    · simp
  ext i j
  have hj_flip : (jacobiSym ((i : ℤ) - (j : ℤ)) p : ℂ) =
      lam * (jacobiSym ((j : ℤ) - (i : ℤ)) p : ℂ) := by
    have : jacobiSym ((i : ℤ) - (j : ℤ)) p = (-1 : ℤ) ^ n * jacobiSym ((j : ℤ) - (i : ℤ)) p := by
      rw [show (i : ℤ) - (j : ℤ) = (-1) * ((j : ℤ) - (i : ℤ)) by ring, jacobiSym.mul_left,
        jacobiSym_neg_one_prime hp hp2]
    dsimp only [lam]; exact_mod_cast this
  rw [Matrix.of_apply, hj_flip, jacobiSym_half_gauss hp hp2 ((j : ℤ) - (i : ℤ))]
  let W : Fin (n + 1) → Fin (n + 1) → ℂ := fun r s =>
    lam * tau2⁻¹ *
      ((Fin.cases 0 (fun s0 => (jacobiSym ((s0.val + 1 : ℕ) : ℤ) p : ℂ) *
          ((∏ t : Fin (n + 1), (cycNodesBar p n s0.succ - u t)) * (lagDiag u s0.succ)⁻¹) /
          (cycNodesBar p n s0.succ - u r)) s) +
       lam * (Fin.cases 0 (fun r0 => (jacobiSym ((r0.val + 1 : ℕ) : ℤ) p : ℂ) *
          ((∏ t : Fin (n + 1), (cycNodesBar p n r0.succ - u t)) * (lagDiag u r0.succ)⁻¹) /
          (cycNodesBar p n r0.succ - u s)) r))
  have hW_eq : ∀ r s : Fin (n + 1), W r s = alpha1 * uToep p n r s := by
    intro r s
    have hcoeff : lam * tau2⁻¹ * (-lam * (p : ℂ) * zeta p ^ ((n : ℤ) * ((n : ℤ) + 1))) =
        -lam * alpha1 := by
      dsimp only [alpha1]
      apply mul_left_cancel₀ htau2_ne
      calc tau2 * (lam * tau2⁻¹ * (-lam * (p : ℂ) * zeta p ^ ((n : ℤ) * ((n : ℤ) + 1))))
          = -lam ^ 2 * (p : ℂ) * zeta p ^ ((n : ℤ) * ((n : ℤ) + 1)) := by
            field_simp [htau2_ne]
        _ = -lam * (lam * (p : ℂ)) * zeta p ^ ((n : ℤ) * ((n : ℤ) + 1)) := by
            rw [hlam2]; linear_combination (p : ℂ) * zeta p ^ ((n : ℤ) * ((n : ℤ) + 1)) * hlam2
        _ = tau2 * (-lam * (tau2 * zeta p ^ ((n : ℤ) * ((n : ℤ) + 1)))) := by
            rw [← htau2_sq]; ring
    have hterm_x : ∀ m : Fin n,
        (jacobiSym ((m.val + 1 : ℕ) : ℤ) p : ℂ) *
          (zeta p ^ (-((m.val + 1 : ℕ) : ℤ)) - zeta p ^ (-(3 * ((m.val + 1 : ℕ) : ℤ)))) =
        (xNode p n m)⁻¹ * (1 - (xNode p n m ^ 2)⁻¹) := by
      intro m
      have hnd : ¬ (p : ℤ) ∣ ((m.val + 1 : ℕ) : ℤ) := fun hd =>
        Nat.not_dvd_of_pos_of_lt (Nat.succ_pos m.val) (by have := m.isLt; omega)
          (Int.natCast_dvd_natCast.mp hd)
      have hj2 : (jacobiSym ((m.val + 1 : ℕ) : ℤ) p : ℂ) ^ 2 = 1 := by
        exact_mod_cast jacobiSym_sq_one hp hnd
      have hji : ((jacobiSym ((m.val + 1 : ℕ) : ℤ) p : ℂ))⁻¹ =
          (jacobiSym ((m.val + 1 : ℕ) : ℤ) p : ℂ) := by
        have hne : (jacobiSym ((m.val + 1 : ℕ) : ℤ) p : ℂ) ≠ 0 := fun h => by
          rw [h] at hj2; norm_num at hj2
        field_simp [hne]; exact hj2.symm
      rw [xNode_sq hp m]
      dsimp only [xNode, cycNodes, Fin.val_succ]
      rw [mul_inv, hji, ← zpow_neg, ← zpow_neg]; symm
      have e1 : -((m.val + 1 : ℕ) : ℤ) + -(2 * ((m.val + 1 : ℕ) : ℤ)) =
          -(3 * ((m.val + 1 : ℕ) : ℤ)) := by ring
      rw [mul_sub, mul_one, mul_assoc, ← zpow_add₀ (zeta_ne_zero p), e1, ← mul_sub]
    have hbar_x : ∀ m : Fin n, cycNodesBar p n m.succ = (xNode p n m ^ 2)⁻¹ := by
      intro m; rw [xNode_sq hp m]; simp [cycNodesBar, cycNodes]
    dsimp only [W, uToep, Matrix.of_apply]
    refine Fin.cases ?_ (fun r0 => ?_) r <;> refine Fin.cases ?_ (fun s0 => ?_) s
    · simp
    · simp only [Fin.cases_zero, Fin.cases_succ, mul_zero, add_zero]
      rw [prod_bar_sub_nodes_div_dL hp hp2 s0, hbar_x s0,
        show u 0 = 1 by simp [u, cycNodes]]
      have hxs := xNode_ne_zero hp hp2 s0
      have hd0 : (xNode p n s0 ^ 2)⁻¹ - 1 ≠ 0 := by
        rw [← hbar_x s0]
        exact sub_ne_zero.mpr (by simpa [cycNodes] using cycNodes_ne_bar hp hp2 0 s0)
      calc lam * tau2⁻¹ *
              ((jacobiSym ((s0.val + 1 : ℕ) : ℤ) p : ℂ) *
                (-lam * (p : ℂ) * zeta p ^ ((n : ℤ) * ((n : ℤ) + 1)) *
                  (zeta p ^ (-((s0.val + 1 : ℕ) : ℤ)) -
                    zeta p ^ (-(3 * ((s0.val + 1 : ℕ) : ℤ))))) /
                ((xNode p n s0 ^ 2)⁻¹ - 1))
          = (lam * tau2⁻¹ * (-lam * (p : ℂ) * zeta p ^ ((n : ℤ) * ((n : ℤ) + 1)))) *
              ((xNode p n s0)⁻¹ * (1 - (xNode p n s0 ^ 2)⁻¹) / ((xNode p n s0 ^ 2)⁻¹ - 1)) := by
            rw [← hterm_x s0]; ring
        _ = alpha1 * (lam * (xNode p n s0)⁻¹) := by
            rw [hcoeff]; field_simp [hd0, hxs]; simp only [div_eq_mul_inv]; ring
    · simp only [Fin.cases_zero, Fin.cases_succ, zero_add]
      rw [prod_bar_sub_nodes_div_dL hp hp2 r0, hbar_x r0, show u 0 = 1 by simp [u, cycNodes]]
      have hxr := xNode_ne_zero hp hp2 r0
      have hd0 : (xNode p n r0 ^ 2)⁻¹ - 1 ≠ 0 := by
        rw [← hbar_x r0]
        exact sub_ne_zero.mpr (by simpa [cycNodes] using cycNodes_ne_bar hp hp2 0 r0)
      calc lam * tau2⁻¹ *
              (lam * ((jacobiSym ((r0.val + 1 : ℕ) : ℤ) p : ℂ) *
                (-lam * (p : ℂ) * zeta p ^ ((n : ℤ) * ((n : ℤ) + 1)) *
                  (zeta p ^ (-((r0.val + 1 : ℕ) : ℤ)) -
                    zeta p ^ (-(3 * ((r0.val + 1 : ℕ) : ℤ))))) /
                ((xNode p n r0 ^ 2)⁻¹ - 1)))
          = lam * (lam * tau2⁻¹ * (-lam * (p : ℂ) * zeta p ^ ((n : ℤ) * ((n : ℤ) + 1)))) *
              ((xNode p n r0)⁻¹ * (1 - (xNode p n r0 ^ 2)⁻¹) / ((xNode p n r0 ^ 2)⁻¹ - 1)) := by
            rw [← hterm_x r0]; ring
        _ = alpha1 * (xNode p n r0)⁻¹ := by
            rw [hcoeff]
            rcases sq_eq_one_iff.mp hlam2 with hL1 | hL1 <;>
              (dsimp only [lam] at hL1 ⊢; rw [hL1]; field_simp [hd0, hxr]; ring)
    · simp only [Fin.cases_succ]
      rw [prod_bar_sub_nodes_div_dL hp hp2 s0, prod_bar_sub_nodes_div_dL hp hp2 r0,
        hbar_x s0, hbar_x r0]
      have hur : u r0.succ = xNode p n r0 ^ 2 := (xNode_sq hp r0).symm
      have hus : u s0.succ = xNode p n s0 ^ 2 := (xNode_sq hp s0).symm
      rw [hur, hus]
      set xr := xNode p n r0; set xs := xNode p n s0
      have hxr := xNode_ne_zero hp hp2 r0; have hxs := xNode_ne_zero hp hp2 s0
      have hds : (xs ^ 2)⁻¹ - xr ^ 2 ≠ 0 := by
        rw [← hbar_x s0, ← hur]; exact sub_ne_zero.mpr (cycNodes_ne_bar hp hp2 r0.succ s0)
      have hdr : (xr ^ 2)⁻¹ - xs ^ 2 ≠ 0 := by
        rw [← hbar_x r0, ← hus]; exact sub_ne_zero.mpr (cycNodes_ne_bar hp hp2 s0.succ r0)
      have hdp := one_add_lam_xNode_ne_zero hp hp2 r0 s0
      calc lam * tau2⁻¹ *
              ((jacobiSym ((s0.val + 1 : ℕ) : ℤ) p : ℂ) *
                  (-lam * (p : ℂ) * zeta p ^ ((n : ℤ) * ((n : ℤ) + 1)) *
                    (zeta p ^ (-((s0.val + 1 : ℕ) : ℤ)) -
                      zeta p ^ (-(3 * ((s0.val + 1 : ℕ) : ℤ))))) /
                  ((xs ^ 2)⁻¹ - xr ^ 2) +
                lam * ((jacobiSym ((r0.val + 1 : ℕ) : ℤ) p : ℂ) *
                  (-lam * (p : ℂ) * zeta p ^ ((n : ℤ) * ((n : ℤ) + 1)) *
                    (zeta p ^ (-((r0.val + 1 : ℕ) : ℤ)) -
                      zeta p ^ (-(3 * ((r0.val + 1 : ℕ) : ℤ))))) /
                  ((xr ^ 2)⁻¹ - xs ^ 2)))
          = (-lam * alpha1) *
              (xs⁻¹ * (1 - (xs ^ 2)⁻¹) / ((xs ^ 2)⁻¹ - xr ^ 2) +
                lam * (xr⁻¹ * (1 - (xr ^ 2)⁻¹) / ((xr ^ 2)⁻¹ - xs ^ 2))) := by
            rw [← hcoeff, ← hterm_x s0, ← hterm_x r0]; ring
        _ = alpha1 * ((xr⁻¹ + lam * xs⁻¹) / (1 + lam * xr * xs)) := by
            have hxr' : xr ≠ 0 := hxr; have hxs' : xs ≠ 0 := hxs
            have hn1 : 1 - xr ^ 2 * xs ^ 2 ≠ 0 := fun h => hds (by
              have e1 : xs ^ 2 * ((xs ^ 2)⁻¹ - xr ^ 2) = 1 - xr ^ 2 * xs ^ 2 := by
                rw [mul_sub, mul_inv_cancel₀ (pow_ne_zero 2 hxs')]; ring
              exact (mul_eq_zero.mp (e1.trans h)).resolve_left (pow_ne_zero 2 hxs'))
            have h1 : xs⁻¹ * (1 - (xs ^ 2)⁻¹) / ((xs ^ 2)⁻¹ - xr ^ 2) =
                (xs ^ 2 - 1) / (xs * (1 - xr ^ 2 * xs ^ 2)) := by
              rw [div_eq_div_iff hds (mul_ne_zero hxs' hn1)]; field_simp [hxs']
            have h2 : xr⁻¹ * (1 - (xr ^ 2)⁻¹) / ((xr ^ 2)⁻¹ - xs ^ 2) =
                (xr ^ 2 - 1) / (xr * (1 - xr ^ 2 * xs ^ 2)) := by
              rw [div_eq_div_iff hdr (mul_ne_zero hxr' hn1)]; field_simp [hxr']
            have hdp' : 1 + (-1 : ℂ) ^ n * xr * xs ≠ 0 := hdp
            rw [h1, h2]; dsimp only [lam] at hlam2 ⊢
            rcases sq_eq_one_iff.mp hlam2 with hL1 | hL1
            · rw [hL1] at hdp' ⊢
              have hd1 : 1 + xs * xr ≠ 0 := by convert hdp' using 1; ring
              have hn1' : 1 - xs ^ 2 * xr ^ 2 ≠ 0 := by convert hn1 using 1; ring
              simp only [one_mul]; field_simp [hxr', hxs', hn1, hn1', hd1]; ring
            · rw [hL1] at hdp' ⊢
              have hd1 : 1 + -(xs * xr) ≠ 0 := by convert hdp' using 1; ring
              have hn1' : 1 - xs ^ 2 * xr ^ 2 ≠ 0 := by convert hn1 using 1; ring
              field_simp [hxr', hxs', hn1, hn1', hd1]; ring
  have hrhs : (alpha1 • (V * D * uToep p n * (D * V.transpose))) i j =
      ∑ r : Fin (n + 1), ∑ s : Fin (n + 1), V i r * lagDiag u r * W r s *
        (lagDiag u s * V j s) := by
    have hVD : V * D = Matrix.of fun a b => V a b * lagDiag u b := by
      ext a b; simp [D, Matrix.mul_diagonal]
    have hDV : D * V.transpose = Matrix.of fun a b => lagDiag u a * V b a := by
      ext a b; simp [D, Matrix.diagonal_mul]
    rw [hVD, hDV, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, mul_sum]
    simp_rw [Matrix.mul_apply, Matrix.of_apply, sum_mul, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun r _ => sum_congr rfl fun s _ => by rw [hW_eq r s]; ring
  rw [hrhs]
  calc lam * (tau2⁻¹ * ∑ m : Fin n,
          (jacobiSym ((m.val + 1 : ℕ) : ℤ) p : ℂ) *
            (zeta p ^ (2 * ((m.val + 1 : ℕ) : ℤ) * ((j : ℤ) - (i : ℤ))) +
              lam * zeta p ^ (-(2 * ((m.val + 1 : ℕ) : ℤ) * ((j : ℤ) - (i : ℤ))))))
      = lam * tau2⁻¹ *
          ((∑ m : Fin n, (jacobiSym ((m.val + 1 : ℕ) : ℤ) p : ℂ) *
              zeta p ^ (-(2 * ((m.val + 1 : ℕ) : ℤ) * (i.val : ℤ))) *
              (V j m.succ)) +
           lam * (∑ m : Fin n, (jacobiSym ((m.val + 1 : ℕ) : ℤ) p : ℂ) *
              (V i m.succ) *
              zeta p ^ (-(2 * ((m.val + 1 : ℕ) : ℤ) * (j.val : ℤ))))) := by
        simp_rw [mul_add]; rw [← mul_assoc, sum_add_distrib]
        have hs1 : ∑ m : Fin n, (jacobiSym ((m.val + 1 : ℕ) : ℤ) p : ℂ) *
            zeta p ^ (2 * ((m.val + 1 : ℕ) : ℤ) * ((j : ℤ) - (i : ℤ))) =
            ∑ m : Fin n, (jacobiSym ((m.val + 1 : ℕ) : ℤ) p : ℂ) *
              zeta p ^ (-(2 * ((m.val + 1 : ℕ) : ℤ) * (i.val : ℤ))) * V j m.succ := by
          refine sum_congr rfl fun m _ => ?_
          simp only [V, Matrix.vandermonde_apply, u, cycNodes, Fin.val_succ, ← zpow_natCast,
            ← zpow_mul, mul_assoc, ← zpow_add₀ (zeta_ne_zero p)]
          congr 1; congr 1; ring
        have hs2 : ∑ m : Fin n, (jacobiSym ((m.val + 1 : ℕ) : ℤ) p : ℂ) *
            (lam * zeta p ^ (-(2 * ((m.val + 1 : ℕ) : ℤ) * ((j : ℤ) - (i : ℤ))))) =
            lam * ∑ m : Fin n, (jacobiSym ((m.val + 1 : ℕ) : ℤ) p : ℂ) *
              V i m.succ * zeta p ^ (-(2 * ((m.val + 1 : ℕ) : ℤ) * (j.val : ℤ))) := by
          rw [mul_sum]
          refine sum_congr rfl fun m _ => ?_
          simp only [V, Matrix.vandermonde_apply, u, cycNodes, Fin.val_succ, ← zpow_natCast,
            ← zpow_mul]
          rw [show (jacobiSym ((m.val + 1 : ℕ) : ℤ) p : ℂ) *
              (lam * zeta p ^ (-(2 * ((m.val + 1 : ℕ) : ℤ) * ((j : ℤ) - (i : ℤ))))) =
              lam * (jacobiSym ((m.val + 1 : ℕ) : ℤ) p : ℂ) *
                zeta p ^ (-(2 * ((m.val + 1 : ℕ) : ℤ) * ((j : ℤ) - (i : ℤ)))) by ring,
            mul_assoc (jacobiSym ((m.val + 1 : ℕ) : ℤ) p : ℂ),
            ← zpow_add₀ (zeta_ne_zero p), ← mul_assoc lam]
          congr 1; congr 1; ring
        rw [hs1, hs2, mul_add]
    _ = ∑ r : Fin (n + 1), ∑ s : Fin (n + 1),
          V i r * lagDiag u r * W r s * (lagDiag u s * V j s) := by
        dsimp only [W]
        simp_rw [hinterp i, hinterp j]
        have hpart1 : ∑ m : Fin n, (jacobiSym ((m.val + 1 : ℕ) : ℤ) p : ℂ) *
            (∑ r : Fin (n + 1), V i r * lagDiag u r *
              ((∏ t : Fin (n + 1), (cycNodesBar p n m.succ - u t)) /
                (cycNodesBar p n m.succ - u r))) * V j m.succ =
            ∑ r : Fin (n + 1), ∑ s : Fin (n + 1), V i r * lagDiag u r *
              (Fin.cases 0 (fun s0 => (jacobiSym ((s0.val + 1 : ℕ) : ℤ) p : ℂ) *
                ((∏ t : Fin (n + 1), (cycNodesBar p n s0.succ - u t)) * (lagDiag u s0.succ)⁻¹) /
                (cycNodesBar p n s0.succ - u r)) s) * (lagDiag u s * V j s) := by
          conv_rhs => arg 2; ext r; rw [Fin.sum_univ_succ]; simp only [Fin.cases_zero,
            Fin.cases_succ, mul_zero, zero_mul, zero_add]
          rw [sum_comm]
          refine sum_congr rfl fun m _ => ?_
          rw [mul_sum, sum_mul]
          refine sum_congr rfl fun r _ => ?_
          have hdi : (lagDiag u m.succ)⁻¹ * lagDiag u m.succ = 1 :=
            inv_mul_cancel₀ (lagDiag_ne_zero hu_inj m.succ)
          calc (jacobiSym ((m.val + 1 : ℕ) : ℤ) p : ℂ) *
                  (V i r * lagDiag u r *
                    ((∏ t, (cycNodesBar p n m.succ - u t)) / (cycNodesBar p n m.succ - u r))) *
                  V j m.succ
              = ((lagDiag u m.succ)⁻¹ * lagDiag u m.succ) *
                  ((jacobiSym ((m.val + 1 : ℕ) : ℤ) p : ℂ) * V i r * lagDiag u r *
                    ((∏ t, (cycNodesBar p n m.succ - u t)) / (cycNodesBar p n m.succ - u r)) *
                    V j m.succ) := by rw [hdi, one_mul]; ring
            _ = _ := by ring
        have hpart2 : ∑ m : Fin n, (jacobiSym ((m.val + 1 : ℕ) : ℤ) p : ℂ) * V i m.succ *
            (∑ s : Fin (n + 1), V j s * lagDiag u s *
              ((∏ t : Fin (n + 1), (cycNodesBar p n m.succ - u t)) /
                (cycNodesBar p n m.succ - u s))) =
            ∑ r : Fin (n + 1), ∑ s : Fin (n + 1), V i r * lagDiag u r *
              (Fin.cases 0 (fun r0 => (jacobiSym ((r0.val + 1 : ℕ) : ℤ) p : ℂ) *
                ((∏ t : Fin (n + 1), (cycNodesBar p n r0.succ - u t)) * (lagDiag u r0.succ)⁻¹) /
                (cycNodesBar p n r0.succ - u s)) r) * (lagDiag u s * V j s) := by
          rw [Fin.sum_univ_succ]
          simp only [Fin.cases_zero, Fin.cases_succ, mul_zero, zero_mul, sum_const_zero, zero_add]
          refine sum_congr rfl fun m _ => ?_
          rw [mul_sum]
          refine sum_congr rfl fun s _ => ?_
          have hdi : lagDiag u m.succ * (lagDiag u m.succ)⁻¹ = 1 :=
            mul_inv_cancel₀ (lagDiag_ne_zero hu_inj m.succ)
          calc (jacobiSym ((m.val + 1 : ℕ) : ℤ) p : ℂ) * V i m.succ *
                  (V j s * lagDiag u s *
                    ((∏ t, (cycNodesBar p n m.succ - u t)) / (cycNodesBar p n m.succ - u s)))
              = (lagDiag u m.succ * (lagDiag u m.succ)⁻¹) *
                  ((jacobiSym ((m.val + 1 : ℕ) : ℤ) p : ℂ) * V i m.succ * V j s * lagDiag u s *
                    ((∏ t, (cycNodesBar p n m.succ - u t)) / (cycNodesBar p n m.succ - u s))) := by
                rw [hdi, one_mul]; ring
            _ = _ := by ring
        rw [hpart1, hpart2, mul_add, mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun r _ => ?_
        rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun s _ => by ring

/-- Unified Hankel factorization `[(i + j) / p] = (-λ * τ_2) * V * D_L * U^+ * (D_R * V_bar^T)`
for ALL odd primes `p = 2*n + 1`. -/
private lemma hankel_factorization {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    let n := (p - 1) / 2
    let u := cycNodes p n
    let ub := cycNodesBar p n
    let V := Matrix.vandermonde u
    let Vb := Matrix.vandermonde ub
    let DL := Matrix.diagonal (lagDiag u)
    let DR := Matrix.diagonal (lagDiag ub)
    let beta : ℂ := -((-1 : ℂ) ^ n) * (jacobiSym 2 p : ℂ) * tau p
    (Matrix.of fun i j : Fin (n + 1) => (jacobiSym ((i : ℤ) + (j : ℤ)) p : ℂ)) =
      beta • (V * DL * uHank p n * (DR * Vb.transpose)) := by
  intro n u ub V Vb DL DR beta
  have hu_inj := cycNodes_injective hp hp2
  have hub_inj := cycNodesBar_injective hp hp2
  set lam : ℂ := (-1 : ℂ) ^ n
  have hlam2 : lam ^ 2 = 1 := by dsimp [lam]; rw [← pow_mul, mul_comm, pow_mul]; simp
  set tau2 : ℂ := (jacobiSym 2 p : ℂ) * tau p
  have htau2_sq : tau2 ^ 2 = lam * (p : ℂ) := by
    dsimp only [tau2, lam]
    have hj2 : (jacobiSym 2 p : ℂ) ^ 2 = 1 := by
      exact_mod_cast jacobiSym_sq_one hp fun hd =>
        hp2 (le_antisymm (Nat.le_of_dvd (Nat.succ_pos 1) (Int.natCast_dvd_natCast.mp hd)) hp.two_le)
    rw [mul_pow, hj2, one_mul, tau_sq hp hp2]
  have htau2_ne : tau2 ≠ 0 := fun h => by
    rw [h, zero_pow two_ne_zero] at htau2_sq
    exact mul_ne_zero (pow_ne_zero n (by norm_num)) (Nat.cast_ne_zero.mpr hp.ne_zero) htau2_sq.symm
  have hbeta_eq : tau2⁻¹ * (-(p : ℂ)) = beta := by
    dsimp only [beta]
    apply mul_left_cancel₀ htau2_ne
    calc tau2 * (tau2⁻¹ * -(p : ℂ)) = -(lam ^ 2) * (p : ℂ) := by
          rw [hlam2]; field_simp [htau2_ne]
      _ = -lam * (lam * (p : ℂ)) := by ring
      _ = tau2 * (-lam * (jacobiSym 2 p : ℂ) * tau p) := by rw [← htau2_sq]; dsimp [tau2]; ring
  have hprod_pos : ∀ m : Fin n,
      (∏ t : Fin (n + 1), (u m.succ - ub t)) * (lagDiag u m.succ)⁻¹ =
        -(p : ℂ) * (ub m.succ - 1) := by
    intro m
    have hconj_z : ∀ a : ℤ, starRingEnd ℂ (zeta p ^ a) = zeta p ^ (-a) := by
      intro a
      rw [zeta, ← Complex.exp_int_mul, ← Complex.exp_int_mul, ← Complex.exp_conj]
      congr 1; simp [div_eq_mul_inv, map_ofNat]
    have hc_u : ∀ t : Fin (n + 1), starRingEnd ℂ (cycNodes p n t) = cycNodesBar p n t :=
      fun t => hconj_z _
    have hc_ub : ∀ t : Fin (n + 1), starRingEnd ℂ (cycNodesBar p n t) = cycNodes p n t :=
      fun t => by simpa [cycNodes, cycNodesBar] using hconj_z (-(2 * (t.val : ℤ)))
    have hc_dR : starRingEnd ℂ ((lagDiag (cycNodesBar p n) m.succ)⁻¹) =
        (lagDiag (cycNodes p n) m.succ)⁻¹ := by
      simp [lagDiag, map_prod, hc_ub]
    have h1 : starRingEnd ℂ (zeta p ^ (2 * ((m.val + 1 : ℕ) : ℤ))) = ub m.succ := by
      simpa [ub, cycNodesBar] using hconj_z (2 * ((m.val + 1 : ℕ) : ℤ))
    have h0 : (∏ t : Fin (n + 1), (cycNodesBar p n m.succ - cycNodes p n t)) *
        (lagDiag (cycNodesBar p n) m.succ)⁻¹ =
        -(p : ℂ) * (zeta p ^ (2 * ((m.val + 1 : ℕ) : ℤ)) - 1) :=
      prod_bar_sub_nodes_div_dR hp hp2 m
    have h' := congr_arg (starRingEnd ℂ) h0
    simp only [map_mul, map_prod, map_sub, map_neg, map_natCast, map_one,
      hc_u, hc_ub, hc_dR, h1] at h'
    exact h'
  have hinterpL : ∀ (i : Fin (n + 1)) (m : Fin n),
      zeta p ^ (-(2 * ((m.val + 1 : ℕ) : ℤ) * (i.val : ℤ))) =
        ∑ k : Fin (n + 1), V i k * lagDiag u k *
          ((∏ t : Fin (n + 1), (ub m.succ - u t)) / (ub m.succ - u k)) := by
    intro i m
    have hpow : zeta p ^ (-(2 * ((m.val + 1 : ℕ) : ℤ) * (i.val : ℤ))) = (ub m.succ) ^ i.val := by
      dsimp only [ub, cycNodesBar, Fin.val_succ]; rw [← zpow_natCast, ← zpow_mul]; congr 1
    rw [hpow, lagrange_interp_pow hu_inj (fun k => cycNodes_ne_bar hp hp2 k m) i]
    refine sum_congr rfl fun k _ => by
      rw [show u k ^ i.val = V i k from congr_fun (congr_fun (cycNodes_vsym p n) i) k]
  have hinterpR : ∀ (j : Fin (n + 1)) (m : Fin n),
      zeta p ^ (2 * ((m.val + 1 : ℕ) : ℤ) * (j.val : ℤ)) =
        ∑ l : Fin (n + 1), Vb j l * lagDiag ub l *
          ((∏ t : Fin (n + 1), (u m.succ - ub t)) / (u m.succ - ub l)) := by
    intro j m
    have hpow : zeta p ^ (2 * ((m.val + 1 : ℕ) : ℤ) * (j.val : ℤ)) = (u m.succ) ^ j.val := by
      dsimp only [u, cycNodes, Fin.val_succ]; rw [← zpow_natCast, ← zpow_mul]
    have hne : ∀ l : Fin (n + 1), u m.succ ≠ ub l := by
      intro l; refine Fin.cases ?_ (fun l0 h => cycNodes_ne_bar hp hp2 m.succ l0 h.symm) l
      intro h; have h0 : ub 0 = u 0 := by simp [u, ub, cycNodes, cycNodesBar]
      exact Fin.succ_ne_zero m (hu_inj (h.trans h0))
    rw [hpow, lagrange_interp_pow hub_inj hne j]
    refine sum_congr rfl fun l _ => by
      rw [show ub l ^ j.val = Vb j l from congr_fun (congr_fun (cycNodesBar_vsym p n) j) l]
  have hj0 : jacobiSym (0 : ℤ) p = 0 := (jacobiSym_prime_eq_zero_iff hp 0).mpr (dvd_zero _)
  ext i j
  rw [Matrix.of_apply, jacobiSym_half_gauss hp hp2 ((i : ℤ) + (j : ℤ))]
  calc tau2⁻¹ * ∑ m : Fin n, (jacobiSym ((m.val + 1 : ℕ) : ℤ) p : ℂ) *
          (zeta p ^ (2 * ((m.val + 1 : ℕ) : ℤ) * ((i : ℤ) + (j : ℤ))) +
            lam * zeta p ^ (-(2 * ((m.val + 1 : ℕ) : ℤ) * ((i : ℤ) + (j : ℤ)))))
      = tau2⁻¹ *
          ((∑ m : Fin n, (jacobiSym ((m.val + 1 : ℕ) : ℤ) p : ℂ) * V i m.succ *
              zeta p ^ (2 * ((m.val + 1 : ℕ) : ℤ) * (j.val : ℤ))) +
           lam * (∑ m : Fin n, (jacobiSym ((m.val + 1 : ℕ) : ℤ) p : ℂ) *
              zeta p ^ (-(2 * ((m.val + 1 : ℕ) : ℤ) * (i.val : ℤ))) * Vb j m.succ)) := by
        congr 1
        simp_rw [mul_add]; rw [sum_add_distrib]; congr 1
        · refine sum_congr rfl fun m _ => ?_
          simp only [V, Matrix.vandermonde_apply, u, cycNodes, Fin.val_succ, ← zpow_natCast,
            ← zpow_mul, mul_assoc, ← zpow_add₀ (zeta_ne_zero p)]
          congr 1; congr 1; ring
        · rw [mul_sum]
          refine sum_congr rfl fun m _ => ?_
          simp only [Vb, Matrix.vandermonde_apply, ub, cycNodesBar, Fin.val_succ, ← zpow_natCast,
            ← zpow_mul]
          have h1 : zeta p ^ (-(2 * ((m.val + 1 : ℕ) : ℤ) * (i : ℤ) +
              2 * ((m.val + 1 : ℕ) : ℤ) * (j : ℤ))) =
              zeta p ^ (-(2 * ((m.val + 1 : ℕ) : ℤ) * (i : ℤ))) *
                zeta p ^ (-(2 * (j : ℤ)) * ((m.val + 1 : ℕ) : ℤ)) := by
            rw [← zpow_add₀ (zeta_ne_zero p)]; congr 1; ring
          rw [h1]; ring
    _ = ∑ k : Fin (n + 1), ∑ l : Fin (n + 1),
          V i k * lagDiag u k * (beta * uHank p n k l) * (lagDiag ub l * Vb j l) := by
        simp_rw [hinterpR j, hinterpL i]
        have hp1 : ∑ m : Fin n, (jacobiSym ((m.val + 1 : ℕ) : ℤ) p : ℂ) * V i m.succ *
            (∑ l : Fin (n + 1), Vb j l * lagDiag ub l *
              ((∏ t : Fin (n + 1), (u m.succ - ub t)) / (u m.succ - ub l))) =
            ∑ k : Fin (n + 1), ∑ l : Fin (n + 1), V i k * lagDiag u k *
              (if k.val = 0 ∧ l.val = 0 then 0
               else (-(p : ℂ)) * (-(jacobiSym (k.val : ℤ) p : ℂ) * (ub k - 1)) / (ub l - u k)) *
              (lagDiag ub l * Vb j l) := by
          conv_rhs => rw [Fin.sum_univ_succ]
          have hk0 : ∑ l : Fin (n + 1), V i 0 * lagDiag u 0 *
              (if (0 : Fin (n + 1)).val = 0 ∧ l.val = 0 then (0 : ℂ)
               else (-(p : ℂ)) * (-(jacobiSym ((0 : Fin (n + 1)).val : ℤ) p : ℂ) * (ub 0 - 1)) /
                 (ub l - u 0)) * (lagDiag ub l * Vb j l) = 0 := by
            refine sum_eq_zero fun l _ => by split_ifs <;> simp [hj0]
          rw [hk0, zero_add]
          refine sum_congr rfl fun m _ => ?_
          rw [mul_sum]
          refine sum_congr rfl fun l _ => ?_
          simp only [Fin.val_succ, Nat.succ_ne_zero, false_and, ↓reduceIte]
          have hdm := lagDiag_ne_zero hu_inj m.succ
          have hsub : u m.succ - ub l ≠ 0 := by
            refine Fin.cases ?_
              (fun l0 => sub_ne_zero.mpr fun h => cycNodes_ne_bar hp hp2 m.succ l0 h.symm) l
            refine sub_ne_zero.mpr fun h => Fin.succ_ne_zero m (hu_inj (h.trans ?_))
            simp [ub, cycNodes, cycNodesBar]
          have hsub' : ub l - u m.succ ≠ 0 := fun h => hsub (by linear_combination -h)
          have hpr := hprod_pos m
          calc (jacobiSym ((m.val + 1 : ℕ) : ℤ) p : ℂ) * V i m.succ *
                  (Vb j l * lagDiag ub l * ((∏ t : Fin (n + 1), (u m.succ - ub t)) /
                    (u m.succ - ub l)))
              = V i m.succ * lagDiag u m.succ *
                  ((jacobiSym ((m.val + 1 : ℕ) : ℤ) p : ℂ) *
                    ((∏ t : Fin (n + 1), (u m.succ - ub t)) * (lagDiag u m.succ)⁻¹) /
                    (u m.succ - ub l)) * (lagDiag ub l * Vb j l) := by
                have hdi : lagDiag u m.succ * (lagDiag u m.succ)⁻¹ = 1 := mul_inv_cancel₀ hdm
                calc (jacobiSym ((m.val + 1 : ℕ) : ℤ) p : ℂ) * V i m.succ *
                        (Vb j l * lagDiag ub l * ((∏ t, (u m.succ - ub t)) / (u m.succ - ub l)))
                    = (lagDiag u m.succ * (lagDiag u m.succ)⁻¹) *
                        ((jacobiSym ((m.val + 1 : ℕ) : ℤ) p : ℂ) * V i m.succ *
                          (Vb j l * lagDiag ub l *
                            ((∏ t, (u m.succ - ub t)) / (u m.succ - ub l)))) :=
                      by rw [hdi, one_mul]
                  _ = _ := by ring
            _ = _ := by rw [hpr]; congr 2; field_simp [hsub, hsub']; ring
        have hp2' : ∑ m : Fin n, (jacobiSym ((m.val + 1 : ℕ) : ℤ) p : ℂ) *
            (∑ k : Fin (n + 1), V i k * lagDiag u k *
              ((∏ t : Fin (n + 1), (ub m.succ - u t)) / (ub m.succ - u k))) * Vb j m.succ =
            ∑ k : Fin (n + 1), ∑ l : Fin (n + 1), V i k * lagDiag u k *
              (if k.val = 0 ∧ l.val = 0 then 0
               else (-(p : ℂ)) * ((jacobiSym (l.val : ℤ) p : ℂ) * (u l - 1)) / (ub l - u k)) *
              (lagDiag ub l * Vb j l) := by
          conv_rhs => arg 2; ext k; rw [Fin.sum_univ_succ]
          have hl0 : ∀ k : Fin (n + 1), V i k * lagDiag u k *
              (if k.val = 0 ∧ (0 : Fin (n + 1)).val = 0 then (0 : ℂ)
               else (-(p : ℂ)) * ((jacobiSym ((0 : Fin (n + 1)).val : ℤ) p : ℂ) * (u 0 - 1)) /
                 (ub 0 - u k)) * (lagDiag ub 0 * Vb j 0) = 0 :=
            fun k => by split_ifs <;> simp [hj0]
          simp_rw [hl0, zero_add]
          rw [sum_comm]
          refine sum_congr rfl fun m _ => ?_
          rw [mul_sum, sum_mul]
          refine sum_congr rfl fun k _ => ?_
          simp only [Fin.val_succ, Nat.succ_ne_zero, and_false, ↓reduceIte]
          have hdm := lagDiag_ne_zero hub_inj m.succ
          have hpr := prod_bar_sub_nodes_div_dR hp hp2 m
          calc (jacobiSym ((m.val + 1 : ℕ) : ℤ) p : ℂ) *
                  (V i k * lagDiag u k * ((∏ t : Fin (n + 1), (ub m.succ - u t)) /
                    (ub m.succ - u k))) * Vb j m.succ
              = V i k * lagDiag u k *
                  ((jacobiSym ((m.val + 1 : ℕ) : ℤ) p : ℂ) *
                    ((∏ t : Fin (n + 1), (ub m.succ - u t)) * (lagDiag ub m.succ)⁻¹) /
                    (ub m.succ - u k)) * (lagDiag ub m.succ * Vb j m.succ) := by
                have hdi : (lagDiag ub m.succ)⁻¹ * lagDiag ub m.succ = 1 := inv_mul_cancel₀ hdm
                calc (jacobiSym ((m.val + 1 : ℕ) : ℤ) p : ℂ) *
                        (V i k * lagDiag u k * ((∏ t, (ub m.succ - u t)) / (ub m.succ - u k))) *
                        Vb j m.succ
                    = ((lagDiag ub m.succ)⁻¹ * lagDiag ub m.succ) *
                        ((jacobiSym ((m.val + 1 : ℕ) : ℤ) p : ℂ) *
                          (V i k * lagDiag u k * ((∏ t, (ub m.succ - u t)) / (ub m.succ - u k))) *
                          Vb j m.succ) := by rw [hdi, one_mul]
                  _ = _ := by ring
            _ = _ := by dsimp only [u, ub]; rw [hpr]; simp only [div_eq_mul_inv]; ring
        rw [hp1, hp2', mul_add, mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun k _ => ?_
        rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun l _ => ?_
        dsimp only [uHank, Matrix.of_apply]
        split_ifs with h0
        · simp
        · rw [← hbeta_eq]; ring
    _ = (beta • (V * DL * uHank p n * (DR * Vb.transpose))) i j := by
        have hVD : V * DL = Matrix.of fun a b => V a b * lagDiag u b := by
          ext a b; simp [DL, Matrix.mul_diagonal]
        have hDV : DR * Vb.transpose = Matrix.of fun a b => lagDiag ub a * Vb b a := by
          ext a b; simp [DR, Matrix.diagonal_mul]
        rw [hVD, hDV, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, mul_sum]
        simp_rw [Matrix.mul_apply, Matrix.of_apply, sum_mul, mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => by ring

/-- Unified first-row-ones determinant reduction: if `M 0 j = 1` and `M i j = (V * D * W * R) i j`
for `i ≠ 0` (where `R = D_R * V_R^T` with `u_R 0 = 1`), then
`M.det = (V * D).det * R.det * ((-1)^n * (∏ u_k) / lagDiag u_R 0)`
times `det [W_{i+1, j+1} - u_{i+1}⁻¹ * W_{0, j+1}]`.
-/
private lemma det_firstRowOnes_factor {n : ℕ} {u uR : Fin (n + 1) → ℂ}
    (hu : Function.Injective u) (huR : Function.Injective uR)
    (hsL : (Matrix.vandermonde u).transpose = Matrix.vandermonde u)
    (hsR : (Matrix.vandermonde uR).transpose = Matrix.vandermonde uR)
    (hu0 : ∀ k, u k ≠ 0) (hu_zero : u 0 = 1)
    (W M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (hM0 : ∀ j, M 0 j = 1)
    (hMi : ∀ (i : Fin n) (j : Fin (n + 1)),
      M i.succ j = (Matrix.vandermonde u * Matrix.diagonal (lagDiag u) * W *
        (Matrix.diagonal (lagDiag uR) * (Matrix.vandermonde uR).transpose)) i.succ j) :
    M.det = (Matrix.vandermonde u * Matrix.diagonal (lagDiag u)).det *
      (Matrix.diagonal (lagDiag uR) * (Matrix.vandermonde uR).transpose).det *
      ((-1 : ℂ) ^ n * (∏ k : Fin (n + 1), u k) * (lagDiag uR 0)⁻¹) *
      (Matrix.of fun i j : Fin n => W i.succ j.succ - (u i.succ)⁻¹ * W 0 j.succ).det := by
  set L := Matrix.vandermonde u * Matrix.diagonal (lagDiag u)
  set R := Matrix.diagonal (lagDiag uR) * (Matrix.vandermonde uR).transpose
  set Linv := (lagInvMat u).transpose
  set Rinv := lagInvMat uR
  have hLL : Linv * L = 1 := mul_eq_one_comm_matrix (vandermonde_diag_mul_lagInvMat hu hsL)
  have hRR : R * Rinv = 1 := lagInvMat_mul_vandermonde_diag huR hsR
  set K := Linv * M * Rinv
  have hM_LKR : M = L * K * R := by
    dsimp only [K]
    calc M = (L * Linv) * M * (Rinv * R) := by
          rw [vandermonde_diag_mul_lagInvMat hu hsL, mul_eq_one_comm_matrix hRR, one_mul, mul_one]
      _ = L * (Linv * M * Rinv) * R := by simp only [Matrix.mul_assoc]
  set c : ℂ := (-1 : ℂ) ^ n * ∏ k : Fin (n + 1), u k
  have hc_ne : c ≠ 0 := mul_ne_zero (pow_ne_zero n (by norm_num))
    (prod_ne_zero_iff.mpr fun k _ => hu0 k)
  set N := M - L * W * R
  have hN_sub : ∀ (i : Fin n) (j : Fin (n + 1)), N i.succ j = 0 := fun i j => by
    simp [N, hMi i j]
  have hK_sub : ∀ k l : Fin (n + 1),
      K k l = W k l + c * (u k)⁻¹ * (N * Rinv) 0 l := by
    intro k l
    have hKW : K - W = Linv * N * Rinv := by
      dsimp only [K, N]
      rw [Matrix.mul_sub, Matrix.sub_mul]
      have h1 : Linv * (L * W * R) * Rinv = (Linv * L) * W * (R * Rinv) := by
        simp only [Matrix.mul_assoc]
      rw [h1, hLL, hRR, one_mul, mul_one]
    have hval := congr_fun (congr_fun hKW k) l
    rw [Matrix.sub_apply, Matrix.mul_assoc, Matrix.mul_apply, Fin.sum_univ_succ] at hval
    have hrest : ∑ i : Fin n, Linv k i.succ * (N * Rinv) i.succ l = 0 :=
      sum_eq_zero fun i _ => by simp [Matrix.mul_apply, hN_sub i]
    rw [hrest, add_zero] at hval
    have hLinv0 : Linv k 0 = c * (u k)⁻¹ := lagInvMat_zero hu0 k
    rw [hLinv0] at hval
    linear_combination hval
  have hrow0 : ∀ l : Fin (n + 1),
      ∑ k : Fin (n + 1), lagDiag u k * K k l =
        if l = 0 then (lagDiag uR 0)⁻¹ else 0 := by
    intro l
    have hLK : (L * K) 0 l = (M * Rinv) 0 l := by
      dsimp only [K]
      rw [← Matrix.mul_assoc L, ← Matrix.mul_assoc L,
        vandermonde_diag_mul_lagInvMat hu hsL, one_mul]
    have hL0 : (L * K) 0 l = ∑ k : Fin (n + 1), lagDiag u k * K k l := by
      have hL_eq : L = Matrix.of fun a b => u a ^ b.val * lagDiag u b := by
        ext a b; simp [L, Matrix.mul_diagonal, Matrix.vandermonde_apply]
      simp [hL_eq, Matrix.mul_apply, hu_zero]
    have hMR0 : (M * Rinv) 0 l = if l = 0 then (lagDiag uR 0)⁻¹ else 0 := by
      have hR0 : ∀ j : Fin (n + 1), R 0 j = lagDiag uR 0 := fun j => by
        simp [R, Matrix.diagonal_mul, Matrix.vandermonde_apply]
      have h1 := congr_fun (congr_fun hRR 0) l
      rw [Matrix.mul_apply, Matrix.one_apply] at h1
      simp_rw [hR0, ← mul_sum] at h1
      have hM_sum : (M * Rinv) 0 l = ∑ j : Fin (n + 1), Rinv j l := by
        simp [Matrix.mul_apply, hM0]
      rw [hM_sum]
      have hdR0 := lagDiag_ne_zero huR 0
      by_cases hl0 : l = 0
      · subst hl0; rw [if_pos rfl] at h1 ⊢
        exact mul_left_cancel₀ hdR0 (h1.trans (mul_inv_cancel₀ hdR0).symm)
      · rw [if_neg (Ne.symm hl0)] at h1; rw [if_neg hl0]
        exact (mul_eq_zero.mp h1).resolve_left hdR0
    exact hL0.symm.trans (hLK.trans hMR0)
  have hsum_du : ∑ k : Fin (n + 1), lagDiag u k * (u k)⁻¹ = c⁻¹ := by
    have h1 := congr_fun (congr_fun (vandermonde_diag_mul_lagInvMat hu hsL) 0) 0
    rw [Matrix.mul_apply] at h1
    simp only [Matrix.mul_diagonal, Matrix.vandermonde_apply, hu_zero, one_pow, one_mul,
      Matrix.transpose_apply, lagInvMat_zero hu0, Matrix.one_apply, ↓reduceIte] at h1
    have h1' : c * ∑ k : Fin (n + 1), lagDiag u k * (u k)⁻¹ = 1 := by
      rw [mul_sum]; convert h1 using 2 with k _; dsimp [c]; ring
    exact mul_left_cancel₀ hc_ne (h1'.trans (mul_inv_cancel₀ hc_ne).symm)
  let E1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := Matrix.of fun r k =>
    if r = k then 1 else if k = 0 then -(u r)⁻¹ else 0
  have hE1_det : E1.det = 1 := by
    refine (Matrix.det_of_isLowerTriangular E1 fun r k (hrk : r < k) => ?_).trans (by simp [E1])
    simp [E1, hrk.ne, (lt_of_le_of_lt (Fin.zero_le r) hrk).ne']
  let E2 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := Matrix.of fun r k =>
    if r = 0 then (if k = 0 then c⁻¹ else lagDiag u k)
    else if r = k then 1 else 0
  have hE2_det : E2.det = c⁻¹ := by
    refine (Matrix.det_of_isUpperTriangular (M := E2) fun r k (hkr : k < r) => ?_).trans ?_
    · have hr0 : r ≠ 0 := (lt_of_le_of_lt (Fin.zero_le k) hkr).ne'
      simp [E2, hr0, hkr.ne']
    · rw [Fin.prod_univ_succ]; simp [E2, Fin.succ_ne_zero]
  have hprod_row0 : ∀ l : Fin (n + 1), (E2 * (E1 * K)) 0 l =
      if l = 0 then (lagDiag uR 0)⁻¹ else 0 := by
    intro l
    rw [← hrow0 l, Matrix.mul_apply, Fin.sum_univ_succ]
    simp only [E2, Matrix.of_apply, ↓reduceIte, Fin.succ_ne_zero]
    have hE1_0 : (E1 * K) 0 l = K 0 l := by
      rw [Matrix.mul_apply, sum_eq_single 0] <;> simp +contextual [E1, Ne.symm]
    have hE1_s : ∀ i : Fin n, (E1 * K) i.succ l = K i.succ l - (u i.succ)⁻¹ * K 0 l := by
      intro i
      rw [Matrix.mul_apply, Fin.sum_univ_succ]
      simp only [E1, Matrix.of_apply, Fin.succ_ne_zero, ↓reduceIte, Fin.succ_inj]
      rw [sum_eq_single i]
      · simp; ring
      · intro m _ hm; simp [hm.symm]
      · simp
    rw [hE1_0, sum_congr rfl fun i _ => by rw [hE1_s i]]
    have hdu : c⁻¹ - ∑ i : Fin n, lagDiag u i.succ * (u i.succ)⁻¹ = lagDiag u 0 := by
      rw [← hsum_du, Fin.sum_univ_succ, hu_zero, inv_one, mul_one]; ring
    simp_rw [mul_sub, sum_sub_distrib, ← mul_assoc, ← sum_mul]
    conv_rhs => rw [Fin.sum_univ_succ]
    rw [← hdu]; ring
  have hprod_sub : (E2 * (E1 * K)).submatrix Fin.succ Fin.succ =
      Matrix.of fun i j : Fin n => W i.succ j.succ - (u i.succ)⁻¹ * W 0 j.succ := by
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.of_apply]
    have he2 : (E2 * (E1 * K)) i.succ j.succ = (E1 * K) i.succ j.succ := by
      rw [Matrix.mul_apply, sum_eq_single i.succ]
      · simp [E2, Fin.succ_ne_zero]
      · intro k _ hk; simp [E2, Fin.succ_ne_zero, hk.symm]
      · simp
    rw [he2, Matrix.mul_apply, Fin.sum_univ_succ]
    simp only [E1, Matrix.of_apply, Fin.succ_ne_zero, ↓reduceIte, Fin.succ_inj]
    rw [sum_eq_single i]
    · simp only [↓reduceIte, one_mul, hK_sub, hu_zero, inv_one, mul_one]; ring
    · intro k _ hk; simp [hk.symm]
    · simp
  have hE2E1K : (E2 * (E1 * K)).det = (lagDiag uR 0)⁻¹ *
      (Matrix.of fun i j : Fin n => W i.succ j.succ - (u i.succ)⁻¹ * W 0 j.succ).det := by
    rw [Matrix.det_succ_row_zero, sum_eq_single 0]
    · simp [hprod_row0 0, Fin.succAbove_zero, hprod_sub]
    · intro l _ hl0; simp [hprod_row0 l, hl0]
    · simp
  have hK_det : K.det = c * (lagDiag uR 0)⁻¹ *
      (Matrix.of fun i j : Fin n => W i.succ j.succ - (u i.succ)⁻¹ * W 0 j.succ).det := by
    rw [Matrix.det_mul, Matrix.det_mul, hE2_det, hE1_det, one_mul] at hE2E1K
    apply mul_left_cancel₀ (inv_ne_zero hc_ne)
    rw [hE2E1K, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hc_ne, one_mul]
  rw [hM_LKR, Matrix.det_mul, Matrix.det_mul, hK_det]
  dsimp only [c]; ring

/-- Exact closed form of `det M_p` (Wang and Wu, 2025): `det M_p = deltaP p` for prime `p > 3`. -/
private lemma mpMat_det_eq {p : ℕ} (hp : p.Prime) (hgt : 3 < p) :
    (mpMat p ((p - 1) / 2)).det = deltaP p := by
  set n := (p - 1) / 2
  have hp2 : p ≠ 2 := by omega
  have hpn : p = 2 * n + 1 := by rcases hp.odd_of_ne_two hp2 with ⟨k, rfl⟩; omega
  set π1 : ℂ := 1 - zeta p
  have hpi_ne : π1 ≠ 0 := by
    dsimp only [π1]
    rw [sub_ne_zero, ne_comm, ← zpow_one (zeta p), ne_eq, zeta_zpow_eq_one_iff hp.pos]
    exact fun hd => hp.not_dvd_one (Int.natCast_dvd_natCast.mp hd)
  set u := cycNodes p n
  set lam : ℂ := (-1 : ℂ) ^ n
  have hlam2 : lam ^ 2 = 1 := by dsimp [lam]; rw [← pow_mul, mul_comm, pow_mul]; simp
  set alpha1 : ℂ := (jacobiSym 2 p : ℂ) * tau p * zeta p ^ ((n : ℤ) * ((n : ℤ) + 1))
  have hu_inj := cycNodes_injective hp hp2
  have hcop : IsCoprime (p : ℤ) 2 :=
    Nat.isCoprime_iff_coprime.mpr (hp.coprime_iff_not_dvd.mpr fun hd =>
      hp2 (le_antisymm (Nat.le_of_dvd (Nat.succ_pos 1) hd) hp.two_le))
  set MC : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := (mpMat p n).map Int.cast
  have hMC_det : MC.det = ((mpMat p n).det : ℂ) := by
    simpa [MC] using ((Int.castRingHom ℂ).map_det (mpMat p n)).symm
  have hfac := det_firstRowOnes_factor hu_inj hu_inj (cycNodes_vsym p n) (cycNodes_vsym p n)
    (fun _ => zpow_ne_zero _ (zeta_ne_zero p)) (by simp [cycNodes])
    (alpha1 • uToep p n) MC
    (fun j => by simp [MC, mpMat])
    (fun i j => by
      have htf := congr_fun (congr_fun (toeplitz_factorization hp hp2) i.succ) j
      simp only [MC, mpMat, Matrix.map_apply, Matrix.of_apply, Fin.val_succ, Nat.succ_ne_zero,
        ↓reduceIte, Matrix.mul_smul, Matrix.smul_mul] at htf ⊢
      exact htf)
  have hVD_unit : IsCycUnit
      ((Matrix.vandermonde u * Matrix.diagonal (lagDiag u)).det * π1 ^ (n * (n + 1) / 2)) := by
    have hV_unit : IsCycUnit ((Matrix.vandermonde u).det / π1 ^ (n * (n + 1) / 2)) := by
      rw [Matrix.det_vandermonde]
      have hsum_c : ∑ i : Fin (n + 1), (Ioi i).card = n * (n + 1) / 2 := by
        simp only [Fin.card_Ioi]
        clear hfac hMC_det MC alpha1 hlam2 lam u hpi_ne π1 hpn hp2 hgt hp hcop hu_inj
        induction n with
        | zero => simp
        | succ r ihr =>
          rw [Fin.sum_univ_succ]; simp only [Fin.val_zero, tsub_zero, add_tsub_cancel_right,
            Fin.val_succ, Nat.succ_sub_succ_eq_sub]
          simp only [add_tsub_cancel_right] at ihr; rw [ihr]
          have h1 : 2 * (r * (r + 1) / 2) = r * (r + 1) := by
            rw [mul_comm r]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self (r + 1)).two_dvd
          have h2 : 2 * ((r + 1) * (r + 2) / 2) = (r + 1) * (r + 2) := by
            rw [mul_comm (r + 1)]
            exact Nat.mul_div_cancel' (Nat.even_mul_pred_self (r + 2)).two_dvd
          exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2) (by rw [mul_add, h1, h2]; ring)
      rw [← hsum_c, ← Finset.prod_pow_eq_pow_sum, ← prod_div_distrib]
      refine IsCycUnit.prod _ fun i _ => ?_
      have hc : π1 ^ (Ioi i).card = ∏ _j ∈ Ioi i, π1 := by simp
      rw [hc, ← prod_div_distrib]
      refine IsCycUnit.prod _ fun j hj => ?_
      refine isCycUnit_zeta_sub_div hp fun hd => ?_
      have hij : i < j := mem_Ioi.mp hj
      exact hij.ne' (hu_inj ((zeta_zpow_eq_iff hp.pos _ _).mpr hd))
    have hD_eq : (Matrix.diagonal (lagDiag u)).det =
        (-1 : ℂ) ^ (n * (n + 1) / 2) * ((Matrix.vandermonde u).det ^ 2)⁻¹ := by
      rw [Matrix.det_diagonal, Matrix.det_vandermonde, sq]
      simp only [lagDiag, prod_inv_distrib]
      have hsplit : ∏ k : Fin (n + 1), ∏ j ∈ univ.erase k, (u k - u j) =
          (∏ k : Fin (n + 1), ∏ j ∈ Ioi k, (u k - u j)) *
            (∏ k : Fin (n + 1), ∏ j ∈ Iio k, (u k - u j)) := by
        rw [← prod_mul_distrib]
        refine prod_congr rfl fun k _ => ?_
        have heq : univ.erase k = Ioi k ∪ Iio k := by
          ext j; simp only [mem_erase, mem_univ, and_true, mem_union, mem_Ioi, mem_Iio]
          exact ne_iff_lt_or_gt.trans or_comm
        have hdis : Disjoint (Ioi k) (Iio k) := by
          rw [disjoint_left]; intro j h1 h2; exact not_lt_of_gt (mem_Ioi.mp h1) (mem_Iio.mp h2)
        rw [heq, prod_union hdis]
      have hflip1 : ∏ k : Fin (n + 1), ∏ j ∈ Ioi k, (u k - u j) =
          (-1 : ℂ) ^ (n * (n + 1) / 2) * ∏ k : Fin (n + 1), ∏ j ∈ Ioi k, (u j - u k) := by
        have hsum_c : ∑ i : Fin (n + 1), (Ioi i).card = n * (n + 1) / 2 := by
          have : ∀ m : ℕ, ∑ i : Fin (m + 1), (m - i.val) = m * (m + 1) / 2 := fun m => by
            induction m with
            | zero => simp
            | succ r ihr =>
              rw [Fin.sum_univ_succ]
              simp only [Fin.val_zero, tsub_zero, Fin.val_succ, Nat.succ_sub_succ_eq_sub, ihr]
              have h1 : 2 * (r * (r + 1) / 2) = r * (r + 1) := by
                rw [mul_comm r]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self (r + 1)).two_dvd
              have h2 : 2 * ((r + 1) * (r + 2) / 2) = (r + 1) * (r + 2) := by
                rw [mul_comm (r + 1)]
                exact Nat.mul_div_cancel' (Nat.even_mul_pred_self (r + 2)).two_dvd
              exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2) (by rw [mul_add, h1, h2]; ring)
          simpa [Fin.card_Ioi] using this n
        rw [← hsum_c, ← Finset.prod_pow_eq_pow_sum, ← prod_mul_distrib]
        refine prod_congr rfl fun k _ => ?_
        have hc : (-1 : ℂ) ^ (Ioi k).card = ∏ _j ∈ Ioi k, (-1 : ℂ) := by simp
        rw [hc, ← prod_mul_distrib]
        exact prod_congr rfl fun j _ => by ring
      have hflip2 : ∏ k : Fin (n + 1), ∏ j ∈ Iio k, (u k - u j) =
          ∏ j : Fin (n + 1), ∏ k ∈ Ioi j, (u k - u j) := by
        rw [prod_sigma', prod_sigma']
        refine prod_bij (fun s _ => ⟨s.2, s.1⟩)
          (fun s hs => by
            simp only [mem_sigma, mem_univ, mem_Iio, mem_Ioi, true_and] at hs ⊢; exact hs)
          (fun s1 _ s2 _ h => by
            rcases s1 with ⟨a1, b1⟩; rcases s2 with ⟨a2, b2⟩
            cases h; rfl)
          (fun t ht => ⟨⟨t.2, t.1⟩,
            by simp only [mem_sigma, mem_univ, mem_Iio, mem_Ioi, true_and] at ht ⊢; exact ht, rfl⟩)
          (fun _ _ => rfl)
      have hpm : ((-1 : ℂ) ^ (n * (n + 1) / 2))⁻¹ = (-1 : ℂ) ^ (n * (n + 1) / 2) := by
        rw [← inv_pow]; simp
      rw [hsplit, hflip1, hflip2, mul_assoc, mul_inv, hpm]
    have hV_ne : (Matrix.vandermonde u).det ≠ 0 := fun h => hV_unit.1 (by simp [h])
    have heq : (Matrix.vandermonde u * Matrix.diagonal (lagDiag u)).det * π1 ^ (n * (n + 1) / 2) =
        (-1 : ℂ) ^ (n * (n + 1) / 2) * ((Matrix.vandermonde u).det / π1 ^ (n * (n + 1) / 2))⁻¹ := by
      rw [Matrix.det_mul, hD_eq, sq, inv_div]; field_simp [hV_ne]
    rw [heq]
    exact (IsCycUnit.neg_one.pow _).mul hV_unit.inv
  have hd0_unit : IsCycUnit ((lagDiag u 0)⁻¹ / π1 ^ n) := by
    dsimp only [lagDiag]; rw [inv_inv]
    have her : (univ : Finset (Fin (n + 1))).erase 0 =
        univ.map ⟨Fin.succ, fun _ _ => Fin.succ_inj.mp⟩ := by
      ext k; simp only [mem_erase, mem_univ, and_true, Finset.mem_map]
      exact ⟨fun h => ⟨k.pred h, trivial, Fin.succ_pred k h⟩,
        fun ⟨i, _, hi⟩ => hi ▸ Fin.succ_ne_zero i⟩
    have hc : π1 ^ n = ∏ _i : Fin n, π1 := by simp
    rw [her, prod_map, hc, ← prod_div_distrib]
    refine IsCycUnit.prod _ fun i _ => ?_
    rw [show u 0 = 1 by simp [u, cycNodes]]; dsimp only [u, cycNodes, Fin.val_succ]
    refine isCycUnit_one_sub_zeta_div hp fun hd => ?_
    exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos i.val) (by have := i.isLt; omega)
      (Int.natCast_dvd_natCast.mp (hcop.dvd_of_dvd_mul_left hd))
  have halpha_unit : IsCycUnit (alpha1 / π1 ^ n) := by
    dsimp only [alpha1]
    have hj2 : IsCycUnit (jacobiSym 2 p : ℂ) := by
      have h2nd : ¬ (p : ℤ) ∣ (2 : ℤ) := fun hd =>
        hp2 (le_antisymm (Nat.le_of_dvd (Nat.succ_pos 1) (Int.natCast_dvd_natCast.mp hd)) hp.two_le)
      rcases jacobiSym_eq_one_or_neg_one hp h2nd with h | h <;> rw [h]
      · simpa using IsCycUnit.one
      · simpa using IsCycUnit.neg_one
    rw [show (jacobiSym 2 p : ℂ) * tau p * zeta p ^ ((n : ℤ) * ((n : ℤ) + 1)) / π1 ^ n =
      (jacobiSym 2 p : ℂ) * (tau p / π1 ^ n) * zeta p ^ ((n : ℤ) * ((n : ℤ) + 1)) by ring]
    exact (hj2.mul (isCycUnit_tau_div hp hp2)).mul (isCycUnit_zeta_zpow hp.pos _)
  have hsub_unit : IsCycUnit
      ((Matrix.of fun i j : Fin n =>
        (alpha1 • uToep p n) i.succ j.succ - (u i.succ)⁻¹ * (alpha1 • uToep p n) 0 j.succ).det /
        π1 ^ n ^ 2) := by
    set x := xNode p n
    have hmat : (Matrix.of fun i j : Fin n =>
        (alpha1 • uToep p n) i.succ j.succ - (u i.succ)⁻¹ * (alpha1 • uToep p n) 0 j.succ) =
        alpha1 • (Matrix.diagonal (fun i : Fin n => lam * (1 - (u i.succ)⁻¹) * (x i)⁻¹) *
          (Matrix.of fun i j : Fin n => ((x i)⁻¹ - (-lam * x j))⁻¹) *
          Matrix.diagonal (fun j : Fin n => (x j)⁻¹)) := by
      ext i j
      rw [Matrix.of_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.smul_apply,
        smul_eq_mul, smul_eq_mul, smul_eq_mul,
        show alpha1 * uToep p n i.succ j.succ - (u i.succ)⁻¹ * (alpha1 * uToep p n 0 j.succ) =
          alpha1 * (uToep p n i.succ j.succ - (u i.succ)⁻¹ * uToep p n 0 j.succ) by ring,
        uToep_row_sub hp hp2 i j,
        Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.of_apply]
      congr 1
      have hxi : x i ≠ 0 := xNode_ne_zero hp hp2 i
      have hxj : x j ≠ 0 := xNode_ne_zero hp hp2 j
      have hd : 1 + lam * x i * x j ≠ 0 := one_add_lam_xNode_ne_zero hp hp2 i j
      have hd' : (x i)⁻¹ - -lam * x j ≠ 0 := fun h0 => hd (by
        have h1 : x i * ((x i)⁻¹ - -lam * x j) = 1 + lam * x i * x j := by
          rw [mul_sub, mul_inv_cancel₀ hxi]; ring
        rw [h0, mul_zero] at h1; exact h1.symm)
      have hxi' : xNode p n i ≠ 0 := hxi; have hxj' : xNode p n j ≠ 0 := hxj
      have hd1 : 1 + (-1 : ℂ) ^ n * xNode p n i * xNode p n j ≠ 0 := hd
      have hd2 : (xNode p n i)⁻¹ - -(-1 : ℂ) ^ n * xNode p n j ≠ 0 := hd'
      set lm : ℂ := (-1 : ℂ) ^ n; set xi : ℂ := xNode p n i; set xj : ℂ := xNode p n j
      set ui : ℂ := cycNodes p n i.succ
      have hfac_d : 1 + lm * xi * xj = xi * (xi⁻¹ - -lm * xj) := by
        rw [mul_sub, mul_inv_cancel₀ hxi']; ring
      change lm * (1 - ui⁻¹) / (xj * (1 + lm * xi * xj)) =
        lm * (1 - ui⁻¹) * xi⁻¹ * (xi⁻¹ - -lm * xj)⁻¹ * xj⁻¹
      rw [hfac_d, div_eq_mul_inv, mul_inv, mul_inv]; ring
    have hcauchy_ne : ∀ i j : Fin n, (x i)⁻¹ ≠ -lam * x j := fun i j h => by
      apply one_add_lam_xNode_ne_zero hp hp2 i j
      have : x i * (x i)⁻¹ = x i * (-lam * x j) := by rw [h]
      rw [mul_inv_cancel₀ (xNode_ne_zero hp hp2 i)] at this
      linear_combination this
    rw [hmat, Matrix.det_smul, Fintype.card_fin, Matrix.det_mul, Matrix.det_mul,
      Matrix.det_diagonal, Matrix.det_diagonal, det_cauchy n (fun i => (x i)⁻¹)
        (fun j => -lam * x j) hcauchy_ne]
    have hx_unit : ∀ i : Fin n, IsCycUnit (x i) := fun i => by
      dsimp only [x, xNode]
      have hnd : ¬ (p : ℤ) ∣ ((i.val + 1 : ℕ) : ℤ) := fun hd =>
        Nat.not_dvd_of_pos_of_lt (Nat.succ_pos i.val) (by have := i.isLt; omega)
          (Int.natCast_dvd_natCast.mp hd)
      have hj : IsCycUnit (jacobiSym ((i.val + 1 : ℕ) : ℤ) p : ℂ) := by
        rcases jacobiSym_eq_one_or_neg_one hp hnd with h | h <;> rw [h]
        · simpa using IsCycUnit.one
        · simpa using IsCycUnit.neg_one
      exact hj.mul (isCycUnit_zeta_zpow hp.pos _)
    have h1u_unit : IsCycUnit ((∏ i : Fin n, (1 - (u i.succ)⁻¹)) / π1 ^ n) := by
      have hc : π1 ^ n = ∏ _i : Fin n, π1 := by simp
      rw [hc, ← prod_div_distrib]
      refine IsCycUnit.prod _ fun i _ => ?_
      simp only [u, cycNodes, Fin.val_succ, ← zpow_neg]
      refine isCycUnit_one_sub_zeta_div hp fun hd => ?_
      exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos i.val) (by have := i.isLt; omega)
        (Int.natCast_dvd_natCast.mp (hcop.dvd_of_dvd_mul_left (dvd_neg.mp hd)))
    let chi : Fin n → ℤ := fun i => jacobiSym ((i.val + 1 : ℕ) : ℤ) p
    have hchi_pm : ∀ i : Fin n, chi i = 1 ∨ chi i = -1 := fun i =>
      jacobiSym_eq_one_or_neg_one hp fun hd =>
        Nat.not_dvd_of_pos_of_lt (Nat.succ_pos i.val) (by have := i.isLt; omega)
          (Int.natCast_dvd_natCast.mp hd)
    have hnum_fac : ∀ (i j : Fin n), i < j →
        IsCycUnit (((((x j)⁻¹ - (x i)⁻¹) * (-lam * x i - -lam * x j))) /
          π1 ^ (if chi i = chi j then 2 else 0)) := by
      intro i j hij
      have hijv : i.val < j.val := hij
      have hnd_sub : ¬ (p : ℤ) ∣ ((j.val + 1 : ℕ) : ℤ) - ((i.val + 1 : ℕ) : ℤ) := fun hd =>
        Nat.not_dvd_of_pos_of_lt (show 0 < j.val - i.val by omega) (by have := j.isLt; omega)
          (Int.natCast_dvd_natCast.mp (show (p : ℤ) ∣ ((j.val - i.val : ℕ) : ℤ) by
            rwa [Nat.cast_sub hijv.le, show ((j.val : ℤ) - i.val) =
              ((j.val + 1 : ℕ) : ℤ) - ((i.val + 1 : ℕ) : ℤ) by push_cast; ring]))
      have hnd_nsub : ¬ (p : ℤ) ∣ -((j.val + 1 : ℕ) : ℤ) - -((i.val + 1 : ℕ) : ℤ) := fun hd =>
        hnd_sub (by
          have h1 := hd.neg_right; rwa [show -(-((j.val + 1 : ℕ) : ℤ) - -((i.val + 1 : ℕ) : ℤ)) =
          ((j.val + 1 : ℕ) : ℤ) - ((i.val + 1 : ℕ) : ℤ) by ring] at h1)
      have hx_inv : ∀ k : Fin n, (x k)⁻¹ = (chi k : ℂ) * zeta p ^ (-((k.val + 1 : ℕ) : ℤ)) := by
        intro k; have hk : chi k = 1 ∨ chi k = -1 := hchi_pm k
        dsimp only [x, xNode]; change ((chi k : ℂ) * _)⁻¹ = _
        rw [mul_inv, ← zpow_neg]; rcases hk with h | h <;> (rw [h]; simp)
      by_cases hcc : chi i = chi j
      · rw [if_pos hcc, sq]
        have hu1 : IsCycUnit (((x j)⁻¹ - (x i)⁻¹) / π1) := by
          rw [hx_inv j, hx_inv i, ← hcc, ← mul_sub, mul_div_assoc]
          have hc1 : IsCycUnit (chi i : ℂ) := by
            rcases hchi_pm i with h | h <;> simp [h, IsCycUnit.one, IsCycUnit.neg_one]
          exact hc1.mul (isCycUnit_zeta_sub_div hp hnd_nsub)
        have hu2 : IsCycUnit ((-lam * x i - -lam * x j) / π1) := by
          dsimp only [x, xNode]
          change IsCycUnit ((-lam * ((chi i : ℂ) * _) - -lam * ((chi j : ℂ) * _)) / π1)
          rw [← hcc, show -lam * ((chi i : ℂ) * zeta p ^ ((i.val + 1 : ℕ) : ℤ)) -
              -lam * ((chi i : ℂ) * zeta p ^ ((j.val + 1 : ℕ) : ℤ)) =
              lam * (chi i : ℂ) * (zeta p ^ ((j.val + 1 : ℕ) : ℤ) -
                zeta p ^ ((i.val + 1 : ℕ) : ℤ)) by ring, mul_div_assoc]
          have hc1 : IsCycUnit (lam * (chi i : ℂ)) := by
            refine (IsCycUnit.neg_one.pow n).mul ?_
            rcases hchi_pm i with h | h <;> simp [h, IsCycUnit.one, IsCycUnit.neg_one]
          exact hc1.mul (isCycUnit_zeta_sub_div hp hnd_sub)
        rw [show ((x j)⁻¹ - (x i)⁻¹) * (-lam * x i - -lam * x j) / (π1 * π1) =
          ((-lam * x i - -lam * x j) / π1) * (((x j)⁻¹ - (x i)⁻¹) / π1) by ring_nf]
        exact hu2.mul hu1
      · rw [if_neg hcc, pow_zero, div_one]
        have hneg_c : (chi j : ℂ) = -(chi i : ℂ) := by
          rcases hchi_pm i with h1 | h1 <;> rcases hchi_pm j with h2 | h2 <;>
            simp_all
        have hu1 : IsCycUnit ((x j)⁻¹ - (x i)⁻¹) := by
          rw [hx_inv j, hx_inv i, hneg_c,
            show -(chi i : ℂ) * zeta p ^ (-((j.val + 1 : ℕ) : ℤ)) -
                (chi i : ℂ) * zeta p ^ (-((i.val + 1 : ℕ) : ℤ)) =
              -(chi i : ℂ) * (zeta p ^ (-((j.val + 1 : ℕ) : ℤ)) +
                zeta p ^ (-((i.val + 1 : ℕ) : ℤ))) by ring]
          have hc1 : IsCycUnit (-(chi i : ℂ)) := by
            rcases hchi_pm i with h | h <;> simp [h, IsCycUnit.one, IsCycUnit.neg_one]
          exact hc1.mul (isCycUnit_zeta_add hp hp2 hnd_nsub)
        have hu2 : IsCycUnit (-lam * x i - -lam * x j) := by
          dsimp only [x, xNode]
          change IsCycUnit (-lam * ((chi i : ℂ) * _) - -lam * ((chi j : ℂ) * _))
          rw [hneg_c, show -lam * ((chi i : ℂ) * zeta p ^ ((i.val + 1 : ℕ) : ℤ)) -
              -lam * (-(chi i : ℂ) * zeta p ^ ((j.val + 1 : ℕ) : ℤ)) =
              -lam * (chi i : ℂ) * (zeta p ^ ((j.val + 1 : ℕ) : ℤ) +
                zeta p ^ ((i.val + 1 : ℕ) : ℤ)) by ring]
          have hc1 : IsCycUnit (-lam * (chi i : ℂ)) := by
            refine (IsCycUnit.neg_one.pow n).neg.mul ?_
            rcases hchi_pm i with h | h <;> simp [h, IsCycUnit.one, IsCycUnit.neg_one]
          exact hc1.mul (isCycUnit_zeta_add hp hp2 hnd_sub)
        exact hu1.mul hu2
    set lamZ : ℤ := (-1 : ℤ) ^ n
    have hden_fac : ∀ i j : Fin n,
        IsCycUnit (((x i)⁻¹ - -lam * x j) / π1 ^ (if chi i = -lamZ * chi j then 1 else 0)) := by
      intro i j
      have hnd_sum : ¬ (p : ℤ) ∣ -((i.val + 1 : ℕ) : ℤ) - ((j.val + 1 : ℕ) : ℤ) := fun hd => by
        have h1 : (p : ℤ) ∣ ((i.val + 1 + (j.val + 1) : ℕ) : ℤ) := by
          have h0 := hd.neg_right
          rwa [show -(-((i.val + 1 : ℕ) : ℤ) - ((j.val + 1 : ℕ) : ℤ)) =
            ((i.val + 1 + (j.val + 1) : ℕ) : ℤ) by push_cast; ring] at h0
        have hle : p ≤ i.val + 1 + (j.val + 1) :=
          Nat.le_of_dvd (Nat.succ_pos _) (Int.natCast_dvd_natCast.mp h1)
        have hi := i.isLt; have hj := j.isLt; omega
      have hx_inv : (x i)⁻¹ = (chi i : ℂ) * zeta p ^ (-((i.val + 1 : ℕ) : ℤ)) := by
        have hk : chi i = 1 ∨ chi i = -1 := hchi_pm i
        dsimp only [x, xNode]; change ((chi i : ℂ) * _)⁻¹ = _
        rw [mul_inv, ← zpow_neg]; rcases hk with h | h <;> (rw [h]; simp)
      have hsub_eq : (x i)⁻¹ - -lam * x j =
          (chi i : ℂ) * zeta p ^ (-((i.val + 1 : ℕ) : ℤ)) +
            ((lamZ * chi j : ℤ) : ℂ) * zeta p ^ ((j.val + 1 : ℕ) : ℤ) := by
        rw [hx_inv]; dsimp [x, xNode, chi, lam, lamZ]; push_cast; ring
      have hpm2 : lamZ * chi j = 1 ∨ lamZ * chi j = -1 := by
        have hl : lamZ = 1 ∨ lamZ = -1 := neg_one_pow_eq_or ℤ n
        rcases hl with h1 | h1 <;> rcases hchi_pm j with h2 | h2 <;> simp [h1, h2]
      by_cases hcc : chi i = -lamZ * chi j
      · rw [if_pos hcc, pow_one, hsub_eq]
        have hneg : ((lamZ * chi j : ℤ) : ℂ) = -(chi i : ℂ) := by
          have : lamZ * chi j = -chi i := by linarith
          exact_mod_cast this
        rw [hneg, show (chi i : ℂ) * zeta p ^ (-((i.val + 1 : ℕ) : ℤ)) +
            -(chi i : ℂ) * zeta p ^ ((j.val + 1 : ℕ) : ℤ) =
            (chi i : ℂ) * (zeta p ^ (-((i.val + 1 : ℕ) : ℤ)) -
              zeta p ^ ((j.val + 1 : ℕ) : ℤ)) by ring, mul_div_assoc]
        have hc1 : IsCycUnit (chi i : ℂ) := by
          rcases hchi_pm i with h | h <;> simp [h, IsCycUnit.one, IsCycUnit.neg_one]
        exact hc1.mul (isCycUnit_zeta_sub_div hp hnd_sum)
      · rw [if_neg hcc, pow_zero, div_one, hsub_eq]
        have heq_c : ((lamZ * chi j : ℤ) : ℂ) = (chi i : ℂ) := by
          have : lamZ * chi j = chi i := by
            have : lamZ * chi j ≠ -chi i := fun h => hcc (by linarith)
            rcases hchi_pm i with h1 | h1 <;> rcases hpm2 with h2 | h2 <;> omega
          exact_mod_cast this
        rw [heq_c, ← mul_add]
        have hc1 : IsCycUnit (chi i : ℂ) := by
          rcases hchi_pm i with h | h <;> simp [h, IsCycUnit.one, IsCycUnit.neg_one]
        exact hc1.mul (isCycUnit_zeta_add hp hp2 hnd_sum)
    set Vnum : ℕ := ∑ i : Fin n, ∑ j ∈ Ioi i, (if chi i = chi j then 2 else 0)
    set Vden : ℕ := ∑ i : Fin n, ∑ j : Fin n, (if chi i = -lamZ * chi j then 1 else 0)
    have hexp_eq : Vnum + n = Vden := by
      set Ip := (univ : Finset (Fin n)).filter (fun i => chi i = 1)
      set Im := (univ : Finset (Fin n)).filter (fun i => chi i = -1)
      have hdis_I : Disjoint Ip Im := by
        rw [disjoint_left]; intro i h1 h2; simp only [Ip, Im, mem_filter] at h1 h2; omega
      have hunion_I : Ip ∪ Im = univ := by
        ext i; simp only [Ip, Im, mem_union, mem_filter, mem_univ, true_and]
        exact ⟨fun _ => trivial, fun _ => hchi_pm i⟩
      have hcard_I : Ip.card + Im.card = n := by
        rw [← card_union_of_disjoint hdis_I, hunion_I, card_fin]
      have hVnum : Vnum = Ip.card * Ip.card + Im.card * Im.card - n := by
        have hdiag_split : ∑ i : Fin n, ∑ j : Fin n, (if chi i = chi j then (1 : ℕ) else 0) =
            n + Vnum := by
          have h1 : ∀ i : Fin n, ∑ j : Fin n, (if chi i = chi j then (1 : ℕ) else 0) =
              1 + (∑ j ∈ Ioi i, if chi i = chi j then 1 else 0) +
                (∑ j ∈ Iio i, if chi i = chi j then 1 else 0) := by
            intro i
            have hu' : (univ : Finset (Fin n)) = insert i (Ioi i ∪ Iio i) := by
              ext j; simp only [mem_univ, mem_insert, mem_union, mem_Ioi, mem_Iio, true_iff]
              rcases lt_trichotomy i j with h | rfl | h
              · exact Or.inr (Or.inl h)
              · exact Or.inl rfl
              · exact Or.inr (Or.inr h)
            have hni : i ∉ Ioi i ∪ Iio i := by simp
            have hdi : Disjoint (Ioi i) (Iio i) := by
              rw [disjoint_left]; intro j a b; exact not_lt_of_gt (mem_Ioi.mp a) (mem_Iio.mp b)
            rw [hu', sum_insert hni, sum_union hdi]; simp [add_assoc]
          have hsym_s : ∑ i : Fin n, ∑ j ∈ Iio i, (if chi i = chi j then (1 : ℕ) else 0) =
              ∑ i : Fin n, ∑ j ∈ Ioi i, (if chi i = chi j then (1 : ℕ) else 0) := by
            rw [sum_sigma', sum_sigma']
            refine sum_bij (fun s _ => ⟨s.2, s.1⟩)
              (fun s hs => by
                simp only [mem_sigma, mem_univ, mem_Iio, mem_Ioi, true_and] at hs ⊢; exact hs)
              (fun s1 _ s2 _ h => by rcases s1; rcases s2; cases h; rfl)
              (fun t ht => ⟨⟨t.2, t.1⟩,
                by simp only [mem_sigma, mem_univ, mem_Iio, mem_Ioi, true_and] at ht ⊢; exact ht,
                rfl⟩)
              (fun s _ => by simp [eq_comm])
          simp_rw [h1, sum_add_distrib, hsym_s]
          have hn1 : ∑ _i : Fin n, (1 : ℕ) = n := by simp
          rw [hn1, add_assoc]
          congr 1
          dsimp only [Vnum]
          rw [← sum_add_distrib]
          refine sum_congr rfl fun i _ => by
            rw [← sum_add_distrib]; exact sum_congr rfl fun j _ => by split_ifs <;> rfl
        have hsq_sum : ∑ i : Fin n, ∑ j : Fin n, (if chi i = chi j then (1 : ℕ) else 0) =
            Ip.card * Ip.card + Im.card * Im.card := by
          rw [← sum_filter_add_sum_filter_not univ (fun i : Fin n => chi i = 1)]
          have hnot1 : univ.filter (fun i : Fin n => ¬chi i = 1) = Im := by
            ext i; simp only [mem_filter, mem_univ, true_and, Im]
            rcases hchi_pm i with h | h <;> simp [h]
          change (∑ i ∈ Ip, _) + _ = _; rw [hnot1]
          congr 1
          · have h1 : ∀ i ∈ Ip, ∑ j : Fin n, (if chi i = chi j then (1 : ℕ) else 0) = Ip.card := by
              intro i hi; rw [(mem_filter.mp hi).2]
              simp [Ip, eq_comm]
            rw [sum_congr rfl h1, sum_const, smul_eq_mul]
          · have h1 : ∀ i ∈ Im, ∑ j : Fin n, (if chi i = chi j then (1 : ℕ) else 0) = Im.card := by
              intro i hi; rw [(mem_filter.mp hi).2]
              simp [Im, eq_comm]
            rw [sum_congr rfl h1, sum_const, smul_eq_mul]
        omega
      have hmod4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
      rcases hmod4 with hm1 | hm3
      · have hlam1 : lamZ = 1 := (show Even n from ⟨p / 4, by omega⟩).neg_one_pow
        have hVden : Vden = 2 * (Ip.card * Im.card) := by
          dsimp only [Vden]; simp_rw [hlam1, neg_one_mul]
          rw [← sum_filter_add_sum_filter_not univ (fun i : Fin n => chi i = 1)]
          have hnot1 : univ.filter (fun i : Fin n => ¬chi i = 1) = Im := by
            ext i; simp only [mem_filter, mem_univ, true_and, Im]
            rcases hchi_pm i with h | h <;> simp [h]
          change (∑ i ∈ Ip, _) + _ = _; rw [hnot1]
          have h1 : ∀ i ∈ Ip, ∑ j : Fin n, (if chi i = -chi j then (1 : ℕ) else 0) = Im.card := by
            intro i hi; rw [(mem_filter.mp hi).2]
            have : ∀ j : Fin n, ((1 : ℤ) = -chi j) ↔ chi j = -1 := fun j => by omega
            simp [Im, this]
          have h2 : ∀ i ∈ Im, ∑ j : Fin n, (if chi i = -chi j then (1 : ℕ) else 0) = Ip.card := by
            intro i hi; rw [(mem_filter.mp hi).2]
            have : ∀ j : Fin n, ((-1 : ℤ) = -chi j) ↔ chi j = 1 := fun j => by omega
            simp [Ip, this]
          rw [sum_congr rfl h1, sum_congr rfl h2, sum_const, sum_const, smul_eq_mul, smul_eq_mul]
          ring
        have heq_I : Ip.card = Im.card := by
          have hqr := card_qr_eq_card_nqr_half hp hm1
          have hbij : ∀ s : ℤ,
              ((univ : Finset (Fin n)).filter (fun i => chi i = s)).card =
                ((Icc 1 n).filter (fun k : ℕ => jacobiSym (k : ℤ) p = s)).card := fun s =>
            card_bij (fun i _ => i.val + 1)
              (fun i hi => by
                simp only [mem_filter, mem_univ, true_and, mem_Icc, chi] at hi ⊢
                exact ⟨⟨Nat.succ_pos _, by omega⟩, hi⟩)
              (fun i1 _ i2 _ h => Fin.ext (by omega))
              (fun k hk => by
                simp only [mem_filter, mem_Icc] at hk
                have hk1 := hk.1; have hk2 := hk.2
                refine ⟨⟨k - 1, by omega⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩,
                  Nat.sub_add_cancel hk1.1⟩
                change jacobiSym ((k - 1 + 1 : ℕ) : ℤ) p = s
                rw [show k - 1 + 1 = k by omega]; exact hk2)
          rw [hbij 1, hbij (-1)]; exact hqr
        have : Vnum + n = Ip.card * Ip.card + Im.card * Im.card := by
          have : n ≤ Ip.card * Ip.card + Im.card * Im.card := by
            have : 1 ≤ Im.card := by omega
            nlinarith
          omega
        rw [this, hVden, heq_I]; ring
      · have hlamm1 : lamZ = -1 := (show Odd n from ⟨p / 4, by omega⟩).neg_one_pow
        have hVden : Vden = Ip.card * Ip.card + Im.card * Im.card := by
          dsimp only [Vden]; simp_rw [hlamm1, neg_neg, one_mul]
          rw [← sum_filter_add_sum_filter_not univ (fun i : Fin n => chi i = 1)]
          have hnot1 : univ.filter (fun i : Fin n => ¬chi i = 1) = Im := by
            ext i; simp only [mem_filter, mem_univ, true_and, Im]
            rcases hchi_pm i with h | h <;> simp [h]
          change (∑ i ∈ Ip, _) + _ = _; rw [hnot1]
          congr 1
          · have h1 : ∀ i ∈ Ip, ∑ j : Fin n, (if chi i = chi j then (1 : ℕ) else 0) = Ip.card :=
              fun i hi => by rw [(mem_filter.mp hi).2]; simp [Ip, eq_comm]
            rw [sum_congr rfl h1, sum_const, smul_eq_mul]
          · have h1 : ∀ i ∈ Im, ∑ j : Fin n, (if chi i = chi j then (1 : ℕ) else 0) = Im.card :=
              fun i hi => by rw [(mem_filter.mp hi).2]; simp [Im, eq_comm]
            rw [sum_congr rfl h1, sum_const, smul_eq_mul]
        have : n ≤ Ip.card * Ip.card + Im.card * Im.card := by
          have h1 : Ip.card ≤ Ip.card * Ip.card := Nat.le_mul_self _
          have h2 : Im.card ≤ Im.card * Im.card := Nat.le_mul_self _
          omega
        omega
    have hnum_u : IsCycUnit
        ((∏ i : Fin n, ∏ j ∈ Ioi i, (((x j)⁻¹ - (x i)⁻¹) * (-lam * x i - -lam * x j))) /
          π1 ^ Vnum) := by
      dsimp only [Vnum]
      rw [← Finset.prod_pow_eq_pow_sum, ← prod_div_distrib]
      refine IsCycUnit.prod _ fun i _ => ?_
      rw [← Finset.prod_pow_eq_pow_sum, ← prod_div_distrib]
      exact IsCycUnit.prod _ fun j hj => hnum_fac i j (mem_Ioi.mp hj)
    have hden_u : IsCycUnit
        ((∏ i : Fin n, ∏ j : Fin n, ((x i)⁻¹ - -lam * x j)) / π1 ^ Vden) := by
      dsimp only [Vden]
      rw [← Finset.prod_pow_eq_pow_sum, ← prod_div_distrib]
      refine IsCycUnit.prod _ fun i _ => ?_
      rw [← Finset.prod_pow_eq_pow_sum, ← prod_div_distrib]
      exact IsCycUnit.prod _ fun j _ => hden_fac i j
    have hcauchy_u : IsCycUnit
        (((∏ i : Fin n, ∏ j ∈ Ioi i, (((x j)⁻¹ - (x i)⁻¹) * (-lam * x i - -lam * x j))) /
          (∏ i : Fin n, ∏ j : Fin n, ((x i)⁻¹ - -lam * x j))) * π1 ^ n) := by
      have heq : ((∏ i : Fin n, ∏ j ∈ Ioi i, (((x j)⁻¹ - (x i)⁻¹) * (-lam * x i - -lam * x j))) /
          (∏ i : Fin n, ∏ j : Fin n, ((x i)⁻¹ - -lam * x j))) * π1 ^ n =
          ((∏ i : Fin n, ∏ j ∈ Ioi i, (((x j)⁻¹ - (x i)⁻¹) * (-lam * x i - -lam * x j))) /
            π1 ^ Vnum) /
          ((∏ i : Fin n, ∏ j : Fin n, ((x i)⁻¹ - -lam * x j)) / π1 ^ Vden) := by
        rw [← hexp_eq, pow_add]
        have h1 : π1 ^ Vnum ≠ 0 := pow_ne_zero _ hpi_ne
        have h2 : π1 ^ n ≠ 0 := pow_ne_zero _ hpi_ne
        have h3 := hden_u.1
        have h4 : ∏ i : Fin n, ∏ j : Fin n, ((x i)⁻¹ - -lam * x j) ≠ 0 :=
          fun h => h3 (by rw [h, zero_div])
        set N1 : ℂ := ∏ i : Fin n, ∏ j ∈ Ioi i, (((x j)⁻¹ - (x i)⁻¹) * (-lam * x i - -lam * x j))
        set D1 : ℂ := ∏ i : Fin n, ∏ j : Fin n, ((x i)⁻¹ - -lam * x j)
        change N1 / D1 * π1 ^ n = (N1 / π1 ^ Vnum) / (D1 / (π1 ^ Vnum * π1 ^ n))
        field_simp [h1, h2, h4]
      rw [heq]; exact hnum_u.div hden_u
    have hdiag1 : ∏ i : Fin n, (lam * (1 - (u i.succ)⁻¹) * (x i)⁻¹) =
        lam ^ n * (∏ i : Fin n, (1 - (u i.succ)⁻¹)) * (∏ i : Fin n, (x i)⁻¹) := by
      rw [prod_mul_distrib, prod_mul_distrib, prod_const, card_fin]
    rw [hdiag1]
    set Cdet := (∏ i : Fin n, ∏ j ∈ Ioi i, (((x j)⁻¹ - (x i)⁻¹) * (-lam * x i - -lam * x j))) /
      (∏ i : Fin n, ∏ j : Fin n, ((x i)⁻¹ - -lam * x j))
    have hcomb : alpha1 ^ n *
        (lam ^ n * (∏ i : Fin n, (1 - (u i.succ)⁻¹)) * (∏ i : Fin n, (x i)⁻¹) * Cdet *
          (∏ j : Fin n, (x j)⁻¹)) / π1 ^ n ^ 2 =
        (alpha1 / π1 ^ n) ^ n * lam ^ n * ((∏ i : Fin n, (1 - (u i.succ)⁻¹)) / π1 ^ n) *
          (Cdet * π1 ^ n) * (∏ i : Fin n, (x i)⁻¹) ^ 2 := by
      rw [div_pow, ← pow_mul, ← sq]
      have h1 : π1 ^ n ≠ 0 := pow_ne_zero _ hpi_ne
      have h2 : π1 ^ n ^ 2 ≠ 0 := pow_ne_zero _ hpi_ne
      field_simp [h1, h2]; ring
    rw [hcomb]
    exact ((((halpha_unit.pow n).mul (IsCycUnit.neg_one.pow n |>.pow n)).mul h1u_unit).mul
      hcauchy_u).mul ((IsCycUnit.prod _ fun i _ => (hx_unit i).inv).pow 2)
  have hMC_unit : IsCycUnit MC.det := by
    have hR_det : (Matrix.diagonal (lagDiag u) * (Matrix.vandermonde u).transpose).det =
        (Matrix.vandermonde u * Matrix.diagonal (lagDiag u)).det := by
      rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_mul, mul_comm]
    set VD := (Matrix.vandermonde u * Matrix.diagonal (lagDiag u)).det
    set Sub := (Matrix.of fun i j : Fin n =>
      (alpha1 • uToep p n) i.succ j.succ - (u i.succ)⁻¹ * (alpha1 • uToep p n) 0 j.succ).det
    have hexp_tot : 2 * (n * (n + 1) / 2) = n ^ 2 + n := by
      have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := by
        rw [mul_comm n]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self (n + 1)).two_dvd
      rw [h2]; ring
    have hrewrite : MC.det =
        (VD * π1 ^ (n * (n + 1) / 2)) ^ 2 *
          ((-1 : ℂ) ^ n * ∏ k : Fin (n + 1), u k) *
          ((lagDiag u 0)⁻¹ / π1 ^ n) * (Sub / π1 ^ n ^ 2) := by
      rw [hfac, hR_det]
      have h1 : π1 ^ n ≠ 0 := pow_ne_zero _ hpi_ne
      have h2 : π1 ^ n ^ 2 ≠ 0 := pow_ne_zero _ hpi_ne
      have h3 : (π1 ^ (n * (n + 1) / 2)) ^ 2 = π1 ^ n ^ 2 * π1 ^ n := by
        rw [← pow_mul, mul_comm _ 2, hexp_tot, pow_add]
      have hrew1 : (VD * π1 ^ (n * (n + 1) / 2)) ^ 2 = VD ^ 2 * (π1 ^ n ^ 2 * π1 ^ n) := by
        rw [mul_pow, h3]
      rw [hrew1]; set d0i : ℂ := (lagDiag u 0)⁻¹; set P1 : ℂ := ∏ k : Fin (n + 1), u k
      calc VD * VD * (((-1 : ℂ) ^ n * P1) / lagDiag u 0) * Sub
          = VD * VD * ((-1 : ℂ) ^ n * P1) * d0i * Sub := by dsimp only [d0i, div_eq_mul_inv]; ring
        _ = VD ^ 2 * (π1 ^ n ^ 2 * π1 ^ n) * ((-1 : ℂ) ^ n * P1) *
              (d0i / π1 ^ n) * (Sub / π1 ^ n ^ 2) := by field_simp [h1, h2]
    rw [hrewrite]
    exact (((hVD_unit.pow 2).mul ((IsCycUnit.neg_one.pow n).mul
      (IsCycUnit.prod _ fun k _ => isCycUnit_zeta_zpow hp.pos _))).mul hd0_unit).mul hsub_unit
  rw [hMC_det] at hMC_unit
  have hpm : (mpMat p n).det = 1 ∨ (mpMat p n).det = -1 :=
    int_eq_one_or_neg_one_of_isCycUnit hMC_unit
  have hd_pm : deltaP p = 1 ∨ deltaP p = -1 := by
    dsimp only [deltaP]
    split_ifs <;> exact neg_one_pow_eq_or ℤ _
  have hmod := mpMat_det_mod_p hp hgt
  have h2ne : (2 : ZMod p) ≠ 0 := by
    change ((2 : ℕ) : ZMod p) ≠ 0
    rw [Ne, ZMod.natCast_eq_zero_iff]; exact fun hd => by have := Nat.le_of_dvd (by omega) hd; omega
  rcases hpm with h1 | h1 <;> rcases hd_pm with h2 | h2
  · rw [h1, h2]
  · exfalso; rw [h1, h2] at hmod
    exact h2ne (by simpa [show (1 : ZMod p) - -1 = 2 by ring] using sub_eq_zero.mpr hmod)
  · exfalso; rw [h1, h2] at hmod
    exact h2ne (by simpa [show (1 : ZMod p) - -1 = 2 by ring] using sub_eq_zero.mpr hmod.symm)
  · rw [h1, h2]

/-- Block-Cauchy determinant for a partitioned matrix whose only nonzero entries connect
`A1 × B1` and `A2 × B2` with `|A1| = |B1|` and `|A2| = |B2|`. -/
private lemma det_two_block_partition {n m1 m2 : ℕ}
    (eR eC : Fin m1 ⊕ Fin m2 ≃ Fin n)
    (M : Matrix (Fin n) (Fin n) ℂ)
    (h12 : ∀ (i : Fin m1) (j : Fin m2), M (eR (Sum.inl i)) (eC (Sum.inr j)) = 0)
    (h21 : ∀ (i : Fin m2) (j : Fin m1), M (eR (Sum.inr i)) (eC (Sum.inl j)) = 0) :
    ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
      M.det = (s : ℂ) *
        (Matrix.of fun i j : Fin m1 => M (eR (Sum.inl i)) (eC (Sum.inl j))).det *
        (Matrix.of fun i j : Fin m2 => M (eR (Sum.inr i)) (eC (Sum.inr j))).det := by
  let σ : Equiv.Perm (Fin n) := eR.symm.trans eC
  have hperm : (M.submatrix id σ).det = (Equiv.Perm.sign σ : ℂ) * M.det := by
    simpa [Units.smul_def] using Matrix.det_permute' σ M
  have hblk : (M.submatrix eR eC).det = (M.submatrix id σ).det := by
    have : M.submatrix eR eC = (M.submatrix id σ).submatrix eR eR := by
      ext x y; simp [σ]
    rw [this]; exact Matrix.det_reindex_self eR.symm (M.submatrix id σ)
  have hfb : M.submatrix eR eC = Matrix.fromBlocks
      (Matrix.of fun i j : Fin m1 => M (eR (Sum.inl i)) (eC (Sum.inl j))) 0 0
      (Matrix.of fun i j : Fin m2 => M (eR (Sum.inr i)) (eC (Sum.inr j))) := by
    ext (i | i) (j | j) <;> simp [h12, h21]
  rw [hfb, Matrix.det_fromBlocks_zero₁₂] at hblk
  set s : ℤ := (Equiv.Perm.sign σ : ℤ)
  have hs : s = 1 ∨ s = -1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [s, h]
  have hs2 : (s : ℂ) ^ 2 = 1 := by rcases hs with h | h <;> simp [h]
  refine ⟨s, hs, ?_⟩
  have h1 : (s : ℂ) * M.det =
      (Matrix.of fun i j : Fin m1 => M (eR (Sum.inl i)) (eC (Sum.inl j))).det *
        (Matrix.of fun i j : Fin m2 => M (eR (Sum.inr i)) (eC (Sum.inr j))).det := by
    have hsc : ((Equiv.Perm.sign σ : ℤ) : ℂ) = (s : ℂ) := rfl
    rw [← hsc, ← hperm, hblk]
  calc M.det = (s : ℂ) ^ 2 * M.det := by rw [hs2, one_mul]
    _ = (s : ℂ) * ((s : ℂ) * M.det) := by ring
    _ = _ := by rw [h1]; ring

/-- Exact closed form of `det M_p^+` (Wang and Wu, 2022):
`det M_p^+ = 2^((p - 1)/2) * deltaP p` for prime `p > 3`. -/
private lemma mppMat_det_eq {p : ℕ} (hp : p.Prime) (hgt : 3 < p) :
    (mppMat p ((p - 1) / 2)).det = (2 : ℤ) ^ ((p - 1) / 2) * deltaP p := by
  set n := (p - 1) / 2
  have hp2 : p ≠ 2 := by omega
  have hpn : p = 2 * n + 1 := by rcases hp.odd_of_ne_two hp2 with ⟨k, rfl⟩; omega
  set π1 : ℂ := 1 - zeta p
  have hpi_ne : π1 ≠ 0 := by
    dsimp only [π1]
    rw [sub_ne_zero, ne_comm, ← zpow_one (zeta p), ne_eq, zeta_zpow_eq_one_iff hp.pos]
    exact fun hd => hp.not_dvd_one (Int.natCast_dvd_natCast.mp hd)
  have hcop : IsCoprime (p : ℤ) 2 :=
    Nat.isCoprime_iff_coprime.mpr (hp.coprime_iff_not_dvd.mpr fun hd =>
      hp2 (le_antisymm (Nat.le_of_dvd (Nat.succ_pos 1) hd) hp.two_le))
  set u := cycNodes p n
  set ub := cycNodesBar p n
  have hu_inj := cycNodes_injective hp hp2
  have hub_inj := cycNodesBar_injective hp hp2
  set lam : ℂ := (-1 : ℂ) ^ n
  set lamZ : ℤ := (-1 : ℤ) ^ n
  set beta : ℂ := -lam * (jacobiSym 2 p : ℂ) * tau p
  set MC : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := (mppMat p n).map Int.cast
  have hMC_det : MC.det = ((mppMat p n).det : ℂ) := by
    simpa [MC] using ((Int.castRingHom ℂ).map_det (mppMat p n)).symm
  have hfac := det_firstRowOnes_factor hu_inj hub_inj (cycNodes_vsym p n) (cycNodesBar_vsym p n)
    (fun _ => zpow_ne_zero _ (zeta_ne_zero p)) (by simp [cycNodes])
    (beta • uHank p n) MC
    (fun j => by simp [MC, mppMat])
    (fun i j => by
      have hhf := congr_fun (congr_fun (hankel_factorization hp hp2) i.succ) j
      simp only [MC, mppMat, Matrix.map_apply, Matrix.of_apply, Fin.val_succ, Nat.succ_ne_zero,
        ↓reduceIte, Matrix.mul_smul, Matrix.smul_mul] at hhf ⊢
      exact hhf)
  have hsum_tri : ∑ i : Fin (n + 1), (Ioi i).card = n * (n + 1) / 2 := by
    simp only [Fin.card_Ioi]
    clear hfac hMC_det MC beta lamZ lam hub_inj hu_inj ub u hcop hpi_ne π1 hpn hp2 hgt hp
    induction n with
    | zero => simp
    | succ r ihr =>
      rw [Fin.sum_univ_succ]; simp only [Fin.val_zero, tsub_zero, add_tsub_cancel_right,
        Fin.val_succ, Nat.succ_sub_succ_eq_sub]
      simp only [add_tsub_cancel_right] at ihr; rw [ihr]
      have h1 : 2 * (r * (r + 1) / 2) = r * (r + 1) := by
        rw [mul_comm r]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self (r + 1)).two_dvd
      have h2 : 2 * ((r + 1) * (r + 2) / 2) = (r + 1) * (r + 2) := by
        rw [mul_comm (r + 1)]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self (r + 2)).two_dvd
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2) (by rw [mul_add, h1, h2]; ring)
  have hvd_gen : ∀ (e : ℤ), (e = 2 ∨ e = -2) →
      let w : Fin (n + 1) → ℂ := fun k => zeta p ^ (e * (k.val : ℤ))
      Function.Injective w →
      IsCycUnit ((Matrix.vandermonde w * Matrix.diagonal (lagDiag w)).det *
        π1 ^ (n * (n + 1) / 2)) := by
    intro e _ w hw_inj
    have hV_u : IsCycUnit ((Matrix.vandermonde w).det / π1 ^ (n * (n + 1) / 2)) := by
      rw [Matrix.det_vandermonde, ← hsum_tri, ← Finset.prod_pow_eq_pow_sum, ← prod_div_distrib]
      refine IsCycUnit.prod _ fun i _ => ?_
      have hc : π1 ^ (Ioi i).card = ∏ _j ∈ Ioi i, π1 := by simp
      rw [hc, ← prod_div_distrib]
      refine IsCycUnit.prod _ fun j hj => isCycUnit_zeta_sub_div hp fun hd =>
        (mem_Ioi.mp hj).ne' (hw_inj ((zeta_zpow_eq_iff hp.pos _ _).mpr hd))
    have hD_eq : (Matrix.diagonal (lagDiag w)).det =
        (-1 : ℂ) ^ (n * (n + 1) / 2) * ((Matrix.vandermonde w).det ^ 2)⁻¹ := by
      rw [Matrix.det_diagonal, Matrix.det_vandermonde, sq]
      simp only [lagDiag, prod_inv_distrib]
      have hsp : ∏ k : Fin (n + 1), ∏ j ∈ univ.erase k, (w k - w j) =
          (∏ k : Fin (n + 1), ∏ j ∈ Ioi k, (w k - w j)) *
            (∏ k : Fin (n + 1), ∏ j ∈ Iio k, (w k - w j)) := by
        rw [← prod_mul_distrib]; refine prod_congr rfl fun k _ => ?_
        have heq : univ.erase k = Ioi k ∪ Iio k := by
          ext j; simp only [mem_erase, mem_univ, and_true, mem_union, mem_Ioi, mem_Iio]
          exact ne_iff_lt_or_gt.trans or_comm
        rw [heq]; exact prod_union (disjoint_left.mpr fun j a b =>
          not_lt_of_gt (mem_Ioi.mp a) (mem_Iio.mp b))
      have hf1 : ∏ k : Fin (n + 1), ∏ j ∈ Ioi k, (w k - w j) =
          (-1 : ℂ) ^ (n * (n + 1) / 2) * ∏ k : Fin (n + 1), ∏ j ∈ Ioi k, (w j - w k) := by
        rw [← hsum_tri, ← Finset.prod_pow_eq_pow_sum, ← prod_mul_distrib]
        refine prod_congr rfl fun k _ => ?_
        have hc : (-1 : ℂ) ^ (Ioi k).card = ∏ _j ∈ Ioi k, (-1 : ℂ) := by simp
        rw [hc, ← prod_mul_distrib]; exact prod_congr rfl fun _ _ => by ring
      have hf2 : ∏ k : Fin (n + 1), ∏ j ∈ Iio k, (w k - w j) =
          ∏ j : Fin (n + 1), ∏ k ∈ Ioi j, (w k - w j) := by
        rw [prod_sigma', prod_sigma']
        refine prod_bij (fun s _ => ⟨s.2, s.1⟩)
          (fun s hs => by
            simp only [mem_sigma, mem_univ, mem_Iio, mem_Ioi, true_and] at hs ⊢; exact hs)
          (fun s1 _ s2 _ h => by rcases s1; rcases s2; cases h; rfl)
          (fun t ht => ⟨⟨t.2, t.1⟩,
            by simp only [mem_sigma, mem_univ, mem_Iio, mem_Ioi, true_and] at ht ⊢; exact ht, rfl⟩)
          (fun _ _ => rfl)
      have hpm : ((-1 : ℂ) ^ (n * (n + 1) / 2))⁻¹ = (-1 : ℂ) ^ (n * (n + 1) / 2) := by
        rw [← inv_pow]; simp
      rw [hsp, hf1, hf2, mul_assoc, mul_inv, hpm]
    have hV_ne : (Matrix.vandermonde w).det ≠ 0 := fun h => hV_u.1 (by simp [h])
    have heq : (Matrix.vandermonde w * Matrix.diagonal (lagDiag w)).det * π1 ^ (n * (n + 1) / 2) =
        (-1 : ℂ) ^ (n * (n + 1) / 2) * ((Matrix.vandermonde w).det / π1 ^ (n * (n + 1) / 2))⁻¹ := by
      rw [Matrix.det_mul, hD_eq, sq, inv_div]; field_simp [hV_ne]
    rw [heq]; exact (IsCycUnit.neg_one.pow _).mul hV_u.inv
  have hVDL_u := hvd_gen 2 (Or.inl rfl) hu_inj
  have hVDR_u : IsCycUnit
      ((Matrix.diagonal (lagDiag ub) * (Matrix.vandermonde ub).transpose).det *
        π1 ^ (n * (n + 1) / 2)) := by
    have h1 : (Matrix.diagonal (lagDiag ub) * (Matrix.vandermonde ub).transpose).det =
        (Matrix.vandermonde ub * Matrix.diagonal (lagDiag ub)).det := by
      rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_mul, mul_comm]
    have hub_eq : ub = fun k : Fin (n + 1) => zeta p ^ ((-2 : ℤ) * (k.val : ℤ)) := by
      ext k; simp [ub, cycNodesBar]
    rw [h1, hub_eq]; exact hvd_gen (-2) (Or.inr rfl) (by rwa [← hub_eq])
  have hdR0_u : IsCycUnit ((lagDiag ub 0)⁻¹ / π1 ^ n) := by
    dsimp only [lagDiag]; rw [inv_inv]
    have her : (univ : Finset (Fin (n + 1))).erase 0 =
        univ.map ⟨Fin.succ, fun _ _ => Fin.succ_inj.mp⟩ := by
      ext k; simp only [mem_erase, mem_univ, and_true, Finset.mem_map]
      exact ⟨fun h => ⟨k.pred h, trivial, Fin.succ_pred k h⟩,
        fun ⟨i, _, hi⟩ => hi ▸ Fin.succ_ne_zero i⟩
    have hc : π1 ^ n = ∏ _i : Fin n, π1 := by simp
    rw [her, prod_map, hc, ← prod_div_distrib]
    refine IsCycUnit.prod _ fun i _ => ?_
    rw [show ub 0 = 1 by simp [ub, cycNodesBar]]; dsimp only [ub, cycNodesBar, Fin.val_succ]
    refine isCycUnit_one_sub_zeta_div hp fun hd => ?_
    exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos i.val) (by have := i.isLt; omega)
      (Int.natCast_dvd_natCast.mp (hcop.dvd_of_dvd_mul_left (dvd_neg.mp hd)))
  have hbeta_u : IsCycUnit (beta / π1 ^ n) := by
    dsimp only [beta]
    have hj2 : IsCycUnit (jacobiSym 2 p : ℂ) := by
      have h2nd : ¬ (p : ℤ) ∣ (2 : ℤ) := fun hd =>
        hp2 (le_antisymm (Nat.le_of_dvd (Nat.succ_pos 1) (Int.natCast_dvd_natCast.mp hd)) hp.two_le)
      rcases jacobiSym_eq_one_or_neg_one hp h2nd with h | h <;>
        (rw [h]; simp [IsCycUnit.one, IsCycUnit.neg_one])
    rw [show -lam * (jacobiSym 2 p : ℂ) * tau p / π1 ^ n =
      (-lam) * (jacobiSym 2 p : ℂ) * (tau p / π1 ^ n) by ring]
    exact ((IsCycUnit.neg_one.pow n).neg.mul hj2).mul (isCycUnit_tau_div hp hp2)
  let Q : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun k l =>
    (lam * (jacobiSym ((l.val + 1 : ℕ) : ℤ) p : ℂ) -
      (jacobiSym ((k.val + 1 : ℕ) : ℤ) p : ℂ)) / (ub l.succ - u k.succ)
  have hQ_unit : IsCycUnit ((Q.det / (2 : ℂ) ^ n) * π1 ^ n) := by
    let chi : Fin n → ℤ := fun k => jacobiSym ((k.val + 1 : ℕ) : ℤ) p
    have hchi_pm : ∀ k : Fin n, chi k = 1 ∨ chi k = -1 := fun k =>
      jacobiSym_eq_one_or_neg_one hp fun hd =>
        Nat.not_dvd_of_pos_of_lt (Nat.succ_pos k.val) (by have := k.isLt; omega)
          (Int.natCast_dvd_natCast.mp hd)
    set Ip := (univ : Finset (Fin n)).filter (fun k => chi k = 1)
    set Im := (univ : Finset (Fin n)).filter (fun k => chi k = -1)
    set J1 := (univ : Finset (Fin n)).filter (fun l => chi l = -lamZ)
    set J2 := (univ : Finset (Fin n)).filter (fun l => chi l = lamZ)
    have hlamZ_pm : lamZ = 1 ∨ lamZ = -1 := neg_one_pow_eq_or ℤ n
    have hcard_1 : Ip.card = J1.card := by
      have hmod4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
      rcases hmod4 with hm1 | hm3
      · have hl1 : lamZ = 1 := (show Even n from ⟨p / 4, by omega⟩).neg_one_pow
        have hJ1 : J1 = Im := by simp [J1, Im, hl1]
        rw [hJ1]
        have hbij : ∀ s : ℤ, ((univ : Finset (Fin n)).filter (fun i => chi i = s)).card =
            ((Icc 1 n).filter (fun k : ℕ => jacobiSym (k : ℤ) p = s)).card := fun s =>
          card_bij (fun i _ => i.val + 1)
            (fun i hi => ⟨mem_Icc.mpr ⟨Nat.succ_pos _, by omega⟩, (mem_filter.mp hi).2⟩ |>
              mem_filter.mpr)
            (fun i1 _ i2 _ h => Fin.ext (by omega))
            (fun k hk => ⟨⟨k - 1, by have := (mem_Icc.mp (mem_filter.mp hk).1).2; omega⟩,
              mem_filter.mpr ⟨mem_univ _, by
                have hk1 := (mem_Icc.mp (mem_filter.mp hk).1).1
                change jacobiSym ((k - 1 + 1 : ℕ) : ℤ) p = s
                rw [Nat.sub_add_cancel hk1]; exact (mem_filter.mp hk).2⟩,
              Nat.sub_add_cancel (mem_Icc.mp (mem_filter.mp hk).1).1⟩)
        rw [hbij 1, hbij (-1)]
        exact card_qr_eq_card_nqr_half hp hm1
      · have hlm1 : lamZ = -1 := (show Odd n from ⟨p / 4, by omega⟩).neg_one_pow
        have hJ1 : J1 = Ip := by simp [J1, Ip, hlm1]
        rw [hJ1]
    have hsum_R : Ip.card + Im.card = n := by
      have hd : Disjoint Ip Im := disjoint_left.mpr fun k a b => by
        simp only [Ip, Im, mem_filter] at a b; omega
      have hu' : Ip ∪ Im = univ := by
        ext k; simp [Ip, Im, hchi_pm k]
      rw [← card_union_of_disjoint hd, hu', card_fin]
    have hsum_C : J1.card + J2.card = n := by
      have hd : Disjoint J1 J2 := disjoint_left.mpr fun l a b => by
        simp only [J1, J2, mem_filter] at a b; rcases hlamZ_pm with h | h <;> omega
      have hu' : J1 ∪ J2 = univ := by
        ext l; simp only [J1, J2, mem_union, mem_filter, mem_univ, true_and]
        exact ⟨fun _ => trivial, fun _ => by
          rcases hchi_pm l with h1 | h1 <;> rcases hlamZ_pm with h2 | h2 <;> simp [h1, h2]⟩
      rw [← card_union_of_disjoint hd, hu', card_fin]
    set m1 := Ip.card; set m2 := Im.card
    have hcard_2 : J2.card = m2 := by omega
    let eIp : Fin m1 ≃ {k : Fin n // k ∈ Ip} := Ip.equivFin.symm
    let eIm : Fin m2 ≃ {k : Fin n // k ∈ Im} := Im.equivFin.symm
    let eJ1 : Fin m1 ≃ {l : Fin n // l ∈ J1} :=
      (finCongr hcard_1).trans J1.equivFin.symm
    let eJ2 : Fin m2 ≃ {l : Fin n // l ∈ J2} :=
      (finCongr hcard_2.symm).trans J2.equivFin.symm
    have heR_bij : Function.Bijective (fun s : Fin m1 ⊕ Fin m2 =>
        Sum.elim (fun i => (eIp i).1) (fun i => (eIm i).1) s) := by
      refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, by simp [hsum_R]⟩
      rintro (i | i) (j | j) h
      · exact congr_arg Sum.inl (eIp.injective (Subtype.ext h))
      · exfalso; have h1 := (mem_filter.mp (eIp i).2).2; have h2 := (mem_filter.mp (eIm j).2).2
        have hh : _ = _ := h; simp only [Sum.elim_inl, Sum.elim_inr] at hh; rw [hh] at h1; omega
      · exfalso; have h1 := (mem_filter.mp (eIm i).2).2; have h2 := (mem_filter.mp (eIp j).2).2
        have hh : _ = _ := h; simp only [Sum.elim_inl, Sum.elim_inr] at hh; rw [hh] at h1; omega
      · exact congr_arg Sum.inr (eIm.injective (Subtype.ext h))
    have heC_bij : Function.Bijective (fun s : Fin m1 ⊕ Fin m2 =>
        Sum.elim (fun j => (eJ1 j).1) (fun j => (eJ2 j).1) s) := by
      refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, by simp [hsum_R]⟩
      rintro (i | i) (j | j) h
      · exact congr_arg Sum.inl (eJ1.injective (Subtype.ext h))
      · exfalso; have h1 := (mem_filter.mp (eJ1 i).2).2; have h2 := (mem_filter.mp (eJ2 j).2).2
        have hh : _ = _ := h; simp only [Sum.elim_inl, Sum.elim_inr] at hh; rw [hh] at h1
        rcases hlamZ_pm with hl | hl <;> omega
      · exfalso; have h1 := (mem_filter.mp (eJ2 i).2).2; have h2 := (mem_filter.mp (eJ1 j).2).2
        have hh : _ = _ := h; simp only [Sum.elim_inl, Sum.elim_inr] at hh; rw [hh] at h1
        rcases hlamZ_pm with hl | hl <;> omega
      · exact congr_arg Sum.inr (eJ2.injective (Subtype.ext h))
    let eR := Equiv.ofBijective _ heR_bij
    let eC := Equiv.ofBijective _ heC_bij
    have hlam_cast : (lamZ : ℂ) = lam := by dsimp [lamZ, lam]; push_cast; rfl
    have hlamZ_sq : lamZ ^ 2 = 1 := by rcases hlamZ_pm with h | h <;> simp [h]
    rcases det_two_block_partition eR eC Q
      (fun i j => by
        have hi : (chi (eIp i).1 : ℂ) = 1 := by exact_mod_cast (mem_filter.mp (eIp i).2).2
        have hj : (chi (eJ2 j).1 : ℂ) = lam := by
          rw [← hlam_cast]; exact_mod_cast (mem_filter.mp (eJ2 j).2).2
        have hl2 : lam * lam = 1 := by
          rw [← hlam_cast, ← Int.cast_mul, ← sq, hlamZ_sq, Int.cast_one]
        simp only [Q, Matrix.of_apply, eR, eC, Equiv.ofBijective_apply, Sum.elim_inl, Sum.elim_inr]
        change (lam * (chi (eJ2 j).1 : ℂ) - (chi (eIp i).1 : ℂ)) / _ = 0
        rw [hi, hj, hl2, sub_self, zero_div])
      (fun i j => by
        have hi : (chi (eIm i).1 : ℂ) = -1 := by exact_mod_cast (mem_filter.mp (eIm i).2).2
        have hj : (chi (eJ1 j).1 : ℂ) = -lam := by
          rw [← hlam_cast, ← Int.cast_neg]; exact_mod_cast (mem_filter.mp (eJ1 j).2).2
        have hl2 : lam * -lam = -1 := by
          rw [mul_neg, ← hlam_cast, ← Int.cast_mul, ← sq, hlamZ_sq, Int.cast_one]
        simp only [Q, Matrix.of_apply, eR, eC, Equiv.ofBijective_apply, Sum.elim_inl, Sum.elim_inr]
        change (lam * (chi (eJ1 j).1 : ℂ) - (chi (eIm i).1 : ℂ)) / _ = 0
        rw [hi, hj, hl2, sub_self, zero_div]) with ⟨sgn, hsgn, hQ_blk⟩
    have hblk_cauchy : ∀ (m : ℕ) (f g : Fin m → Fin n),
        Function.Injective f → Function.Injective g →
        IsCycUnit ((Matrix.of fun i j : Fin m => (ub (g j).succ - u (f i).succ)⁻¹).det *
          π1 ^ m) := by
      intro m f g hf hg
      have hdet_flip : (Matrix.of fun i j : Fin m => (ub (g j).succ - u (f i).succ)⁻¹).det =
          (-1 : ℂ) ^ m * (Matrix.of fun i j : Fin m => (u (f i).succ - ub (g j).succ)⁻¹).det := by
        have hsm : (Matrix.of fun i j : Fin m => (ub (g j).succ - u (f i).succ)⁻¹) =
            (-1 : ℂ) • (Matrix.of fun i j : Fin m => (u (f i).succ - ub (g j).succ)⁻¹) := by
          ext i j; simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, neg_one_mul]
          rw [← inv_neg, neg_sub]
        rw [hsm, Matrix.det_smul, Fintype.card_fin]
      rw [hdet_flip, det_cauchy m (fun i => u (f i).succ) (fun j => ub (g j).succ)
        (fun i j => (cycNodes_ne_bar hp hp2 (f i).succ (g j)).symm)]
      have hsum_m : 2 * ∑ i : Fin m, (Ioi i).card + m = m * m := by
        simp only [Fin.card_Ioi]
        clear hdet_flip hf hg f g hQ_blk hsgn sgn
        induction m with
        | zero => simp
        | succ r ihr =>
          rw [Fin.sum_univ_succ]
          simp only [Fin.val_zero, tsub_zero, add_tsub_cancel_right, Fin.val_succ]
          simp_rw [show ∀ x : Fin r, r - (x.val + 1) = r - 1 - x.val from fun _ => by omega]
          linarith
      set K := ∑ i : Fin m, (Ioi i).card
      have hnum_m : IsCycUnit
          ((∏ i : Fin m, ∏ j ∈ Ioi i,
            ((u (f j).succ - u (f i).succ) * (ub (g i).succ - ub (g j).succ))) /
            π1 ^ (2 * K)) := by
        dsimp only [K]; rw [two_mul, ← sum_add_distrib, ← Finset.prod_pow_eq_pow_sum,
          ← prod_div_distrib]
        refine IsCycUnit.prod _ fun i _ => ?_
        have hc : π1 ^ ((Ioi i).card + (Ioi i).card) = ∏ _j ∈ Ioi i, (π1 * π1) := by
          rw [prod_const, ← sq, ← pow_mul, ← two_mul]
        rw [hc, ← prod_div_distrib]
        refine IsCycUnit.prod _ fun j hj => ?_
        have hij := (mem_Ioi.mp hj).ne
        rw [mul_div_mul_comm]
        refine (isCycUnit_zeta_sub_div hp fun hd => hij (hf (Fin.succ_inj.mp
          (hu_inj ((zeta_zpow_eq_iff hp.pos _ _).mpr hd))).symm)).mul
          (isCycUnit_zeta_sub_div hp fun hd => hij (hg (Fin.succ_inj.mp
            (hub_inj ((zeta_zpow_eq_iff hp.pos _ _).mpr hd)))))
      have hden_m : IsCycUnit
          ((∏ i : Fin m, ∏ j : Fin m, (u (f i).succ - ub (g j).succ)) / π1 ^ (m * m)) := by
        have hc : π1 ^ (m * m) = ∏ _i : Fin m, ∏ _j : Fin m, π1 := by simp [pow_mul]
        rw [hc, ← prod_div_distrib]
        refine IsCycUnit.prod _ fun i _ => ?_
        rw [← prod_div_distrib]
        refine IsCycUnit.prod _ fun j _ => isCycUnit_zeta_sub_div hp fun hd =>
          (cycNodes_ne_bar hp hp2 (f i).succ (g j)).symm
            ((zeta_zpow_eq_iff hp.pos _ _).mpr hd)
      have heq_m : (-1 : ℂ) ^ m *
          ((∏ i : Fin m, ∏ j ∈ Ioi i,
            ((u (f j).succ - u (f i).succ) * (ub (g i).succ - ub (g j).succ))) /
          (∏ i : Fin m, ∏ j : Fin m, (u (f i).succ - ub (g j).succ))) * π1 ^ m =
          (-1 : ℂ) ^ m *
          (((∏ i : Fin m, ∏ j ∈ Ioi i,
              ((u (f j).succ - u (f i).succ) * (ub (g i).succ - ub (g j).succ))) /
              π1 ^ (2 * K)) /
           ((∏ i : Fin m, ∏ j : Fin m, (u (f i).succ - ub (g j).succ)) / π1 ^ (m * m))) := by
        rw [← hsum_m, pow_add]
        have h1 : π1 ^ (2 * K) ≠ 0 := pow_ne_zero _ hpi_ne
        have h2 : π1 ^ m ≠ 0 := pow_ne_zero _ hpi_ne
        have h3 : ∏ i : Fin m, ∏ j : Fin m, (u (f i).succ - ub (g j).succ) ≠ 0 :=
          fun h => hden_m.1 (by simp [h])
        field_simp [h1, h2, h3]
      rw [heq_m]; exact (IsCycUnit.neg_one.pow m).mul (hnum_m.div hden_m)
    have hB1 : (Matrix.of fun i j : Fin m1 => Q (eR (Sum.inl i)) (eC (Sum.inl j))).det =
        (-2 : ℂ) ^ m1 *
          (Matrix.of fun i j : Fin m1 => (ub (eJ1 j).1.succ - u (eIp i).1.succ)⁻¹).det := by
      have hsm : (Matrix.of fun i j : Fin m1 => Q (eR (Sum.inl i)) (eC (Sum.inl j))) =
          (-2 : ℂ) • Matrix.of fun i j : Fin m1 => (ub (eJ1 j).1.succ - u (eIp i).1.succ)⁻¹ := by
        ext i j
        have hi : (chi (eIp i).1 : ℂ) = 1 := by exact_mod_cast (mem_filter.mp (eIp i).2).2
        have hj : (chi (eJ1 j).1 : ℂ) = -lam := by
          rw [← hlam_cast, ← Int.cast_neg]; exact_mod_cast (mem_filter.mp (eJ1 j).2).2
        have hl2 : lam * -lam = -1 := by
          rw [mul_neg, ← hlam_cast, ← Int.cast_mul, ← sq, hlamZ_sq, Int.cast_one]
        simp only [Q, Matrix.of_apply, eR, eC, Equiv.ofBijective_apply, Sum.elim_inl,
          Matrix.smul_apply, smul_eq_mul, div_eq_mul_inv]
        congr 1; change lam * (chi (eJ1 j).1 : ℂ) - (chi (eIp i).1 : ℂ) = -2
        rw [hi, hj, hl2]; ring
      rw [hsm, Matrix.det_smul, Fintype.card_fin]
    have hB2 : (Matrix.of fun i j : Fin m2 => Q (eR (Sum.inr i)) (eC (Sum.inr j))).det =
        (2 : ℂ) ^ m2 *
          (Matrix.of fun i j : Fin m2 => (ub (eJ2 j).1.succ - u (eIm i).1.succ)⁻¹).det := by
      have hsm : (Matrix.of fun i j : Fin m2 => Q (eR (Sum.inr i)) (eC (Sum.inr j))) =
          (2 : ℂ) • Matrix.of fun i j : Fin m2 => (ub (eJ2 j).1.succ - u (eIm i).1.succ)⁻¹ := by
        ext i j
        have hi : (chi (eIm i).1 : ℂ) = -1 := by exact_mod_cast (mem_filter.mp (eIm i).2).2
        have hj : (chi (eJ2 j).1 : ℂ) = lam := by
          rw [← hlam_cast]; exact_mod_cast (mem_filter.mp (eJ2 j).2).2
        have hl2 : lam * lam = 1 := by
          rw [← hlam_cast, ← Int.cast_mul, ← sq, hlamZ_sq, Int.cast_one]
        simp only [Q, Matrix.of_apply, eR, eC, Equiv.ofBijective_apply, Sum.elim_inr,
          Matrix.smul_apply, smul_eq_mul, div_eq_mul_inv]
        congr 1; change lam * (chi (eJ2 j).1 : ℂ) - (chi (eIm i).1 : ℂ) = 2
        rw [hi, hj, hl2]; ring
      rw [hsm, Matrix.det_smul, Fintype.card_fin]
    set C1 := (Matrix.of fun i j : Fin m1 => (ub (eJ1 j).1.succ - u (eIp i).1.succ)⁻¹).det
    set C2 := (Matrix.of fun i j : Fin m2 => (ub (eJ2 j).1.succ - u (eIm i).1.succ)⁻¹).det
    have hrew : Q.det / (2 : ℂ) ^ n * π1 ^ n =
        (sgn : ℂ) * (-1 : ℂ) ^ m1 * (C1 * π1 ^ m1) * (C2 * π1 ^ m2) := by
      rw [hQ_blk, hB1, hB2, ← hsum_R, pow_add (2 : ℂ), pow_add π1,
        show (-2 : ℂ) ^ m1 = (-1 : ℂ) ^ m1 * (2 : ℂ) ^ m1 by
          rw [← mul_pow]; congr 1; ring]
      have h21 : (2 : ℂ) ^ m1 ≠ 0 := pow_ne_zero _ two_ne_zero
      have h22 : (2 : ℂ) ^ m2 ≠ 0 := pow_ne_zero _ two_ne_zero
      field_simp [h21, h22]
    rw [hrew]
    have hsgn_u : IsCycUnit (sgn : ℂ) := by
      rcases hsgn with rfl | rfl <;> simp [IsCycUnit.one, IsCycUnit.neg_one]
    exact ((hsgn_u.mul (IsCycUnit.neg_one.pow m1)).mul
      (hblk_cauchy m1 (fun i => (eIp i).1) (fun j => (eJ1 j).1)
        (fun _ _ h => eIp.injective (Subtype.ext h))
        (fun _ _ h => eJ1.injective (Subtype.ext h)))).mul
      (hblk_cauchy m2 (fun i => (eIm i).1) (fun j => (eJ2 j).1)
        (fun _ _ h => eIm.injective (Subtype.ext h))
        (fun _ _ h => eJ2.injective (Subtype.ext h)))
  have hsub_eq : (Matrix.of fun i j : Fin n =>
      (beta • uHank p n) i.succ j.succ - (u i.succ)⁻¹ * (beta • uHank p n) 0 j.succ).det =
      beta ^ n * (∏ k : Fin n, (ub k.succ - 1)) * Q.det := by
    have hm : (Matrix.of fun i j : Fin n =>
        (beta • uHank p n) i.succ j.succ - (u i.succ)⁻¹ * (beta • uHank p n) 0 j.succ) =
        beta • (Matrix.diagonal (fun k : Fin n => ub k.succ - 1) * Q) := by
      ext k l
      rw [Matrix.of_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.smul_apply,
        smul_eq_mul, smul_eq_mul, smul_eq_mul,
        show beta * uHank p n k.succ l.succ - (u k.succ)⁻¹ * (beta * uHank p n 0 l.succ) =
          beta * (uHank p n k.succ l.succ - (u k.succ)⁻¹ * uHank p n 0 l.succ) by ring,
        uHank_row_sub hp hp2 k l, Matrix.diagonal_mul]
      change beta * ((ub k.succ - 1) * _ / _) = beta * ((ub k.succ - 1) * (_ / _)); ring
    rw [hm, Matrix.det_smul, Fintype.card_fin, Matrix.det_mul, Matrix.det_diagonal, mul_assoc]
  have hub1_u : IsCycUnit ((∏ k : Fin n, (ub k.succ - 1)) / π1 ^ n) := by
    have hc : π1 ^ n = ∏ _k : Fin n, π1 := by simp
    rw [hc, ← prod_div_distrib]
    refine IsCycUnit.prod _ fun k _ => ?_
    rw [show (ub k.succ - 1) / π1 = -((1 - ub k.succ) / π1) by ring]
    refine (isCycUnit_one_sub_zeta_div hp fun hd => ?_).neg
    exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos k.val) (by have := k.isLt; omega)
      (Int.natCast_dvd_natCast.mp (hcop.dvd_of_dvd_mul_left (dvd_neg.mp hd)))
  have hMC_u : IsCycUnit (MC.det / (2 : ℂ) ^ n) := by
    set VDL := (Matrix.vandermonde u * Matrix.diagonal (lagDiag u)).det
    set VDR := (Matrix.diagonal (lagDiag ub) * (Matrix.vandermonde ub).transpose).det
    have hexp_tot : (π1 ^ (n * (n + 1) / 2)) ^ 2 = π1 ^ n ^ 2 * π1 ^ n := by
      have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := by
        rw [mul_comm n]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self (n + 1)).two_dvd
      rw [← pow_mul, mul_comm _ 2, h2, ← pow_add]; congr 1; ring
    have hrew : MC.det / (2 : ℂ) ^ n =
        (VDL * π1 ^ (n * (n + 1) / 2)) * (VDR * π1 ^ (n * (n + 1) / 2)) *
          ((-1 : ℂ) ^ n * ∏ k : Fin (n + 1), u k) *
          ((lagDiag ub 0)⁻¹ / π1 ^ n) * (beta / π1 ^ n) ^ n *
          ((∏ k : Fin n, (ub k.succ - 1)) / π1 ^ n) * ((Q.det / (2 : ℂ) ^ n) * π1 ^ n) := by
      rw [hfac, hsub_eq, div_pow, ← pow_mul, ← sq]
      have h1 : π1 ^ n ≠ 0 := pow_ne_zero _ hpi_ne
      have h2 : π1 ^ n ^ 2 ≠ 0 := pow_ne_zero _ hpi_ne
      have h3 : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero _ two_ne_zero
      set d0i : ℂ := (lagDiag ub 0)⁻¹; set P1 : ℂ := ∏ k : Fin (n + 1), u k
      set P2 : ℂ := ∏ k : Fin n, (ub k.succ - 1); set bn : ℂ := beta ^ n
      set pn : ℂ := π1 ^ (n * (n + 1) / 2)
      have he : pn * pn = π1 ^ n ^ 2 * π1 ^ n := by rw [← sq]; exact hexp_tot
      calc VDL * VDR * (((-1 : ℂ) ^ n * P1) / lagDiag ub 0) * (bn * P2 * Q.det) / (2 : ℂ) ^ n
          = VDL * VDR * ((-1 : ℂ) ^ n * P1) * d0i * (bn * P2 * Q.det) * (pn * pn) /
              ((π1 ^ n ^ 2 * π1 ^ n) * (2 : ℂ) ^ n) := by
            rw [he]; dsimp only [d0i]; field_simp [h1, h2, h3]
        _ = VDL * pn * (VDR * pn) * ((-1 : ℂ) ^ n * P1) * (d0i / π1 ^ n) * (bn / π1 ^ n ^ 2) *
              (P2 / π1 ^ n) * (Q.det / (2 : ℂ) ^ n * π1 ^ n) := by
            field_simp [h1, h2, h3]
    rw [hrew]
    exact ((((((hVDL_u.mul hVDR_u).mul ((IsCycUnit.neg_one.pow n).mul
      (IsCycUnit.prod _ fun k _ => isCycUnit_zeta_zpow hp.pos _))).mul hdR0_u).mul
      (hbeta_u.pow n)).mul hub1_u).mul hQ_unit)
  rw [hMC_det] at hMC_u
  have hpm := int_eq_pow_two_or_neg_of_isCycUnit hMC_u
  have hd_pm : deltaP p = 1 ∨ deltaP p = -1 := by
    dsimp only [deltaP]; split_ifs <;> exact neg_one_pow_eq_or ℤ _
  have hmod := mppMat_det_mod_p hp hgt
  have h2ne : (2 : ZMod p) ≠ 0 := by
    change ((2 : ℕ) : ZMod p) ≠ 0
    rw [Ne, ZMod.natCast_eq_zero_iff]; exact fun hd => by have := Nat.le_of_dvd (by omega) hd; omega
  have _hf : Fact p.Prime := ⟨hp⟩
  have h2n_ne : (2 : ZMod p) ^ (n + 1) ≠ 0 := pow_ne_zero _ h2ne
  rcases hpm with h1 | h1 <;> rcases hd_pm with h2 | h2
  · rw [h1, h2, mul_one]
  · exfalso; rw [h1, h2] at hmod; push_cast at hmod
    exact h2n_ne (by rw [pow_succ]; linear_combination hmod)
  · exfalso; rw [h1, h2] at hmod; push_cast at hmod
    exact h2n_ne (by rw [pow_succ]; linear_combination -hmod)
  · rw [h1, h2, mul_neg_one]

/-! ## Section 6. Proof of Sun's Conjecture 1 (`a(n)` for odd primes `p = 2*n + 1`) -/

/-- General solver lemma for the last two columns of `M_p⁻¹` and `M_p^+⁻¹`. -/
private lemma firstRowOnes_solve {n : ℕ} {u uR : Fin (n + 1) → ℂ}
    (hu : Function.Injective u) (huR : Function.Injective uR)
    (hsL : (Matrix.vandermonde u).transpose = Matrix.vandermonde u)
    (hsR : (Matrix.vandermonde uR).transpose = Matrix.vandermonde uR)
    (hu0 : ∀ k, u k ≠ 0) (hu_zero : u 0 = 1) (_huR_zero : uR 0 = 1)
    (W M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (hM0 : ∀ j, M 0 j = 1)
    (hMi : ∀ (i : Fin n) (j : Fin (n + 1)),
      M i.succ j = (Matrix.vandermonde u * Matrix.diagonal (lagDiag u) * W *
        (Matrix.diagonal (lagDiag uR) * (Matrix.vandermonde uR).transpose)) i.succ j)
    (q : Fin n → ℂ) (rhs : Fin (n + 1) → ℂ)
    (hsys : ∀ r : Fin n,
      ∑ s : Fin n, (W r.succ s.succ - (u r.succ)⁻¹ * W 0 s.succ) * q s =
        rhs r.succ - (u r.succ)⁻¹ * rhs 0) :
    let qFull : Fin (n + 1) → ℂ := Fin.cases 0 q
    let y : Fin (n + 1) → ℂ := (lagInvMat uR).mulVec qFull
    M.mulVec y 0 = 0 ∧
      ∀ i : Fin n, M.mulVec y i.succ =
        ((Matrix.vandermonde u * Matrix.diagonal (lagDiag u)).mulVec rhs) i.succ := by
  intro qFull y
  have hRR : Matrix.diagonal (lagDiag uR) * (Matrix.vandermonde uR).transpose * lagInvMat uR = 1 :=
    lagInvMat_mul_vandermonde_diag huR hsR
  have hRy :
      (Matrix.diagonal (lagDiag uR) * (Matrix.vandermonde uR).transpose).mulVec y = qFull := by
    dsimp only [y]; rw [Matrix.mulVec_mulVec, hRR, Matrix.one_mulVec]
  have hy0 : M.mulVec y 0 = 0 := by
    have h0 := congr_fun hRy 0
    simp only [Matrix.mulVec, dotProduct, Matrix.diagonal_mul, Matrix.transpose_apply,
      Matrix.vandermonde_apply, Fin.val_zero, pow_zero, mul_one, ← mul_sum, qFull,
      Fin.cases_zero] at h0
    have hsum0 : ∑ j : Fin (n + 1), y j = 0 :=
      (mul_eq_zero.mp h0).resolve_left (lagDiag_ne_zero huR 0)
    simpa [Matrix.mulVec, dotProduct, hM0] using hsum0
  refine ⟨hy0, fun i => ?_⟩
  set c0 : ℂ := (∑ s : Fin n, W 0 s.succ * q s) - rhs 0
  have hWq : W.mulVec qFull = fun r => rhs r + (u r)⁻¹ * c0 := by
    ext r
    refine Fin.cases ?_ (fun r0 => ?_) r
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, qFull, Fin.cases_zero,
        Fin.cases_succ, mul_zero, zero_add, hu_zero, inv_one, one_mul, c0]
      ring
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, qFull, Fin.cases_zero,
        Fin.cases_succ, mul_zero, zero_add, c0]
      have hs := hsys r0
      have hlin : ∑ s : Fin n, (W r0.succ s.succ - (u r0.succ)⁻¹ * W 0 s.succ) * q s =
          (∑ s : Fin n, W r0.succ s.succ * q s) -
            (u r0.succ)⁻¹ * (∑ s : Fin n, W 0 s.succ * q s) := by
        simp_rw [sub_mul, sum_sub_distrib, mul_assoc, ← mul_sum]
      rw [hlin] at hs
      linear_combination hs
  have hMy : M.mulVec y i.succ =
      ((Matrix.vandermonde u * Matrix.diagonal (lagDiag u)).mulVec (W.mulVec qFull)) i.succ := by
    have h1 : M.mulVec y i.succ =
        ((Matrix.vandermonde u * Matrix.diagonal (lagDiag u) * W *
          (Matrix.diagonal (lagDiag uR) * (Matrix.vandermonde uR).transpose)).mulVec y) i.succ := by
      simp only [Matrix.mulVec, dotProduct, hMi i]
    rw [h1, ← Matrix.mulVec_mulVec, hRy, ← Matrix.mulVec_mulVec]
  rw [hMy, hWq]
  have huinv_zero : ((Matrix.vandermonde u * Matrix.diagonal (lagDiag u)).mulVec
      (fun r => (u r)⁻¹)) i.succ = 0 := by
    set g : ℂ := (-1 : ℂ) ^ n * ∏ k : Fin (n + 1), u k
    have hg0 : g ≠ 0 := mul_ne_zero (pow_ne_zero n (by norm_num))
      (prod_ne_zero_iff.mpr fun k _ => hu0 k)
    have h1 := congr_fun (congr_fun (vandermonde_diag_mul_lagInvMat hu hsL) i.succ) 0
    rw [Matrix.mul_apply] at h1
    simp only [Matrix.transpose_apply, lagInvMat_zero hu0, Matrix.one_apply,
      Fin.succ_ne_zero, ↓reduceIte] at h1
    have h2 : g * ((Matrix.vandermonde u * Matrix.diagonal (lagDiag u)).mulVec
        (fun r => (u r)⁻¹)) i.succ = 0 := by
      rw [← h1, Matrix.mulVec, dotProduct, mul_sum]
      exact sum_congr rfl fun r _ => by dsimp only [g]; ring
    exact (mul_eq_zero.mp h2).resolve_left hg0
  have hadd : (fun r => rhs r + (u r)⁻¹ * c0) = rhs + c0 • (fun r => (u r)⁻¹) := by
    ext r; simp [mul_comm]
  rw [hadd, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, huinv_zero,
    smul_zero, add_zero]

/-- Proof of Sun's Conjecture 1: for `n > 1` with `p = 2*n + 1` prime,
`det [if i = 0 then 1 else (i - j) / p]_{0 ≤ i, j < n - 1} = -((p - 2) / 3) * deltaP p`. -/
private lemma conj1_eq_neg_floor_mul_delta {n : ℕ} (hn : 1 < n) (hp : (2 * n + 1).Prime) :
    (Matrix.of fun i j : Fin (n - 1) =>
      if i.val = 0 then (1 : ℤ) else jacobiSym ((i : ℤ) - (j : ℤ)) (2 * n + 1)).det =
      -((((2 * n + 1 - 2) / 3 : ℕ) : ℤ)) * deltaP (2 * n + 1) := by
  set p := 2 * n + 1
  have hgt : 3 < p := by omega
  have hp2 : p ≠ 2 := by omega
  have hn_eq : (p - 1) / 2 = n := by omega
  set lam : ℂ := (-1 : ℂ) ^ n
  have hlam2 : lam ^ 2 = 1 := by dsimp [lam]; rw [← pow_mul, mul_comm, pow_mul]; simp
  have hlam0 : lam ≠ 0 := pow_ne_zero n (by norm_num)
  have hlam_n : lam ^ n = lam := by
    dsimp only [lam]
    rcases Nat.even_or_odd n with hev | hod
    · rw [hev.neg_one_pow, one_pow]
    · rw [hod.neg_one_pow, hod.neg_one_pow]
  set u : Fin (n + 1) → ℂ := cycNodes p n
  have hu_inj : Function.Injective u := fun a b h =>
    Fin.ext (Fin.mk.inj (@cycNodes_injective p hp hp2 ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ h))
  have hu0 : ∀ k, u k ≠ 0 := fun _ => zpow_ne_zero _ (zeta_ne_zero p)
  set x : Fin n → ℂ := xNode p n
  have hx0 : ∀ k, x k ≠ 0 := fun k => xNode_ne_zero hp hp2 ⟨k.val, by omega⟩
  have hx_inj : Function.Injective x := fun a b h =>
    Fin.ext (Fin.mk.inj (@xNode_injective p hp hp2 ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ h))
  have hx_sq : ∀ k, x k ^ 2 = u k.succ := fun k => xNode_sq hp ⟨k.val, by omega⟩
  have hnondeg : ∀ r s, 1 + lam * x r * x s ≠ 0 := fun r s => by
    have h : ∀ (m : ℕ) (_ : (p - 1) / 2 = m) (a b : Fin m),
        1 + (-1 : ℂ) ^ m * xNode p m a * xNode p m b ≠ 0 := by
      rintro _ rfl a b; exact one_add_lam_xNode_ne_zero hp hp2 a b
    exact h n hn_eq r s
  set tau2 : ℂ := (jacobiSym 2 p : ℂ) * tau p
  have htau2_sq : tau2 ^ 2 = lam * (p : ℂ) := by
    dsimp only [tau2, lam]
    have hj2 : (jacobiSym 2 p : ℂ) ^ 2 = 1 := by
      exact_mod_cast jacobiSym_sq_one hp fun hd => by
        have := Nat.le_of_dvd (Nat.succ_pos 1) (Int.natCast_dvd_natCast.mp hd); omega
    rw [mul_pow, hj2, one_mul, tau_sq hp hp2, hn_eq]
  set alpha1 : ℂ := tau2 * zeta p ^ ((n : ℤ) * ((n : ℤ) + 1))
  have halpha1_ne : alpha1 ≠ 0 := mul_ne_zero
    (fun h => by
      rw [h, zero_pow two_ne_zero] at htau2_sq
      exact (mul_ne_zero hlam0 (Nat.cast_ne_zero.mpr hp.ne_zero)) htau2_sq.symm)
    (zpow_ne_zero _ (zeta_ne_zero p))
  set L : ℂ := lam ^ n * ∏ k : Fin n, x k
  set g0 : ℂ := (-1 : ℂ) ^ n * ∏ k : Fin n, x k
  have hg0_L : g0 = L := by dsimp [g0, L, lam]; rw [hlam_n]
  have hL_sq : L ^ 2 = zeta p ^ ((n : ℤ) * ((n : ℤ) + 1)) := by
    dsimp only [L]
    rw [hlam_n, mul_pow, hlam2, one_mul, ← prod_pow]
    have h1 : ∏ k : Fin n, x k ^ 2 = ∏ k : Fin n, zeta p ^ (2 * ((k.val + 1 : ℕ) : ℤ)) :=
      prod_congr rfl fun k _ => by rw [hx_sq k]; rfl
    rw [h1]
    have hsum : ∀ m : ℕ, ∏ k : Fin m, zeta p ^ (2 * ((k.val + 1 : ℕ) : ℤ)) =
        zeta p ^ ((m : ℤ) * ((m : ℤ) + 1)) := by
      intro m; induction m with
      | zero => simp
      | succ d ih =>
        rw [Fin.prod_univ_castSucc]; dsimp only [Fin.val_castSucc]
        rw [ih, ← zpow_add₀ (zeta_ne_zero p)]
        congr 1; simp only [Fin.val_last]; push_cast; ring
    exact hsum n
  have hL_ne : L ≠ 0 := fun h =>
    zpow_ne_zero ((n : ℤ) * ((n : ℤ) + 1)) (zeta_ne_zero p)
      (by rw [← hL_sq, h, zero_pow two_ne_zero])
  set A : Fin n → ℂ := fun s => (∏ k : Fin n, (1 + lam * x k * x s)) * lagDiag x s
  set p1 : ℂ := ∑ k : Fin n, (x k + lam * (x k)⁻¹)
  set p2 : ℂ := ∑ k : Fin n, (x k ^ 2 - (x k)⁻¹ ^ 2)
  set p3 : ℂ := ∑ k : Fin n, (x k ^ 3 + lam * (x k)⁻¹ ^ 3)
  set u1 : ℂ := lam * p1
  set u2 : ℂ := (u1 ^ 2 - p2) / 2
  rcases phi_partial_fraction_and_moments lam hlam2 x hx0 hx_inj hnondeg with
    ⟨hsys0, hsys2, hcm1, hcm2, hc0, hc1, hc2⟩
  have hp_odd_sum : ∀ m : ℕ,
      ∑ k : Fin n, ((x k) ^ (2 * m + 1) + lam * ((x k)⁻¹) ^ (2 * m + 1)) =
        (jacobiSym ((2 * m + 1 : ℕ) : ℤ) p : ℂ) * tau p := by
    intro m
    rw [← gauss_shift hp hp2 ((2 * m + 1 : ℕ) : ℤ)]
    have hunion : Icc 1 (p - 1) = Icc 1 n ∪ Icc (n + 1) (p - 1) := by
      ext a; simp only [mem_Icc, mem_union]; omega
    have hdis : Disjoint (Icc 1 n) (Icc (n + 1) (p - 1)) := by
      rw [disjoint_left]; intro a a1 a2; simp only [mem_Icc] at a1 a2; omega
    have h2s : ∑ a ∈ Icc (n + 1) (p - 1),
        (jacobiSym (a : ℤ) p : ℂ) * zeta p ^ ((a : ℤ) * ((2 * m + 1 : ℕ) : ℤ)) =
        ∑ a ∈ Icc 1 n, lam * (jacobiSym (a : ℤ) p : ℂ) *
          zeta p ^ (-((a : ℤ) * ((2 * m + 1 : ℕ) : ℤ))) := by
      refine sum_bij (fun a _ => p - a) (fun a ha => by rw [mem_Icc] at ha ⊢; omega)
        (fun a1 h1 a2 h2 h => by rw [mem_Icc] at h1 h2; omega)
        (fun r hr => ⟨p - r, by rw [mem_Icc] at hr ⊢; omega, by rw [mem_Icc] at hr; omega⟩)
        (fun a ha => ?_)
      rw [mem_Icc] at ha
      set r := p - a
      have har : (a : ℤ) = (p : ℤ) + (-1) * (r : ℤ) := by omega
      have hj : (jacobiSym (a : ℤ) p : ℂ) = lam * (jacobiSym (r : ℤ) p : ℂ) := by
        have : jacobiSym (a : ℤ) p = (-1 : ℤ) ^ n * jacobiSym (r : ℤ) p := by
          rw [har, jacobiSym_mod_add_p, jacobiSym.mul_left, jacobiSym_neg_one_prime hp hp2, hn_eq]
        dsimp only [lam]; exact_mod_cast this
      have hz : zeta p ^ ((a : ℤ) * ((2 * m + 1 : ℕ) : ℤ)) =
          zeta p ^ (-((r : ℤ) * ((2 * m + 1 : ℕ) : ℤ))) :=
        (zeta_zpow_eq_iff hp.pos _ _).mpr ⟨((2 * m + 1 : ℕ) : ℤ), by rw [har]; ring⟩
      rw [hj, hz]
    rw [hunion, sum_union hdis, h2s, ← sum_add_distrib]
    refine sum_bij (fun (k : Fin n) _ => k.val + 1)
      (fun k _ => mem_Icc.mpr ⟨Nat.succ_pos _, by omega⟩)
      (fun _ _ _ _ h => Fin.ext (by omega))
      (fun a ha => ⟨⟨a - 1, by have := mem_Icc.mp ha; omega⟩, mem_univ _,
        Nat.sub_add_cancel (mem_Icc.mp ha).1⟩)
      (fun k _ => ?_)
    have hnd : ¬ (p : ℤ) ∣ ((k.val + 1 : ℕ) : ℤ) := fun hd =>
      Nat.not_dvd_of_pos_of_lt (Nat.succ_pos k.val) (by have := k.isLt; omega)
        (Int.natCast_dvd_natCast.mp hd)
    have hchi_odd : (jacobiSym ((k.val + 1 : ℕ) : ℤ) p : ℂ) ^ (2 * m + 1) =
        (jacobiSym ((k.val + 1 : ℕ) : ℤ) p : ℂ) := by
      rw [pow_succ, pow_mul, show (jacobiSym ((k.val + 1 : ℕ) : ℤ) p : ℂ) ^ 2 = 1 by
        exact_mod_cast jacobiSym_sq_one hp hnd, one_pow, one_mul]
    have hchi_inv : ((jacobiSym ((k.val + 1 : ℕ) : ℤ) p : ℂ))⁻¹ =
        (jacobiSym ((k.val + 1 : ℕ) : ℤ) p : ℂ) := by
      rcases jacobiSym_eq_one_or_neg_one hp hnd with h | h <;> (rw [h]; simp)
    change (x k) ^ (2 * m + 1) + lam * (x k)⁻¹ ^ (2 * m + 1) = _
    dsimp only [x, xNode]
    rw [mul_pow, mul_inv, mul_pow, hchi_inv, hchi_odd, ← zpow_natCast _ (2 * m + 1), ← zpow_mul,
      ← zpow_neg, ← zpow_natCast _ (2 * m + 1), ← zpow_mul,
      show -((k.val + 1 : ℕ) : ℤ) * ((2 * m + 1 : ℕ) : ℤ) =
        -(((k.val + 1 : ℕ) : ℤ) * ((2 * m + 1 : ℕ) : ℤ)) by ring,
      ← mul_assoc]
  have hp1_val : p1 = tau p := by simpa [p1] using hp_odd_sum 0
  have hp3_val : p3 = (jacobiSym 3 p : ℂ) * tau p := by simpa [p3] using hp_odd_sum 1
  set MC : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := (mpMat p n).map Int.cast
  let t0 : Fin n → ℂ := fun s => -g0 * A s * (x s)⁻¹
  let t2 : Fin n → ℂ := fun s =>
    g0 * A s * (-(x s)⁻¹ ^ 3 + u1 * (x s)⁻¹ ^ 2 + (u2 - u1 ^ 2) * (x s)⁻¹)
  let q0 : Fin n → ℂ := fun s => lam * alpha1⁻¹ * x s * t0 s
  let q2 : Fin n → ℂ := fun s => lam * alpha1⁻¹ * x s * t2 s
  let y0 : Fin (n + 1) → ℂ := (lagInvMat u).mulVec (Fin.cases 0 q0)
  let y2 : Fin (n + 1) → ℂ := (lagInvMat u).mulVec (Fin.cases 0 q2)
  set S1 : ℂ := ∑ k : Fin (n + 1), u k
  let y1 : Fin (n + 1) → ℂ := fun j => y2 j - (S1 - 1) * y0 j
  have htf_i : ∀ (i : Fin n) (j : Fin (n + 1)),
      MC i.succ j = (Matrix.vandermonde u * Matrix.diagonal (lagDiag u) *
        (alpha1 • uToep p n) *
          (Matrix.diagonal (lagDiag u) * (Matrix.vandermonde u).transpose)) i.succ j := by
    intro i j
    have htf : ∀ (m : ℕ) (_ : (p - 1) / 2 = m) (a b : Fin (m + 1)),
        (jacobiSym ((a : ℤ) - (b : ℤ)) p : ℂ) =
          (((jacobiSym 2 p : ℂ) * tau p * zeta p ^ ((m : ℤ) * ((m : ℤ) + 1))) •
            (Matrix.vandermonde (cycNodes p m) * Matrix.diagonal (lagDiag (cycNodes p m)) *
              uToep p m * (Matrix.diagonal (lagDiag (cycNodes p m)) *
                (Matrix.vandermonde (cycNodes p m)).transpose))) a b := by
      rintro _ rfl a b; exact congr_fun (congr_fun (toeplitz_factorization hp hp2) a) b
    have h2 := htf n hn_eq i.succ j
    simp only [MC, mpMat, Matrix.map_apply, Matrix.of_apply, Fin.val_succ, Nat.succ_ne_zero,
      ↓reduceIte, Matrix.mul_smul, Matrix.smul_mul] at h2 ⊢
    exact h2
  have huToep_sub : ∀ r s : Fin n,
      (alpha1 • uToep p n) r.succ s.succ - (u r.succ)⁻¹ * (alpha1 • uToep p n) 0 s.succ =
        alpha1 * (lam * (1 - (u r.succ)⁻¹) / (x s * (1 + lam * x r * x s))) := by
    intro r s
    have hsub : ∀ (m : ℕ) (_ : (p - 1) / 2 = m) (a b : Fin m),
        uToep p m a.succ b.succ - (cycNodes p m a.succ)⁻¹ * uToep p m 0 b.succ =
          (-1 : ℂ) ^ m * (1 - (cycNodes p m a.succ)⁻¹) /
            (xNode p m b * (1 + (-1 : ℂ) ^ m * xNode p m a * xNode p m b)) := by
      rintro _ rfl a b; exact uToep_row_sub hp hp2 a b
    simp only [Matrix.smul_apply, smul_eq_mul]
    rw [show alpha1 * uToep p n r.succ s.succ - (u r.succ)⁻¹ * (alpha1 * uToep p n 0 s.succ) =
      alpha1 * (uToep p n r.succ s.succ - (u r.succ)⁻¹ * uToep p n 0 s.succ) by ring]
    exact congr_arg (alpha1 * ·) (hsub n hn_eq r s)
  have hsol0 := firstRowOnes_solve hu_inj hu_inj (cycNodes_vsym p n) (cycNodes_vsym p n) hu0
    (by simp [u, cycNodes])
    (by simp [u, cycNodes]) (alpha1 • uToep p n) MC (fun j => by simp [MC, mpMat]) htf_i
    q0 (fun _ => 1) (fun r => by
      simp_rw [huToep_sub r]
      have hrew : ∑ s : Fin n,
          alpha1 * (lam * (1 - (u r.succ)⁻¹) / (x s * (1 + lam * x r * x s))) * q0 s =
          (1 - (u r.succ)⁻¹) * ∑ s : Fin n, t0 s / (1 + lam * x r * x s) := by
        rw [mul_sum]; refine sum_congr rfl fun s _ => ?_
        dsimp only [q0]; have hxs := hx0 s; have hd := hnondeg r s
        rcases sq_eq_one_iff.mp hlam2 with hL | hL <;>
          (rw [hL] at hd ⊢; field_simp [halpha1_ne, hxs, hd])
      rw [hrew, hsys0 r]; ring)
  have hsol2 := firstRowOnes_solve hu_inj hu_inj (cycNodes_vsym p n) (cycNodes_vsym p n) hu0
    (by simp [u, cycNodes])
    (by simp [u, cycNodes]) (alpha1 • uToep p n) MC (fun j => by simp [MC, mpMat]) htf_i
    q2 (fun k => u k - 1) (fun r => by
      simp_rw [huToep_sub r]
      have hrew : ∑ s : Fin n,
          alpha1 * (lam * (1 - (u r.succ)⁻¹) / (x s * (1 + lam * x r * x s))) * q2 s =
          (1 - (u r.succ)⁻¹) * ∑ s : Fin n, t2 s / (1 + lam * x r * x s) := by
        rw [mul_sum]; refine sum_congr rfl fun s _ => ?_
        dsimp only [q2]; have hxs := hx0 s; have hd := hnondeg r s
        rcases sq_eq_one_iff.mp hlam2 with hL | hL <;>
          (rw [hL] at hd ⊢; field_simp [halpha1_ne, hxs, hd])
      rw [hrew, hsys2 r, hx_sq r, show u 0 = 1 by simp [u, cycNodes]]
      have hur := hu0 r.succ; field_simp [hur]; ring)
  set iPen : Fin (n + 1) := ⟨n - 1, by omega⟩
  have hVD_1 : ∀ i : Fin (n + 1),
      (Matrix.vandermonde u * Matrix.diagonal (lagDiag u)).mulVec (fun _ => 1) i =
        if i = Fin.last n then 1 else 0 := by
    intro i
    have h := congr_fun (congr_fun
      (vandermonde_diag_mul_lagInvMat hu_inj (cycNodes_vsym p n)) i) (Fin.last n)
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, lagInvMat_last, Matrix.one_apply] using h
  have hVD_pen : ∀ i : Fin (n + 1),
      (Matrix.vandermonde u * Matrix.diagonal (lagDiag u)).mulVec (fun k => u k - S1) i =
        if i = iPen then 1 else 0 := by
    intro i
    have h := congr_fun (congr_fun
      (vandermonde_diag_mul_lagInvMat hu_inj (cycNodes_vsym p n)) i) iPen
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, lagInvMat_penult (by omega : 1 ≤ n),
      S1, Matrix.one_apply, iPen] using h
  have hMC_y0 : ∀ i : Fin (n + 1), MC.mulVec y0 i = if i = Fin.last n then 1 else 0 := by
    intro i; refine Fin.cases ?_ (fun i0 => ?_) i
    · rw [hsol0.1, if_neg (by simp [Fin.ext_iff]; omega)]
    · exact (hsol0.2 i0).trans (hVD_1 i0.succ)
  have hMC_y1 : ∀ i : Fin (n + 1), MC.mulVec y1 i = if i = iPen then 1 else 0 := by
    intro i
    have hy1_eq : y1 = y2 - (S1 - 1) • y0 := rfl
    rw [hy1_eq, Matrix.mulVec_sub, Matrix.mulVec_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    refine Fin.cases ?_ (fun i0 => ?_) i
    · have hne : (0 : Fin (n + 1)) ≠ iPen := by
        intro h; have := congr_arg Fin.val h; simp [iPen] at this; omega
      rw [hsol2.1, hsol0.1, mul_zero, sub_zero, if_neg hne]
    · rw [hsol2.2 i0, hsol0.2 i0, ← hVD_pen i0.succ]
      have hlin : (fun k => u k - S1) =
          (fun k => u k - 1) - (S1 - 1) • (fun _ : Fin (n + 1) => (1 : ℂ)) := by
        ext k; simp
      rw [hlin, Matrix.mulVec_sub, Matrix.mulVec_smul]; simp
  set AC : Matrix (Fin (n - 1)) (Fin (n - 1)) ℂ :=
    Matrix.of fun i j => if i.val = 0 then 1 else (jacobiSym ((i : ℤ) - (j : ℤ)) p : ℂ)
  have hjacobi : AC.det = MC.det * (y1 iPen * y0 (Fin.last n) - y1 (Fin.last n) * y0 iPen) := by
    let e : Fin (n - 1) ⊕ Fin 2 ≃ Fin (n + 1) :=
      (finSumFinEquiv (m := n - 1) (n := 2)).trans (finCongr (by omega))
    have he_r0 : e (Sum.inr 0) = iPen := by ext; simp [e, finSumFinEquiv, iPen]
    have he_r1 : e (Sum.inr 1) = Fin.last n := by ext; simp [e, finSumFinEquiv]; omega
    have he_l : ∀ i : Fin (n - 1), (e (Sum.inl i)).val = i.val := fun i => by
      simp [e, finSumFinEquiv]
    let B : Matrix (Fin (n - 1) ⊕ Fin 2) (Fin (n - 1) ⊕ Fin 2) ℂ :=
      Matrix.fromBlocks 1
        (Matrix.of fun (i : Fin (n - 1)) (b : Fin 2) =>
          if b.val = 0 then y1 (e (Sum.inl i)) else y0 (e (Sum.inl i)))
        0
        (Matrix.of fun (a b : Fin 2) =>
          if b.val = 0 then y1 (e (Sum.inr a)) else y0 (e (Sum.inr a)))
    have hB_det : B.det = y1 iPen * y0 (Fin.last n) - y1 (Fin.last n) * y0 iPen := by
      dsimp only [B]
      rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul, Matrix.det_fin_two]
      simp [he_r0, he_r1]; ring
    set Mre := MC.submatrix e e
    have hMre_det : Mre.det = MC.det := Matrix.det_reindex_self e.symm MC
    have hcol : ∀ (x : Fin (n - 1) ⊕ Fin 2) (b : Fin 2),
        (Mre * B) x (Sum.inr b) = if x = Sum.inr b then 1 else 0 := by
      intro x b
      have hsum : (Mre * B) x (Sum.inr b) =
          MC.mulVec (if b.val = 0 then y1 else y0) (e x) := by
        simp only [Matrix.mul_apply, Fintype.sum_sum_type, Mre, Matrix.submatrix_apply, B,
          Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂, Matrix.of_apply,
          Matrix.mulVec, dotProduct]
        rw [← e.sum_comp (fun j => MC (e x) j * (if b.val = 0 then y1 else y0) j),
          Fintype.sum_sum_type]
        congr 1 <;> refine sum_congr rfl fun t _ => by split_ifs <;> rfl
      rw [hsum]
      rcases b with ⟨_ | ⟨_ | kb⟩, hkb⟩
      · simp only [↓reduceIte, hMC_y1, ← he_r0, e.apply_eq_iff_eq]; rfl
      · dsimp only; rw [if_neg (Nat.succ_ne_zero 0), hMC_y0, ← he_r1]; simp [e.apply_eq_iff_eq]
      · omega
    have hprod_blk : Mre * B = Matrix.fromBlocks AC 0
        (Matrix.of fun (a : Fin 2) (j : Fin (n - 1)) => Mre (Sum.inr a) (Sum.inl j)) 1 := by
      ext (i | a) (j | b)
      · have he0 : e (Sum.inl i) = 0 ↔ i.val = 0 := by rw [Fin.ext_iff, he_l i]; rfl
        simp [Matrix.mul_apply, Fintype.sum_sum_type, B, Matrix.one_apply, Mre, MC, mpMat, AC,
          he_l, he0]
      · simpa using hcol (Sum.inl i) b
      · simp [Matrix.mul_apply, Fintype.sum_sum_type, B, Matrix.one_apply]
      · simpa [Matrix.one_apply] using hcol (Sum.inr a) b
    have hdet_eq := congr_arg Matrix.det hprod_blk
    rw [Matrix.det_mul, hMre_det, hB_det, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one,
      mul_one] at hdet_eq
    exact hdet_eq.symm
  have hlast_eval : ∀ q : Fin n → ℂ,
      (lagInvMat u).mulVec (Fin.cases 0 q) (Fin.last n) = ∑ s : Fin n, q s := fun q => by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, lagInvMat_last]
  have hpen_eval : ∀ q : Fin n → ℂ,
      (lagInvMat u).mulVec (Fin.cases 0 q) iPen =
        (∑ s : Fin n, x s ^ 2 * q s) - S1 * (∑ s : Fin n, q s) := fun q => by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.cases_zero, Fin.cases_succ,
      mul_zero, zero_add, iPen, lagInvMat_penult (by omega : 1 ≤ n), S1, hx_sq, sub_mul,
      sum_sub_distrib, ← mul_sum]
  have hdet2 : y1 iPen * y0 (Fin.last n) - y1 (Fin.last n) * y0 iPen =
      -((((p - 2) / 3 : ℕ) : ℂ)) := by
    have hsimp1 : y1 iPen * y0 (Fin.last n) - y1 (Fin.last n) * y0 iPen =
        (∑ s : Fin n, x s ^ 2 * q2 s) * (∑ s : Fin n, q0 s) -
          (∑ s : Fin n, q2 s) * (∑ s : Fin n, x s ^ 2 * q0 s) := by
      dsimp only [y1, y0, y2]
      rw [hlast_eval q0, hlast_eval q2, hpen_eval q0, hpen_eval q2]; ring
    rw [hsimp1]
    set cm2 := ∑ s : Fin n, A s * (x s)⁻¹ ^ 2
    set cm1 := ∑ s : Fin n, A s * (x s)⁻¹
    set c0 := ∑ s : Fin n, A s
    set c1 := ∑ s : Fin n, A s * x s
    set c2 := ∑ s : Fin n, A s * x s ^ 2
    set k0 := u2 - u1 ^ 2
    set sc := lam * alpha1⁻¹ * L
    have hs_q0 : ∑ s : Fin n, q0 s = sc * (-c0) := by
      dsimp only [q0, t0, sc, c0]; rw [hg0_L, mul_neg, mul_sum, ← sum_neg_distrib]
      refine sum_congr rfl fun s _ => by have h := hx0 s; field_simp [h]
    have hs_xq0 : ∑ s : Fin n, x s ^ 2 * q0 s = sc * (-c2) := by
      dsimp only [q0, t0, sc, c2]; rw [hg0_L, mul_neg, mul_sum, ← sum_neg_distrib]
      refine sum_congr rfl fun s _ => by have h := hx0 s; field_simp [h]
    have hs_q2 : ∑ s : Fin n, q2 s = sc * (-cm2 + u1 * cm1 + k0 * c0) := by
      dsimp only [q2, t2, sc, cm2, cm1, c0]; rw [hg0_L]
      have : -∑ s : Fin n, A s * (x s)⁻¹ ^ 2 + u1 * ∑ s : Fin n, A s * (x s)⁻¹ +
          k0 * ∑ s : Fin n, A s =
          ∑ s : Fin n, (-(A s * (x s)⁻¹ ^ 2) + u1 * (A s * (x s)⁻¹) + k0 * A s) := by
        rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← sum_neg_distrib]
      rw [this, mul_sum]
      refine sum_congr rfl fun s _ => by dsimp only [k0]; have h := hx0 s; field_simp [h]
    have hs_xq2 : ∑ s : Fin n, x s ^ 2 * q2 s = sc * (-c0 + u1 * c1 + k0 * c2) := by
      dsimp only [q2, t2, sc, c0, c1, c2]; rw [hg0_L]
      have : -∑ s : Fin n, A s + u1 * ∑ s : Fin n, A s * x s + k0 * ∑ s : Fin n, A s * x s ^ 2 =
          ∑ s : Fin n, (-A s + u1 * (A s * x s) + k0 * (A s * x s ^ 2)) := by
        rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← sum_neg_distrib]
      rw [this, mul_sum]
      refine sum_congr rfl fun s _ => by dsimp only [k0]; have h := hx0 s; field_simp [h]
    have hsc2 : sc ^ 2 = (lam * (p : ℂ) * L ^ 2)⁻¹ := by
      dsimp only [sc, alpha1]
      rw [mul_pow, mul_pow, hlam2, one_mul, inv_pow, mul_pow, htau2_sq, ← hL_sq]
      have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      field_simp [hlam0, hpC, hL_ne]
    have hcm_comb : -cm2 + u1 * cm1 = u1 * L := by
      rw [show cm2 = -(u1 * g0⁻¹) from hcm2, show cm1 = L - g0⁻¹ from hcm1, hg0_L]
      field_simp [hL_ne]; ring
    have hp1_sq : p1 ^ 2 = lam * (p : ℂ) := by rw [hp1_val, tau_sq hp hp2, hn_eq]
    have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have halg : sc * (-c0 + u1 * c1 + k0 * c2) * (sc * (-c0)) -
        sc * (-cm2 + u1 * cm1 + k0 * c0) * (sc * (-c2)) =
        1 - (p : ℂ) / 3 + lam * (jacobiSym 3 p : ℂ) / 3 := by
      have hcancel : sc * (-c0 + u1 * c1 + k0 * c2) * (sc * (-c0)) -
          sc * (-cm2 + u1 * cm1 + k0 * c0) * (sc * (-c2)) =
          sc ^ 2 * (c0 ^ 2 - u1 * c1 * c0 + (-cm2 + u1 * cm1) * c2) := by ring
      rw [hcancel, hcm_comb, hsc2]
      rw [show c0 = L * p1 from hc0, show c1 = L * (p1 ^ 2 + p2) / 2 from hc1,
        show c2 = L * (p1 ^ 3 + 3 * p1 * p2 + 2 * p3) / 6 from hc2]; dsimp only [u1]
      have hp1p3 : p1 * p3 = (jacobiSym 3 p : ℂ) * (lam * (p : ℂ)) := by
        rw [hp1_val, hp3_val, mul_left_comm, ← sq, tau_sq hp hp2, hn_eq]
      have hnum : (L * p1) ^ 2 - lam * p1 * (L * (p1 ^ 2 + p2) / 2) * (L * p1) +
          lam * p1 * L * (L * (p1 ^ 3 + 3 * p1 * p2 + 2 * p3) / 6) =
          L ^ 2 * (p1 ^ 2 - lam * (p1 ^ 2) ^ 2 / 3 + lam * (p1 * p3) / 3) := by ring
      rw [hnum, hp1_sq, hp1p3]
      rcases sq_eq_one_iff.mp hlam2 with hL | hL
      · rw [hL]; field_simp [hp_ne, hL_ne]
      · rw [hL]; field_simp [hp_ne, hL_ne]; ring
    rw [hs_q0, hs_xq0, hs_q2, hs_xq2, halg]
    have hqr : lam * (jacobiSym 3 p : ℂ) = (jacobiSym (p : ℤ) 3 : ℂ) := by
      have := jacobiSym_three_mul_neg_one hp hgt
      rw [hn_eq] at this; dsimp only [lam]; exact_mod_cast this
    rw [hqr]
    have hfloor : (3 : ℤ) - (p : ℤ) + jacobiSym (p : ℤ) 3 = -3 * (((p - 2) / 3 : ℕ) : ℤ) := by
      have hmod3 : p % 3 = 1 ∨ p % 3 = 2 := by
        have hne0 : p % 3 ≠ 0 := fun h0 => by
          rcases hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
        omega
      rw [jacobiSym.mod_left (p : ℤ) 3]
      rcases hmod3 with h1 | h2
      · have hm : (p : ℤ) % (3 : ℕ) = 1 := by omega
        rw [hm, jacobiSym.one_left 3]; omega
      · have hm : (p : ℤ) % (3 : ℕ) = 2 := by omega
        have hj2 : jacobiSym 2 3 = -1 := by
          rw [jacobiSym.at_two (⟨1, rfl⟩ : Odd 3), ZMod.χ₈_nat_eq_if_mod_eight]; norm_num
        rw [hm, hj2]; omega
    have hflC : (3 : ℂ) - (p : ℂ) + (jacobiSym (p : ℤ) 3 : ℂ) =
        -3 * (((p - 2) / 3 : ℕ) : ℂ) := by
      have := congr_arg (Int.cast : ℤ → ℂ) hfloor; push_cast at this; exact this
    linear_combination hflC / 3
  rw [hdet2] at hjacobi
  have hAC : AC.det =
      (((Matrix.of fun i j : Fin (n - 1) =>
        if i.val = 0 then (1 : ℤ) else jacobiSym ((i : ℤ) - (j : ℤ)) p).det : ℤ) : ℂ) := by
    let Amat : Matrix (Fin (n - 1)) (Fin (n - 1)) ℤ :=
      Matrix.of fun i j => if i.val = 0 then (1 : ℤ) else jacobiSym ((i : ℤ) - (j : ℤ)) p
    have h1 : AC = Amat.map Int.cast := by ext i j; simp [AC, Amat]
    rw [h1]; exact ((Int.castRingHom ℂ).map_det Amat).symm
  have hMC : MC.det = (deltaP p : ℂ) := by
    have h1 : MC.det = ((mpMat p n).det : ℂ) := by
      simpa [MC] using ((Int.castRingHom ℂ).map_det (mpMat p n)).symm
    have h2 := mpMat_det_eq hp hgt; rw [hn_eq] at h2
    rw [h1, h2]
  rw [hAC, hMC] at hjacobi
  have hZ : (Matrix.of fun i j : Fin (n - 1) =>
      if i.val = 0 then (1 : ℤ) else jacobiSym ((i : ℤ) - (j : ℤ)) p).det =
      -(((p - 2) / 3 : ℕ) : ℤ) * deltaP p := by
    exact_mod_cast (show (((Matrix.of fun i j : Fin (n - 1) =>
        if i.val = 0 then (1 : ℤ) else jacobiSym ((i : ℤ) - (j : ℤ)) p).det : ℤ) : ℂ) =
      -(((p - 2) / 3 : ℕ) : ℂ) * (deltaP p : ℂ) by linear_combination hjacobi)
  exact hZ

/-! ## Section 7. Proof of Sun's Conjecture 2 (`det S(p)` and `det T(p) = -2 * det S(p)`) -/

private lemma conj2_detT_and_detS {p : ℕ} (hp : p.Prime) (hgt : 3 < p) :
    let n := (p - 1) / 2
    let tMat : Matrix (Fin n) (Fin n) ℤ :=
      Matrix.of fun i j => if i.val = 0 then 1 else jacobiSym ((i : ℤ) + (j : ℤ)) p
    let sMat : Matrix (Fin (n - 1)) (Fin (n - 1)) ℤ :=
      Matrix.of fun i j =>
        if i.val = 0 then 1 else jacobiSym (((i : ℤ) + 1) + ((j : ℤ) + 1)) p
    tMat.det = (-1 : ℤ) ^ n * (2 : ℤ) ^ (n - 1) * deltaP p ∧
      tMat.det = -2 * sMat.det := by
  intro n tMat sMat
  have hp2 : p ≠ 2 := by omega
  have hpn : p = 2 * n + 1 := by rcases hp.odd_of_ne_two hp2 with ⟨k, rfl⟩; omega
  have hn1 : 2 ≤ n := by omega
  set u := cycNodes p n
  set ub := cycNodesBar p n
  have hu_inj := cycNodes_injective hp hp2
  have hub_inj := cycNodesBar_injective hp hp2
  have hu0 : ∀ k, u k ≠ 0 := fun _ => zpow_ne_zero _ (zeta_ne_zero p)
  have hub0 : ∀ k, ub k ≠ 0 := fun _ => zpow_ne_zero _ (zeta_ne_zero p)
  set lamZ : ℤ := (-1 : ℤ) ^ n
  set lam : ℂ := (-1 : ℂ) ^ n
  have hlamZ_pm : lamZ = 1 ∨ lamZ = -1 := neg_one_pow_eq_or ℤ n
  have hlamZ_sq : lamZ ^ 2 = 1 := by rcases hlamZ_pm with h | h <;> simp [h]
  have hlam2 : lam ^ 2 = 1 := by dsimp only [lam, lamZ] at hlamZ_sq ⊢; exact_mod_cast hlamZ_sq
  set tau2 : ℂ := (jacobiSym 2 p : ℂ) * tau p
  set beta : ℂ := -lam * tau2
  have htau2_ne : tau2 ≠ 0 := mul_ne_zero
    (by rw [Int.cast_ne_zero, Ne, jacobiSym_prime_eq_zero_iff hp]; intro hd
        have := Nat.le_of_dvd (Nat.succ_pos 1) (Int.natCast_dvd_natCast.mp hd); omega)
    (tau_ne_zero hp hp2)
  have hbeta_ne : beta ≠ 0 := mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero n (by norm_num))) htau2_ne
  let chi : Fin n → ℤ := fun k => jacobiSym ((k.val + 1 : ℕ) : ℤ) p
  have hchi_pm : ∀ k : Fin n, chi k = 1 ∨ chi k = -1 := fun k =>
    jacobiSym_eq_one_or_neg_one hp fun hd =>
      Nat.not_dvd_of_pos_of_lt (Nat.succ_pos k.val) (by have := k.isLt; omega)
        (Int.natCast_dvd_natCast.mp hd)
  let Iset : ℤ → Finset (Fin n) := fun e => (univ : Finset (Fin n)).filter (fun k => chi k = e)
  have hcard_eps : ∀ e : ℤ, (e = 1 ∨ e = -1) → (Iset e).card = (Iset (-lamZ * e)).card := by
    intro e he
    have hmod4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
    rcases hmod4 with hm1 | hm3
    · have hl1 : lamZ = 1 := (show Even n from ⟨p / 4, by omega⟩).neg_one_pow
      rw [hl1, neg_one_mul]
      have hbij : ∀ s : ℤ, (Iset s).card =
          ((Icc 1 n).filter (fun k : ℕ => jacobiSym (k : ℤ) p = s)).card := fun s =>
        card_bij (fun i _ => i.val + 1)
          (fun i hi => mem_filter.mpr
            ⟨mem_Icc.mpr ⟨Nat.succ_pos _, by omega⟩, (mem_filter.mp hi).2⟩)
          (fun i1 _ i2 _ h => Fin.ext (by omega))
          (fun k hk => ⟨⟨k - 1, by have := (mem_Icc.mp (mem_filter.mp hk).1).2; omega⟩,
            mem_filter.mpr ⟨mem_univ _, by
              change jacobiSym ((k - 1 + 1 : ℕ) : ℤ) p = s
              rw [Nat.sub_add_cancel (mem_Icc.mp (mem_filter.mp hk).1).1]
              exact (mem_filter.mp hk).2⟩,
            Nat.sub_add_cancel (mem_Icc.mp (mem_filter.mp hk).1).1⟩)
      rcases he with rfl | rfl
      · rw [hbij 1, hbij (-1)]; exact card_qr_eq_card_nqr_half hp hm1
      · rw [neg_neg, hbij (-1), hbij 1]; exact (card_qr_eq_card_nqr_half hp hm1).symm
    · have hlm1 : lamZ = -1 := (show Odd n from ⟨p / 4, by omega⟩).neg_one_pow
      rw [hlm1, neg_neg, one_mul]
  let res : Fin n → ℂ := fun l =>
    let e : ℤ := -lamZ * chi l
    (∏ k ∈ Iset e, (ub l.succ - u k.succ)) *
      (∏ l' ∈ (Iset (chi l)).erase l, (ub l.succ - ub l'.succ))⁻¹
  let q : Fin n → ℂ := fun l =>
    (((-lamZ * chi l : ℤ) : ℂ) / (2 * beta)) * res l
  have hblock : ∀ e : ℤ, (e = 1 ∨ e = -1) →
      (∀ k ∈ Iset e, ∑ l ∈ Iset (-lamZ * e), res l / (ub l.succ - u k.succ) = 1) ∧
      (∑ l ∈ Iset (-lamZ * e), res l =
        (∑ l ∈ Iset (-lamZ * e), ub l.succ) - (∑ k ∈ Iset e, u k.succ)) ∧
      (∑ l ∈ Iset (-lamZ * e), res l * (ub l.succ)⁻¹ =
        1 - (∏ k ∈ Iset e, u k.succ) * (∏ l ∈ Iset (-lamZ * e), (ub l.succ)⁻¹)) := by
    intro e he
    set m := (Iset e).card
    let ek : Fin m ≃ {k : Fin n // k ∈ Iset e} := (Iset e).equivFin.symm
    let el : Fin m ≃ {l : Fin n // l ∈ Iset (-lamZ * e)} :=
      (finCongr (hcard_eps e he)).trans (Iset (-lamZ * e)).equivFin.symm
    let a : Fin m → ℂ := fun i => u (ek i).1.succ
    let b : Fin m → ℂ := fun j => ub (el j).1.succ
    have hb_inj : Function.Injective b := fun j1 j2 h =>
      el.injective (Subtype.ext (Fin.succ_inj.mp (hub_inj h)))
    have hres_el : ∀ j : Fin m, res (el j).1 = (∏ i : Fin m, (b j - a i)) * lagDiag b j := by
      intro j
      have hcl : chi (el j).1 = -lamZ * e := (mem_filter.mp (el j).2).2
      have he_back : -lamZ * chi (el j).1 = e := by
        rw [hcl]; linear_combination e * hlamZ_sq
      dsimp only [res, lagDiag]
      rw [he_back, hcl]
      congr 1
      · symm
        exact prod_bij (fun i _ => (ek i).1) (fun i _ => (ek i).2)
          (fun i1 _ i2 _ h => ek.injective (Subtype.ext h))
          (fun k hk => ⟨ek.symm ⟨k, hk⟩, mem_univ _, by simp⟩)
          (fun _ _ => rfl)
      · congr 1; symm
        refine prod_bij (fun j' _ => (el j').1)
          (fun j' hj' => mem_erase.mpr
            ⟨fun h => (mem_erase.mp hj').1 (el.injective (Subtype.ext h)), (el j').2⟩)
          (fun j1 _ j2 _ h => el.injective (Subtype.ext h))
          (fun l' hl' => ⟨el.symm ⟨l', (mem_erase.mp hl').2⟩,
            mem_erase.mpr ⟨fun h => (mem_erase.mp hl').1 (by
              have := congr_arg (fun t => (el t).1) h; simpa using this), mem_univ _⟩,
            by simp⟩)
          (fun _ _ => rfl)
    have hsum_el : ∀ g : Fin n → ℂ, ∑ l ∈ Iset (-lamZ * e), g l = ∑ j : Fin m, g (el j).1 :=
      fun g => (sum_bij (fun j _ => (el j).1) (fun j _ => (el j).2)
        (fun j1 _ j2 _ h => el.injective (Subtype.ext h))
        (fun l hl => ⟨el.symm ⟨l, hl⟩, mem_univ _, by simp⟩) (fun _ _ => rfl)).symm
    refine ⟨?_, ?_, ?_⟩
    · intro k hk
      rw [hsum_el]
      have hpf := partial_fraction_monic a hb_inj (T := u k.succ)
        (fun j => (cycNodes_ne_bar hp hp2 k.succ (el j).1).symm)
      obtain ⟨i0, hi0⟩ : ∃ i0 : Fin m, (ek i0).1 = k := ⟨ek.symm ⟨k, hk⟩, by simp⟩
      have hzero : ∏ i : Fin m, (u k.succ - a i) = 0 :=
        prod_eq_zero (mem_univ i0) (by simp [a, hi0])
      rw [hzero, zero_div] at hpf
      have hflip : ∑ j : Fin m, res (el j).1 / (ub (el j).1.succ - u k.succ) =
          -(∑ j : Fin m, (∏ i : Fin m, (b j - a i)) * lagDiag b j / (u k.succ - b j)) := by
        rw [← sum_neg_distrib]
        refine sum_congr rfl fun j _ => by
          rw [hres_el j]; dsimp only [b]
          rw [div_eq_mul_inv, div_eq_mul_inv, ← mul_neg, ← inv_neg, neg_sub]
      rw [hflip]; linear_combination hpf
    · rw [hsum_el, sum_congr rfl fun j _ => hres_el j, sum_residues_monic a hb_inj,
        sum_sub_distrib, hsum_el]
      have hsum_a : ∑ i : Fin m, a i = ∑ k ∈ Iset e, u k.succ :=
        sum_bij (fun i _ => (ek i).1) (fun i _ => (ek i).2)
          (fun i1 _ i2 _ h => ek.injective (Subtype.ext h))
          (fun k hk => ⟨ek.symm ⟨k, hk⟩, mem_univ _, by simp⟩) (fun _ _ => rfl)
      rw [hsum_a]
    · rw [hsum_el]
      have hpf0 := partial_fraction_monic a hb_inj (T := 0)
        (fun j => (hub0 (el j).1.succ).symm)
      have h0_lhs : (∏ i : Fin m, (0 - a i)) / (∏ j : Fin m, (0 - b j)) =
          (∏ k ∈ Iset e, u k.succ) * (∏ l ∈ Iset (-lamZ * e), (ub l.succ)⁻¹) := by
        have hna : ∏ i : Fin m, ((0 : ℂ) - a i) = (-1 : ℂ) ^ m * ∏ i : Fin m, a i := by
          have : ∀ i : Fin m, (0 : ℂ) - a i = (-1 : ℂ) * a i := fun _ => by ring
          rw [prod_congr rfl fun i _ => this i, prod_mul_distrib, prod_const, card_fin]
        have hnb : ∏ j : Fin m, ((0 : ℂ) - b j) = (-1 : ℂ) ^ m * ∏ j : Fin m, b j := by
          have : ∀ j : Fin m, (0 : ℂ) - b j = (-1 : ℂ) * b j := fun _ => by ring
          rw [prod_congr rfl fun j _ => this j, prod_mul_distrib, prod_const, card_fin]
        rw [hna, hnb, mul_div_mul_left _ _ (pow_ne_zero m (by norm_num)), div_eq_mul_inv,
          ← prod_inv_distrib]
        congr 1
        · exact prod_bij (fun i _ => (ek i).1) (fun i _ => (ek i).2)
            (fun i1 _ i2 _ h => ek.injective (Subtype.ext h))
            (fun k hk => ⟨ek.symm ⟨k, hk⟩, mem_univ _, by simp⟩) (fun _ _ => rfl)
        · exact prod_bij (fun j _ => (el j).1) (fun j _ => (el j).2)
            (fun j1 _ j2 _ h => el.injective (Subtype.ext h))
            (fun l hl => ⟨el.symm ⟨l, hl⟩, mem_univ _, by simp⟩) (fun _ _ => rfl)
      have h0_rhs : ∑ j : Fin m, (∏ i : Fin m, (b j - a i)) * lagDiag b j / (0 - b j) =
          -(∑ j : Fin m, res (el j).1 * (ub (el j).1.succ)⁻¹) := by
        rw [← sum_neg_distrib]
        refine sum_congr rfl fun j _ => by
          rw [hres_el j]; dsimp [b]; rw [zero_sub, div_neg, div_eq_mul_inv]
      rw [h0_lhs, h0_rhs] at hpf0
      linear_combination hpf0
  have hpart_J : (univ : Finset (Fin n)) = Iset (-lamZ) ∪ Iset lamZ := by
    ext l; simp only [Iset, mem_univ, mem_union, mem_filter, true_and, true_iff]
    rcases hchi_pm l with h1 | h1 <;> rcases hlamZ_pm with h2 | h2 <;> simp [h1, h2]
  have hdis_J : Disjoint (Iset (-lamZ)) (Iset lamZ) :=
    disjoint_left.mpr fun l a b => by
      simp only [Iset, mem_filter] at a b; rcases hlamZ_pm with h | h <;> omega
  set MC : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := (mppMat p n).map Int.cast
  let w : Fin (n + 1) → ℂ := (lagInvMat ub).mulVec (Fin.cases 0 q)
  have hsol_w := firstRowOnes_solve hu_inj hub_inj (cycNodes_vsym p n) (cycNodesBar_vsym p n) hu0
    (by simp [cycNodes]) (by simp [cycNodesBar]) (beta • uHank p n) MC
    (fun j => by simp [MC, mppMat])
    (fun i j => by
      have h1 := congr_fun (congr_fun (hankel_factorization hp hp2) i.succ) j
      rw [Matrix.smul_apply, smul_eq_mul] at h1
      simp only [MC, mppMat, Matrix.map_apply, Matrix.of_apply, Fin.val_succ, Nat.succ_ne_zero,
        ↓reduceIte, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
      exact h1.trans (by dsimp only [beta, lam, tau2, n]; ring))
    q (fun _ => 1) (fun k => by
      have hub_inv : (u k.succ)⁻¹ = ub k.succ := by simp [u, ub, cycNodes, cycNodesBar]
      have hsub_k : ∀ l : Fin n,
          (beta • uHank p n) k.succ l.succ - (u k.succ)⁻¹ * (beta • uHank p n) 0 l.succ =
            beta * (ub k.succ - 1) *
              ((lam * (chi l : ℂ) - (chi k : ℂ)) / (ub l.succ - u k.succ)) := fun l => by
        simp only [Matrix.smul_apply, smul_eq_mul]
        rw [show beta * uHank p n k.succ l.succ - (u k.succ)⁻¹ * (beta * uHank p n 0 l.succ) =
          beta * (uHank p n k.succ l.succ - (u k.succ)⁻¹ * uHank p n 0 l.succ) by ring,
          uHank_row_sub hp hp2 k l]
        dsimp only [chi, ub, u, lam]; ring
      have hrew_k : ∑ s : Fin n, ((beta • uHank p n) k.succ s.succ -
          (u k.succ)⁻¹ * (beta • uHank p n) 0 s.succ) * q s =
          beta * (ub k.succ - 1) * ∑ s : Fin n,
            ((lam * (chi s : ℂ) - (chi k : ℂ)) / (ub s.succ - u k.succ)) * q s := by
        rw [mul_sum]; exact sum_congr rfl fun s _ => by rw [hsub_k s]; ring
      rw [hrew_k]
      set e := chi k
      have he : e = 1 ∨ e = -1 := hchi_pm k
      have hsum_q : ∑ l : Fin n,
          ((lam * (chi l : ℂ) - (e : ℂ)) / (ub l.succ - u k.succ)) * q l = -beta⁻¹ := by
        have honly : ∑ l : Fin n,
            ((lam * (chi l : ℂ) - (e : ℂ)) / (ub l.succ - u k.succ)) * q l =
            ∑ l ∈ Iset (-lamZ * e),
              ((lam * (chi l : ℂ) - (e : ℂ)) / (ub l.succ - u k.succ)) * q l := by
          symm; refine sum_subset (subset_univ _) fun l _ hnl => ?_
          have hcl : chi l = lamZ * e := by
            simp only [Iset, mem_filter, mem_univ, true_and] at hnl
            rcases hchi_pm l with h1 | h1 <;> rcases hlamZ_pm with h2 | h2 <;>
              rcases he with h3 | h3 <;> (rw [h1, h2, h3] at hnl ⊢; omega)
          have hnum0 : lam * (chi l : ℂ) - (e : ℂ) = 0 := by
            have : lamZ * chi l - e = 0 := by rw [hcl]; linear_combination e * hlamZ_sq
            dsimp only [lam, lamZ] at this ⊢; exact_mod_cast this
          rw [hnum0, zero_div, zero_mul]
        rw [honly]
        have hterm : ∀ l ∈ Iset (-lamZ * e),
            ((lam * (chi l : ℂ) - (e : ℂ)) / (ub l.succ - u k.succ)) * q l =
              -beta⁻¹ * (res l / (ub l.succ - u k.succ)) := by
          intro l hl
          have hcl : chi l = -lamZ * e := (mem_filter.mp hl).2
          have he_back : -lamZ * chi l = e := by rw [hcl]; linear_combination e * hlamZ_sq
          have hnum : lam * (chi l : ℂ) - (e : ℂ) = -2 * (e : ℂ) := by
            have : lamZ * chi l - e = -2 * e := by rw [hcl]; linear_combination -e * hlamZ_sq
            dsimp only [lam, lamZ] at this ⊢; exact_mod_cast this
          dsimp only [q]
          rw [he_back, hnum]
          rcases he with h3 | h3 <;>
            (rw [h3]; push_cast; rw [div_mul_eq_mul_div, ← mul_div_assoc];
             field_simp [hbeta_ne])
        rw [sum_congr rfl hterm, ← mul_sum, (hblock e he).1 k (mem_filter.mpr ⟨mem_univ _, rfl⟩),
          mul_one]
      rw [hsum_q, hub_inv]; field_simp [hbeta_ne]; ring)
  have hMC_w : ∀ i : Fin (n + 1), MC.mulVec w i = if i = Fin.last n then 1 else 0 := by
    intro i; refine Fin.cases ?_ (fun i0 => ?_) i
    · rw [hsol_w.1, if_neg (by simp [Fin.ext_iff]; omega)]
    · have h := congr_fun (congr_fun
        (vandermonde_diag_mul_lagInvMat hu_inj (cycNodes_vsym p n)) i0.succ) (Fin.last n)
      have h2 : (Matrix.vandermonde u * Matrix.diagonal (lagDiag u)).mulVec (fun _ => 1)
          i0.succ = if i0.succ = Fin.last n then 1 else 0 := by
        dsimp only [u, n] at h ⊢
        simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, lagInvMat_last,
          Matrix.one_apply] using h
      exact (hsol_w.2 i0).trans h2
  have hw_last : w (Fin.last n) = lam / 2 := by
    have h1 : w (Fin.last n) = ∑ l : Fin n, q l := by
      simp [w, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, lagInvMat_last]
    rw [h1, hpart_J, sum_union hdis_J]
    have hq1 : ∑ l ∈ Iset (-lamZ), q l = (1 / (2 * beta)) *
        ((∑ l ∈ Iset (-lamZ), ub l.succ) - (∑ k ∈ Iset 1, u k.succ)) := by
      have h2 := (hblock 1 (Or.inl rfl)).2.1
      rw [mul_one] at h2; rw [← h2, mul_sum]
      refine sum_congr rfl fun l hl => by
        dsimp only [q]; rw [(mem_filter.mp hl).2]
        have : -lamZ * -lamZ = 1 := by linear_combination hlamZ_sq
        rw [this, Int.cast_one]
    have hq2 : ∑ l ∈ Iset lamZ, q l = (-1 / (2 * beta)) *
        ((∑ l ∈ Iset lamZ, ub l.succ) - (∑ k ∈ Iset (-1), u k.succ)) := by
      have h2 := (hblock (-1) (Or.inr rfl)).2.1
      rw [mul_neg_one, neg_neg] at h2; rw [← h2, mul_sum]
      refine sum_congr rfl fun l hl => by
        dsimp only [q]; rw [(mem_filter.mp hl).2]
        have : -lamZ * lamZ = -1 := by linear_combination -hlamZ_sq
        rw [this, Int.cast_neg, Int.cast_one]
    rw [hq1, hq2]
    have hpart_I : (univ : Finset (Fin n)) = Iset 1 ∪ Iset (-1) := by
      ext k; simp [Iset, hchi_pm k]
    have hdis_I : Disjoint (Iset 1) (Iset (-1)) :=
      disjoint_left.mpr fun k a b => by simp only [Iset, mem_filter] at a b; omega
    have hsu : (∑ k ∈ Iset 1, u k.succ) - (∑ k ∈ Iset (-1), u k.succ) =
        ∑ k : Fin n, (chi k : ℂ) * u k.succ := by
      conv_rhs => rw [hpart_I, sum_union hdis_I]
      have s1 : ∑ k ∈ Iset 1, (chi k : ℂ) * u k.succ = ∑ k ∈ Iset 1, u k.succ :=
        sum_congr rfl fun k hk => by rw [(mem_filter.mp hk).2]; simp
      have s2 : ∑ k ∈ Iset (-1), (chi k : ℂ) * u k.succ = -(∑ k ∈ Iset (-1), u k.succ) := by
        rw [← sum_neg_distrib]; exact sum_congr rfl fun k hk => by rw [(mem_filter.mp hk).2]; simp
      rw [s1, s2]; ring
    have hsub : (∑ l ∈ Iset (-lamZ), ub l.succ) - (∑ l ∈ Iset lamZ, ub l.succ) =
        -(lam * ∑ l : Fin n, (chi l : ℂ) * ub l.succ) := by
      conv_rhs => rw [hpart_J, sum_union hdis_J]
      have s1 : ∑ l ∈ Iset (-lamZ), (chi l : ℂ) * ub l.succ =
          -lam * ∑ l ∈ Iset (-lamZ), ub l.succ := by
        rw [mul_sum]; refine sum_congr rfl fun l hl => by
          rw [(mem_filter.mp hl).2]; dsimp [lamZ, lam]; push_cast; ring
      have s2 : ∑ l ∈ Iset lamZ, (chi l : ℂ) * ub l.succ =
          lam * ∑ l ∈ Iset lamZ, ub l.succ := by
        rw [mul_sum]; refine sum_congr rfl fun l hl => by
          rw [(mem_filter.mp hl).2]; dsimp [lamZ, lam]; push_cast; ring
      rw [s1, s2]; linear_combination ((∑ l ∈ Iset (-lamZ), ub l.succ) -
        (∑ l ∈ Iset lamZ, ub l.succ)) * (-hlam2)
    have htau2_sum : (∑ k : Fin n, (chi k : ℂ) * u k.succ) +
        lam * (∑ k : Fin n, (chi k : ℂ) * ub k.succ) = tau2 := by
      have hg := jacobiSym_half_gauss hp hp2 1
      have hj1 : (jacobiSym 1 p : ℂ) = 1 := by simp [jacobiSym.one_left]
      rw [hj1] at hg
      have hmul : tau2 = ∑ r : Fin n, (chi r : ℂ) * (u r.succ + lam * ub r.succ) := by
        apply mul_left_cancel₀ (inv_ne_zero htau2_ne)
        rw [inv_mul_cancel₀ htau2_ne]
        refine hg.trans (congr_arg (tau2⁻¹ * ·) (sum_congr rfl fun r _ => ?_))
        dsimp only [chi, u, ub, cycNodes, cycNodesBar, lam, n]; simp only [mul_one, Fin.val_succ]
      rw [hmul, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun r _ => by ring
    have hnum : (1 / (2 * beta)) * ((∑ l ∈ Iset (-lamZ), ub l.succ) - (∑ k ∈ Iset 1, u k.succ)) +
        (-1 / (2 * beta)) * ((∑ l ∈ Iset lamZ, ub l.succ) - (∑ k ∈ Iset (-1), u k.succ)) =
        (1 / (2 * beta)) * (-tau2) := by
      rw [← htau2_sum, ← hsu]
      linear_combination (1 / (2 * beta)) * hsub
    rw [hnum]; dsimp only [beta]
    rcases sq_eq_one_iff.mp hlam2 with hL | hL <;> (rw [hL]; field_simp [htau2_ne])
  have hw_zero : w 0 = 0 := by
    have h1 : w 0 = ((-1 : ℂ) ^ n * ∏ k : Fin (n + 1), ub k) *
        ∑ l : Fin n, q l * (ub l.succ)⁻¹ := by
      simp only [w, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.cases_zero, Fin.cases_succ,
        mul_zero, zero_add, lagInvMat_zero hub0, mul_sum]
      exact sum_congr rfl fun l _ => by ring
    rw [h1]
    suffices hs0 : ∑ l : Fin n, q l * (ub l.succ)⁻¹ = 0 by rw [hs0, mul_zero]
    rw [hpart_J, sum_union hdis_J]
    have hq1 : ∑ l ∈ Iset (-lamZ), q l * (ub l.succ)⁻¹ = (1 / (2 * beta)) *
        (1 - (∏ k ∈ Iset 1, u k.succ) * (∏ l ∈ Iset (-lamZ), (ub l.succ)⁻¹)) := by
      have h2 := (hblock 1 (Or.inl rfl)).2.2; rw [mul_one] at h2; rw [← h2, mul_sum]
      refine sum_congr rfl fun l hl => by
        dsimp only [q]; rw [(mem_filter.mp hl).2]
        have : -lamZ * -lamZ = 1 := by linear_combination hlamZ_sq
        rw [this, Int.cast_one, mul_assoc]
    have hq2 : ∑ l ∈ Iset lamZ, q l * (ub l.succ)⁻¹ = (-1 / (2 * beta)) *
        (1 - (∏ k ∈ Iset (-1), u k.succ) * (∏ l ∈ Iset lamZ, (ub l.succ)⁻¹)) := by
      have h2 := (hblock (-1) (Or.inr rfl)).2.2
      rw [mul_neg_one, neg_neg] at h2; rw [← h2, mul_sum]
      refine sum_congr rfl fun l hl => by
        dsimp only [q]; rw [(mem_filter.mp hl).2]
        have : -lamZ * lamZ = -1 := by linear_combination -hlamZ_sq
        rw [this, Int.cast_neg, Int.cast_one, mul_assoc]
    rw [hq1, hq2]
    have hub_inv : ∀ l : Fin n, (ub l.succ)⁻¹ = u l.succ := fun l => by
      simp [ub, u, cycNodesBar, cycNodes]
    simp_rw [hub_inv]
    suffices hpeq : (∏ k ∈ Iset 1, u k.succ) * (∏ l ∈ Iset (-lamZ), u l.succ) =
        (∏ k ∈ Iset (-1), u k.succ) * (∏ l ∈ Iset lamZ, u l.succ) by
      rw [hpeq]; ring
    have hmod4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
    rcases hmod4 with hm1 | hm3
    · have hl1 : lamZ = 1 := (show Even n from ⟨p / 4, by omega⟩).neg_one_pow
      rw [hl1, mul_comm]
    · have hlm1 : lamZ = -1 := (show Odd n from ⟨p / 4, by omega⟩).neg_one_pow
      rw [hlm1, neg_neg]
      have hzprod : ∀ S : Finset (Fin n),
          (∏ k ∈ S, u k.succ) * (∏ k ∈ S, u k.succ) =
            zeta p ^ (4 * ∑ k ∈ S, ((k.val + 1 : ℕ) : ℤ)) := by
        intro S
        induction S using Finset.induction_on with
        | empty => simp
        | @insert a S ha ih =>
          rw [prod_insert ha, sum_insert ha, mul_add, zpow_add₀ (zeta_ne_zero p),
            show u a.succ * (∏ k ∈ S, u k.succ) * (u a.succ * ∏ k ∈ S, u k.succ) =
              (u a.succ * u a.succ) * ((∏ k ∈ S, u k.succ) * (∏ k ∈ S, u k.succ)) by ring, ih]
          congr 1
          simp only [u, cycNodes, Fin.val_succ, ← zpow_add₀ (zeta_ne_zero p)]
          congr 1; ring
      rw [hzprod (Iset 1), hzprod (Iset (-1)), zeta_zpow_eq_iff hp.pos, ← mul_sub]
      convert sum_qr_sub_sum_nqr_dvd hp hm3 hgt using 2
      have hpart_I : (univ : Finset (Fin n)) = Iset 1 ∪ Iset (-1) := by
        ext k; simp [Iset, hchi_pm k]
      have hdis_I : Disjoint (Iset 1) (Iset (-1)) :=
        disjoint_left.mpr fun k a b => by simp only [Iset, mem_filter] at a b; omega
      have hfin : ∑ r ∈ Icc 1 n, (r : ℤ) * jacobiSym (r : ℤ) p =
          ∑ k : Fin n, ((k.val + 1 : ℕ) : ℤ) * chi k := by
        symm; exact sum_bij (fun (k : Fin n) _ => k.val + 1)
          (fun k _ => mem_Icc.mpr ⟨Nat.succ_pos _, by omega⟩)
          (fun _ _ _ _ h => Fin.ext (by omega))
          (fun r hr => ⟨⟨r - 1, by have := mem_Icc.mp hr; omega⟩, mem_univ _,
            Nat.sub_add_cancel (mem_Icc.mp hr).1⟩)
          (fun _ _ => rfl)
      have hsI1 : ∑ k ∈ Iset 1, ((k.val + 1 : ℕ) : ℤ) * chi k =
          ∑ k ∈ Iset 1, ((k.val + 1 : ℕ) : ℤ) :=
        sum_congr rfl fun k hk => by rw [(mem_filter.mp hk).2, mul_one]
      have hsI2 : ∑ k ∈ Iset (-1), ((k.val + 1 : ℕ) : ℤ) * chi k =
          -(∑ k ∈ Iset (-1), ((k.val + 1 : ℕ) : ℤ)) := by
        rw [← sum_neg_distrib]
        exact sum_congr rfl fun k hk => by rw [(mem_filter.mp hk).2, mul_neg_one]
      rw [hfin, hpart_I, sum_union hdis_I, hsI1, hsI2, ← sub_eq_add_neg]
  set TC : Matrix (Fin n) (Fin n) ℂ := tMat.map Int.cast
  have hTC_det : TC.det = MC.det * w (Fin.last n) := by
    let e : Fin n ⊕ Fin 1 ≃ Fin (n + 1) := finSumFinEquiv
    have he_r : e (Sum.inr 0) = Fin.last n := by ext; simp [e, finSumFinEquiv]
    have he_l : ∀ i : Fin n, e (Sum.inl i) = i.castSucc := fun i => by ext; simp [e, finSumFinEquiv]
    let B : Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) ℂ :=
      Matrix.fromBlocks 1 (Matrix.of fun i _ => w i.castSucc)
        0 (Matrix.of fun _ _ => w (Fin.last n))
    have hB_det : B.det = w (Fin.last n) := by
      simp [B, Matrix.det_fromBlocks_zero₂₁]
    have hprod : MC.submatrix e e * B = Matrix.fromBlocks TC 0
        (Matrix.of fun _ j => MC (Fin.last n) j.castSucc) 1 := by
      ext (i | a) (j | b)
      · have hi0 : i.castSucc = (0 : Fin (n + 1)) ↔ i.val = 0 := by simp [Fin.ext_iff]
        simp [Matrix.mul_apply, Fintype.sum_sum_type, B, Matrix.one_apply, he_l, TC, MC, tMat,
          mppMat, hi0]
      · rw [Subsingleton.elim b 0]
        have hc := hMC_w i.castSucc
        rw [if_neg (Fin.castSucc_lt_last i).ne] at hc
        simpa [Matrix.mul_apply, Fintype.sum_sum_type, B, he_l, he_r, Matrix.mulVec, dotProduct,
          Fin.sum_univ_castSucc] using hc
      · rw [Subsingleton.elim a 0]
        simp [Matrix.mul_apply, Fintype.sum_sum_type, B, Matrix.one_apply, he_l, he_r]
      · rw [Subsingleton.elim a 0, Subsingleton.elim b 0]
        have hc := hMC_w (Fin.last n)
        rw [if_pos rfl] at hc
        simpa [Matrix.mul_apply, Fintype.sum_sum_type, B, he_l, he_r, Matrix.mulVec, dotProduct,
          Fin.sum_univ_castSucc] using hc
    have hd := congr_arg Matrix.det hprod
    have hre : (MC.submatrix e e).det = MC.det := Matrix.det_reindex_self e.symm MC
    rw [Matrix.det_mul, hre, hB_det, Matrix.det_fromBlocks_zero₁₂,
      Matrix.det_one, mul_one] at hd
    exact hd.symm
  have htMat_val : tMat.det = (-1 : ℤ) ^ n * (2 : ℤ) ^ (n - 1) * deltaP p := by
    have h1 : TC.det = (tMat.det : ℂ) := by
      simpa [TC] using ((Int.castRingHom ℂ).map_det tMat).symm
    have h2 : MC.det = (((2 : ℤ) ^ n * deltaP p : ℤ) : ℂ) := by
      have hm : MC.det = ((mppMat p n).det : ℂ) := by
        simpa [MC] using ((Int.castRingHom ℂ).map_det (mppMat p n)).symm
      rw [hm, mppMat_det_eq hp hgt]
    rw [h1, h2, hw_last] at hTC_det
    have hpow : (2 : ℂ) ^ n = 2 * (2 : ℂ) ^ (n - 1) := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
    have hC : (tMat.det : ℂ) = (((-1 : ℤ) ^ n * (2 : ℤ) ^ (n - 1) * deltaP p : ℤ) : ℂ) := by
      rw [hTC_det]; dsimp only [lam]; push_cast; rw [hpow]; ring
    exact_mod_cast hC
  let x1 : Fin (n + 1) → ℂ := fun j => lam * w j.rev
  have hx1_last : x1 (Fin.last n) = 0 := by simp [x1, Fin.rev_last, hw_zero]
  have hx1_zero : x1 0 = 1 / 2 := by
    simp only [x1, Fin.rev_zero, hw_last, ← mul_div_assoc, ← sq, hlam2, one_div]
  have hsum_w0 : ∑ j : Fin (n + 1), w j = 0 := by
    have h0 := hMC_w 0
    rw [if_neg (by simp [Fin.ext_iff]; omega)] at h0
    simpa [Matrix.mulVec, dotProduct, MC, mppMat] using h0
  have hMC_x1 : ∀ i : Fin (n + 1), MC.mulVec x1 i = if i.val = 1 then 1 else 0 := by
    intro i
    refine Fin.cases ?_ (fun i0 => ?_) i
    · simp only [Fin.val_zero, zero_ne_one, ↓reduceIte, Matrix.mulVec, dotProduct, MC, mppMat,
        Matrix.map_apply, Matrix.of_apply, Int.cast_one, one_mul, x1, ← mul_sum]
      have hrev_s : ∑ j : Fin (n + 1), w j.rev = ∑ j : Fin (n + 1), w j :=
        Function.Bijective.sum_comp Fin.rev_bijective w
      rw [hrev_s, hsum_w0, mul_zero]
    · set i' : Fin (n + 1) := ⟨n - i0.val, by omega⟩
      have hsum_eq : MC.mulVec x1 i0.succ = MC.mulVec w i' := by
        simp only [Matrix.mulVec, dotProduct, x1]
        rw [← Function.Bijective.sum_comp Fin.rev_bijective
          (fun j => MC i0.succ j * (lam * w j.rev))]
        refine sum_congr rfl fun k _ => ?_
        simp only [Fin.rev_rev, MC, mppMat, Matrix.map_apply, Matrix.of_apply, Fin.val_succ,
          Nat.succ_ne_zero, ↓reduceIte, i', show n - i0.val ≠ 0 by have := i0.isLt; omega,
          Fin.val_rev]
        have hj : (jacobiSym (((i0.val + 1 : ℕ) : ℤ) + ((n - k.val : ℕ) : ℤ)) p : ℂ) * lam =
            (jacobiSym (((n - i0.val : ℕ) : ℤ) + (k.val : ℤ)) p : ℂ) := by
          have hsub : ((i0.val + 1 : ℕ) : ℤ) + ((n - k.val : ℕ) : ℤ) =
              (p : ℤ) + (-1) * (((n - i0.val : ℕ) : ℤ) + (k.val : ℤ)) := by
            have := i0.isLt; have := k.isLt; omega
          have hZ : jacobiSym (((i0.val + 1 : ℕ) : ℤ) + ((n - k.val : ℕ) : ℤ)) p * (-1) ^ n =
              jacobiSym (((n - i0.val : ℕ) : ℤ) + (k.val : ℤ)) p := by
            rw [hsub, jacobiSym_mod_add_p, jacobiSym.mul_left, jacobiSym_neg_one_prime hp hp2]
            have h1 : ((-1 : ℤ) ^ ((p - 1) / 2)) = (-1 : ℤ) ^ n := rfl
            rw [h1]
            calc (-1 : ℤ) ^ n * jacobiSym (((n - i0.val : ℕ) : ℤ) + (k.val : ℤ)) p * (-1 : ℤ) ^ n
                = ((-1 : ℤ) ^ n) ^ 2 * jacobiSym (((n - i0.val : ℕ) : ℤ) + (k.val : ℤ)) p := by ring
              _ = _ := by rw [hlamZ_sq, one_mul]
          dsimp only [lam]; exact_mod_cast hZ
        rw [← mul_assoc, ← hj]; push_cast; rfl
      rw [hsum_eq, hMC_w i']
      have hiff : (i' = Fin.last n) ↔ i0.succ.val = 1 := by
        simp only [Fin.ext_iff, i', Fin.val_last, Fin.val_succ]; have := i0.isLt; omega
      by_cases h : i0.succ.val = 1
      · rw [if_pos h, if_pos (hiff.mpr h)]
      · rw [if_neg h, if_neg (mt hiff.mp h)]
  let z0 : Fin n := ⟨0, by omega⟩
  let v : Fin n → ℂ := fun j => x1 j.castSucc
  have hv0 : v z0 = 1 / 2 := hx1_zero
  have hTC_v : ∀ i : Fin n, TC.mulVec v i = if i.val = 1 then 1 else 0 := fun i => by
    have h := hMC_x1 i.castSucc
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, hx1_last, mul_zero, add_zero,
      Fin.val_castSucc] at h
    have hi0 : i.castSucc = (0 : Fin (n + 1)) ↔ i.val = 0 := by simp [Fin.ext_iff]
    exact (sum_congr rfl fun j _ =>
      by dsimp only [TC, MC, tMat, mppMat, v]; simp [hi0]).trans h
  set SC : Matrix (Fin (n - 1)) (Fin (n - 1)) ℂ := sMat.map Int.cast
  let Cmat : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun j k =>
    if k.val = 0 then v j else if j = k then 1 else 0
  have hC_det : Cmat.det = 1 / 2 := by
    refine (Matrix.det_of_isLowerTriangular Cmat fun j k (hjk : j < k) => ?_).trans ?_
    · have hk0 : k.val ≠ 0 := by have := hjk; omega
      simp [Cmat, hk0, hjk.ne]
    · obtain ⟨d, hd⟩ : ∃ d, n = d + 1 := ⟨n - 1, by omega⟩
      have hprod : ∏ j : Fin n, Cmat j j = v z0 := by
        rw [prod_eq_single z0]
        · simp [Cmat, z0]
        · intro j _ hj0; simp [Cmat, show j.val ≠ 0 from fun h => hj0 (Fin.ext h)]
        · simp
      rw [hprod, hv0]
  have hTCC_det : (TC * Cmat).det = -SC.det := by
    let ec : Fin ((n - 1) + 1) ≃ Fin n := finCongr (by omega)
    set P := (TC * Cmat).submatrix ec ec
    have hP_det : P.det = (TC * Cmat).det := Matrix.det_reindex_self ec.symm (TC * Cmat)
    rw [← hP_det, Matrix.det_succ_column_zero]
    set i1 : Fin ((n - 1) + 1) := ⟨1, by omega⟩
    rw [sum_eq_single i1]
    · have hcol1 : P i1 0 = 1 := by
        have hv1 := hTC_v (ec i1)
        rw [if_pos (by simp [ec, i1] : (ec i1).val = 1)] at hv1
        have h0 : (ec 0).val = 0 := rfl
        simpa only [P, Matrix.submatrix_apply, Matrix.mul_apply, Cmat, Matrix.of_apply, h0,
          ↓reduceIte, Matrix.mulVec, dotProduct] using hv1
      have hsub_eq : P.submatrix i1.succAbove Fin.succ = SC := by
        ext a b
        have hb0 : (ec b.succ).val ≠ 0 := by simp [ec]
        have hcol_b : P (i1.succAbove a) b.succ = TC (ec (i1.succAbove a)) (ec b.succ) := by
          simp only [P, Matrix.submatrix_apply, Matrix.mul_apply, Cmat, Matrix.of_apply, hb0,
            ↓reduceIte, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ]
        change P (i1.succAbove a) b.succ = SC a b
        rw [hcol_b]
        by_cases ha0 : a.val = 0
        · have hia : (ec (i1.succAbove a)).val = 0 := by
            have hlt : a.castSucc < i1 := by
              simp only [Fin.lt_def, Fin.val_castSucc, ha0, i1]; omega
            simp [ec, Fin.succAbove_of_castSucc_lt _ _ hlt, ha0]
          simp [TC, SC, tMat, sMat, ha0, hia]
        · have hge : ¬ (a.castSucc < i1) := by
            simp only [Fin.lt_def, Fin.val_castSucc, i1]; omega
          have hia : (ec (i1.succAbove a)).val = a.val + 1 := by
            simp [ec, Fin.succAbove_of_le_castSucc _ _ (not_lt.mp hge)]
          have hia0 : (ec (i1.succAbove a)).val ≠ 0 := by omega
          have hbv : (ec b.succ).val = b.val + 1 := by simp [ec]
          simp only [TC, SC, tMat, sMat, Matrix.map_apply, Matrix.of_apply, hia0, ha0, ↓reduceIte]
          rw [hia, hbv]; push_cast; rfl
      rw [hcol1, hsub_eq]; simp [i1]
    · intro i _ hi
      have hne1 : (ec i).val ≠ 1 := fun h => hi (Fin.ext (by simpa [ec, i1] using h))
      have hcol0 : P i 0 = 0 := by
        have hvi := hTC_v (ec i)
        rw [if_neg hne1] at hvi
        have h0 : (ec 0).val = 0 := rfl
        simpa only [P, Matrix.submatrix_apply, Matrix.mul_apply, Cmat, Matrix.of_apply, h0,
          ↓reduceIte, Matrix.mulVec, dotProduct] using hvi
      simp [hcol0]
    · simp
  rw [Matrix.det_mul, hC_det] at hTCC_det
  have hTC_Z : TC.det = (tMat.det : ℂ) := by
    simpa [TC] using ((Int.castRingHom ℂ).map_det tMat).symm
  have hSC_Z : SC.det = (sMat.det : ℂ) := by
    simpa [SC] using ((Int.castRingHom ℂ).map_det sMat).symm
  rw [hTC_Z, hSC_Z] at hTCC_det
  refine ⟨htMat_val, ?_⟩
  exact_mod_cast (show (tMat.det : ℂ) = -2 * (sMat.det : ℂ) by linear_combination 2 * hTCC_det)

/-! ### Sign reconciliation `-deltaP p` and `-(-1)^n * deltaP p` -/

private lemma neg_deltaP_eq {p : ℕ} (hp : p.Prime) (hgt : 3 < p) :
    -deltaP p =
      if p % 4 = 1 then (-1 : ℤ) ^ ((p + 3) / 4)
      else (-1 : ℤ) ^ (((reducedForms p).card + 1) / 2) := by
  dsimp only [deltaP]
  have hmod : p % 4 = 1 ∨ p % 4 = 3 := by
    rcases hp.odd_of_ne_two (by omega) with ⟨k, rfl⟩; omega
  rcases hmod with h1 | h3
  · rw [if_pos h1, if_pos h1, show (p + 3) / 4 = (p - 1) / 4 + 1 by omega, pow_succ]; ring
  · have hne : p % 4 ≠ 1 := by omega
    rw [if_neg hne, if_neg hne]
    rcases classNum_odd hp h3 hgt with ⟨m, hm⟩
    rw [show ((reducedForms p).card + 1) / 2 = ((reducedForms p).card - 1) / 2 + 1 by omega,
      pow_succ]; ring

private lemma neg_lam_mul_deltaP_eq {p : ℕ} (hp : p.Prime) (hgt : 3 < p) :
    -((-1 : ℤ) ^ ((p - 1) / 2)) * deltaP p =
      if p % 4 = 1 then (-1 : ℤ) ^ ((p + 3) / 4)
      else (-1 : ℤ) ^ (((reducedForms p).card - 1) / 2) := by
  dsimp only [deltaP]
  have hmod : p % 4 = 1 ∨ p % 4 = 3 := by
    rcases hp.odd_of_ne_two (by omega) with ⟨k, rfl⟩; omega
  rcases hmod with h1 | h3
  · have hev : Even ((p - 1) / 2) := ⟨p / 4, by omega⟩
    rw [if_pos h1, if_pos h1, (hev.neg_one_pow : (-1 : ℤ) ^ _ = 1),
      show (p + 3) / 4 = (p - 1) / 4 + 1 by omega, pow_succ]; ring
  · have hne : p % 4 ≠ 1 := by omega
    have hod : Odd ((p - 1) / 2) := ⟨p / 4, by omega⟩
    rw [if_neg hne, if_neg hne, (hod.neg_one_pow : (-1 : ℤ) ^ _ = -1)]; ring

end OeisA372409

namespace OeisA372409

/-- `OEIS A372409(n)`: the determinant of the matrix obtained from
`[jacobiSym (i - j) (2*n + 1)]_{0 < i, j < n}` by replacing the first row with `1`s. -/
def a (n : ℕ) : ℤ :=
  (Matrix.of fun i j : Fin (n - 1) =>
    if i.val = 0 then (1 : ℤ) else jacobiSym ((i : ℤ) - (j : ℤ)) (2 * n + 1)).det

/-- `det S(p)`: the determinant of the matrix obtained from
`[jacobiSym (i + j) p]_{1 <= i, j <= (p - 3)/2}` by replacing the first row with `1`s. -/
def detS (p : ℕ) : ℤ :=
  (Matrix.of fun i j : Fin ((p - 3) / 2) =>
    if i.val = 0 then (1 : ℤ) else jacobiSym (((i : ℤ) + 1) + ((j : ℤ) + 1)) p).det

/-- `det T(p)`: the determinant of the matrix obtained from
`[jacobiSym (i + j) p]_{0 <= i, j <= (p - 3)/2}` by replacing the first row with `1`s. -/
def detT (p : ℕ) : ℤ :=
  (Matrix.of fun i j : Fin ((p - 3) / 2 + 1) =>
    if i.val = 0 then (1 : ℤ) else jacobiSym ((i : ℤ) + (j : ℤ)) p).det

/-- `det M_p`: the determinant of the matrix obtained from
`[jacobiSym (i - j) p]_{0 <= i, j <= (p - 1)/2}` by replacing the first row with `1`s. -/
def detMp (p : ℕ) : ℤ :=
  (Matrix.of fun i j : Fin ((p - 1) / 2 + 1) =>
    if i.val = 0 then (1 : ℤ) else jacobiSym ((i : ℤ) - (j : ℤ)) p).det

/-- `det M_p^+`: the determinant of the matrix obtained from
`[jacobiSym (i + j) p]_{0 <= i, j <= (p - 1)/2}` by replacing the first row with `1`s. -/
def detMpPlus (p : ℕ) : ℤ :=
  (Matrix.of fun i j : Fin ((p - 1) / 2 + 1) =>
    if i.val = 0 then (1 : ℤ) else jacobiSym ((i : ℤ) + (j : ℤ)) p).det

/-- The number of reduced positive definite binary quadratic forms `(a, b, c)` of discriminant
`b^2 - 4*a*c = -p`, equal to the class number `h(-p)` of `Q(sqrt(-p))` for prime `p = 3 (mod 4)`. -/
noncomputable def classNum (p : ℕ) : ℕ :=
  ((Finset.Icc (1 : ℤ) p ×ˢ Finset.Icc (-(p : ℤ)) p ×ˢ Finset.Icc (1 : ℤ) p).filter
    (fun t : ℤ × ℤ × ℤ => t.2.1 ^ 2 - 4 * t.1 * t.2.2 = -(p : ℤ) ∧ |t.2.1| ≤ t.1 ∧ t.1 ≤ t.2.2 ∧
      ((|t.2.1| = t.1 ∨ t.1 = t.2.2) → 0 ≤ t.2.1))).card

/-- Evaluation of `det M_p` for every prime `p > 3` (Wang and Wu, 2025). -/
theorem detMp_prime (p : ℕ) (hp : p.Prime) (hgt : 3 < p) :
    detMp p =
      if p % 4 = 1 then (-1 : ℤ) ^ ((p - 1) / 4)
      else (-1 : ℤ) ^ ((classNum p - 1) / 2) :=
  mpMat_det_eq hp hgt

/-- Evaluation of `det M_p^+` for every prime `p > 3` (Wang and Wu, 2022). -/
theorem detMpPlus_prime (p : ℕ) (hp : p.Prime) (hgt : 3 < p) :
    detMpPlus p = 2 ^ ((p - 1) / 2) * detMp p :=
  (mppMat_det_eq hp hgt).trans (by rw [detMp_prime p hp hgt]; rfl)

/-- Resolution of Zhi-Wei Sun's Conjecture 1 in `OEIS A372409`: exact closed form of `a(n)` whenever
`n > 1` and `2*n + 1` is prime. -/
theorem a_prime (n : ℕ) (hn : 1 < n) (hp : (2 * n + 1).Prime) :
    a n = (((2 * n + 1 - 2) / 3 : ℕ) : ℤ) *
      (if (2 * n + 1) % 4 = 1 then (-1 : ℤ) ^ ((2 * n + 1 + 3) / 4)
        else (-1 : ℤ) ^ ((classNum (2 * n + 1) + 1) / 2)) := by
  have h1 := conj1_eq_neg_floor_mul_delta hn hp
  have h2 := neg_deltaP_eq hp (by omega)
  change a n = _ at h1
  change -deltaP (2 * n + 1) =
    (if (2 * n + 1) % 4 = 1 then (-1 : ℤ) ^ ((2 * n + 1 + 3) / 4)
      else (-1 : ℤ) ^ ((classNum (2 * n + 1) + 1) / 2)) at h2
  rw [h1, ← h2]; ring

/-- Exact identity `det T(p) = -2 * det S(p)` for every prime `p > 3`, correcting the missing factor
of `2` in `OEIS A372409` Conjecture 2. -/
theorem detT_eq_neg_two_mul_detS (p : ℕ) (hp : p.Prime) (hgt : 3 < p) :
    detT p = -2 * detS p := by
  rcases conj2_detT_and_detS hp hgt with ⟨_, hrel⟩
  have hszT : (p - 3) / 2 + 1 = (p - 1) / 2 := by omega
  have hszS : (p - 3) / 2 = (p - 1) / 2 - 1 := by omega
  have hT : detT p = (Matrix.of fun i j : Fin ((p - 1) / 2) =>
      if i.val = 0 then (1 : ℤ) else jacobiSym ((i : ℤ) + (j : ℤ)) p).det := by
    dsimp only [detT]
    rw [← Matrix.det_reindex_self (finCongr hszT)]
    congr 1
  have hS : detS p = (Matrix.of fun i j : Fin ((p - 1) / 2 - 1) =>
      if i.val = 0 then (1 : ℤ) else jacobiSym (((i : ℤ) + 1) + ((j : ℤ) + 1)) p).det := by
    dsimp only [detS]
    rw [← Matrix.det_reindex_self (finCongr hszS)]
    congr 1
  rw [hT, hS]; exact hrel

/-- Resolution of Zhi-Wei Sun's Conjecture 2 in `OEIS A372409`: exact closed form of `det S(p)` for
every prime `p > 3`. -/
theorem detS_prime (p : ℕ) (hp : p.Prime) (hgt : 3 < p) :
    detS p = 2 ^ ((p - 5) / 2) *
      (if p % 4 = 1 then (-1 : ℤ) ^ ((p + 3) / 4)
        else (-1 : ℤ) ^ ((classNum p - 1) / 2)) := by
  rcases conj2_detT_and_detS hp hgt with ⟨htval, hrel⟩
  have hszS : (p - 3) / 2 = (p - 1) / 2 - 1 := by omega
  have hS : detS p = (Matrix.of fun i j : Fin ((p - 1) / 2 - 1) =>
      if i.val = 0 then (1 : ℤ) else jacobiSym (((i : ℤ) + 1) + ((j : ℤ) + 1)) p).det := by
    dsimp only [detS]
    rw [← Matrix.det_reindex_self (finCongr hszS)]
    congr 1
  have hpow : (2 : ℤ) ^ ((p - 1) / 2 - 1) = 2 * (2 : ℤ) ^ ((p - 5) / 2) := by
    have hexp : (p - 1) / 2 - 1 = (p - 5) / 2 + 1 := by
      rcases hp.odd_of_ne_two (by omega) with ⟨k, rfl⟩; omega
    rw [hexp, pow_succ']
  have hsgn := neg_lam_mul_deltaP_eq hp hgt
  change -((-1 : ℤ) ^ ((p - 1) / 2)) * deltaP p =
    (if p % 4 = 1 then (-1 : ℤ) ^ ((p + 3) / 4) else (-1 : ℤ) ^ ((classNum p - 1) / 2)) at hsgn
  rw [hS, ← hsgn]
  rw [htval, hpow] at hrel
  linarith

/-- Closed form of `det T(p)` for every prime `p > 3`. -/
theorem detT_prime (p : ℕ) (hp : p.Prime) (hgt : 3 < p) :
    detT p = -(2 ^ ((p - 3) / 2)) *
      (if p % 4 = 1 then (-1 : ℤ) ^ ((p + 3) / 4)
        else (-1 : ℤ) ^ ((classNum p - 1) / 2)) := by
  rw [detT_eq_neg_two_mul_detS p hp hgt, detS_prime p hp hgt]
  have hexp : (p - 3) / 2 = (p - 5) / 2 + 1 := by
    rcases hp.odd_of_ne_two (by omega) with ⟨k, rfl⟩; omega
  rw [hexp, pow_succ']; ring

/-- Combined resolution of Conjecture 1 and Conjecture 2 of Zhi-Wei Sun for `OEIS A372409`. -/
theorem oeis_a372409 :
    (∀ n : ℕ, 1 < n → (2 * n + 1).Prime →
      a n = (((2 * n + 1 - 2) / 3 : ℕ) : ℤ) *
        (if (2 * n + 1) % 4 = 1 then (-1 : ℤ) ^ ((2 * n + 1 + 3) / 4)
          else (-1 : ℤ) ^ ((classNum (2 * n + 1) + 1) / 2))) ∧
    (∀ p : ℕ, p.Prime → 3 < p →
      detS p = 2 ^ ((p - 5) / 2) *
        (if p % 4 = 1 then (-1 : ℤ) ^ ((p + 3) / 4)
          else (-1 : ℤ) ^ ((classNum p - 1) / 2))) :=
  ⟨a_prime, detS_prime⟩

end OeisA372409

theorem OMA.solution : type_of% @OMA.S_oeis_a372409.main :=
  OeisA372409.oeis_a372409
