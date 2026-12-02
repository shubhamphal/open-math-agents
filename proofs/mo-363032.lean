import OMAStatements.S_mo_363032

/-!
# Log-Periodic Continuum Limit and Non-Convergence in the Cyclic Random-Target Duel
# (MathOverflow 363032, OEIS A071818, and OEIS A336233)

We resolve the `p = 1` asymptotic dynamics of MathOverflow question 363032 (posed by Eric,
June 14, 2020; revised June 18, 2020), refute the universal convergence statement for
`B(n) / n` on `(0, 1]`, and establish the exact uniform log-periodic scaling law governing
OEIS A071818 (Henry Bottomley, June 7, 2002) and OEIS A336233 (Yancheng Lu, July 13, 2020,
the "Random Josephus Game"). The small-`p` regime (whether `B(n) / n` can converge for some
`p ∈ (0, 1)` and whether `B(n) → 1` for sufficiently small `p > 0`) remains open.

In the `n`-player cyclic mock duel with marksmanship `p ∈ (0, 1]`, players `1, 2, ..., n` take
turns cyclically starting from player `1`; the active shooter chooses one of the other remaining
players uniformly at random and eliminates that target with probability `p`, continuing until one
survivor wins. Let `s(p, n, k)` be player `k`'s absorption winning probability and `B(n)` any
player maximizing `k ↦ s(p, n, k)`. MathOverflow 363032 asks:
1. Does `lim_{n → ∞} B(n) / n` exist for every `p ∈ (0, 1]`?
2. Is `lim_{n → ∞} B(n) = 1` for all sufficiently small `p > 0`?

The combined statement `mathoverflow_363032` negates the conjunction of affirmative answers to
(1) and (2). We disprove (1) at `p = 1` (hence also the conjunction) and prove the complete
asymptotic continuum limit at `p = 1`:

* **Exact Markov-chain recurrence (all `p ∈ (0, 1]`, `n ≥ 1`)**: `s_nonneg`, `sum_s_eq_one`,
  `s_rec_first`, `s_rec_second`, and `s_rec_general` rigorously derive normalization and the
  three-branch cyclic recurrence directly from the finite absorbing Markov chain `step p n`.
* **Uniform log-periodic continuum limit (`uniform_log_periodic_profile`)**: At `p = 1`, there
  exists a Lipschitz continuous, `1`-periodic, nonnegative, non-constant profile `Ψ : ℝ → ℝ` with
  `∫ z in 0..1, Ψ z = 1` and `‖∫ z in 0..1, (Ψ z : ℂ) * exp (2πi z)‖ ≥ 1 / 50` (in particular
  `sInf (range Ψ) < 1 < sSup (range Ψ)`) such that
  `max_{1 ≤ k ≤ n} |n * s(1, n, k) - Ψ(log n - (k - 1) / n)| → 0` as `n → ∞`.
* **Asymptotic winning probability and macroscopic oscillation (`best_scaled_prob_tendsto`,
  `liminf_lt_limsup_best_ratio_one`, `not_tendsto_best_ratio_one`)**: For every maximizer
  sequence `B(n)` at `p = 1` (including OEIS A336233), `n * s(1, n, B(n)) → sSup (range Ψ) > 1`,
  `liminf (B(n) / n) < limsup (B(n) / n)`, and `B(n) / n` does not converge.
* **Resolution of MO 363032**: `Mathoverflow363032.mathoverflow_363032`.
-/

namespace Mathoverflow363032

open Filter Topology
open scoped BigOperators

/-! ## Problem definitions -/

/-- A state of the `n`-player game: remaining players and current shooter. -/
abbrev State (n : ℕ) := Finset (Fin n) × Fin n

/-- The next remaining player after `i` in the cyclic order on `Fin n`. -/
def nextShooter {n : ℕ} (A : Finset (Fin n)) (i : Fin n) : Fin n :=
  if h : (A.filter fun j ↦ i < j).Nonempty then (A.filter fun j ↦ i < j).min' h
  else if h' : A.Nonempty then A.min' h' else i

/-- One-turn transition matrix of the `n`-player cyclic random-target duel. -/
noncomputable def step (p : ℝ) (n : ℕ) : Matrix (State n) (State n) ℝ := fun x y ↦
  if x.1.card ≤ 1 ∨ x.2 ∉ x.1 then (if y = x then 1 else 0)
  else
    (1 - p) * (if y = (x.1, nextShooter x.1 x.2) then 1 else 0) +
      ∑ t ∈ x.1.erase x.2,
        p / ((x.1.card : ℝ) - 1) *
          (if y = (x.1.erase t, nextShooter (x.1.erase t) x.2) then 1 else 0)

/-- Absorption winning probability of player `k : Fin n` in the `n`-player game. -/
noncomputable def winProb (p : ℝ) (n : ℕ) (k : Fin n) : ℝ :=
  ⨆ t : ℕ, ∑ j : Fin n, (step p n ^ t) (Finset.univ, ⟨0, Fin.pos k⟩) ({k}, j)

/-- Winning probability `s(p, n, k)` of player `k ∈ {1, ..., n}` in the `n`-player game. -/
noncomputable def s (p : ℝ) (n k : ℕ) : ℝ :=
  if h : 1 ≤ k ∧ k ≤ n then winProb p n ⟨k - 1, by omega⟩ else 0

/-- Player `b ∈ {1, ..., n}` achieves the maximum winning probability in the `n`-player game. -/
def IsBest (p : ℝ) (n b : ℕ) : Prop :=
  1 ≤ b ∧ b ≤ n ∧ ∀ k, 1 ≤ k → k ≤ n → s p n k ≤ s p n b

/-! ## Section 1: Exact Markov-chain symmetry and cyclic recurrence for all `p ∈ (0, 1]` -/

/-- Element of `A` at cyclic offset `r` after `i` (using `orderEmbOfFin`). -/
private noncomputable def cycAt {n : ℕ} (A : Finset (Fin n)) (i : Fin n) (r : ℕ) : Fin n :=
  if hm : 0 < A.card then
    let e := A.orderEmbOfFin rfl
    let idx0 := (A.filter fun j ↦ j < i).card
    e ⟨(idx0 + r) % A.card, Nat.mod_lt _ hm⟩
  else i

private lemma card_filter_lt_orderEmbOfFin {n : ℕ} (A : Finset (Fin n)) (a : Fin A.card) :
    (A.filter fun j ↦ j < A.orderEmbOfFin rfl a).card = a.val := by
  let e := A.orderEmbOfFin rfl
  have hbij : Finset.image (fun b : Fin A.card ↦ e b) (Finset.univ.filter fun b ↦ b < a) =
      A.filter fun j ↦ j < e a := by
    ext j
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨b, hba, rfl⟩
      exact ⟨A.orderEmbOfFin_mem rfl b, e.strictMono hba⟩
    · rintro ⟨hjA, hja⟩
      obtain ⟨b, rfl⟩ : ∃ b, e b = j := by
        have hj : j ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hjA
        exact hj
      exact ⟨b, e.lt_iff_lt.mp hja, rfl⟩
  rw [← hbij, Finset.card_image_of_injective _ e.injective]
  have hcard : (Finset.univ.filter fun b : Fin A.card ↦ b < a) = Finset.Iio a := by
    ext b; simp
  rw [hcard, Fin.card_Iio]

private lemma orderEmbOfFin_card_filter_lt {n : ℕ} {A : Finset (Fin n)} {i : Fin n} (hi : i ∈ A) :
    ∃ hlt : (A.filter fun j ↦ j < i).card < A.card,
      A.orderEmbOfFin rfl ⟨(A.filter fun j ↦ j < i).card, hlt⟩ = i := by
  have hi' : i ∈ Set.range (A.orderEmbOfFin rfl) := by
    rw [Finset.range_orderEmbOfFin]; exact hi
  obtain ⟨a, ha⟩ := hi'
  have hcard : (A.filter fun j ↦ j < i).card = a.val := by
    rw [← ha]; exact card_filter_lt_orderEmbOfFin A a
  refine ⟨by rw [hcard]; exact a.isLt, ?_⟩
  convert ha

private lemma nextShooter_orderEmbOfFin {n : ℕ} (A : Finset (Fin n)) (hm : 0 < A.card)
    (a : Fin A.card) :
    nextShooter A (A.orderEmbOfFin rfl a) =
      A.orderEmbOfFin rfl ⟨(a.val + 1) % A.card, Nat.mod_lt _ hm⟩ := by
  let e := A.orderEmbOfFin rfl
  unfold nextShooter
  by_cases hlast : a.val + 1 < A.card
  · let a' : Fin A.card := ⟨a.val + 1, hlast⟩
    have hmem : e a' ∈ A.filter fun j ↦ e a < j := by
      rw [Finset.mem_filter]
      exact ⟨A.orderEmbOfFin_mem rfl a', e.strictMono (by show a.val < a.val + 1; omega)⟩
    have hne : (A.filter fun j ↦ e a < j).Nonempty := ⟨e a', hmem⟩
    rw [dif_pos hne]
    have hmod : (a.val + 1) % A.card = a.val + 1 := Nat.mod_eq_of_lt hlast
    have htarget : e ⟨(a.val + 1) % A.card, Nat.mod_lt _ hm⟩ = e a' := by
      congr 1; exact Fin.ext hmod
    rw [htarget]
    apply le_antisymm (Finset.min'_le _ _ hmem)
    refine (Finset.le_min'_iff _ _).mpr fun y hy ↦ ?_
    rw [Finset.mem_filter] at hy
    have hyr : y ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hy.1
    obtain ⟨b, rfl⟩ := hyr
    have hab : a < b := e.lt_iff_lt.mp hy.2
    exact e.monotone (show a' ≤ b from Fin.le_def.mpr (by show a.val + 1 ≤ b.val; omega))
  · have hne : ¬ (A.filter fun j ↦ e a < j).Nonempty := by
      rintro ⟨y, hy⟩
      rw [Finset.mem_filter] at hy
      have hyr : y ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hy.1
      obtain ⟨b, rfl⟩ := hyr
      have hab : a.val < b.val := e.lt_iff_lt.mp hy.2
      have hb := b.isLt
      omega
    have hAne : A.Nonempty := Finset.card_pos.mp hm
    rw [dif_neg hne, dif_pos hAne]
    have haeq : a.val + 1 = A.card := by have := a.isLt; omega
    have hmod : (a.val + 1) % A.card = 0 := by rw [haeq, Nat.mod_self]
    have htarget : e ⟨(a.val + 1) % A.card, Nat.mod_lt _ hm⟩ = e ⟨0, hm⟩ := by
      congr 1; exact Fin.ext hmod
    rw [htarget, Finset.orderEmbOfFin_zero rfl hm]

private lemma cycAt_mem {n : ℕ} {A : Finset (Fin n)} {i : Fin n} (hi : i ∈ A) (r : ℕ) :
    cycAt A i r ∈ A := by
  have hm : 0 < A.card := Finset.card_pos.mpr ⟨i, hi⟩
  simp only [cycAt, dif_pos hm]
  exact A.orderEmbOfFin_mem rfl _

private lemma cycAt_zero {n : ℕ} {A : Finset (Fin n)} {i : Fin n} (hi : i ∈ A) :
    cycAt A i 0 = i := by
  have hm : 0 < A.card := Finset.card_pos.mpr ⟨i, hi⟩
  obtain ⟨hlt, heq⟩ := orderEmbOfFin_card_filter_lt hi
  simp only [cycAt, dif_pos hm, add_zero, Nat.mod_eq_of_lt hlt]
  exact heq

private lemma cycAt_mod {n : ℕ} (A : Finset (Fin n)) (i : Fin n) (r : ℕ) :
    cycAt A i (r % A.card) = cycAt A i r := by
  by_cases hm : 0 < A.card
  · simp only [cycAt, dif_pos hm, Nat.add_mod_mod]
  · simp only [cycAt, dif_neg hm]

private lemma cycAt_injOn {n : ℕ} {A : Finset (Fin n)} {i : Fin n} (hi : i ∈ A)
    {r₁ r₂ : ℕ} (hr₁ : r₁ < A.card) (hr₂ : r₂ < A.card)
    (heq : cycAt A i r₁ = cycAt A i r₂) : r₁ = r₂ := by
  have hm : 0 < A.card := Finset.card_pos.mpr ⟨i, hi⟩
  simp only [cycAt, dif_pos hm] at heq
  have hfin := (A.orderEmbOfFin rfl).injective heq
  have hval : ((A.filter fun j ↦ j < i).card + r₁) % A.card =
      ((A.filter fun j ↦ j < i).card + r₂) % A.card := congr_arg Fin.val hfin
  obtain ⟨hlt, _⟩ := orderEmbOfFin_card_filter_lt hi
  set c := (A.filter fun j ↦ j < i).card
  by_cases h1 : c + r₁ < A.card <;> by_cases h2 : c + r₂ < A.card
  · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hval; omega
  · have h2' : (c + r₂) % A.card = c + r₂ - A.card := by
      conv_lhs => rw [show c + r₂ = (c + r₂ - A.card) + A.card by omega]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [Nat.mod_eq_of_lt h1, h2'] at hval; omega
  · have h1' : (c + r₁) % A.card = c + r₁ - A.card := by
      conv_lhs => rw [show c + r₁ = (c + r₁ - A.card) + A.card by omega]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1', Nat.mod_eq_of_lt h2] at hval; omega
  · have h1' : (c + r₁) % A.card = c + r₁ - A.card := by
      conv_lhs => rw [show c + r₁ = (c + r₁ - A.card) + A.card by omega]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have h2' : (c + r₂) % A.card = c + r₂ - A.card := by
      conv_lhs => rw [show c + r₂ = (c + r₂ - A.card) + A.card by omega]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1', h2'] at hval; omega

private lemma cycAt_nextShooter {n : ℕ} {A : Finset (Fin n)} {i : Fin n} (hi : i ∈ A) (r : ℕ) :
    cycAt A (nextShooter A i) r = cycAt A i (r + 1) := by
  have hm : 0 < A.card := Finset.card_pos.mpr ⟨i, hi⟩
  obtain ⟨hlt, heq⟩ := orderEmbOfFin_card_filter_lt hi
  have hns : nextShooter A i =
      A.orderEmbOfFin rfl ⟨((A.filter fun j ↦ j < i).card + 1) % A.card, Nat.mod_lt _ hm⟩ := by
    conv_lhs => rw [← heq]
    exact nextShooter_orderEmbOfFin A hm _
  have hcard : (A.filter fun j ↦ j < nextShooter A i).card =
      ((A.filter fun j ↦ j < i).card + 1) % A.card := by
    rw [hns]; exact card_filter_lt_orderEmbOfFin A _
  simp only [cycAt, dif_pos hm, hcard, Nat.mod_add_mod]
  congr 1; apply Fin.ext; dsimp; rw [Nat.add_assoc, Nat.add_comm 1 r]

private lemma image_cycAt_range {n : ℕ} {A : Finset (Fin n)} {i : Fin n} (hi : i ∈ A) :
    Finset.image (cycAt A i) (Finset.range A.card) = A := by
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    rw [Finset.mem_image] at hx
    rcases hx with ⟨r, _, rfl⟩
    exact cycAt_mem hi r
  · rw [Finset.card_image_of_injOn]
    · simp
    · intro r₁ hr₁ r₂ hr₂ h
      exact cycAt_injOn hi (Finset.mem_range.mp hr₁) (Finset.mem_range.mp hr₂) h

private lemma image_cycAt_Ico_eq_erase {n : ℕ} {A : Finset (Fin n)} {i : Fin n} (hi : i ∈ A) :
    Finset.image (cycAt A i) (Finset.Ico 1 A.card) = A.erase i := by
  ext x
  simp only [Finset.mem_image, Finset.mem_Ico, Finset.mem_erase]
  constructor
  · rintro ⟨r, ⟨hr1, hr2⟩, rfl⟩
    refine ⟨?_, cycAt_mem hi r⟩
    intro heq
    have heq' : cycAt A i r = cycAt A i 0 := heq.trans (cycAt_zero hi).symm
    have := cycAt_injOn hi hr2 (show 0 < A.card by omega) heq'
    omega
  · rintro ⟨hxi, hxA⟩
    rw [← image_cycAt_range hi, Finset.mem_image] at hxA
    rcases hxA with ⟨r, hr, rfl⟩
    rw [Finset.mem_range] at hr
    rcases Nat.eq_zero_or_pos r with rfl | hrpos
    · exact absurd (cycAt_zero hi) hxi
    · exact ⟨r, ⟨hrpos, hr⟩, rfl⟩

/-- Cyclic distance in `A` from `i` to `x ∈ A`: unique `r < A.card` with `cycAt A i r = x`. -/
private lemma cycDist_formula {n : ℕ} {A : Finset (Fin n)} {i x : Fin n}
    (hi : i ∈ A) (hx : x ∈ A) :
    cycAt A i (((A.filter fun j ↦ j < x).card + A.card -
      (A.filter fun j ↦ j < i).card) % A.card) = x := by
  have hm : 0 < A.card := Finset.card_pos.mpr ⟨i, hi⟩
  obtain ⟨hi_lt, _⟩ := orderEmbOfFin_card_filter_lt hi
  obtain ⟨hx_lt, hx_eq⟩ := orderEmbOfFin_card_filter_lt hx
  simp only [cycAt, dif_pos hm]
  set ci := (A.filter fun j ↦ j < i).card
  set cx := (A.filter fun j ↦ j < x).card
  have hmod : (ci + (cx + A.card - ci) % A.card) % A.card = cx := by
    rw [Nat.add_mod_mod, show ci + (cx + A.card - ci) = cx + A.card by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hx_lt]
  convert hx_eq

/-- Removing `t = cycAt A i u` (`1 ≤ u < m`, `m = A.card ≥ 2`) shifts cyclic coordinates relative
to `nextShooter (A.erase t) i` as: `0 ↦ m - 2`, `r < u ↦ r - 1`, `r > u ↦ r - 2`. -/
private lemma cycAt_erase_shift {n : ℕ} {A : Finset (Fin n)} {i : Fin n} (hi : i ∈ A)
    (hm : 2 ≤ A.card) {u : ℕ} (hu1 : 1 ≤ u) (hu2 : u < A.card) :
    let B := A.erase (cycAt A i u)
    let i' := nextShooter B i
    cycAt B i' (A.card - 2) = i ∧
      (∀ r, 1 ≤ r → r < u → cycAt B i' (r - 1) = cycAt A i r) ∧
      (∀ r, u < r → r < A.card → cycAt B i' (r - 2) = cycAt A i r) := by
  intro B i'
  set m := A.card
  set t := cycAt A i u
  have hti : t ≠ i := by
    intro h; rw [← cycAt_zero hi] at h
    have := cycAt_injOn hi hu2 (by omega) h; omega
  have htA : t ∈ A := cycAt_mem hi u
  have hiB : i ∈ B := Finset.mem_erase.mpr ⟨hti.symm, hi⟩
  have hBcard : B.card = m - 1 := Finset.card_erase_of_mem htA
  have hBpos : 0 < B.card := by omega
  have hrank : ∀ x ∈ A, x ≠ t →
      (B.filter fun j ↦ j < x).card =
        (A.filter fun j ↦ j < x).card - if t < x then 1 else 0 := by
    intro x _ _
    by_cases htx : t < x
    · rw [if_pos htx]
      have hmem : t ∈ A.filter fun j ↦ j < x := Finset.mem_filter.mpr ⟨htA, htx⟩
      have hfeq : B.filter (fun j ↦ j < x) = (A.filter fun j ↦ j < x).erase t :=
        Finset.filter_erase _ _ _
      rw [hfeq, Finset.card_erase_of_mem hmem]
    · rw [if_neg htx, Nat.sub_zero]
      have hnmem : t ∉ A.filter fun j ↦ j < x := by
        rw [Finset.mem_filter]; rintro ⟨_, h⟩; exact htx h
      rw [Finset.filter_erase, Finset.erase_eq_of_notMem hnmem]
  have hrel : ∀ r, r < m → r ≠ u →
      cycAt B i (if r < u then r else r - 1) = cycAt A i r := by
    intro r hr hru
    set x := cycAt A i r
    have hxA : x ∈ A := cycAt_mem hi r
    have hxt : x ≠ t := by
      intro h; exact hru (cycAt_injOn hi hr hu2 h)
    have hxB : x ∈ B := Finset.mem_erase.mpr ⟨hxt, hxA⟩
    set ci := (A.filter fun j ↦ j < i).card
    set ct := (A.filter fun j ↦ j < t).card
    set cx := (A.filter fun j ↦ j < x).card
    obtain ⟨hci, _⟩ := orderEmbOfFin_card_filter_lt hi
    have hmpos : 0 < A.card := by omega
    have hct : ct = (ci + u) % m := by
      have ht_eq : t = A.orderEmbOfFin rfl ⟨(ci + u) % A.card, Nat.mod_lt _ hmpos⟩ := by
        simp only [t, cycAt, dif_pos hmpos, ci]
      simpa only [ct, ht_eq, m] using card_filter_lt_orderEmbOfFin A
        ⟨(ci + u) % A.card, Nat.mod_lt _ hmpos⟩
    have hcx : cx = (ci + r) % m := by
      have hx_eq : x = A.orderEmbOfFin rfl ⟨(ci + r) % A.card, Nat.mod_lt _ hmpos⟩ := by
        simp only [x, cycAt, dif_pos hmpos, ci]
      simpa only [cx, hx_eq, m] using card_filter_lt_orderEmbOfFin A
        ⟨(ci + r) % A.card, Nat.mod_lt _ hmpos⟩
    have hlt_iff : ∀ a ∈ A, ∀ b ∈ A,
        a < b ↔ (A.filter fun j ↦ j < a).card < (A.filter fun j ↦ j < b).card := by
      intro a ha b hb
      obtain ⟨hla, hea⟩ := orderEmbOfFin_card_filter_lt ha
      obtain ⟨hlb, heb⟩ := orderEmbOfFin_card_filter_lt hb
      conv_lhs => rw [← hea, ← heb]
      rw [(A.orderEmbOfFin rfl).lt_iff_lt, Fin.lt_def]
    have hbi := hrank i hi hti.symm
    have hbx := hrank x hxA hxt
    simp only [hlt_iff t htA i hi] at hbi
    simp only [hlt_iff t htA x hxA] at hbx
    have hmod_eq : ((B.filter fun j ↦ j < x).card + B.card -
        (B.filter fun j ↦ j < i).card) % B.card = if r < u then r else r - 1 := by
      rw [hbi, hbx, hBcard]
      have hct_lt : ct < m := by rw [hct]; exact Nat.mod_lt _ (by omega)
      have hcx_lt : cx < m := by rw [hcx]; exact Nat.mod_lt _ (by omega)
      have hct_cases : (ci + u < m ∧ ct = ci + u) ∨ (m ≤ ci + u ∧ ct = ci + u - m) := by
        by_cases h : ci + u < m
        · left; exact ⟨h, by rw [hct, Nat.mod_eq_of_lt h]⟩
        · right; refine ⟨by omega, ?_⟩
          rw [hct]
          conv_lhs => rw [show ci + u = (ci + u - m) + m by omega]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have hcx_cases : (ci + r < m ∧ cx = ci + r) ∨ (m ≤ ci + r ∧ cx = ci + r - m) := by
        by_cases h : ci + r < m
        · left; exact ⟨h, by rw [hcx, Nat.mod_eq_of_lt h]⟩
        · right; refine ⟨by omega, ?_⟩
          rw [hcx]
          conv_lhs => rw [show ci + r = (ci + r - m) + m by omega]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      by_cases hru_lt : r < u
      · rw [if_pos hru_lt]
        rcases hct_cases with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          rcases hcx_cases with ⟨h3, h4⟩ | ⟨h3, h4⟩
        · rw [if_neg (by omega), if_neg (by omega)]
          rw [show cx - 0 + (m - 1) - (ci - 0) = r + (m - 1) by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        · omega
        · rw [if_pos (by omega), if_pos (by omega)]
          rw [show cx - 1 + (m - 1) - (ci - 1) = r + (m - 1) by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        · rw [if_pos (show ct < ci by omega), if_neg (show ¬ ct < cx by omega)]
          rw [show cx - 0 + (m - 1) - (ci - 1) = r by omega, Nat.mod_eq_of_lt (by omega)]
      · rw [if_neg hru_lt]
        have hur : u < r := by omega
        rcases hct_cases with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          rcases hcx_cases with ⟨h3, h4⟩ | ⟨h3, h4⟩
        · rw [if_pos (by omega), if_neg (by omega)]
          rw [show cx - 1 + (m - 1) - (ci - 0) = r - 1 + (m - 1) by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        · rw [if_neg (by omega), if_neg (by omega)]
          rw [show cx - 0 + (m - 1) - (ci - 0) = r - 1 by omega, Nat.mod_eq_of_lt (by omega)]
        · omega
        · rw [if_pos (by omega), if_pos (by omega)]
          rw [show cx - 1 + (m - 1) - (ci - 1) = r - 1 by omega, Nat.mod_eq_of_lt (by omega)]
    rw [← hmod_eq]
    exact cycDist_formula hiB hxB
  refine ⟨?_, ?_, ?_⟩
  · rw [cycAt_nextShooter hiB, show m - 2 + 1 = B.card by omega, ← cycAt_mod, Nat.mod_self]
    exact cycAt_zero hiB
  · intro r hr1 hru
    rw [cycAt_nextShooter hiB, show r - 1 + 1 = r by omega]
    have h := hrel r (by omega) (by omega)
    rwa [if_pos hru] at h
  · intro r hur hrm
    rw [cycAt_nextShooter hiB, show r - 2 + 1 = r - 1 by omega]
    have h := hrel r hrm (by omega)
    rwa [if_neg (by omega)] at h

private lemma step_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) (x y : State n) :
    0 ≤ step p n x y := by
  unfold step
  by_cases h : x.1.card ≤ 1 ∨ x.2 ∉ x.1
  · rw [if_pos h]
    split_ifs <;> positivity
  · rw [if_neg h]
    have h2 : 2 ≤ x.1.card := by omega
    apply add_nonneg
    · apply mul_nonneg (by linarith)
      split_ifs <;> positivity
    · apply Finset.sum_nonneg
      intro t _
      apply mul_nonneg
      · apply div_nonneg hp0
        have : (2 : ℝ) ≤ x.1.card := by exact_mod_cast h2
        linarith
      · split_ifs <;> positivity

private lemma step_row_sum (p : ℝ) (n : ℕ) (x : State n) :
    ∑ y : State n, step p n x y = 1 := by
  unfold step
  by_cases h : x.1.card ≤ 1 ∨ x.2 ∉ x.1
  · simp [h]
  · simp only [if_neg h, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_one,
      Finset.sum_const, nsmul_eq_mul]
    have h2 : 2 ≤ x.1.card := by omega
    have hx2 : x.2 ∈ x.1 := by tauto
    rw [Finset.card_erase_of_mem hx2, Nat.cast_sub (by omega), Nat.cast_one]
    have hne : (x.1.card : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ x.1.card := by exact_mod_cast h2
      linarith
    field_simp [hne]
    ring

private lemma step_pow_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n t : ℕ) (x y : State n) :
    0 ≤ (step p n ^ t) x y := by
  induction t generalizing x y with
  | zero =>
    change 0 ≤ (1 : Matrix (State n) (State n) ℝ) x y
    simp only [Matrix.one_apply]
    split_ifs <;> positivity
  | succ t ih =>
    rw [pow_succ', Matrix.mul_apply]
    exact Finset.sum_nonneg fun z _ ↦ mul_nonneg (step_nonneg hp0 hp1 n x z) (ih z y)

private lemma step_pow_row_sum (p : ℝ) (n t : ℕ) (x : State n) :
    ∑ y : State n, (step p n ^ t) x y = 1 := by
  induction t generalizing x with
  | zero =>
    change ∑ y : State n, (1 : Matrix (State n) (State n) ℝ) x y = 1
    simp [Matrix.one_apply]
  | succ t ih =>
    simp_rw [pow_succ', Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, ih, mul_one]
    exact step_row_sum p n x

private lemma step_of_absorbing (p : ℝ) (n : ℕ) {x : State n} (hx : x.1.card ≤ 1) (y : State n) :
    step p n x y = if y = x then 1 else 0 := by
  unfold step; rw [if_pos (Or.inl hx)]

private lemma step_support_subset {p : ℝ} {n : ℕ} {x y : State n} (h : step p n x y ≠ 0) :
    y.1 ⊆ x.1 := by
  unfold step at h
  by_cases habs : x.1.card ≤ 1 ∨ x.2 ∉ x.1
  · simp only [if_pos habs] at h
    split_ifs at h with hyx
    · exact hyx ▸ Finset.Subset.rfl
    · exact absurd rfl h
  · simp only [if_neg habs] at h
    by_cases h1 : y = (x.1, nextShooter x.1 x.2)
    · rw [h1]
    · simp only [if_neg h1, mul_zero, zero_add] at h
      obtain ⟨t, _, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
      split_ifs at ht with h2
      · rw [h2]; exact Finset.erase_subset t x.1
      · simp at ht

private lemma step_pow_support_subset {p : ℝ} {n t : ℕ} {x y : State n}
    (h : (step p n ^ t) x y ≠ 0) : y.1 ⊆ x.1 := by
  induction t generalizing x y with
  | zero =>
    change (1 : Matrix (State n) (State n) ℝ) x y ≠ 0 at h
    simp only [Matrix.one_apply] at h
    split_ifs at h with hxy
    · exact hxy ▸ Finset.Subset.rfl
    · exact absurd rfl h
  | succ t ih =>
    rw [pow_succ', Matrix.mul_apply] at h
    obtain ⟨z, _, hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    exact (ih (right_ne_zero_of_mul hz)).trans (step_support_subset (left_ne_zero_of_mul hz))

/-- Absorption probability into `{k}` starting from an arbitrary state `x`. -/
private noncomputable def stateWin (p : ℝ) (n : ℕ) (x : State n) (k : Fin n) : ℝ :=
  ⨆ t : ℕ, ∑ j : Fin n, (step p n ^ t) x ({k}, j)

private lemma hitProb_le_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n t : ℕ)
    (x : State n) (k : Fin n) :
    ∑ j : Fin n, (step p n ^ t) x ({k}, j) ≤ 1 := by
  have hinj : Function.Injective (fun j : Fin n ↦ (({k}, j) : State n)) :=
    fun j₁ j₂ h ↦ congr_arg Prod.snd h
  calc
    ∑ j : Fin n, (step p n ^ t) x ({k}, j) =
        ∑ y ∈ Finset.univ.image (fun j : Fin n ↦ (({k}, j) : State n)), (step p n ^ t) x y := by
      rw [Finset.sum_image (fun a _ b _ h ↦ hinj h)]
    _ ≤ ∑ y : State n, (step p n ^ t) x y :=
      Finset.sum_le_univ_sum_of_nonneg fun y ↦ step_pow_nonneg hp0 hp1 n t x y
    _ = 1 := step_pow_row_sum p n t x

private lemma hitProb_mono {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ)
    (x : State n) (k : Fin n) :
    Monotone (fun t : ℕ ↦ ∑ j : Fin n, (step p n ^ t) x ({k}, j)) := by
  refine monotone_nat_of_le_succ fun t ↦ ?_
  have hstep : ∀ j : Fin n, (step p n ^ t) x ({k}, j) ≤ (step p n ^ (t + 1)) x ({k}, j) := by
    intro j
    rw [pow_succ, Matrix.mul_apply]
    have hmem : (({k}, j) : State n) ∈ (Finset.univ : Finset (State n)) := Finset.mem_univ _
    calc
      (step p n ^ t) x ({k}, j) =
          (step p n ^ t) x ({k}, j) * step p n ({k}, j) ({k}, j) := by
        rw [step_of_absorbing p n (by simp), if_pos rfl, mul_one]
      _ ≤ ∑ z : State n, (step p n ^ t) x z * step p n z ({k}, j) :=
        Finset.single_le_sum
          (fun z _ ↦ mul_nonneg (step_pow_nonneg hp0 hp1 n t x z)
            (step_nonneg hp0 hp1 n z ({k}, j))) hmem
  exact Finset.sum_le_sum fun j _ ↦ hstep j

private lemma tendsto_hitProb {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ)
    (x : State n) (k : Fin n) :
    Tendsto (fun t : ℕ ↦ ∑ j : Fin n, (step p n ^ t) x ({k}, j)) atTop
      (𝓝 (stateWin p n x k)) :=
  tendsto_atTop_ciSup (hitProb_mono hp0 hp1 n x k) ⟨1, by
    rintro _ ⟨t, rfl⟩; exact hitProb_le_one hp0 hp1 n t x k⟩

private lemma stateWin_of_notMem {p : ℝ} {n : ℕ} {x : State n} {k : Fin n} (hk : k ∉ x.1) :
    stateWin p n x k = 0 := by
  unfold stateWin
  have hzero : ∀ t : ℕ, ∑ j : Fin n, (step p n ^ t) x ({k}, j) = 0 := by
    intro t
    apply Finset.sum_eq_zero
    intro j _
    by_contra hne
    have hsub := step_pow_support_subset hne
    exact hk (hsub (Finset.mem_singleton_self k))
  simp [hzero]

private lemma stateWin_singleton (p : ℝ) (n : ℕ) (k i : Fin n) :
    stateWin p n ({k}, i) k = 1 := by
  have hall : ∀ t : ℕ, ∀ y : State n,
      (step p n ^ t) ({k}, i) y = if y = ({k}, i) then 1 else 0 := by
    intro t
    induction t with
    | zero =>
      intro y
      change (1 : Matrix (State n) (State n) ℝ) ({k}, i) y = _
      simp [Matrix.one_apply, eq_comm]
    | succ t ih =>
      intro y
      rw [pow_succ, Matrix.mul_apply]
      have habs : ∀ z : State n, z = ({k}, i) → step p n z y = if y = ({k}, i) then 1 else 0 := by
        rintro _ rfl; exact step_of_absorbing p n (by simp) y
      simp only [ih, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      exact habs _ rfl
  have hsum : ∀ t : ℕ, ∑ j : Fin n, (step p n ^ t) ({k}, i) ({k}, j) = 1 := by
    intro t; simp [hall t]
  unfold stateWin
  simp [hsum]

private lemma stateWin_harmonic {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ)
    {A : Finset (Fin n)} {i : Fin n} (hA : 2 ≤ A.card) (hi : i ∈ A) (k : Fin n) :
    stateWin p n (A, i) k =
      (1 - p) * stateWin p n (A, nextShooter A i) k +
        ∑ u ∈ A.erase i,
          p / ((A.card : ℝ) - 1) * stateWin p n (A.erase u, nextShooter (A.erase u) i) k := by
  let f : State n → ℕ → ℝ := fun x t ↦ ∑ j : Fin n, (step p n ^ t) x ({k}, j)
  have hstep : ∀ t : ℕ, f (A, i) (t + 1) =
      (1 - p) * f (A, nextShooter A i) t +
        ∑ u ∈ A.erase i,
          p / ((A.card : ℝ) - 1) * f (A.erase u, nextShooter (A.erase u) i) t := by
    intro t
    have hnot : ¬ (A.card ≤ 1 ∨ i ∉ A) := by
      intro hor; exact hor.elim (fun _ ↦ by omega) (fun h2 ↦ h2 hi)
    calc
      f (A, i) (t + 1) = ∑ z : State n, step p n (A, i) z * f z t := by
        simp only [f, pow_succ', Matrix.mul_apply]
        rw [Finset.sum_comm]
        simp_rw [Finset.mul_sum]
      _ = _ := by
        simp only [step, if_neg hnot, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
        congr 1
        · simp [ite_mul]
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          simp [ite_mul]
  have hlhs : Tendsto (fun t ↦ f (A, i) (t + 1)) atTop (𝓝 (stateWin p n (A, i) k)) :=
    (tendsto_hitProb hp0 hp1 n (A, i) k).comp (tendsto_add_atTop_nat 1)
  have hrhs : Tendsto
      (fun t ↦ (1 - p) * f (A, nextShooter A i) t +
        ∑ u ∈ A.erase i,
          p / ((A.card : ℝ) - 1) * f (A.erase u, nextShooter (A.erase u) i) t)
      atTop
      (𝓝 ((1 - p) * stateWin p n (A, nextShooter A i) k +
        ∑ u ∈ A.erase i,
          p / ((A.card : ℝ) - 1) * stateWin p n (A.erase u, nextShooter (A.erase u) i) k)) := by
    refine Tendsto.add ((tendsto_hitProb hp0 hp1 n _ k).const_mul _) ?_
    exact tendsto_finsetSum _ fun u _ ↦ (tendsto_hitProb hp0 hp1 n _ k).const_mul _
  exact tendsto_nhds_unique hlhs (hrhs.congr fun t ↦ (hstep t).symm)

/-- Explicit cyclic recurrence solution `recWin p m r` (`m ≥ 1`, `0 ≤ r < m`). -/
private noncomputable def recWin (p : ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | 1, r => if r = 0 then 1 else 0
  | m + 2, r =>
    let q := 1 - p
    let N := m + 2
    let rhs : ℕ → ℝ := fun j ↦
      if j = 0 then recWin p (m + 1) m
      else
        (((m + 1 - j : ℕ) : ℝ) * recWin p (m + 1) (j - 1) +
          ((j - 1 : ℕ) : ℝ) * recWin p (m + 1) (j - 2)) / ((m + 1 : ℕ) : ℝ)
    if r < N then
      (p / (1 - q ^ N)) * ∑ d ∈ Finset.range N, q ^ d * rhs ((r + N - d) % N)
    else 0

private lemma recWin_one (p : ℝ) : recWin p 1 0 = 1 := by simp [recWin]

private lemma recWin_cyclic_eq {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) {m : ℕ} (hm : 2 ≤ m)
    {r : ℕ} (hr : r < m) :
    recWin p m r =
      (1 - p) * recWin p m ((r + m - 1) % m) +
        p * (if r = 0 then recWin p (m - 1) (m - 2)
          else (((m - 1 - r : ℕ) : ℝ) * recWin p (m - 1) (r - 1) +
            ((r - 1 : ℕ) : ℝ) * recWin p (m - 1) (r - 2)) / ((m - 1 : ℕ) : ℝ)) := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by omega⟩
  set N := m' + 2
  set q := 1 - p
  have hq0 : 0 ≤ q := by linarith
  have hq1 : q < 1 := by linarith
  have hqN : 1 - q ^ N ≠ 0 := by
    have : q ^ N < 1 := pow_lt_one₀ hq0 hq1 (by omega)
    linarith
  let rhs : ℕ → ℝ := fun j ↦
    if j = 0 then recWin p (m' + 1) m'
    else
      (((m' + 1 - j : ℕ) : ℝ) * recWin p (m' + 1) (j - 1) +
        ((j - 1 : ℕ) : ℝ) * recWin p (m' + 1) (j - 2)) / ((m' + 1 : ℕ) : ℝ)
  have hdef : ∀ s < N, recWin p N s =
      (p / (1 - q ^ N)) * ∑ d ∈ Finset.range N, q ^ d * rhs ((s + N - d) % N) := by
    intro s hs; simp only [N, recWin, if_pos hs]; rfl
  have hprev_lt : (r + N - 1) % N < N := Nat.mod_lt _ (by omega)
  rw [hdef r hr, hdef _ hprev_lt]
  change (p / (1 - q ^ N)) * ∑ d ∈ Finset.range N, q ^ d * rhs ((r + N - d) % N) =
    q * ((p / (1 - q ^ N)) *
      ∑ d ∈ Finset.range N, q ^ d * rhs (((r + N - 1) % N + N - d) % N)) + p * rhs r
  have hshift : ∀ d < N, ((r + N - 1) % N + N - d) % N = (r + N + N - (d + 1)) % N := by
    intro d hd
    have h1 : (r + N - 1) % N + N - d = (r + N - 1) % N + (N - d) := by omega
    rw [h1, Nat.mod_add_mod]
    have h2 : r + N - 1 + (N - d) = r + N + N - (d + 1) := by omega
    rw [h2]
  have hsum_prev : q * ∑ d ∈ Finset.range N, q ^ d * rhs (((r + N - 1) % N + N - d) % N) =
      (∑ d ∈ Finset.Ico 1 N, q ^ d * rhs ((r + N - d) % N)) + q ^ N * rhs r := by
    rw [Finset.mul_sum, Finset.sum_range_succ]
    congr 1
    · have hbij : ∑ d ∈ Finset.range (m' + 1),
          q * (q ^ d * rhs (((r + N - 1) % N + N - d) % N)) =
          ∑ d ∈ Finset.range (m' + 1), q ^ (d + 1) * rhs ((r + N - (d + 1)) % N) := by
        refine Finset.sum_congr rfl fun d hd ↦ ?_
        rw [Finset.mem_range] at hd
        rw [hshift d (by omega)]
        have hmod : (r + N + N - (d + 1)) % N = (r + N - (d + 1)) % N := by
          rw [show r + N + N - (d + 1) = (r + N - (d + 1)) + N by omega, Nat.add_mod_right]
        rw [hmod, ← mul_assoc, ← pow_succ']
      rw [hbij]
      have hico := Finset.sum_Ico_add' (fun k ↦ q ^ k * rhs ((r + N - k) % N)) 0 (m' + 1) 1
      rw [zero_add, show m' + 1 + 1 = N from rfl, ← Finset.range_eq_Ico] at hico
      exact hico
    · rw [hshift (m' + 1) (by omega), show m' + 1 + 1 = N by rfl,
        show r + N + N - N = r + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hr,
        ← mul_assoc, ← pow_succ']
  have hsum_cur : ∑ d ∈ Finset.range N, q ^ d * rhs ((r + N - d) % N) =
      rhs r + ∑ d ∈ Finset.Ico 1 N, q ^ d * rhs ((r + N - d) % N) := by
    have : Finset.range N = insert 0 (Finset.Ico 1 N) := by
      ext d; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [this, Finset.sum_insert (by simp), pow_zero, one_mul, Nat.sub_zero,
      Nat.add_mod_right, Nat.mod_eq_of_lt hr]
  set S := ∑ d ∈ Finset.Ico 1 N, q ^ d * rhs ((r + N - d) % N)
  rw [hsum_cur, show q * ((p / (1 - q ^ N)) *
      ∑ d ∈ Finset.range N, q ^ d * rhs (((r + N - 1) % N + N - d) % N)) =
      (p / (1 - q ^ N)) * (q *
      ∑ d ∈ Finset.range N, q ^ d * rhs (((r + N - 1) % N + N - d) % N)) by ring,
    hsum_prev]
  field_simp [hqN]
  ring

private lemma nextShooter_mem {n : ℕ} {A : Finset (Fin n)} {i : Fin n} (hi : i ∈ A) :
    nextShooter A i ∈ A := by
  unfold nextShooter
  by_cases h : (A.filter fun j ↦ i < j).Nonempty
  · rw [dif_pos h]; exact (Finset.mem_filter.mp (Finset.min'_mem _ h)).1
  · have hA : A.Nonempty := ⟨i, hi⟩
    rw [dif_neg h, dif_pos hA]; exact Finset.min'_mem _ hA

private lemma stateWin_eq_recWin {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (n : ℕ) :
    ∀ m : ℕ, 1 ≤ m → ∀ (A : Finset (Fin n)) (i : Fin n),
      A.card = m → i ∈ A → ∀ r < m, stateWin p n (A, i) (cycAt A i r) = recWin p m r := by
  intro m
  induction m with
  | zero => intro hm; omega
  | succ m ih =>
    intro _ A i₀ hcard hi₀
    rcases Nat.eq_zero_or_pos m with rfl | hmpos
    · intro r hr
      have hr0 : r = 0 := by omega
      subst hr0
      rw [cycAt_zero hi₀, recWin_one]
      have hsing : A = {i₀} := by
        rw [Finset.card_eq_one] at hcard
        rcases hcard with ⟨a, rfl⟩
        rw [Finset.mem_singleton] at hi₀
        rw [hi₀]
      rw [hsing]
      exact stateWin_singleton p n i₀ i₀
    · have hm2 : 2 ≤ m + 1 := by omega
      have hA2 : 2 ≤ A.card := by omega
      have hkill : ∀ i ∈ A, ∀ r < m + 1,
          ∑ u ∈ A.erase i,
            p / ((A.card : ℝ) - 1) * stateWin p n (A.erase u, nextShooter (A.erase u) i)
              (cycAt A i r) =
            p * (if r = 0 then recWin p m (m - 1)
              else (((m - r : ℕ) : ℝ) * recWin p m (r - 1) +
                ((r - 1 : ℕ) : ℝ) * recWin p m (r - 2)) / (m : ℝ)) := by
        intro i hi r hr
        rw [← image_cycAt_Ico_eq_erase hi, Finset.sum_image (by
          intro a ha b hb hab
          exact cycAt_injOn hi (Finset.mem_Ico.mp ha).2 (Finset.mem_Ico.mp hb).2 hab)]
        rw [hcard, Nat.cast_add, Nat.cast_one, add_sub_cancel_right, ← Finset.mul_sum]
        have hmne : (m : ℝ) ≠ 0 := by exact_mod_cast hmpos.ne'
        have hterm : ∀ u ∈ Finset.Ico 1 (m + 1),
            stateWin p n (A.erase (cycAt A i u), nextShooter (A.erase (cycAt A i u)) i)
              (cycAt A i r) =
              if r = 0 then recWin p m (m - 1)
              else if r < u then recWin p m (r - 1)
              else if u < r then recWin p m (r - 2)
              else 0 := by
          intro u hu
          rw [Finset.mem_Ico] at hu
          set B := A.erase (cycAt A i u)
          set i' := nextShooter B i
          have hBcard : B.card = m := by
            rw [Finset.card_erase_of_mem (cycAt_mem hi u), hcard]; omega
          have hiB : i ∈ B := by
            refine Finset.mem_erase.mpr ⟨?_, hi⟩
            intro heq
            have := cycAt_injOn hi (show u < A.card by omega) (show 0 < A.card by omega)
              (heq.symm.trans (cycAt_zero hi).symm)
            omega
          have hi'B : i' ∈ B := nextShooter_mem hiB
          obtain ⟨h0, hlt, hgt⟩ := cycAt_erase_shift hi hA2 hu.1 (by omega)
          rw [hcard] at h0 hgt
          rcases Nat.eq_zero_or_pos r with rfl | hrpos
          · rw [if_pos rfl, cycAt_zero hi, ← h0, show m + 1 - 2 = m - 1 by omega]
            exact ih hmpos B i' hBcard hi'B (m - 1) (by omega)
          · rw [if_neg hrpos.ne']
            by_cases hru : r < u
            · rw [if_pos hru, ← hlt r hrpos hru]
              exact ih hmpos B i' hBcard hi'B (r - 1) (by omega)
            · rw [if_neg hru]
              by_cases hur : u < r
              · rw [if_pos hur, ← hgt r hur hr]
                exact ih hmpos B i' hBcard hi'B (r - 2) (by omega)
              · rw [if_neg hur]
                have hreq : r = u := by omega
                subst hreq
                exact stateWin_of_notMem (Finset.notMem_erase _ _)
        rw [Finset.sum_congr rfl hterm]
        rcases Nat.eq_zero_or_pos r with rfl | hrpos
        · simp only [↓reduceIte, Finset.sum_const, Nat.card_Ico,
            Nat.add_sub_cancel, nsmul_eq_mul]
          field_simp [hmne]
        · simp only [if_neg hrpos.ne']
          have hsplit : ∑ u ∈ Finset.Ico 1 (m + 1),
              (if r < u then recWin p m (r - 1)
                else if u < r then recWin p m (r - 2) else 0) =
              ((m - r : ℕ) : ℝ) * recWin p m (r - 1) +
                ((r - 1 : ℕ) : ℝ) * recWin p m (r - 2) := by
            have hpart : Finset.Ico 1 (m + 1) =
                Finset.Ico 1 r ∪ insert r (Finset.Ico (r + 1) (m + 1)) := by
              ext u
              simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_insert]
              omega
            have hdisj : Disjoint (Finset.Ico 1 r) (insert r (Finset.Ico (r + 1) (m + 1))) := by
              rw [Finset.disjoint_left]
              intro u hu1 hu2
              simp only [Finset.mem_Ico, Finset.mem_insert] at hu1 hu2
              omega
            rw [hpart, Finset.sum_union hdisj, Finset.sum_insert (by simp)]
            have hs1 : ∑ u ∈ Finset.Ico 1 r,
                (if r < u then recWin p m (r - 1)
                  else if u < r then recWin p m (r - 2) else 0) =
                ((r - 1 : ℕ) : ℝ) * recWin p m (r - 2) := by
              calc
                _ = ∑ _u ∈ Finset.Ico 1 r, recWin p m (r - 2) := by
                  refine Finset.sum_congr rfl fun u hu ↦ ?_
                  rw [Finset.mem_Ico] at hu
                  rw [if_neg (by omega), if_pos hu.2]
                _ = _ := by simp [Nat.card_Ico]
            have hs2 : ∑ u ∈ Finset.Ico (r + 1) (m + 1),
                (if r < u then recWin p m (r - 1)
                  else if u < r then recWin p m (r - 2) else 0) =
                ((m - r : ℕ) : ℝ) * recWin p m (r - 1) := by
              calc
                _ = ∑ _u ∈ Finset.Ico (r + 1) (m + 1), recWin p m (r - 1) := by
                  refine Finset.sum_congr rfl fun u hu ↦ ?_
                  rw [Finset.mem_Ico] at hu
                  rw [if_pos (by omega)]
                _ = _ := by
                  simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul,
                    show m + 1 - (r + 1) = m - r by omega]
            rw [hs1, hs2, if_neg (by omega), if_neg (by omega)]
            ring
          rw [hsplit]
          field_simp [hmne]
      have hdiff : ∀ i ∈ A, ∀ r < m + 1,
          stateWin p n (A, i) (cycAt A i r) - recWin p (m + 1) r =
            (1 - p) * (stateWin p n (A, nextShooter A i)
              (cycAt A (nextShooter A i) ((r + m) % (m + 1))) -
              recWin p (m + 1) ((r + m) % (m + 1))) := by
        intro i hi r hr
        have h1 := stateWin_harmonic hp0.le hp1 n hA2 hi (cycAt A i r)
        rw [hkill i hi r hr] at h1
        have h2 := recWin_cyclic_eq hp0 hp1 hm2 hr
        rw [show r + (m + 1) - 1 = r + m by omega, show m + 1 - 1 = m by omega,
          show m + 1 - 2 = m - 1 by omega] at h2
        have hcyc : cycAt A (nextShooter A i) ((r + m) % (m + 1)) = cycAt A i r := by
          rw [cycAt_nextShooter hi, ← cycAt_mod A i (_ + 1), hcard, Nat.mod_add_mod,
            show r + m + 1 = r + (m + 1) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hr]
        rw [hcyc, h1, h2]; ring
      let S := A ×ˢ Finset.range (m + 1)
      let err : Fin n × ℕ → ℝ := fun z ↦ |stateWin p n (A, z.1) (cycAt A z.1 z.2) -
        recWin p (m + 1) z.2|
      have hSne : S.Nonempty := ⟨(i₀, 0), Finset.mem_product.mpr ⟨hi₀, by simp⟩⟩
      obtain ⟨z₀, hz₀, hzmax⟩ := Finset.exists_max_image S err hSne
      obtain ⟨hzi, hzr⟩ := Finset.mem_product.mp hz₀
      rw [Finset.mem_range] at hzr
      let z₁ : Fin n × ℕ := (nextShooter A z₀.1, (z₀.2 + m) % (m + 1))
      have hz₁ : z₁ ∈ S := Finset.mem_product.mpr
        ⟨nextShooter_mem hzi, Finset.mem_range.mpr (Nat.mod_lt _ (by omega))⟩
      have hle : err z₀ ≤ (1 - p) * err z₀ := by
        calc
          err z₀ = (1 - p) * err z₁ := by
            dsimp only [err, z₁]
            rw [hdiff z₀.1 hzi z₀.2 hzr, abs_mul, abs_of_nonneg (by linarith)]
          _ ≤ (1 - p) * err z₀ := mul_le_mul_of_nonneg_left (hzmax z₁ hz₁) (by linarith)
      have herr0 : err z₀ = 0 := by
        have hnn : 0 ≤ err z₀ := abs_nonneg _
        nlinarith
      intro r hr
      have hmem : (i₀, r) ∈ S := Finset.mem_product.mpr ⟨hi₀, Finset.mem_range.mpr hr⟩
      have h0 : err (i₀, r) = 0 := le_antisymm (herr0 ▸ hzmax _ hmem) (abs_nonneg _)
      exact sub_eq_zero.mp (abs_eq_zero.mp h0)

private lemma cycAt_univ_zero {n : ℕ} (hn : 0 < n) {r : ℕ} (hr : r < n) :
    cycAt (Finset.univ : Finset (Fin n)) ⟨0, hn⟩ r = ⟨r, hr⟩ := by
  have hcard : (Finset.univ : Finset (Fin n)).card = n := Finset.card_fin n
  have hpos : 0 < (Finset.univ : Finset (Fin n)).card := by omega
  have hfilt : ((Finset.univ : Finset (Fin n)).filter fun j : Fin n ↦ j < ⟨0, hn⟩) = ∅ := by
    ext j; simp [Fin.lt_def]
  simp only [cycAt, dif_pos hpos, hfilt, Finset.card_empty, zero_add]
  have hmod : r % (Finset.univ : Finset (Fin n)).card = r := by
    rw [hcard]; exact Nat.mod_eq_of_lt hr
  have hemb : ∀ a : Fin (Finset.univ : Finset (Fin n)).card,
      ((Finset.univ : Finset (Fin n)).orderEmbOfFin rfl a).val = a.val := by
    intro a
    rw [← card_filter_lt_orderEmbOfFin]
    set x := (Finset.univ : Finset (Fin n)).orderEmbOfFin rfl a
    have : ((Finset.univ : Finset (Fin n)).filter fun j ↦ j < x) = Finset.Iio x := by
      ext j; simp
    rw [this, Fin.card_Iio]
  apply Fin.ext
  exact (hemb _).trans hmod

private lemma winProb_eq_recWin {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) {n : ℕ} (k : Fin n) :
    winProb p n k = recWin p n k.val := by
  have hn : 0 < n := Fin.pos k
  change stateWin p n (Finset.univ, ⟨0, hn⟩) k = recWin p n k.val
  have hk : k = cycAt (Finset.univ : Finset (Fin n)) ⟨0, hn⟩ k.val :=
    (cycAt_univ_zero hn k.isLt).symm
  conv_lhs => rw [hk]
  exact stateWin_eq_recWin hp0 hp1 n n (by omega) Finset.univ ⟨0, hn⟩
    (Finset.card_fin n) (Finset.mem_univ _) k.val k.isLt

private lemma s_eq_recWin {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) {n k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k ≤ n) :
    s p n k = recWin p n (k - 1) := by
  unfold s
  rw [dif_pos ⟨hk1, hk2⟩, winProb_eq_recWin hp0 hp1]

private lemma recWin_nonneg {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    ∀ m r : ℕ, 0 ≤ recWin p m r
  | 0, _ => by simp [recWin]
  | 1, r => by simp only [recWin]; split_ifs <;> positivity
  | m + 2, r => by
    simp only [recWin]
    split_ifs with hr
    · apply mul_nonneg
      · apply div_nonneg hp0.le
        have : (1 - p) ^ (m + 2) < 1 := pow_lt_one₀ (by linarith) (by linarith) (by omega)
        linarith
      · refine Finset.sum_nonneg fun d _ ↦ mul_nonneg (pow_nonneg (by linarith) _) ?_
        split_ifs
        · exact recWin_nonneg hp0 hp1 (m + 1) m
        · apply div_nonneg
          · exact add_nonneg
              (mul_nonneg (Nat.cast_nonneg _) (recWin_nonneg hp0 hp1 (m + 1) _))
              (mul_nonneg (Nat.cast_nonneg _) (recWin_nonneg hp0 hp1 (m + 1) _))
          · positivity
    · exact le_rfl

private lemma sum_recWin_eq_one {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    ∀ m : ℕ, 1 ≤ m → ∑ r ∈ Finset.range m, recWin p m r = 1 := by
  intro m
  induction m with
  | zero => intro hm; omega
  | succ m ih =>
    intro _
    rcases Nat.eq_zero_or_pos m with rfl | hmpos
    · simp [recWin]
    · have hm2 : 2 ≤ m + 1 := by omega
      have hsum_eq : ∑ r ∈ Finset.range (m + 1), recWin p (m + 1) r =
          (1 - p) * ∑ r ∈ Finset.range (m + 1), recWin p (m + 1) ((r + m) % (m + 1)) +
            p * ∑ r ∈ Finset.range (m + 1),
              (if r = 0 then recWin p m (m - 1)
                else (((m - r : ℕ) : ℝ) * recWin p m (r - 1) +
                  ((r - 1 : ℕ) : ℝ) * recWin p m (r - 2)) / (m : ℝ)) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        rw [Finset.mem_range] at hr
        simpa [Nat.add_sub_cancel] using recWin_cyclic_eq hp0 hp1 hm2 hr
      have hperm : ∑ r ∈ Finset.range (m + 1), recWin p (m + 1) ((r + m) % (m + 1)) =
          ∑ r ∈ Finset.range (m + 1), recWin p (m + 1) r := by
        refine Finset.sum_bij (fun r _ ↦ (r + m) % (m + 1)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
        · intro r _; exact Finset.mem_range.mpr (Nat.mod_lt _ (by omega))
        · intro r₁ hr₁ r₂ hr₂ heq
          rw [Finset.mem_range] at hr₁ hr₂
          have h1 : ((r₁ + m) % (m + 1) + 1) % (m + 1) =
              ((r₂ + m) % (m + 1) + 1) % (m + 1) := by rw [heq]
          simp only [Nat.mod_add_mod, show ∀ x, x + m + 1 = x + (m + 1) from fun x ↦ by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hr₁, Nat.mod_eq_of_lt hr₂] at h1
          exact h1
        · intro b hb
          rw [Finset.mem_range] at hb
          refine ⟨(b + 1) % (m + 1), Finset.mem_range.mpr (Nat.mod_lt _ (by omega)), ?_⟩
          rw [Nat.mod_add_mod, show b + 1 + m = b + (m + 1) by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hb]
      have hrhs_sum : ∑ r ∈ Finset.range (m + 1),
          (if r = 0 then recWin p m (m - 1)
            else (((m - r : ℕ) : ℝ) * recWin p m (r - 1) +
              ((r - 1 : ℕ) : ℝ) * recWin p m (r - 2)) / (m : ℝ)) =
          ∑ u ∈ Finset.range m, recWin p m u := by
        rw [Finset.sum_range_succ']
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Nat.add_sub_cancel]
        have hmne : (m : ℝ) ≠ 0 := by exact_mod_cast hmpos.ne'
        have h1 : ∑ k ∈ Finset.range m,
            (((m - (k + 1) : ℕ) : ℝ) * recWin p m k +
              (k : ℝ) * recWin p m (k + 1 - 2)) / (m : ℝ) =
            (∑ k ∈ Finset.range m, ((m - 1 - k : ℕ) : ℝ) * recWin p m k +
              ∑ k ∈ Finset.range m, (k : ℝ) * recWin p m (k - 1)) / (m : ℝ) := by
          rw [← Finset.sum_div, ← Finset.sum_add_distrib]
          congr 1
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          by_cases hk0 : k = 0
          · subst hk0; simp
          · rw [show m - (k + 1) = m - 1 - k by omega, show k + 1 - 2 = k - 1 by omega]
        rw [h1]
        obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
        have hshift : ∑ k ∈ Finset.range (m' + 1), (k : ℝ) * recWin p (m' + 1) (k - 1) =
            ∑ u ∈ Finset.range m', ((u + 1 : ℕ) : ℝ) * recWin p (m' + 1) u := by
          rw [Finset.sum_range_succ']
          simp
        rw [hshift, Nat.add_sub_cancel]
        rw [Finset.sum_range_succ (fun k ↦ ((m' - k : ℕ) : ℝ) * recWin p (m' + 1) k) m']
        simp only [Nat.sub_self, Nat.cast_zero, zero_mul, add_zero]
        rw [← Finset.sum_add_distrib]
        have hcomb : ∑ u ∈ Finset.range m',
            (((m' - u : ℕ) : ℝ) * recWin p (m' + 1) u +
              ((u + 1 : ℕ) : ℝ) * recWin p (m' + 1) u) =
            ((m' + 1 : ℕ) : ℝ) * ∑ u ∈ Finset.range m', recWin p (m' + 1) u := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun u hu ↦ ?_
          rw [Finset.mem_range] at hu
          rw [← add_mul, ← Nat.cast_add, show m' - u + (u + 1) = m' + 1 by omega]
        rw [hcomb, mul_div_cancel_left₀ _ hmne, Finset.sum_range_succ]
      rw [hperm, hrhs_sum, ih hmpos, mul_one] at hsum_eq
      set S := ∑ r ∈ Finset.range (m + 1), recWin p (m + 1) r
      have : p * S = p := by linarith
      exact mul_left_cancel₀ hp0.ne' (by simpa using this)

/-- Winning probabilities are nonnegative for all `p ∈ (0, 1]`. -/
theorem s_nonneg {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (n k : ℕ) :
    0 ≤ s p n k := by
  by_cases h : 1 ≤ k ∧ k ≤ n
  · rw [s_eq_recWin hp0 hp1 h.1 h.2]; exact recWin_nonneg hp0 hp1 n (k - 1)
  · simp [s, h]

/-- Winning probabilities sum to `1` in every `n`-player game (`n ≥ 1`, `p ∈ (0, 1]`). -/
theorem sum_s_eq_one {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 n, s p n k = 1 := by
  calc
    ∑ k ∈ Finset.Icc 1 n, s p n k = ∑ r ∈ Finset.range n, s p n (r + 1) := by
      have : Finset.Icc 1 n = Finset.Ico 1 (n + 1) := rfl
      rw [this, ← Finset.sum_Ico_add' (fun k ↦ s p n k) 0 n 1, Finset.range_eq_Ico]
    _ = ∑ r ∈ Finset.range n, recWin p n r := by
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [Finset.mem_range] at hr
      rw [s_eq_recWin hp0 hp1 (by omega) (by omega), Nat.add_sub_cancel]
    _ = 1 := sum_recWin_eq_one hp0 hp1 n hn

/-- First branch of the MO 363032 recurrence: `s(n, 1) = (1 - p) s(n, n) + p s(n - 1, n - 1)`. -/
theorem s_rec_first {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) {n : ℕ} (hn : 2 ≤ n) :
    s p n 1 = (1 - p) * s p n n + p * s p (n - 1) (n - 1) := by
  rw [s_eq_recWin hp0 hp1 le_rfl (by omega), s_eq_recWin hp0 hp1 (by omega) le_rfl,
    s_eq_recWin hp0 hp1 (by omega) le_rfl]
  have h := recWin_cyclic_eq hp0 hp1 hn (show 0 < n by omega)
  simpa [show n - 1 - 1 = n - 2 by omega, Nat.mod_eq_of_lt (show n - 1 < n by omega)] using h

/-- Second branch of the MO 363032 recurrence:
`s(n, 2) = (1 - p) s(n, 1) + ((n - 2) / (n - 1)) p s(n - 1, 1)`. -/
theorem s_rec_second {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) {n : ℕ} (hn : 2 ≤ n) :
    s p n 2 = (1 - p) * s p n 1 + ((n : ℝ) - 2) / ((n : ℝ) - 1) * p * s p (n - 1) 1 := by
  rw [s_eq_recWin hp0 hp1 (by omega) hn, s_eq_recWin hp0 hp1 le_rfl (by omega),
    s_eq_recWin hp0 hp1 le_rfl (by omega)]
  have h := recWin_cyclic_eq hp0 hp1 hn (show 1 < n by omega)
  simp only [one_ne_zero, ↓reduceIte, show 1 + n - 1 = n by omega, Nat.mod_self,
    Nat.sub_self, Nat.cast_zero, zero_mul, add_zero, show n - 1 - 1 = n - 2 by omega] at h
  change recWin p n 1 = _
  rw [h, Nat.cast_sub hn, Nat.cast_sub (by omega : 1 ≤ n)]
  simp only [Nat.cast_ofNat, Nat.cast_one]
  ring

/-- General branch (`3 ≤ k ≤ n`) of the MO 363032 recurrence:
`s(n, k) = (1 - p) s(n, k - 1) + ((n - k)/(n - 1)) p s(n - 1, k - 1) +
((k - 2)/(n - 1)) p s(n - 1, k - 2)`. -/
theorem s_rec_general {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) {n k : ℕ}
    (hk3 : 3 ≤ k) (hkn : k ≤ n) :
    s p n k = (1 - p) * s p n (k - 1) +
      ((n : ℝ) - k) / ((n : ℝ) - 1) * p * s p (n - 1) (k - 1) +
      ((k : ℝ) - 2) / ((n : ℝ) - 1) * p * s p (n - 1) (k - 2) := by
  rw [s_eq_recWin hp0 hp1 (by omega) hkn, s_eq_recWin hp0 hp1 (by omega) (by omega),
    s_eq_recWin hp0 hp1 (by omega) (by omega), s_eq_recWin hp0 hp1 (by omega) (by omega)]
  have h := recWin_cyclic_eq hp0 hp1 (by omega : 2 ≤ n) (show k - 1 < n by omega)
  have hne : k - 1 ≠ 0 := by omega
  have hmod : (k - 1 + n - 1) % n = k - 2 := by
    rw [show k - 1 + n - 1 = (k - 2) + n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  rw [if_neg hne, hmod, show n - 1 - (k - 1) = n - k by omega,
    show k - 1 - 1 = k - 2 by omega, show k - 1 - 2 = k - 3 by omega] at h
  have hk23 : k - 2 - 1 = k - 3 := by omega
  have hnk : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub hkn
  have hk2 : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega : 2 ≤ k), Nat.cast_ofNat]
  have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  rw [hk23, show k - 1 - 1 = k - 2 by omega, h, hnk, hk2, hn1]
  ring

/-! ## Section 2: Uniform boundedness and discrete Lipschitz regularity at `p = 1` -/

/-- Zero-indexed `p = 1` winning probabilities `W m r = s 1 m (r + 1)` (`0 ≤ r < m`). -/
private noncomputable def W (m r : ℕ) : ℝ := recWin 1 m r

private lemma s_one_eq_W {n k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ n) :
    s 1 n k = W n (k - 1) :=
  s_eq_recWin zero_lt_one le_rfl hk1 hk2

private lemma W_one : W 1 0 = 1 := recWin_one 1

private lemma W_nonneg (m r : ℕ) : 0 ≤ W m r := recWin_nonneg zero_lt_one le_rfl m r

private lemma sum_W_eq_one {m : ℕ} (hm : 1 ≤ m) : ∑ r ∈ Finset.range m, W m r = 1 :=
  sum_recWin_eq_one zero_lt_one le_rfl m hm

private lemma W_zero {m : ℕ} (hm : 2 ≤ m) : W m 0 = W (m - 1) (m - 2) := by
  have h := recWin_cyclic_eq (p := 1) zero_lt_one le_rfl hm (by omega : 0 < m)
  simpa [W] using h

private lemma W_pos_idx {m r : ℕ} (hm : 2 ≤ m) (hr1 : 1 ≤ r) (hr2 : r < m) :
    W m r = (((m - 1 - r : ℕ) : ℝ) * W (m - 1) (r - 1) +
      ((r - 1 : ℕ) : ℝ) * W (m - 1) (r - 2)) / ((m - 1 : ℕ) : ℝ) := by
  have h := recWin_cyclic_eq (p := 1) zero_lt_one le_rfl hm hr2
  simpa [W, show r ≠ 0 by omega] using h

/-- Boundary-matching cubic `hCubic t = t^2 * (2 - t)`
(`h(0) = 0, h(1) = 1, h'(0) = 0, h'(1) = 1`). -/
private def hCubic (t : ℝ) : ℝ := t ^ 2 * (2 - t)

private lemma hCubic_zero : hCubic 0 = 0 := by unfold hCubic; ring
private lemma hCubic_one : hCubic 1 = 1 := by unfold hCubic; ring

private lemma hCubic_bounds {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ hCubic t ∧ hCubic t ≤ 1 := by
  unfold hCubic
  refine ⟨by nlinarith, ?_⟩
  have h1 : 1 - t ^ 2 * (2 - t) = (1 - t) * ((1 - t) * (1 + t) + t) := by ring
  have h2 : 0 ≤ (1 - t) * (1 + t) := mul_nonneg (by linarith) (by linarith)
  have h3 : 0 ≤ (1 - t) * ((1 - t) * (1 + t) + t) := mul_nonneg (by linarith) (by linarith)
  linarith

private lemma abs_hCubic_sub_le {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    |hCubic x - hCubic y| ≤ 2 * |x - y| := by
  have hfac : hCubic x - hCubic y = (x - y) * (2 * (x + y) - (x ^ 2 + x * y + y ^ 2)) := by
    unfold hCubic; ring
  set Q := 2 * (x + y) - (x ^ 2 + x * y + y ^ 2)
  have hQ0 : 0 ≤ Q := by
    have : Q = x * (2 - x - y) + y * (2 - y) := by ring
    nlinarith
  have hQ2 : Q ≤ 2 := by
    have : 2 - Q = (1 - x) ^ 2 + (1 - y) ^ 2 + x * y := by ring
    nlinarith
  rw [hfac, abs_mul, mul_comm, abs_of_nonneg hQ0]
  exact mul_le_mul_of_nonneg_right hQ2 (abs_nonneg _)

private lemma abs_hCubic_diff2_le {x y x' y' : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (hx'0 : 0 ≤ x') (hx'1 : x' ≤ 1) (hy'0 : 0 ≤ y') (hy'1 : y' ≤ 1) :
    |(hCubic x - hCubic y) - (hCubic x' - hCubic y')| ≤
      3 * |(x - y) - (x' - y')| + 4 * |x' - y'| * |y - y'| := by
  set d := x - y
  set d' := x' - y'
  set z := y + d'
  have hdecomp : (hCubic x - hCubic y) - (hCubic x' - hCubic y') =
      (x - z) * (2 * (x + z) - (x ^ 2 + x * z + z ^ 2)) +
        d' * (y - y') * (4 - 3 * (y + y' + d')) := by
    simp only [z, hCubic]; ring
  have hxd' : x - z = d - d' := by simp only [z, d, d']; ring
  have hz_lo : -1 ≤ z := by simp only [z, d']; linarith
  have hz_hi : z ≤ 2 := by simp only [z, d']; linarith
  have hQ : |2 * (x + z) - (x ^ 2 + x * z + z ^ 2)| ≤ 3 := by
    rw [abs_le]
    constructor
    · by_cases hz0 : 0 ≤ z
      · have h1 : 3 + (2 * (x + z) - (x ^ 2 + x * z + z ^ 2)) =
            (2 - z) * (1 + z) + z + (1 - x) * (1 + x) + x * (2 - z) := by ring
        have ha := mul_nonneg (show 0 ≤ 2 - z by linarith) (show 0 ≤ 1 + z by linarith)
        have hb := mul_nonneg (show 0 ≤ 1 - x by linarith) (show 0 ≤ 1 + x by linarith)
        have hc := mul_nonneg hx0 (show 0 ≤ 2 - z by linarith)
        linarith [h1]
      · have h1 : 3 + (2 * (x + z) - (x ^ 2 + x * z + z ^ 2)) =
            (1 + z) * (3 - z) + x * (2 - x - z) := by ring
        have ha := mul_nonneg (show 0 ≤ 1 + z by linarith) (show 0 ≤ 3 - z by linarith)
        have hb := mul_nonneg hx0 (show 0 ≤ 2 - x - z by linarith)
        linarith
    · have h1 : 3 - (2 * (x + z) - (x ^ 2 + x * z + z ^ 2)) =
          1 + (1 - x - z / 2) ^ 2 + (1 - z / 2) ^ 2 + z ^ 2 / 2 := by ring
      nlinarith [sq_nonneg (1 - x - z / 2), sq_nonneg (1 - z / 2), sq_nonneg z]
  have hR : |4 - 3 * (y + y' + d')| ≤ 4 := by
    have : y' + d' = x' := by simp only [d']; ring
    rw [abs_le]; constructor <;> linarith
  rw [hdecomp, hxd']
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right hQ (abs_nonneg _)
  · rw [abs_mul, abs_mul, show 4 * |d'| * |y - y'| = |d'| * |y - y'| * 4 by ring]
    exact mul_le_mul_of_nonneg_left hR (mul_nonneg (abs_nonneg _) (abs_nonneg _))

/-- Boundary-matched weight `alphaW m r = (m - 1) + hCubic (r / (m - 1))`. -/
private noncomputable def alphaW (m r : ℕ) : ℝ :=
  ((m - 1 : ℕ) : ℝ) + hCubic ((r : ℝ) / ((m - 1 : ℕ) : ℝ))

/-- Rescaled profile `gW m r = alphaW m r * W m r`. -/
private noncomputable def gW (m r : ℕ) : ℝ := alphaW m r * W m r

private lemma alphaW_bounds {m r : ℕ} (hm : 2 ≤ m) (hr : r < m) :
    ((m - 1 : ℕ) : ℝ) ≤ alphaW m r ∧ alphaW m r ≤ (m : ℝ) := by
  have hq : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < m - 1 by omega)
  have ht0 : 0 ≤ (r : ℝ) / ((m - 1 : ℕ) : ℝ) := div_nonneg (Nat.cast_nonneg _) hq.le
  have ht1 : (r : ℝ) / ((m - 1 : ℕ) : ℝ) ≤ 1 := by
    rw [div_le_one hq]; exact_mod_cast (show r ≤ m - 1 by omega)
  obtain ⟨h0, h1⟩ := hCubic_bounds ht0 ht1
  have hmcast : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]; ring
  unfold alphaW
  exact ⟨by linarith, by linarith⟩

private lemma alphaW_pos {m r : ℕ} (hm : 2 ≤ m) (hr : r < m) : 0 < alphaW m r := by
  have h1 : (1 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ m - 1 by omega)
  linarith [(alphaW_bounds hm hr).1]

private lemma alphaW_zero_eq {m : ℕ} (hm : 3 ≤ m) :
    alphaW m 0 = alphaW (m - 1) (m - 2) := by
  have hp : ((m - 2 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show m - 2 ≠ 0 by omega)
  unfold alphaW
  rw [Nat.cast_zero, zero_div, hCubic_zero, add_zero, show m - 1 - 1 = m - 2 by omega,
    div_self hp, hCubic_one, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_sub (by omega : 2 ≤ m)]
  simp only [Nat.cast_one, Nat.cast_ofNat]
  ring

private lemma gW_zero {m : ℕ} (hm : 3 ≤ m) : gW m 0 = gW (m - 1) (m - 2) := by
  rw [gW, gW, alphaW_zero_eq hm, W_zero (by omega)]

/-- Transition coefficients `c1W m r` and `c2W m r` for `gW m r` (`1 ≤ r < m`). -/
private noncomputable def c1W (m r : ℕ) : ℝ :=
  ((m - 1 - r : ℕ) : ℝ) / ((m - 1 : ℕ) : ℝ) * (alphaW m r / alphaW (m - 1) (r - 1))

private noncomputable def c2W (m r : ℕ) : ℝ :=
  ((r - 1 : ℕ) : ℝ) / ((m - 1 : ℕ) : ℝ) * (alphaW m r / alphaW (m - 1) (r - 2))

private lemma gW_pos_idx {m r : ℕ} (hm : 3 ≤ m) (hr1 : 1 ≤ r) (hr2 : r < m) :
    gW m r = c1W m r * gW (m - 1) (r - 1) + c2W m r * gW (m - 1) (r - 2) := by
  have ha1 : alphaW (m - 1) (r - 1) ≠ 0 := (alphaW_pos (by omega) (by omega)).ne'
  have ha2 : alphaW (m - 1) (r - 2) ≠ 0 := (alphaW_pos (by omega) (by omega)).ne'
  simp only [gW, c1W, c2W, W_pos_idx (by omega) hr1 hr2]
  field_simp [ha1, ha2]

private lemma c1W_nonneg {m r : ℕ} (hm : 3 ≤ m) (hr1 : 1 ≤ r) (hr2 : r < m) :
    0 ≤ c1W m r :=
  mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (div_nonneg (alphaW_pos (by omega) hr2).le (alphaW_pos (by omega) (by omega)).le)

private lemma c2W_nonneg {m r : ℕ} (hm : 3 ≤ m) (_hr1 : 1 ≤ r) (hr2 : r < m) :
    0 ≤ c2W m r :=
  mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (div_nonneg (alphaW_pos (by omega) hr2).le (alphaW_pos (by omega) (by omega)).le)

private lemma c2W_one (m : ℕ) : c2W m 1 = 0 := by simp [c2W]
private lemma c1W_last (m : ℕ) : c1W m (m - 1) = 0 := by simp [c1W]

/-- Normalized weight ratio error
`rhoErr m r u = ((m - 2)/(m - 1)) * alphaW m r / alphaW (m - 1) u - 1`. -/
private noncomputable def rhoErr (m r u : ℕ) : ℝ :=
  ((m - 2 : ℕ) : ℝ) / ((m - 1 : ℕ) : ℝ) * (alphaW m r / alphaW (m - 1) u) - 1

private lemma abs_rhoErr_le {m r d : ℕ} (hm : 5 ≤ m) (hr1 : 1 ≤ r) (hr2 : r < m)
    (hd1 : 1 ≤ d) (hd2 : d ≤ 2) (hdr : d ≤ r) :
    |rhoErr m r (r - d)| ≤ 5 / (((m - 1 : ℕ) : ℝ) * ((m - 2 : ℕ) : ℝ)) := by
  set q : ℝ := ((m - 1 : ℕ) : ℝ)
  set p : ℝ := ((m - 2 : ℕ) : ℝ)
  have hp : 0 < p := Nat.cast_pos.mpr (by omega)
  have hq : 0 < q := Nat.cast_pos.mpr (by omega)
  have hpq : q = p + 1 := by
    simp only [p, q, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_sub (by omega : 2 ≤ m),
      Nat.cast_one, Nat.cast_ofNat]; ring
  set x : ℝ := (r : ℝ) / q
  set y : ℝ := ((r - d : ℕ) : ℝ) / p
  have hx0 : 0 ≤ x := div_nonneg (Nat.cast_nonneg _) hq.le
  have hx1 : x ≤ 1 := (div_le_one hq).mpr (Nat.cast_le.mpr (by omega))
  have hy0 : 0 ≤ y := div_nonneg (Nat.cast_nonneg _) hp.le
  have hy1 : y ≤ 1 := (div_le_one hp).mpr (Nat.cast_le.mpr (by omega))
  have ha : alphaW (m - 1) (r - d) = p + hCubic y := by
    simp only [alphaW, show m - 1 - 1 = m - 2 by omega, p, y]
  have hapos : 0 < p + hCubic y := by linarith [(hCubic_bounds hy0 hy1).1]
  have hform : rhoErr m r (r - d) =
      (p * (hCubic x - hCubic y) - hCubic y) / (q * (p + hCubic y)) := by
    have hax : alphaW m r = q + hCubic x := rfl
    rw [rhoErr, ha, hax]
    have h1 : p * (q + hCubic x) - q * (p + hCubic y) =
        p * (hCubic x - hCubic y) - hCubic y := by linear_combination -(hCubic y) * hpq
    change p / q * ((q + hCubic x) / (p + hCubic y)) - 1 = _
    rw [div_mul_div_comm, div_sub_one (mul_ne_zero hq.ne' hapos.ne'), h1]
  have hxy : |x - y| ≤ 2 / p := by
    have hsub : x - y = ((d : ℝ) * p + ((d : ℝ) - (r : ℝ))) / (p * q) := by
      have hrd : ((r - d : ℕ) : ℝ) = (r : ℝ) - (d : ℝ) := Nat.cast_sub hdr
      have h1 : (r : ℝ) * p - q * ((r : ℝ) - (d : ℝ)) = (d : ℝ) * p + ((d : ℝ) - (r : ℝ)) := by
        linear_combination -((r : ℝ) - (d : ℝ)) * hpq
      change (r : ℝ) / q - ((r - d : ℕ) : ℝ) / p = _
      rw [hrd, div_sub_div _ _ hq.ne' hp.ne', h1, mul_comm q p]
    have hd_le : (d : ℝ) ≤ 2 := by exact_mod_cast hd2
    have hd_ge : (1 : ℝ) ≤ d := by exact_mod_cast hd1
    have hr_le : (r : ℝ) ≤ q := Nat.cast_le.mpr (by omega)
    have hr_ge : (1 : ℝ) ≤ r := by exact_mod_cast hr1
    have habs : |(d : ℝ) * p + ((d : ℝ) - (r : ℝ))| ≤ 2 * q := by
      rw [abs_le]; constructor <;> nlinarith
    rw [hsub, abs_div, abs_of_pos (mul_pos hp hq), div_le_div_iff₀ (mul_pos hp hq) hp]
    nlinarith
  have hnum : |p * (hCubic x - hCubic y) - hCubic y| ≤ 5 := by
    have hh := abs_hCubic_sub_le hx0 hx1 hy0 hy1
    have hyb := hCubic_bounds hy0 hy1
    have h1 : |p * (hCubic x - hCubic y)| ≤ 4 := by
      rw [abs_mul, abs_of_pos hp]
      calc
        p * |hCubic x - hCubic y| ≤ p * (2 * (2 / p)) :=
          mul_le_mul_of_nonneg_left (hh.trans (by linarith)) hp.le
        _ = 4 := by field_simp [hp.ne']; ring
    have h2 : |hCubic y| ≤ 1 := by rw [abs_of_nonneg hyb.1]; exact hyb.2
    exact (abs_sub _ _).trans (by linarith)
  rw [hform, abs_div, abs_of_pos (mul_pos hq hapos)]
  calc
    |p * (hCubic x - hCubic y) - hCubic y| / (q * (p + hCubic y))
        ≤ 5 / (q * (p + hCubic y)) := div_le_div_of_nonneg_right hnum (mul_pos hq hapos).le
    _ ≤ 5 / (q * p) := div_le_div_of_nonneg_left (by norm_num) (mul_pos hq hp)
        (mul_le_mul_of_nonneg_left (by linarith [(hCubic_bounds hy0 hy1).1]) hq.le)

private lemma abs_c1W_add_c2W_sub_one_le {m r : ℕ} (hm : 5 ≤ m) (hr1 : 1 ≤ r) (hr2 : r < m) :
    |c1W m r + c2W m r - 1| ≤ 5 / (((m - 1 : ℕ) : ℝ) * ((m - 2 : ℕ) : ℝ)) := by
  have hp : (0 : ℝ) < ((m - 2 : ℕ) : ℝ) := by exact_mod_cast (show 0 < m - 2 by omega)
  rcases eq_or_lt_of_le hr1 with rfl | hr2'
  · rw [c2W_one, add_zero]
    have : c1W m 1 - 1 = rhoErr m 1 0 := by
      simp only [c1W, rhoErr, show m - 1 - 1 = m - 2 by omega, Nat.sub_self]
    rw [this]
    simpa using abs_rhoErr_le hm le_rfl hr2 le_rfl (by omega) le_rfl
  · have hcomb : c1W m r + c2W m r - 1 =
        ((m - 1 - r : ℕ) : ℝ) / ((m - 2 : ℕ) : ℝ) * rhoErr m r (r - 1) +
          ((r - 1 : ℕ) : ℝ) / ((m - 2 : ℕ) : ℝ) * rhoErr m r (r - 2) := by
      have hsum : ((m - 1 - r : ℕ) : ℝ) + ((r - 1 : ℕ) : ℝ) = ((m - 2 : ℕ) : ℝ) := by
        rw [← Nat.cast_add, show m - 1 - r + (r - 1) = m - 2 by omega]
      have hq' : ((m - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have ha1 : alphaW (m - 1) (r - 1) ≠ 0 := (alphaW_pos (by omega) (by omega)).ne'
      have ha2 : alphaW (m - 1) (r - 2) ≠ 0 := (alphaW_pos (by omega) (by omega)).ne'
      have hc1 : c1W m r =
          ((m - 1 - r : ℕ) : ℝ) / ((m - 2 : ℕ) : ℝ) * (rhoErr m r (r - 1) + 1) := by
        unfold c1W rhoErr; rw [sub_add_cancel]; field_simp [hp.ne', hq', ha1]
      have hc2 : c2W m r =
          ((r - 1 : ℕ) : ℝ) / ((m - 2 : ℕ) : ℝ) * (rhoErr m r (r - 2) + 1) := by
        unfold c2W rhoErr; rw [sub_add_cancel]; field_simp [hp.ne', hq', ha2]
      rw [hc1, hc2]
      have hw : ((m - 1 - r : ℕ) : ℝ) / ((m - 2 : ℕ) : ℝ) +
          ((r - 1 : ℕ) : ℝ) / ((m - 2 : ℕ) : ℝ) = 1 := by
        rw [← add_div, hsum, div_self hp.ne']
      linarith
    have hw1 : 0 ≤ ((m - 1 - r : ℕ) : ℝ) / ((m - 2 : ℕ) : ℝ) := by positivity
    have hw2 : 0 ≤ ((r - 1 : ℕ) : ℝ) / ((m - 2 : ℕ) : ℝ) := by positivity
    have hwsum : ((m - 1 - r : ℕ) : ℝ) / ((m - 2 : ℕ) : ℝ) +
        ((r - 1 : ℕ) : ℝ) / ((m - 2 : ℕ) : ℝ) = 1 := by
      rw [← add_div, ← Nat.cast_add, show m - 1 - r + (r - 1) = m - 2 by omega, div_self hp.ne']
    have he1 := abs_rhoErr_le hm hr1 hr2 le_rfl (by omega) hr1
    have he2 := abs_rhoErr_le hm hr1 hr2 (by omega) le_rfl (by omega)
    rw [hcomb]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hw1, abs_of_nonneg hw2]
    set B := 5 / (((m - 1 : ℕ) : ℝ) * ((m - 2 : ℕ) : ℝ))
    calc
      ((m - 1 - r : ℕ) : ℝ) / ((m - 2 : ℕ) : ℝ) * |rhoErr m r (r - 1)| +
          ((r - 1 : ℕ) : ℝ) / ((m - 2 : ℕ) : ℝ) * |rhoErr m r (r - 2)|
          ≤ ((m - 1 - r : ℕ) : ℝ) / ((m - 2 : ℕ) : ℝ) * B +
            ((r - 1 : ℕ) : ℝ) / ((m - 2 : ℕ) : ℝ) * B :=
        add_le_add (mul_le_mul_of_nonneg_left he1 hw1) (mul_le_mul_of_nonneg_left he2 hw2)
      _ = B := by rw [← add_mul, hwsum, one_mul]

private lemma abs_rhoErr_step_le {m r d : ℕ} (hm : 6 ≤ m) (hr : r < m)
    (hd1 : 1 ≤ d) (hd2 : d ≤ 2) (hdr : d + 1 ≤ r) :
    |rhoErr m r (r - d) - rhoErr m (r - 1) (r - 1 - d)| ≤
      25 / (((m - 1 : ℕ) : ℝ) * ((m - 2 : ℕ) : ℝ) ^ 2) := by
  set q : ℝ := ((m - 1 : ℕ) : ℝ)
  set p : ℝ := ((m - 2 : ℕ) : ℝ)
  have hp : 0 < p := Nat.cast_pos.mpr (by omega)
  have hq : 0 < q := Nat.cast_pos.mpr (by omega)
  have hp4 : (4 : ℝ) ≤ p := show ((4 : ℕ) : ℝ) ≤ ((m - 2 : ℕ) : ℝ) from Nat.cast_le.mpr (by omega)
  have hpq : q = p + 1 := by
    simp only [p, q, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_sub (by omega : 2 ≤ m),
      Nat.cast_one, Nat.cast_ofNat]; ring
  set x : ℝ := (r : ℝ) / q
  set y : ℝ := ((r - d : ℕ) : ℝ) / p
  set x' : ℝ := ((r - 1 : ℕ) : ℝ) / q
  set y' : ℝ := ((r - 1 - d : ℕ) : ℝ) / p
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 := (div_le_one hq).mpr (Nat.cast_le.mpr (by omega))
  have hy0 : 0 ≤ y := by positivity
  have hy1 : y ≤ 1 := (div_le_one hp).mpr (Nat.cast_le.mpr (by omega))
  have hx'0 : 0 ≤ x' := by positivity
  have hx'1 : x' ≤ 1 := (div_le_one hq).mpr (Nat.cast_le.mpr (by omega))
  have hy'0 : 0 ≤ y' := by positivity
  have hy'1 : y' ≤ 1 := (div_le_one hp).mpr (Nat.cast_le.mpr (by omega))
  set N1 : ℝ := p * (hCubic x - hCubic y) - hCubic y
  set N2 : ℝ := p * (hCubic x' - hCubic y') - hCubic y'
  set D1 : ℝ := p + hCubic y
  set D2 : ℝ := p + hCubic y'
  have hD1 : p ≤ D1 := by linarith [(hCubic_bounds hy0 hy1).1]
  have hD2 : p ≤ D2 := by linarith [(hCubic_bounds hy'0 hy'1).1]
  have hD1p : 0 < D1 := lt_of_lt_of_le hp hD1
  have hD2p : 0 < D2 := lt_of_lt_of_le hp hD2
  have hf1 : rhoErr m r (r - d) = N1 / (q * D1) := by
    have ha1 : alphaW m r = q + hCubic x := rfl
    have hb1 : alphaW (m - 1) (r - d) = D1 := by
      simp only [alphaW, show m - 1 - 1 = m - 2 by omega, D1, p, y]
    rw [rhoErr, ha1, hb1]
    have h1 : p * (q + hCubic x) - q * D1 = N1 := by
      dsimp only [N1, D1]; linear_combination -(hCubic y) * hpq
    change p / q * ((q + hCubic x) / D1) - 1 = N1 / (q * D1)
    rw [div_mul_div_comm, div_sub_one (mul_ne_zero hq.ne' hD1p.ne'), h1]
  have hf2 : rhoErr m (r - 1) (r - 1 - d) = N2 / (q * D2) := by
    have ha2 : alphaW m (r - 1) = q + hCubic x' := rfl
    have hb2 : alphaW (m - 1) (r - 1 - d) = D2 := by
      simp only [alphaW, show m - 1 - 1 = m - 2 by omega, D2, p, y']
    rw [rhoErr, ha2, hb2]
    have h1 : p * (q + hCubic x') - q * D2 = N2 := by
      dsimp only [N2, D2]; linear_combination -(hCubic y') * hpq
    change p / q * ((q + hCubic x') / D2) - 1 = N2 / (q * D2)
    rw [div_mul_div_comm, div_sub_one (mul_ne_zero hq.ne' hD2p.ne'), h1]
  have hyy' : y - y' = 1 / p := by
    simp only [y, y', Nat.cast_sub (by omega : d ≤ r), Nat.cast_sub (by omega : d ≤ r - 1),
      Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
    field_simp [hp.ne']; ring
  have hdd' : (x - y) - (x' - y') = -(1 / (p * q)) := by
    have hxx' : x - x' = 1 / q := by
      simp only [x, x', Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
      field_simp [hq.ne']; ring
    rw [show (x - y) - (x' - y') = (x - x') - (y - y') by ring, hxx', hyy',
      div_sub_div _ _ hq.ne' hp.ne', mul_comm q p]
    have h1 : 1 * p - q * 1 = -1 := by linear_combination -hpq
    rw [h1, neg_div]
  have hx'y' : |x' - y'| ≤ 2 / p := by
    have hsub : x' - y' = ((d : ℝ) * p + ((d : ℝ) - ((r - 1 : ℕ) : ℝ))) / (p * q) := by
      have hrd : ((r - 1 - d : ℕ) : ℝ) = ((r - 1 : ℕ) : ℝ) - (d : ℝ) :=
        Nat.cast_sub (by omega : d ≤ r - 1)
      have h1 : ((r - 1 : ℕ) : ℝ) * p - q * (((r - 1 : ℕ) : ℝ) - (d : ℝ)) =
          (d : ℝ) * p + ((d : ℝ) - ((r - 1 : ℕ) : ℝ)) := by
        linear_combination -(((r - 1 : ℕ) : ℝ) - (d : ℝ)) * hpq
      change ((r - 1 : ℕ) : ℝ) / q - ((r - 1 - d : ℕ) : ℝ) / p = _
      rw [hrd, div_sub_div _ _ hq.ne' hp.ne', h1, mul_comm q p]
    have hd_le : (d : ℝ) ≤ 2 := by exact_mod_cast hd2
    have hd_ge : (1 : ℝ) ≤ d := by exact_mod_cast hd1
    have hr_le : ((r - 1 : ℕ) : ℝ) ≤ q := Nat.cast_le.mpr (by omega)
    have hr_ge : (1 : ℝ) ≤ ((r - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ r - 1 by omega)
    have habs : |(d : ℝ) * p + ((d : ℝ) - ((r - 1 : ℕ) : ℝ))| ≤ 2 * q := by
      rw [abs_le]; constructor <;> nlinarith
    rw [hsub, abs_div, abs_of_pos (mul_pos hp hq), div_le_div_iff₀ (mul_pos hp hq) hp]
    nlinarith
  have hd2_bound : |(hCubic x - hCubic y) - (hCubic x' - hCubic y')| ≤ 11 / p ^ 2 := by
    have h := abs_hCubic_diff2_le hx0 hx1 hy0 hy1 hx'0 hx'1 hy'0 hy'1
    have h1 : |(x - y) - (x' - y')| ≤ 1 / p ^ 2 := by
      rw [hdd', abs_neg, abs_of_pos (by positivity)]
      exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith)
    have h2 : |x' - y'| * |y - y'| ≤ 2 / p ^ 2 := by
      have hp1 : 0 < 1 / p := div_pos zero_lt_one hp
      rw [hyy', abs_of_pos hp1]
      calc
        |x' - y'| * (1 / p) ≤ (2 / p) * (1 / p) :=
          mul_le_mul_of_nonneg_right hx'y' hp1.le
        _ = 2 / p ^ 2 := by ring
    calc
      |(hCubic x - hCubic y) - (hCubic x' - hCubic y')|
          ≤ 3 * (1 / p ^ 2) + 4 * (2 / p ^ 2) := by linarith
      _ = 11 / p ^ 2 := by ring
  have hhy : |hCubic y - hCubic y'| ≤ 2 / p := by
    calc
      |hCubic y - hCubic y'| ≤ 2 * |y - y'| := abs_hCubic_sub_le hy0 hy1 hy'0 hy'1
      _ = 2 / p := by rw [hyy', abs_of_pos (div_pos zero_lt_one hp)]; ring
  have hNdiff : |N1 - N2| ≤ 13 / p := by
    have : N1 - N2 = p * ((hCubic x - hCubic y) - (hCubic x' - hCubic y')) -
        (hCubic y - hCubic y') := by simp only [N1, N2]; ring
    rw [this]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_pos hp]
    have hp11 : p * |(hCubic x - hCubic y) - (hCubic x' - hCubic y')| ≤ 11 / p := by
      calc
        p * |(hCubic x - hCubic y) - (hCubic x' - hCubic y')| ≤ p * (11 / p ^ 2) :=
          mul_le_mul_of_nonneg_left hd2_bound hp.le
        _ = 11 / p := by field_simp [hp.ne']
    have : 11 / p + 2 / p = 13 / p := by ring
    linarith
  have hN2 : |N2| ≤ 5 := by
    have hh := abs_hCubic_sub_le hx'0 hx'1 hy'0 hy'1
    have h1 : p * |hCubic x' - hCubic y'| ≤ 4 := by
      calc
        p * |hCubic x' - hCubic y'| ≤ p * (2 * (2 / p)) :=
          mul_le_mul_of_nonneg_left (hh.trans (by linarith)) hp.le
        _ = 4 := by field_simp [hp.ne']; ring
    have hyb := hCubic_bounds hy'0 hy'1
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_pos hp, abs_of_nonneg hyb.1]
    linarith
  have hsplit : N1 / (q * D1) - N2 / (q * D2) =
      (N1 - N2) / (q * D1) + N2 * (D2 - D1) / (q * D1 * D2) := by
    field_simp [hq.ne', hD1p.ne', hD2p.ne']; ring
  rw [hf1, hf2, hsplit]
  refine (abs_add_le _ _).trans ?_
  have ht1 : |(N1 - N2) / (q * D1)| ≤ 13 / (q * p ^ 2) := by
    rw [abs_div, abs_of_pos (mul_pos hq hD1p)]
    calc
      |N1 - N2| / (q * D1) ≤ (13 / p) / (q * p) := by
        refine div_le_div₀ (by positivity) hNdiff (mul_pos hq hp) ?_
        exact mul_le_mul_of_nonneg_left hD1 hq.le
      _ = 13 / (q * p ^ 2) := by field_simp [hp.ne', hq.ne']
  have ht2 : |N2 * (D2 - D1) / (q * D1 * D2)| ≤ 10 / (q * p ^ 3) := by
    rw [abs_div, abs_mul, abs_of_pos (mul_pos (mul_pos hq hD1p) hD2p)]
    have hDdiff : |D2 - D1| ≤ 2 / p := by
      simpa [D1, D2, abs_sub_comm] using hhy
    calc
      |N2| * |D2 - D1| / (q * D1 * D2) ≤ (5 * (2 / p)) / (q * p * p) := by
        refine div_le_div₀ (by positivity)
          (mul_le_mul hN2 hDdiff (abs_nonneg _) (by norm_num)) (by positivity) ?_
        have : p * p ≤ D1 * D2 := mul_le_mul hD1 hD2 hp.le hD1p.le
        nlinarith
      _ = 10 / (q * p ^ 3) := by field_simp [hp.ne', hq.ne']; ring
  have ht2' : 10 / (q * p ^ 3) ≤ 12 / (q * p ^ 2) := by
    have hqpp : 0 < q * p ^ 2 := by positivity
    rw [div_le_div_iff₀ (by positivity) hqpp]
    have : 10 * (q * p ^ 2) ≤ 12 * p * (q * p ^ 2) :=
      mul_le_mul_of_nonneg_right (by linarith) hqpp.le
    linarith
  have : 13 / (q * p ^ 2) + 12 / (q * p ^ 2) = 25 / (q * p ^ 2) := by ring
  linarith

private lemma abs_cW_sum_diff_le {m r : ℕ} (hm : 6 ≤ m) (hr2 : 2 ≤ r) (hr : r < m) :
    |(c1W m r + c2W m r) - (c1W m (r - 1) + c2W m (r - 1))| ≤
      35 / (((m - 1 : ℕ) : ℝ) * ((m - 2 : ℕ) : ℝ) ^ 2) := by
  set q : ℝ := ((m - 1 : ℕ) : ℝ)
  set p : ℝ := ((m - 2 : ℕ) : ℝ)
  have hp : 0 < p := Nat.cast_pos.mpr (by omega)
  have hq : 0 < q := Nat.cast_pos.mpr (by omega)
  have hsum_eq : ∀ s, 1 ≤ s → s < m → c1W m s + c2W m s - 1 =
      ((m - 1 - s : ℕ) : ℝ) / p * rhoErr m s (s - 1) +
        ((s - 1 : ℕ) : ℝ) / p * (if s = 1 then 0 else rhoErr m s (s - 2)) := by
    intro s hs1 hs2
    rcases eq_or_lt_of_le hs1 with rfl | hs
    · simp only [c1W, c2W, rhoErr, show m - 1 - 1 = m - 2 by omega, Nat.sub_self,
        Nat.cast_zero, zero_div, zero_mul, add_zero, ↓reduceIte]
      change p / q * (alphaW m 1 / alphaW (m - 1) 0) - 1 =
        p / p * (p / q * (alphaW m 1 / alphaW (m - 1) 0) - 1)
      rw [div_self hp.ne', one_mul]
    · rw [if_neg (by omega)]
      have hadd : ((m - 1 - s : ℕ) : ℝ) + ((s - 1 : ℕ) : ℝ) = p := by
        change ((m - 1 - s : ℕ) : ℝ) + ((s - 1 : ℕ) : ℝ) = ((m - 2 : ℕ) : ℝ)
        rw [← Nat.cast_add, show m - 1 - s + (s - 1) = m - 2 by omega]
      have hc1 : c1W m s = ((m - 1 - s : ℕ) : ℝ) / p * (rhoErr m s (s - 1) + 1) := by
        unfold c1W rhoErr; rw [sub_add_cancel]
        change ((m - 1 - s : ℕ) : ℝ) / q * _ = ((m - 1 - s : ℕ) : ℝ) / p * (p / q * _)
        field_simp [hp.ne', hq.ne']
      have hc2 : c2W m s = ((s - 1 : ℕ) : ℝ) / p * (rhoErr m s (s - 2) + 1) := by
        unfold c2W rhoErr; rw [sub_add_cancel]
        change ((s - 1 : ℕ) : ℝ) / q * _ = ((s - 1 : ℕ) : ℝ) / p * (p / q * _)
        field_simp [hp.ne', hq.ne']
      rw [hc1, hc2]
      have hw : ((m - 1 - s : ℕ) : ℝ) / p + ((s - 1 : ℕ) : ℝ) / p = 1 := by
        rw [← add_div, hadd, div_self hp.ne']
      linarith
  have hrewrite : (c1W m r + c2W m r) - (c1W m (r - 1) + c2W m (r - 1)) =
      (c1W m r + c2W m r - 1) - (c1W m (r - 1) + c2W m (r - 1) - 1) := by ring
  rw [hrewrite, hsum_eq r (by omega) hr, hsum_eq (r - 1) (by omega) (by omega),
    if_neg (by omega : r ≠ 1)]
  by_cases hr_eq2 : r = 2
  · subst hr_eq2
    simp only [show 2 - 1 = 1 by rfl, ↓reduceIte, Nat.sub_self, Nat.cast_zero, zero_div,
      zero_mul, add_zero, show m - 1 - 1 = m - 2 by omega, show m - 1 - 2 = m - 3 by omega,
      Nat.cast_one]
    have hpdiv : ((m - 2 : ℕ) : ℝ) / p = 1 := div_self hp.ne'
    have hpm1 : ((m - 3 : ℕ) : ℝ) = p - 1 := by
      simp only [p, Nat.cast_sub (by omega : 2 ≤ m), Nat.cast_sub (by omega : 3 ≤ m)]
      push_cast; ring
    rw [hpdiv, one_mul, hpm1]
    have hsplit : (p - 1) / p * rhoErr m 2 1 + 1 / p * rhoErr m 2 0 - rhoErr m 1 0 =
        (rhoErr m 2 1 - rhoErr m 1 0) + (1 / p) * (rhoErr m 2 0 - rhoErr m 2 1) := by
      field_simp [hp.ne']; ring
    rw [hsplit]
    have h1 := abs_rhoErr_step_le hm hr le_rfl (by omega) le_rfl
    have h2 := abs_rhoErr_le (by omega) (by omega) hr (by omega) le_rfl le_rfl
    have h3 := abs_rhoErr_le (by omega) (by omega) hr le_rfl (by omega) (by omega)
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos (div_pos zero_lt_one hp)]
    have h23 : 1 / p * |rhoErr m 2 0 - rhoErr m 2 1| ≤ 10 / (q * p ^ 2) := by
      calc
        1 / p * |rhoErr m 2 0 - rhoErr m 2 1|
            ≤ 1 / p * (5 / (q * p) + 5 / (q * p)) :=
          mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add h2 h3)) (by positivity)
        _ = 10 / (q * p ^ 2) := by field_simp [hp.ne', hq.ne']; ring
    have : 25 / (q * p ^ 2) + 10 / (q * p ^ 2) = 35 / (q * p ^ 2) := by ring
    linarith
  · have hr3 : 3 ≤ r := by omega
    rw [if_neg (by omega : r - 1 ≠ 1)]
    set w1 : ℝ := ((m - 1 - r : ℕ) : ℝ) / p
    set w2 : ℝ := ((r - 2 : ℕ) : ℝ) / p
    have hw1 : 0 ≤ w1 := by positivity
    have hw2 : 0 ≤ w2 := by positivity
    have hw1' : ((m - 1 - (r - 1) : ℕ) : ℝ) / p = w1 + 1 / p := by
      simp only [w1, show m - 1 - (r - 1) = m - 1 - r + 1 by omega, Nat.cast_add, Nat.cast_one,
        add_div]
    have hw2' : ((r - 1 : ℕ) : ℝ) / p = w2 + 1 / p := by
      simp only [w2, show r - 1 = r - 2 + 1 by omega, Nat.cast_add, Nat.cast_one, add_div]
    have hwsum : w1 + w2 ≤ 1 := by
      simp only [w1, w2, ← add_div, ← Nat.cast_add, show m - 1 - r + (r - 2) = m - 3 by omega]
      rw [div_le_one hp]; exact Nat.cast_le.mpr (by omega)
    rw [hw1', hw2', show r - 1 - 1 = r - 2 by omega]
    have hsplit : w1 * rhoErr m r (r - 1) + (w2 + 1 / p) * rhoErr m r (r - 2) -
        ((w1 + 1 / p) * rhoErr m (r - 1) (r - 2) + w2 * rhoErr m (r - 1) (r - 1 - 2)) =
        w1 * (rhoErr m r (r - 1) - rhoErr m (r - 1) (r - 2)) +
          w2 * (rhoErr m r (r - 2) - rhoErr m (r - 1) (r - 1 - 2)) +
          (1 / p) * (rhoErr m r (r - 2) - rhoErr m (r - 1) (r - 2)) := by ring
    rw [hsplit]
    have hs1 : |rhoErr m r (r - 1) - rhoErr m (r - 1) (r - 2)| ≤ 25 / (q * p ^ 2) := by
      simpa [show r - 1 - 1 = r - 2 by omega] using
        abs_rhoErr_step_le hm hr le_rfl (by omega) (by omega)
    have hs2 := abs_rhoErr_step_le hm hr (by omega) le_rfl hr3
    have hb1 := abs_rhoErr_le (by omega) (by omega) hr (by omega) le_rfl (by omega)
    have hb2 : |rhoErr m (r - 1) (r - 2)| ≤ 5 / (q * p) := by
      simpa [show r - 1 - 1 = r - 2 by omega] using
        abs_rhoErr_le (m := m) (r := r - 1) (d := 1) (by omega) (by omega) (by omega)
          le_rfl (by omega) (by omega)
    refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans ?_
    simp only [abs_mul, abs_of_nonneg hw1, abs_of_nonneg hw2,
      abs_of_pos (show (0 : ℝ) < 1 / p by positivity)]
    have hpart1 : w1 * |rhoErr m r (r - 1) - rhoErr m (r - 1) (r - 2)| +
        w2 * |rhoErr m r (r - 2) - rhoErr m (r - 1) (r - 1 - 2)| ≤ 25 / (q * p ^ 2) := by
      calc
        _ ≤ w1 * (25 / (q * p ^ 2)) + w2 * (25 / (q * p ^ 2)) :=
          add_le_add (mul_le_mul_of_nonneg_left hs1 hw1) (mul_le_mul_of_nonneg_left hs2 hw2)
        _ = (w1 + w2) * (25 / (q * p ^ 2)) := by ring
        _ ≤ 1 * (25 / (q * p ^ 2)) := mul_le_mul_of_nonneg_right hwsum (by positivity)
        _ = 25 / (q * p ^ 2) := one_mul _
    have hpart2 : 1 / p * |rhoErr m r (r - 2) - rhoErr m (r - 1) (r - 2)| ≤
        10 / (q * p ^ 2) := by
      calc
        _ ≤ 1 / p * (5 / (q * p) + 5 / (q * p)) :=
          mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add hb1 hb2)) (by positivity)
        _ = 10 / (q * p ^ 2) := by field_simp [hp.ne', hq.ne']; ring
    have : 25 / (q * p ^ 2) + 10 / (q * p ^ 2) = 35 / (q * p ^ 2) := by ring
    linarith

/-- Discrete Gronwall bound for `x m ≤ (1 + A / (m - 4)^2) * x (m - 1) + B / (m - 4)^2`. -/
private lemma seq_bdd_of_inv_sq {x : ℕ → ℝ} {A B : ℝ} (hA : 0 < A) (hB : 0 ≤ B)
    (hx0 : ∀ m, 0 ≤ x m)
    (hstep : ∀ m, 6 ≤ m →
      x m ≤ (1 + A / ((m - 4 : ℕ) : ℝ) ^ 2) * x (m - 1) + B / ((m - 4 : ℕ) : ℝ) ^ 2) :
    ∀ m, 5 ≤ m → x m ≤ Real.exp A * (x 5 + B / A) := by
  have haux : ∀ k : ℕ, x (k + 5) + B / A ≤
      Real.exp (A * (1 - 1 / ((k + 1 : ℕ) : ℝ))) * (x 5 + B / A) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hm6 : 6 ≤ k + 1 + 5 := by omega
      have hs := hstep (k + 1 + 5) hm6
      simp only [show k + 1 + 5 - 1 = k + 5 by omega,
        show k + 1 + 5 - 4 = k + 2 by omega] at hs
      have hlin : x (k + 1 + 5) + B / A ≤
          (1 + A / ((k + 2 : ℕ) : ℝ) ^ 2) * (x (k + 5) + B / A) := by
        have : (1 + A / ((k + 2 : ℕ) : ℝ) ^ 2) * (B / A) =
            B / A + B / ((k + 2 : ℕ) : ℝ) ^ 2 := by
          field_simp [hA.ne']
        linarith
      have hexp1 : 1 + A / ((k + 2 : ℕ) : ℝ) ^ 2 ≤ Real.exp (A / ((k + 2 : ℕ) : ℝ) ^ 2) := by
        linarith [Real.add_one_le_exp (A / ((k + 2 : ℕ) : ℝ) ^ 2)]
      have hinv : 1 / ((k + 2 : ℕ) : ℝ) ^ 2 ≤
          1 / ((k + 1 : ℕ) : ℝ) - 1 / ((k + 2 : ℕ) : ℝ) := by
        have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
        have hk2 : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
        have hsub : 1 / ((k + 1 : ℕ) : ℝ) - 1 / ((k + 2 : ℕ) : ℝ) =
            1 / (((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ)) := by
          field_simp [hk1.ne', hk2.ne']; push_cast; ring
        rw [hsub]
        refine div_le_div_of_nonneg_left zero_le_one (mul_pos hk1 hk2) ?_
        have : ((k + 1 : ℕ) : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega)
        nlinarith
      calc
        x (k + 1 + 5) + B / A
            ≤ Real.exp (A / ((k + 2 : ℕ) : ℝ) ^ 2) *
              (Real.exp (A * (1 - 1 / ((k + 1 : ℕ) : ℝ))) * (x 5 + B / A)) := by
          calc
            _ ≤ (1 + A / ((k + 2 : ℕ) : ℝ) ^ 2) * (x (k + 5) + B / A) := hlin
            _ ≤ Real.exp (A / ((k + 2 : ℕ) : ℝ) ^ 2) *
                (Real.exp (A * (1 - 1 / ((k + 1 : ℕ) : ℝ))) * (x 5 + B / A)) :=
              mul_le_mul hexp1 ih (add_nonneg (hx0 _) (div_nonneg hB hA.le))
                (Real.exp_pos _).le
        _ = Real.exp (A / ((k + 2 : ℕ) : ℝ) ^ 2 + A * (1 - 1 / ((k + 1 : ℕ) : ℝ))) *
            (x 5 + B / A) := by rw [← mul_assoc, ← Real.exp_add]
        _ ≤ Real.exp (A * (1 - 1 / ((k + 2 : ℕ) : ℝ))) * (x 5 + B / A) := by
          refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_)
            (add_nonneg (hx0 5) (div_nonneg hB hA.le))
          have : A / ((k + 2 : ℕ) : ℝ) ^ 2 = A * (1 / ((k + 2 : ℕ) : ℝ) ^ 2) := by ring
          nlinarith
  intro m hm
  have h := haux (m - 5)
  rw [show m - 5 + 5 = m by omega] at h
  have hBA : 0 ≤ B / A := div_nonneg hB hA.le
  have hexp_le : Real.exp (A * (1 - 1 / ((m - 5 + 1 : ℕ) : ℝ))) ≤ Real.exp A := by
    apply Real.exp_le_exp.mpr
    have : 0 ≤ 1 / ((m - 5 + 1 : ℕ) : ℝ) := by positivity
    nlinarith
  calc
    x m ≤ x m + B / A := by linarith
    _ ≤ Real.exp (A * (1 - 1 / ((m - 5 + 1 : ℕ) : ℝ))) * (x 5 + B / A) := h
    _ ≤ Real.exp A * (x 5 + B / A) :=
      mul_le_mul_of_nonneg_right hexp_le (add_nonneg (hx0 5) hBA)

private lemma gW_uniform_bdd : ∃ M : ℝ, 0 < M ∧ ∀ m : ℕ, 2 ≤ m → ∀ r : ℕ, r < m → gW m r ≤ M := by
  let x : ℕ → ℝ := fun m ↦
    if hm : 2 ≤ m then (Finset.range m).sup' ⟨0, Finset.mem_range.mpr (by omega)⟩ (gW m) else 0
  have hx_eq : ∀ m (hm : 2 ≤ m),
      x m = (Finset.range m).sup' ⟨0, Finset.mem_range.mpr (by omega)⟩ (gW m) := by
    intro m hm; simp [x, hm]
  have hg_le : ∀ m : ℕ, 2 ≤ m → ∀ r : ℕ, r < m → gW m r ≤ x m := by
    intro m hm r hr
    rw [hx_eq m hm]
    exact Finset.le_sup' (gW m) (Finset.mem_range.mpr hr)
  have hx0 : ∀ m, 0 ≤ x m := by
    intro m
    by_cases hm : 2 ≤ m
    · refine le_trans ?_ (hg_le m hm 0 (by omega))
      exact mul_nonneg (alphaW_pos hm (by omega)).le (W_nonneg m 0)
    · simp [x, hm]
  have hstep : ∀ m, 6 ≤ m →
      x m ≤ (1 + 5 / ((m - 4 : ℕ) : ℝ) ^ 2) * x (m - 1) + 0 / ((m - 4 : ℕ) : ℝ) ^ 2 := by
    intro m hm
    rw [zero_div, add_zero, hx_eq m (by omega)]
    refine Finset.sup'_le _ _ fun r hr ↦ ?_
    rw [Finset.mem_range] at hr
    have hden : ((m - 4 : ℕ) : ℝ) ^ 2 ≤ ((m - 1 : ℕ) : ℝ) * ((m - 2 : ℕ) : ℝ) := by
      have h1 : ((m - 4 : ℕ) : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega)
      have h2 : ((m - 4 : ℕ) : ℝ) ≤ ((m - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega)
      nlinarith
    rcases Nat.eq_zero_or_pos r with rfl | hrpos
    · rw [gW_zero (by omega)]
      calc
        gW (m - 1) (m - 2) ≤ x (m - 1) := hg_le (m - 1) (by omega) (m - 2) (by omega)
        _ ≤ (1 + 5 / ((m - 4 : ℕ) : ℝ) ^ 2) * x (m - 1) := by
          have : 0 ≤ 5 / ((m - 4 : ℕ) : ℝ) ^ 2 := by positivity
          nlinarith [hx0 (m - 1)]
    · rw [gW_pos_idx (by omega) hrpos hr]
      have hc1 := c1W_nonneg (by omega) hrpos hr
      have hc2 := c2W_nonneg (by omega) hrpos hr
      have hcsum : c1W m r + c2W m r ≤ 1 + 5 / ((m - 4 : ℕ) : ℝ) ^ 2 := by
        have h := (abs_le.mp (abs_c1W_add_c2W_sub_one_le (by omega) hrpos hr)).2
        have hpos : (0 : ℝ) < ((m - 4 : ℕ) : ℝ) ^ 2 := by
          have : (0 : ℝ) < ((m - 4 : ℕ) : ℝ) := by exact_mod_cast (show 0 < m - 4 by omega)
          positivity
        have hdiv : 5 / (((m - 1 : ℕ) : ℝ) * ((m - 2 : ℕ) : ℝ)) ≤
            5 / ((m - 4 : ℕ) : ℝ) ^ 2 :=
          div_le_div_of_nonneg_left (by norm_num) hpos hden
        linarith
      calc
        c1W m r * gW (m - 1) (r - 1) + c2W m r * gW (m - 1) (r - 2)
            ≤ c1W m r * x (m - 1) + c2W m r * x (m - 1) :=
          add_le_add
            (mul_le_mul_of_nonneg_left (hg_le (m - 1) (by omega) (r - 1) (by omega)) hc1)
            (mul_le_mul_of_nonneg_left (hg_le (m - 1) (by omega) (r - 2) (by omega)) hc2)
        _ = (c1W m r + c2W m r) * x (m - 1) := by ring
        _ ≤ (1 + 5 / ((m - 4 : ℕ) : ℝ) ^ 2) * x (m - 1) :=
          mul_le_mul_of_nonneg_right hcsum (hx0 (m - 1))
  have hbdd := seq_bdd_of_inv_sq (by norm_num : (0 : ℝ) < 5) le_rfl hx0 hstep
  set M0 : ℝ := max (max (x 2) (max (x 3) (x 4))) (Real.exp 5 * (x 5 + 0 / 5))
  have hMpos : 0 < 1 + M0 := by
    have : 0 ≤ M0 := le_max_of_le_left (le_max_of_le_left (hx0 2))
    linarith
  refine ⟨1 + M0, hMpos, fun m hm r hr ↦ (hg_le m hm r hr).trans ?_⟩
  by_cases hm5 : 5 ≤ m
  · have h1 := hbdd m hm5
    have h2 : Real.exp 5 * (x 5 + 0 / 5) ≤ M0 := le_max_right _ _
    linarith
  · interval_cases m
    · have h : x 2 ≤ M0 := le_max_of_le_left (le_max_left _ _)
      linarith
    · have h : x 3 ≤ M0 := le_max_of_le_left (le_max_of_le_right (le_max_left _ _))
      linarith
    · have h : x 4 ≤ M0 := le_max_of_le_left (le_max_of_le_right (le_max_right _ _))
      linarith

/-- Cyclic backward difference `deltaG m r = gW m r - gW m ((r + m - 1) % m)`. -/
private noncomputable def deltaG (m r : ℕ) : ℝ := gW m r - gW m ((r + m - 1) % m)

/-- Piecewise-linear difference weight `gammaW m r` (`gammaW m 0 = gammaW (m-1) (m-2)`). -/
private noncomputable def gammaW (m r : ℕ) : ℝ :=
  if r = 0 then ((m - 2 : ℕ) : ℝ)
  else if r = 1 then ((m - 3 : ℕ) : ℝ)
  else ((m - 3 : ℕ) : ℝ) + 2 * ((r - 1 : ℕ) : ℝ) / ((m - 2 : ℕ) : ℝ)

private lemma gammaW_ge {m r : ℕ} (hm : 4 ≤ m) :
    ((m - 3 : ℕ) : ℝ) ≤ gammaW m r := by
  unfold gammaW
  split_ifs
  · exact_mod_cast (show m - 3 ≤ m - 2 by omega)
  · exact le_rfl
  · have : (0 : ℝ) ≤ 2 * ((r - 1 : ℕ) : ℝ) / ((m - 2 : ℕ) : ℝ) := by positivity
    linarith

private lemma gammaW_le {m r : ℕ} (hm : 4 ≤ m) (hr : r < m) :
    gammaW m r ≤ (m : ℝ) := by
  unfold gammaW
  split_ifs
  · exact_mod_cast (show m - 2 ≤ m by omega)
  · exact_mod_cast (show m - 3 ≤ m by omega)
  · have hp : (0 : ℝ) < ((m - 2 : ℕ) : ℝ) := by exact_mod_cast (show 0 < m - 2 by omega)
    have hdiv : ((r - 1 : ℕ) : ℝ) / ((m - 2 : ℕ) : ℝ) ≤ 1 :=
      (div_le_one hp).mpr (by exact_mod_cast (show r - 1 ≤ m - 2 by omega))
    have hm3 : ((m - 3 : ℕ) : ℝ) + 2 ≤ (m : ℝ) := by
      rw [Nat.cast_sub (by omega : 3 ≤ m)]; push_cast; linarith
    rw [mul_div_assoc]; linarith

private lemma gammaW_ratio_le {m r u : ℕ} (hm : 6 ≤ m) (hr2 : 2 ≤ r) (hr : r < m)
    (hu1 : u = r - 1 ∨ (3 ≤ r ∧ u = r - 2)) :
    ((m - 3 : ℕ) : ℝ) / ((m - 2 : ℕ) : ℝ) * (gammaW m r / gammaW (m - 1) u) ≤
      1 + 5 / (((m - 2 : ℕ) : ℝ) * ((m - 4 : ℕ) : ℝ)) := by
  set p : ℝ := ((m - 2 : ℕ) : ℝ)
  have hp4 : (4 : ℝ) ≤ p := show ((4 : ℕ) : ℝ) ≤ ((m - 2 : ℕ) : ℝ) from Nat.cast_le.mpr (by omega)
  have hp : 0 < p := by linarith
  have hpm1 : ((m - 3 : ℕ) : ℝ) = p - 1 := by
    simp only [p, Nat.cast_sub (by omega : 2 ≤ m), Nat.cast_sub (by omega : 3 ≤ m)]
    push_cast; ring
  have hpm2 : ((m - 4 : ℕ) : ℝ) = p - 2 := by
    simp only [p, Nat.cast_sub (by omega : 2 ≤ m), Nat.cast_sub (by omega : 4 ≤ m)]
    push_cast; ring
  have hgr : gammaW m r = (p - 1) + 2 * ((r - 1 : ℕ) : ℝ) / p := by
    simp only [gammaW, if_neg (by omega : r ≠ 0), if_neg (by omega : r ≠ 1), hpm1, p]
  have hgu : (p - 2) + 2 * ((u - 1 : ℕ) : ℝ) / (p - 1) = gammaW (m - 1) u := by
    have hu_pos : 1 ≤ u := by rcases hu1 with rfl | ⟨_, rfl⟩ <;> omega
    by_cases hu_eq1 : u = 1
    · subst hu_eq1
      simp [gammaW, show m - 1 - 3 = m - 4 by omega, hpm2]
    · simp only [gammaW, if_neg (by omega : u ≠ 0), if_neg hu_eq1,
        show m - 1 - 3 = m - 4 by omega, show m - 1 - 2 = m - 3 by omega, hpm1, hpm2]
  have hpm1p : 0 < p - 1 := by linarith
  have hgupos : 0 < gammaW (m - 1) u := by
    rw [← hgu]
    have : (0 : ℝ) ≤ 2 * ((u - 1 : ℕ) : ℝ) / (p - 1) := div_nonneg (by positivity) hpm1p.le
    linarith
  rw [hpm1, hpm2, hgr, ← hgu]
  set s : ℝ := ((r - 1 : ℕ) : ℝ)
  set v : ℝ := ((u - 1 : ℕ) : ℝ)
  have hv0 : 0 ≤ v := by positivity
  have hsv : s - v ≤ 2 := by
    have hle : r - 1 ≤ (u - 1) + 2 := by rcases hu1 with rfl | ⟨_, rfl⟩ <;> omega
    have hle' : ((r - 1 : ℕ) : ℝ) ≤ (((u - 1) + 2 : ℕ) : ℝ) := Nat.cast_le.mpr hle
    rw [Nat.cast_add, Nat.cast_ofNat] at hle'
    change ((r - 1 : ℕ) : ℝ) - ((u - 1 : ℕ) : ℝ) ≤ 2
    linarith
  have hsp : s ≤ p := Nat.cast_le.mpr (by omega)
  have hvp : v ≤ p - 1 := by
    have : u - 1 ≤ m - 3 := by rcases hu1 with rfl | ⟨_, rfl⟩ <;> omega
    linarith [show ((u - 1 : ℕ) : ℝ) ≤ ((m - 3 : ℕ) : ℝ) by exact_mod_cast this]
  have hden2 : 0 < p * (p - 2) := by nlinarith
  have hden1 : 0 < p - 2 + 2 * v / (p - 1) := by rw [hgu]; exact hgupos
  suffices h : (p - 1) * (p - 1 + 2 * s / p) * (p - 2) ≤
      (p * (p - 2) + 5) * (p - 2 + 2 * v / (p - 1)) by
    have h1 : (p - 1) / p * ((p - 1 + 2 * s / p) / (p - 2 + 2 * v / (p - 1))) =
        (p - 1) * (p - 1 + 2 * s / p) / (p * (p - 2 + 2 * v / (p - 1))) := div_mul_div_comm _ _ _ _
    have h2 : 1 + 5 / (p * (p - 2)) = (p * (p - 2) + 5) / (p * (p - 2)) :=
      one_add_div hden2.ne'
    rw [h1, h2, div_le_div_iff₀ (mul_pos hp hden1) hden2]
    nlinarith
  have hl : (p - 1) * (p - 1 + 2 * s / p) * (p - 2) =
      (p - 1) * (p * (p - 1) + 2 * s) * (p - 2) / p := by field_simp [hp.ne']
  have hr' : (p * (p - 2) + 5) * (p - 2 + 2 * v / (p - 1)) =
      (p * (p - 2) + 5) * ((p - 2) * (p - 1) + 2 * v) / (p - 1) := by field_simp [hpm1p.ne']
  rw [hl, hr', div_le_div_iff₀ hp hpm1p]
  have hs_le : s ≤ v + 2 := by linarith
  have hstep1 : (p - 1) * (p * (p - 1) + 2 * s) * (p - 2) * (p - 1) ≤
      (p - 1) * (p * (p - 1) + 2 * (v + 2)) * (p - 2) * (p - 1) := by
    have : 0 ≤ (p - 1) * (p - 2) * (p - 1) :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
    nlinarith
  have hdiff : (p * (p - 2) + 5) * ((p - 2) * (p - 1) + 2 * v) * p -
      (p - 1) * (p * (p - 1) + 2 * (v + 2)) * (p - 2) * (p - 1) =
      (p - 2) * (4 * p - 4) + 2 * v * (2 * p ^ 2 + 2) := by ring
  have hpos1 : 0 ≤ (p - 2) * (4 * p - 4) := mul_nonneg (by linarith) (by linarith)
  have hpos2 : 0 ≤ 2 * v * (2 * p ^ 2 + 2) :=
    mul_nonneg (by linarith) (by nlinarith [sq_nonneg p])
  linarith

private lemma deltaG_uniform_lipschitz :
    ∃ K : ℝ, 0 < K ∧ ∀ m, 4 ≤ m → ∀ r < m, |deltaG m r| ≤ K / (m : ℝ) := by
  obtain ⟨M, hMpos, hM⟩ := gW_uniform_bdd
  let x : ℕ → ℝ := fun m ↦
    if hm : 4 ≤ m then
      (Finset.range m).sup' ⟨0, Finset.mem_range.mpr (by omega)⟩
        (fun r ↦ gammaW m r * |deltaG m r|)
    else 0
  have hx_eq : ∀ m (hm : 4 ≤ m), x m =
      (Finset.range m).sup' ⟨0, Finset.mem_range.mpr (by omega)⟩
        (fun r ↦ gammaW m r * |deltaG m r|) := by
    intro m hm; simp [x, hm]
  have hd_le : ∀ m, 4 ≤ m → ∀ r < m, gammaW m r * |deltaG m r| ≤ x m := by
    intro m hm r hr; rw [hx_eq m hm]
    exact Finset.le_sup' (fun s ↦ gammaW m s * |deltaG m s|) (Finset.mem_range.mpr hr)
  have hx0 : ∀ m, 0 ≤ x m := by
    intro m
    by_cases hm : 4 ≤ m
    · refine le_trans ?_ (hd_le m hm 0 (by omega))
      exact mul_nonneg (le_trans (Nat.cast_nonneg _) (gammaW_ge hm)) (abs_nonneg _)
    · simp [x, hm]
  have hstep : ∀ m, 6 ≤ m →
      x m ≤ (1 + 16 / ((m - 4 : ℕ) : ℝ) ^ 2) * x (m - 1) +
        (42 * M) / ((m - 4 : ℕ) : ℝ) ^ 2 := by
    intro m hm
    set q : ℝ := ((m - 1 : ℕ) : ℝ)
    set p : ℝ := ((m - 2 : ℕ) : ℝ)
    set s4 : ℝ := ((m - 4 : ℕ) : ℝ)
    have hs4 : 0 < s4 := Nat.cast_pos.mpr (by omega)
    have hs4_ge2 : (2 : ℝ) ≤ s4 :=
      show ((2 : ℕ) : ℝ) ≤ ((m - 4 : ℕ) : ℝ) from Nat.cast_le.mpr (by omega)
    have hp : 0 < p := Nat.cast_pos.mpr (by omega)
    have hq : 0 < q := Nat.cast_pos.mpr (by omega)
    have hp_s4 : s4 ≤ p := Nat.cast_le.mpr (by omega)
    have hq_p : p ≤ q := Nat.cast_le.mpr (by omega)
    rw [hx_eq m (by omega)]
    refine Finset.sup'_le _ _ fun r hr ↦ ?_
    rw [Finset.mem_range] at hr
    by_cases hr0 : r = 0
    · subst hr0
      have hdg : deltaG m 0 = deltaG (m - 1) (m - 2) +
          (1 - c2W m (m - 1)) * gW (m - 1) (m - 3) := by
        unfold deltaG
        rw [Nat.zero_add, Nat.mod_eq_of_lt (show m - 1 < m by omega),
          show m - 2 + (m - 1) - 1 = (m - 3) + (m - 1) by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (show m - 3 < m - 1 by omega), gW_zero (show 3 ≤ m by omega),
          gW_pos_idx (show 3 ≤ m by omega) (by omega) (by omega),
          c1W_last, zero_mul, zero_add, show m - 1 - 2 = m - 3 by omega]
        ring
      have hgam : gammaW m 0 = gammaW (m - 1) (m - 2) := by
        have hpm1 : ((m - 3 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show m - 3 ≠ 0 by omega)
        simp only [gammaW, ↓reduceIte, if_neg (show m - 2 ≠ 0 by omega),
          if_neg (show m - 2 ≠ 1 by omega), show m - 1 - 3 = m - 4 by omega,
          show m - 2 - 1 = m - 3 by omega, show m - 1 - 2 = m - 3 by omega,
          mul_div_cancel_right₀ _ hpm1]
        rw [Nat.cast_sub (by omega : 2 ≤ m), Nat.cast_sub (by omega : 4 ≤ m)]; push_cast; ring
      have hc2_err : |1 - c2W m (m - 1)| ≤ 3 / (q * p ^ 2) := by
        have h1 : 1 - c2W m (m - 1) = -rhoErr m (m - 1) (m - 3) := by
          simp only [c2W, rhoErr, show m - 1 - 1 = m - 2 by omega, show m - 1 - 2 = m - 3 by omega]
          ring
        rw [h1, abs_neg]
        have ha1 : alphaW m (m - 1) = q + 1 := by
          simp only [alphaW, q, div_self hq.ne', hCubic_one]
        have hy : ((m - 3 : ℕ) : ℝ) / p = 1 - 1 / p := by
          have : ((m - 3 : ℕ) : ℝ) = p - 1 := by
            simp only [p, Nat.cast_sub (by omega : 2 ≤ m), Nat.cast_sub (by omega : 3 ≤ m)]
            push_cast; ring
          rw [this]; field_simp [hp.ne']
        have hp4 : (4 : ℝ) ≤ p :=
          show ((4 : ℕ) : ℝ) ≤ ((m - 2 : ℕ) : ℝ) from Nat.cast_le.mpr (by omega)
        have ha2 : alphaW (m - 1) (m - 3) = p + 1 - (p ^ 2 + p - 1) / p ^ 3 := by
          rw [alphaW, show m - 1 - 1 = m - 2 by omega]
          change p + hCubic (((m - 3 : ℕ) : ℝ) / p) = _
          rw [hy, hCubic]; field_simp [hp.ne']; ring
        have hapos : p ≤ alphaW (m - 1) (m - 3) :=
          (alphaW_bounds (show 2 ≤ m - 1 by omega) (show m - 3 < m - 1 by omega)).1
        have hapos' : 0 < alphaW (m - 1) (m - 3) := lt_of_lt_of_le hp hapos
        have hpq : q = p + 1 := by
          simp only [p, q, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_sub (by omega : 2 ≤ m)]
          push_cast; ring
        have hval : rhoErr m (m - 1) (m - 3) =
            (2 * p ^ 2 - 1) / (p ^ 3 * q * alphaW (m - 1) (m - 3)) := by
          rw [rhoErr, ha1]
          change p / q * ((q + 1) / alphaW (m - 1) (m - 3)) - 1 = _
          rw [div_mul_div_comm, div_sub_one (mul_ne_zero hq.ne' hapos'.ne')]
          have hnum : p * (q + 1) - q * alphaW (m - 1) (m - 3) = (2 * p ^ 2 - 1) / p ^ 3 := by
            rw [ha2, hpq]; field_simp [hp.ne']; ring
          rw [hnum, div_div, mul_assoc]
        have hnum_pos : 0 < 2 * p ^ 2 - 1 := by nlinarith
        rw [hval, abs_div, abs_of_pos hnum_pos, abs_of_pos (by positivity)]
        calc
          (2 * p ^ 2 - 1) / (p ^ 3 * q * alphaW (m - 1) (m - 3))
              ≤ (3 * p ^ 2) / (p ^ 3 * q * p) :=
            div_le_div₀ (by positivity) (by nlinarith) (by positivity)
              (mul_le_mul_of_nonneg_left hapos (by positivity))
          _ = 3 / (q * p ^ 2) := by field_simp [hp.ne', hq.ne']
      have hterm2 : gammaW m 0 * (|1 - c2W m (m - 1)| * |gW (m - 1) (m - 3)|) ≤
          (42 * M) / s4 ^ 2 := by
        have hg0 : 0 ≤ gW (m - 1) (m - 3) :=
          mul_nonneg (alphaW_pos (by omega) (by omega)).le (W_nonneg _ _)
        have hgle : |gW (m - 1) (m - 3)| ≤ M := by
          rw [abs_of_nonneg hg0]; exact hM (m - 1) (by omega) (m - 3) (by omega)
        have hgm0 : gammaW m 0 = p := by simp [gammaW, p]
        rw [hgm0]
        calc
          p * (|1 - c2W m (m - 1)| * |gW (m - 1) (m - 3)|)
              ≤ p * ((3 / (q * p ^ 2)) * M) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hc2_err hgle (abs_nonneg _) (by positivity)) hp.le
          _ = (3 * M) / (q * p) := by field_simp [hp.ne', hq.ne']
          _ ≤ (3 * M) / s4 ^ 2 :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
          _ ≤ (42 * M) / s4 ^ 2 :=
            div_le_div_of_nonneg_right (by linarith) (by positivity)
      rw [hdg]
      calc
        gammaW m 0 * |deltaG (m - 1) (m - 2) + (1 - c2W m (m - 1)) * gW (m - 1) (m - 3)|
            ≤ gammaW (m - 1) (m - 2) * |deltaG (m - 1) (m - 2)| +
              gammaW m 0 * (|1 - c2W m (m - 1)| * |gW (m - 1) (m - 3)|) := by
          have := mul_le_mul_of_nonneg_left (abs_add_le (deltaG (m - 1) (m - 2))
            ((1 - c2W m (m - 1)) * gW (m - 1) (m - 3)))
            (show 0 ≤ gammaW m 0 by simp [gammaW])
          rw [mul_add, abs_mul] at this
          rwa [← hgam]
        _ ≤ x (m - 1) + (42 * M) / s4 ^ 2 :=
          add_le_add (hd_le (m - 1) (by omega) (m - 2) (by omega)) hterm2
        _ ≤ (1 + 16 / s4 ^ 2) * x (m - 1) + (42 * M) / s4 ^ 2 := by
          have : 0 ≤ 16 / s4 ^ 2 * x (m - 1) := mul_nonneg (by positivity) (hx0 _)
          linarith
    · by_cases hr1 : r = 1
      · subst hr1
        have hdg : deltaG m 1 = deltaG (m - 1) 0 + (c1W m 1 - 1) * gW (m - 1) 0 := by
          unfold deltaG
          rw [show 1 + m - 1 = m by omega, Nat.mod_self, Nat.zero_add,
            show m - 1 - 1 = m - 2 by omega, Nat.mod_eq_of_lt (show m - 2 < m - 1 by omega),
            gW_zero (show 3 ≤ m by omega),
            gW_pos_idx (show 3 ≤ m by omega) le_rfl (show 1 < m by omega),
            c2W_one, zero_mul, add_zero, Nat.sub_self]
          ring
        have hgam : gammaW m 1 = gammaW (m - 1) 0 := by
          simp [gammaW, show m - 1 - 2 = m - 3 by omega]
        have hc1_err : |c1W m 1 - 1| ≤ 2 / q ^ 3 := by
          have hq1 : (1 : ℝ) ≤ q := Nat.one_le_cast.mpr (by omega)
          have hval : c1W m 1 - 1 = (2 * q - 1) / q ^ 4 := by
            rw [c1W, alphaW, alphaW, show m - 1 - 1 = m - 2 by omega, Nat.sub_self,
              Nat.cast_zero, zero_div, hCubic_zero, add_zero, Nat.cast_one, hCubic]
            change p / q * ((q + (1 / q) ^ 2 * (2 - 1 / q)) / p) - 1 = (2 * q - 1) / q ^ 4
            field_simp [hp.ne', hq.ne']; ring
          rw [hval, abs_of_pos (div_pos (by linarith) (by positivity)),
            div_le_div_iff₀ (by positivity) (by positivity)]
          have : (2 * q - 1) * q ^ 3 ≤ 2 * q * q ^ 3 :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          linarith
        have hterm2 : gammaW m 1 * (|c1W m 1 - 1| * |gW (m - 1) 0|) ≤ (42 * M) / s4 ^ 2 := by
          have hg0 : 0 ≤ gW (m - 1) 0 :=
            mul_nonneg (alphaW_pos (by omega) (by omega)).le (W_nonneg _ _)
          have hgle : |gW (m - 1) 0| ≤ M := by
            rw [abs_of_nonneg hg0]; exact hM (m - 1) (by omega) 0 (by omega)
          have hgm1 : gammaW m 1 ≤ q := by
            simp only [gammaW, one_ne_zero, ↓reduceIte, q]
            exact Nat.cast_le.mpr (by omega)
          have hgm1_0 : 0 ≤ gammaW m 1 := by simp [gammaW]
          calc
            gammaW m 1 * (|c1W m 1 - 1| * |gW (m - 1) 0|)
                ≤ q * ((2 / q ^ 3) * M) :=
              mul_le_mul hgm1 (mul_le_mul hc1_err hgle (abs_nonneg _) (by positivity))
                (by positivity) hq.le
            _ = (2 * M) / q ^ 2 := by field_simp [hq.ne']
            _ ≤ (2 * M) / s4 ^ 2 :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
            _ ≤ (42 * M) / s4 ^ 2 :=
              div_le_div_of_nonneg_right (by linarith) (by positivity)
        rw [hdg]
        calc
          gammaW m 1 * |deltaG (m - 1) 0 + (c1W m 1 - 1) * gW (m - 1) 0|
              ≤ gammaW (m - 1) 0 * |deltaG (m - 1) 0| +
                gammaW m 1 * (|c1W m 1 - 1| * |gW (m - 1) 0|) := by
            have := mul_le_mul_of_nonneg_left
              (abs_add_le (deltaG (m - 1) 0) ((c1W m 1 - 1) * gW (m - 1) 0))
              (show 0 ≤ gammaW m 1 by simp [gammaW])
            rw [mul_add, abs_mul] at this
            rwa [← hgam]
          _ ≤ x (m - 1) + (42 * M) / s4 ^ 2 :=
            add_le_add (hd_le (m - 1) (by omega) 0 (by omega)) hterm2
          _ ≤ (1 + 16 / s4 ^ 2) * x (m - 1) + (42 * M) / s4 ^ 2 := by
            have : 0 ≤ 16 / s4 ^ 2 * x (m - 1) := mul_nonneg (by positivity) (hx0 _)
            linarith
      · have hr2 : 2 ≤ r := by omega
        have hdg : deltaG m r = c1W m r * deltaG (m - 1) (r - 1) +
            c2W m (r - 1) * deltaG (m - 1) (r - 2) +
            ((c1W m r + c2W m r) - (c1W m (r - 1) + c2W m (r - 1))) * gW (m - 1) (r - 2) := by
          have hmod_r : (r + m - 1) % m = r - 1 := by
            rw [show r + m - 1 = (r - 1) + m by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)]
          have hmod_1 : (r - 1 + (m - 1) - 1) % (m - 1) = r - 2 := by
            rw [show r - 1 + (m - 1) - 1 = (r - 2) + (m - 1) by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)]
          simp only [deltaG, hmod_r, hmod_1,
            gW_pos_idx (by omega) (by omega : 1 ≤ r) hr,
            gW_pos_idx (by omega) (by omega : 1 ≤ r - 1) (by omega : r - 1 < m),
            show r - 1 - 1 = r - 2 by omega]
          by_cases hr_eq2 : r = 2
          · subst hr_eq2; simp [c2W_one]; ring
          · have hmod_2 : (r - 2 + (m - 1) - 1) % (m - 1) = r - 1 - 2 := by
              rw [show r - 2 + (m - 1) - 1 = (r - 1 - 2) + (m - 1) by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega)]
            rw [hmod_2]; ring
        have hgr0 : 0 ≤ gammaW m r := le_trans (Nat.cast_nonneg _) (gammaW_ge (by omega))
        have hgr_le : gammaW m r ≤ (m : ℝ) := gammaW_le (by omega) hr
        have hinhom : gammaW m r *
            (|(c1W m r + c2W m r) - (c1W m (r - 1) + c2W m (r - 1))| * |gW (m - 1) (r - 2)|) ≤
            (42 * M) / s4 ^ 2 := by
          have hdc := abs_cW_sum_diff_le hm hr2 hr
          have hg0 : 0 ≤ gW (m - 1) (r - 2) :=
            mul_nonneg (alphaW_pos (by omega) (by omega)).le (W_nonneg _ _)
          have hgle : |gW (m - 1) (r - 2)| ≤ M := by
            rw [abs_of_nonneg hg0]; exact hM (m - 1) (by omega) (r - 2) (by omega)
          have hmq : (m : ℝ) = q + 1 := by
            simp only [q, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]; ring
          have hrat : (m : ℝ) * 35 ≤ 42 * q := by
            have hq5 : (5 : ℝ) ≤ q := by
              have : ((5 : ℕ) : ℝ) ≤ q := Nat.cast_le.mpr (by omega)
              norm_num at this; exact this
            rw [hmq]; linarith
          calc
            gammaW m r * (|(c1W m r + c2W m r) - (c1W m (r - 1) + c2W m (r - 1))| *
                |gW (m - 1) (r - 2)|)
                ≤ (m : ℝ) * ((35 / (q * p ^ 2)) * M) :=
              mul_le_mul hgr_le (mul_le_mul hdc hgle (abs_nonneg _) (by positivity))
                (by positivity) (Nat.cast_nonneg _)
            _ ≤ (42 * M) / p ^ 2 := by
              rw [show (m : ℝ) * (35 / (q * p ^ 2) * M) = ((m : ℝ) * 35 * M) / (q * p ^ 2) by
                ring]
              rw [div_le_div_iff₀ (by positivity) (by positivity)]
              have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hrat hMpos.le)
                (sq_nonneg p)
              linarith
            _ ≤ (42 * M) / s4 ^ 2 :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
        have hhom : gammaW m r *
            (c1W m r * |deltaG (m - 1) (r - 1)| + c2W m (r - 1) * |deltaG (m - 1) (r - 2)|) ≤
            (1 + 16 / s4 ^ 2) * x (m - 1) := by
          have hg1p : 0 < gammaW (m - 1) (r - 1) := by
            have : (1 : ℝ) ≤ ((m - 1 - 3 : ℕ) : ℝ) := by
              exact_mod_cast (show 1 ≤ m - 1 - 3 by omega)
            linarith [gammaW_ge (m := m - 1) (r := r - 1) (by omega)]
          have hc1_up : c1W m r ≤ ((m - 1 - r : ℕ) : ℝ) / p * (1 + 5 / (q * p)) := by
            have h1 : c1W m r = ((m - 1 - r : ℕ) : ℝ) / p * (1 + rhoErr m r (r - 1)) := by
              unfold c1W rhoErr
              change ((m - 1 - r : ℕ) : ℝ) / q * _ =
                ((m - 1 - r : ℕ) : ℝ) / p * (1 + (p / q * _ - 1))
              rw [add_sub_cancel]; field_simp [hp.ne', hq.ne']
            rw [h1]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            linarith [(abs_le.mp (abs_rhoErr_le (by omega) (by omega) hr le_rfl (by omega)
              (by omega))).2]
          have hfac : (1 + 5 / (q * p)) * (1 + 5 / (p * s4)) ≤ 1 + 16 / s4 ^ 2 := by
            have h1 : 5 / (q * p) ≤ 5 / s4 ^ 2 :=
              div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
            have h2 : 5 / (p * s4) ≤ 5 / s4 ^ 2 :=
              div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
            have h1a : 5 / (q * p) ≤ 1 / 4 := by
              have hp4' : (4 : ℝ) ≤ p := by
                have : ((4 : ℕ) : ℝ) ≤ p := Nat.cast_le.mpr (by omega)
                norm_num at this; exact this
              have hq5' : (5 : ℝ) ≤ q := by
                have : ((5 : ℕ) : ℝ) ≤ q := Nat.cast_le.mpr (by omega)
                norm_num at this; exact this
              rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
            calc
              (1 + 5 / (q * p)) * (1 + 5 / (p * s4))
                  = 1 + 5 / (q * p) + 5 / (p * s4) + (5 / (q * p)) * (5 / (p * s4)) := by ring
              _ ≤ 1 + 5 / s4 ^ 2 + 5 / s4 ^ 2 + (1 / 4) * (5 / s4 ^ 2) := by
                have hm4 : (5 / (q * p)) * (5 / (p * s4)) ≤ (1 / 4) * (5 / s4 ^ 2) :=
                  mul_le_mul h1a h2 (by positivity) (by norm_num)
                linarith
              _ ≤ 1 + 16 / s4 ^ 2 := by
                have hpos : (0 : ℝ) < 1 / s4 ^ 2 := by positivity
                have ha : 1 + 5 / s4 ^ 2 + 5 / s4 ^ 2 + 1 / 4 * (5 / s4 ^ 2) =
                    1 + (45 / 4) * (1 / s4 ^ 2) := by ring
                have hb : 1 + 16 / s4 ^ 2 = 1 + 16 * (1 / s4 ^ 2) := by ring
                linarith
          have hp3 : (0 : ℝ) < ((m - 3 : ℕ) : ℝ) := by
            exact_mod_cast (show 0 < m - 3 by omega)
          by_cases hr_eq2 : r = 2
          · subst hr_eq2
            rw [show 2 - 1 = 1 by rfl, c2W_one, zero_mul, add_zero]
            have hrat1 := gammaW_ratio_le hm le_rfl hr (Or.inl rfl)
            have hd1 : |deltaG (m - 1) 1| ≤ x (m - 1) / gammaW (m - 1) 1 :=
              (le_div_iff₀ hg1p).mpr (by
                simpa [mul_comm] using hd_le (m - 1) (by omega) 1 (by omega))
            calc
              gammaW m 2 * (c1W m 2 * |deltaG (m - 1) 1|)
                  ≤ gammaW m 2 * ((((m - 3 : ℕ) : ℝ) / p * (1 + 5 / (q * p))) *
                    (x (m - 1) / gammaW (m - 1) 1)) := by
                refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ hd1 (abs_nonneg _) (by positivity))
                  hgr0
                simpa [show m - 1 - 2 = m - 3 by omega] using hc1_up
              _ = (1 + 5 / (q * p)) * (((m - 3 : ℕ) : ℝ) / p *
                  (gammaW m 2 / gammaW (m - 1) 1)) * x (m - 1) := by ring
              _ ≤ (1 + 5 / (q * p)) * (1 + 5 / (p * s4)) * x (m - 1) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hrat1 (by positivity)) (hx0 _)
              _ ≤ (1 + 16 / s4 ^ 2) * x (m - 1) :=
                mul_le_mul_of_nonneg_right hfac (hx0 _)
          · have hr3 : 3 ≤ r := by omega
            have hg2p : 0 < gammaW (m - 1) (r - 2) := by
              have : (1 : ℝ) ≤ ((m - 1 - 3 : ℕ) : ℝ) := by
                exact_mod_cast (show 1 ≤ m - 1 - 3 by omega)
              linarith [gammaW_ge (m := m - 1) (r := r - 2) (by omega)]
            have hc2_up : c2W m (r - 1) ≤ ((r - 2 : ℕ) : ℝ) / p * (1 + 5 / (q * p)) := by
              have h1 : c2W m (r - 1) =
                  ((r - 2 : ℕ) : ℝ) / p * (1 + rhoErr m (r - 1) (r - 1 - 2)) := by
                unfold c2W rhoErr; rw [show r - 1 - 1 = r - 2 by omega]
                change ((r - 2 : ℕ) : ℝ) / q * _ =
                  ((r - 2 : ℕ) : ℝ) / p * (1 + (p / q * _ - 1))
                rw [add_sub_cancel]; field_simp [hp.ne', hq.ne']
              rw [h1]
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              linarith [(abs_le.mp (abs_rhoErr_le (m := m) (r := r - 1) (d := 2)
                (by omega) (by omega) (by omega) (by omega) le_rfl (by omega))).2]
            have hrat1 := gammaW_ratio_le hm hr2 hr (Or.inl rfl)
            have hrat2 := gammaW_ratio_le hm hr2 hr (Or.inr ⟨hr3, rfl⟩)
            have hd1 : |deltaG (m - 1) (r - 1)| ≤ x (m - 1) / gammaW (m - 1) (r - 1) :=
              (le_div_iff₀ hg1p).mpr (by
                simpa [mul_comm] using hd_le (m - 1) (by omega) (r - 1) (by omega))
            have hd2 : |deltaG (m - 1) (r - 2)| ≤ x (m - 1) / gammaW (m - 1) (r - 2) :=
              (le_div_iff₀ hg2p).mpr (by
                simpa [mul_comm] using hd_le (m - 1) (by omega) (r - 2) (by omega))
            have hwsum : ((m - 1 - r : ℕ) : ℝ) / ((m - 3 : ℕ) : ℝ) +
                ((r - 2 : ℕ) : ℝ) / ((m - 3 : ℕ) : ℝ) = 1 := by
              rw [← add_div, ← Nat.cast_add, show m - 1 - r + (r - 2) = m - 3 by omega,
                div_self hp3.ne']
            calc
              gammaW m r * (c1W m r * |deltaG (m - 1) (r - 1)| +
                  c2W m (r - 1) * |deltaG (m - 1) (r - 2)|)
                  ≤ gammaW m r * ((((m - 1 - r : ℕ) : ℝ) / p * (1 + 5 / (q * p))) *
                      (x (m - 1) / gammaW (m - 1) (r - 1)) +
                    (((r - 2 : ℕ) : ℝ) / p * (1 + 5 / (q * p))) *
                      (x (m - 1) / gammaW (m - 1) (r - 2))) := by
                refine mul_le_mul_of_nonneg_left (add_le_add
                  (mul_le_mul hc1_up hd1 (abs_nonneg _) (by positivity))
                  (mul_le_mul hc2_up hd2 (abs_nonneg _) (by positivity))) hgr0
              _ = (1 + 5 / (q * p)) *
                  (((m - 1 - r : ℕ) : ℝ) / ((m - 3 : ℕ) : ℝ) *
                    (((m - 3 : ℕ) : ℝ) / p * (gammaW m r / gammaW (m - 1) (r - 1))) +
                   ((r - 2 : ℕ) : ℝ) / ((m - 3 : ℕ) : ℝ) *
                    (((m - 3 : ℕ) : ℝ) / p * (gammaW m r / gammaW (m - 1) (r - 2)))) *
                  x (m - 1) := by field_simp [hp3.ne']
              _ ≤ (1 + 5 / (q * p)) *
                  (((m - 1 - r : ℕ) : ℝ) / ((m - 3 : ℕ) : ℝ) * (1 + 5 / (p * s4)) +
                   ((r - 2 : ℕ) : ℝ) / ((m - 3 : ℕ) : ℝ) * (1 + 5 / (p * s4))) *
                  x (m - 1) := by
                refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
                  (add_le_add (mul_le_mul_of_nonneg_left hrat1 (by positivity))
                    (mul_le_mul_of_nonneg_left hrat2 (by positivity))) (by positivity)) (hx0 _)
              _ = (1 + 5 / (q * p)) * (1 + 5 / (p * s4)) * x (m - 1) := by
                rw [← add_mul, hwsum, one_mul]
              _ ≤ (1 + 16 / s4 ^ 2) * x (m - 1) :=
                mul_le_mul_of_nonneg_right hfac (hx0 _)
        rw [hdg]
        have htri : |c1W m r * deltaG (m - 1) (r - 1) + c2W m (r - 1) * deltaG (m - 1) (r - 2) +
            ((c1W m r + c2W m r) - (c1W m (r - 1) + c2W m (r - 1))) * gW (m - 1) (r - 2)| ≤
            (c1W m r * |deltaG (m - 1) (r - 1)| + c2W m (r - 1) * |deltaG (m - 1) (r - 2)|) +
            |(c1W m r + c2W m r) - (c1W m (r - 1) + c2W m (r - 1))| * |gW (m - 1) (r - 2)| := by
          refine (abs_add_le _ _).trans (add_le_add ?_ (le_of_eq (abs_mul _ _)))
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul, abs_of_nonneg (c1W_nonneg (by omega) (by omega) hr),
            abs_of_nonneg (c2W_nonneg (by omega) (by omega) (by omega))]
        calc
          gammaW m r * _ ≤ _ := by
            have := mul_le_mul_of_nonneg_left htri hgr0
            rwa [mul_add] at this
          _ ≤ (1 + 16 / s4 ^ 2) * x (m - 1) + (42 * M) / s4 ^ 2 := add_le_add hhom hinhom
  have hbdd := seq_bdd_of_inv_sq (by norm_num : (0 : ℝ) < 16) (by positivity) hx0 hstep
  set K0 : ℝ := 1 + max (x 4) (Real.exp 16 * (x 5 + (42 * M) / 16))
  have hK0 : 0 < K0 := by
    have : 0 ≤ max (x 4) (Real.exp 16 * (x 5 + (42 * M) / 16)) := le_max_of_le_left (hx0 4)
    linarith
  refine ⟨4 * K0, by positivity, fun m hm r hr ↦ ?_⟩
  have hxm : x m ≤ K0 := by
    by_cases hm5 : 5 ≤ m
    · have := hbdd m hm5
      have : Real.exp 16 * (x 5 + (42 * M) / 16) ≤
          max (x 4) (Real.exp 16 * (x 5 + (42 * M) / 16)) := le_max_right _ _
      linarith
    · have hm4 : m = 4 := by omega
      subst hm4
      have : x 4 ≤ max (x 4) (Real.exp 16 * (x 5 + (42 * M) / 16)) := le_max_left _ _
      linarith
  have hgm : (m : ℝ) ≤ 4 * gammaW m r := by
    have h1 := gammaW_ge (m := m) (r := r) hm
    have h2 : (m : ℝ) ≤ 4 * ((m - 3 : ℕ) : ℝ) := by exact_mod_cast (show m ≤ 4 * (m - 3) by omega)
    linarith
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  rw [le_div_iff₀ hmpos, mul_comm]
  calc
    (m : ℝ) * |deltaG m r| ≤ (4 * gammaW m r) * |deltaG m r| :=
      mul_le_mul_of_nonneg_right hgm (abs_nonneg _)
    _ = 4 * (gammaW m r * |deltaG m r|) := by ring
    _ ≤ 4 * K0 := mul_le_mul_of_nonneg_left ((hd_le m hm r hr).trans hxm) (by norm_num)

/-- Uniform sup and discrete Lipschitz bound on the scaled probabilities `m * W m r`. -/
private lemma mul_W_sup_and_lipschitz :
    ∃ C_sup C_Lip : ℝ, 0 < C_sup ∧ 0 < C_Lip ∧
      (∀ m : ℕ, 2 ≤ m → ∀ r : ℕ, r < m → (m : ℝ) * W m r ≤ C_sup) ∧
      (∀ m : ℕ, 2 ≤ m → ∀ r : ℕ, r < m →
        |(m : ℝ) * W m r - (m : ℝ) * W m ((r + m - 1) % m)| ≤ C_Lip / (m : ℝ)) := by
  obtain ⟨M, hMpos, hM⟩ := gW_uniform_bdd
  obtain ⟨K, hKpos, hK⟩ := deltaG_uniform_lipschitz
  let C_sup : ℝ := 2 * M
  let C_Lip : ℝ := 2 * K + 12 * M
  refine ⟨C_sup, C_Lip, by positivity, by positivity, ?_, ?_⟩
  · intro m hm r hr
    have ha : ((m - 1 : ℕ) : ℝ) ≤ alphaW m r := (alphaW_bounds hm hr).1
    have hm2 : (m : ℝ) ≤ 2 * ((m - 1 : ℕ) : ℝ) := by
      exact_mod_cast (show m ≤ 2 * (m - 1) by omega)
    calc
      (m : ℝ) * W m r ≤ (2 * alphaW m r) * W m r :=
        mul_le_mul_of_nonneg_right (by linarith) (W_nonneg m r)
      _ = 2 * gW m r := by simp [gW, mul_assoc]
      _ ≤ 2 * M := mul_le_mul_of_nonneg_left (hM m hm r hr) (by norm_num)
  · intro m hm r hr
    set r' := (r + m - 1) % m
    have hr' : r' < m := Nat.mod_lt _ (by omega)
    by_cases hm4 : 4 ≤ m
    · have ha1 := alphaW_pos hm hr
      have ha2 := alphaW_pos hm hr'
      have hb1 := alphaW_bounds hm hr
      have hb2 := alphaW_bounds hm hr'
      have hdecomp : (m : ℝ) * W m r - (m : ℝ) * W m r' =
          ((m : ℝ) / alphaW m r) * (gW m r - gW m r') +
            (m : ℝ) * (alphaW m r' - alphaW m r) / (alphaW m r * alphaW m r') * gW m r' := by
        simp only [gW]; field_simp [ha1.ne', ha2.ne']; ring
      have hrat : (m : ℝ) / alphaW m r ≤ 2 := by
        rw [div_le_iff₀ ha1]
        have : (m : ℝ) ≤ 2 * ((m - 1 : ℕ) : ℝ) := by
          exact_mod_cast (show m ≤ 2 * (m - 1) by omega)
        linarith
      have hadiff : |alphaW m r' - alphaW m r| ≤ 1 := by
        have : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by
          rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]; ring
        rw [abs_le]; constructor <;> linarith
      have hden : (m : ℝ) ^ 2 ≤ 4 * (alphaW m r * alphaW m r') := by
        have : (m : ℝ) ≤ 2 * ((m - 1 : ℕ) : ℝ) := by
          exact_mod_cast (show m ≤ 2 * (m - 1) by omega)
        nlinarith
      have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
      rw [hdecomp]
      refine (abs_add_le _ _).trans ?_
      have ht1 : |(m : ℝ) / alphaW m r * (gW m r - gW m r')| ≤ (2 * K) / (m : ℝ) := by
        rw [abs_mul, abs_of_pos (div_pos hmpos ha1)]
        calc
          (m : ℝ) / alphaW m r * |deltaG m r| ≤ 2 * (K / (m : ℝ)) :=
            mul_le_mul hrat (hK m hm4 r hr) (abs_nonneg _) (by norm_num)
          _ = (2 * K) / (m : ℝ) := by ring
      have ht2 : |(m : ℝ) * (alphaW m r' - alphaW m r) / (alphaW m r * alphaW m r') * gW m r'| ≤
          (4 * M) / (m : ℝ) := by
        have hg'0 : 0 ≤ gW m r' := mul_nonneg ha2.le (W_nonneg m r')
        rw [abs_mul, abs_div, abs_mul, abs_of_pos hmpos, abs_of_pos (mul_pos ha1 ha2),
          abs_of_nonneg hg'0]
        calc
          (m : ℝ) * |alphaW m r' - alphaW m r| / (alphaW m r * alphaW m r') * gW m r'
              ≤ ((m : ℝ) * 1 / ((m : ℝ) ^ 2 / 4)) * M := by
            refine mul_le_mul ?_ (hM m hm r' hr') hg'0 (by positivity)
            refine div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hadiff hmpos.le)
              (by positivity) (by linarith)
          _ = (4 * M) / (m : ℝ) := by field_simp [hmpos.ne']
      calc
        _ ≤ (2 * K) / (m : ℝ) + (4 * M) / (m : ℝ) := add_le_add ht1 ht2
        _ ≤ C_Lip / (m : ℝ) := by
          rw [← add_div]
          exact div_le_div_of_nonneg_right (by simp only [C_Lip]; linarith) hmpos.le
    · have hm_le3 : (m : ℝ) ≤ 3 := by exact_mod_cast (show m ≤ 3 by omega)
      have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
      have hw1 : (m : ℝ) * W m r ≤ 2 * M := by
        have ha := (alphaW_bounds hm hr).1
        have : (m : ℝ) ≤ 2 * ((m - 1 : ℕ) : ℝ) := by
          exact_mod_cast (show m ≤ 2 * (m - 1) by omega)
        calc
          (m : ℝ) * W m r ≤ 2 * gW m r := by simp only [gW]; nlinarith [W_nonneg m r]
          _ ≤ 2 * M := by linarith [hM m hm r hr]
      have hw2 : (m : ℝ) * W m r' ≤ 2 * M := by
        have ha := (alphaW_bounds hm hr').1
        have : (m : ℝ) ≤ 2 * ((m - 1 : ℕ) : ℝ) := by
          exact_mod_cast (show m ≤ 2 * (m - 1) by omega)
        calc
          (m : ℝ) * W m r' ≤ 2 * gW m r' := by simp only [gW]; nlinarith [W_nonneg m r']
          _ ≤ 2 * M := by linarith [hM m hm r' hr']
      have habs : |(m : ℝ) * W m r - (m : ℝ) * W m r'| ≤ 2 * M := by
        rw [abs_le]; constructor <;> nlinarith [W_nonneg m r, W_nonneg m r']
      rw [le_div_iff₀ hmpos]
      calc
        |(m : ℝ) * W m r - (m : ℝ) * W m r'| * (m : ℝ) ≤ (2 * M) * 3 :=
          mul_le_mul habs hm_le3 hmpos.le (by positivity)
        _ ≤ C_Lip := by simp only [C_Lip]; linarith

/-! ## Section 3: Log-periodic Fourier modes and non-vanishing fundamental mode -/

/-- Unit-circle character `eChar u = exp (2 * π * I * u)`. -/
private noncomputable def eChar (u : ℝ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (u : ℂ))

private lemma eChar_zero : eChar 0 = 1 := by simp [eChar]

private lemma eChar_add (u v : ℝ) : eChar (u + v) = eChar u * eChar v := by
  simp only [eChar, Complex.ofReal_add, mul_add, Complex.exp_add]

private lemma eChar_sub (u v : ℝ) : eChar (u - v) = eChar u * eChar (-v) := by
  rw [sub_eq_add_neg, eChar_add]

private lemma eChar_neg (u : ℝ) : eChar (-u) = (eChar u)⁻¹ := by
  simp only [eChar, Complex.ofReal_neg, mul_neg, Complex.exp_neg]

private lemma eChar_conj (u : ℝ) : starRingEnd ℂ (eChar u) = eChar (-u) := by
  simp only [eChar, ← Complex.exp_conj, map_mul, map_ofNat, Complex.conj_ofReal,
    Complex.conj_I, Complex.ofReal_neg]
  ring_nf

private lemma norm_eChar (u : ℝ) : ‖eChar u‖ = 1 := by
  have : eChar u = Complex.exp (((2 * Real.pi * u : ℝ) : ℂ) * Complex.I) := by
    simp only [eChar, Complex.ofReal_mul, Complex.ofReal_ofNat]; ring_nf
  rw [this, Complex.norm_exp_ofReal_mul_I]

private lemma eChar_int (k : ℤ) : eChar (k : ℝ) = 1 := by
  have : eChar (k : ℝ) = Complex.exp ((k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) := by
    simp only [eChar, Complex.ofReal_intCast]; ring_nf
  rw [this, Complex.exp_int_mul_two_pi_mul_I]

private lemma eChar_add_int (u : ℝ) (k : ℤ) : eChar (u + (k : ℝ)) = eChar u := by
  rw [eChar_add, eChar_int, mul_one]

private lemma eChar_nat_mul (u : ℝ) (r : ℕ) : eChar ((r : ℝ) * u) = (eChar u) ^ r := by
  induction r with
  | zero => simp [eChar_zero]
  | succ r ih =>
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, eChar_add, ih, pow_succ]

private lemma eChar_ne_one_of_mem {u : ℝ} (hu : 0 < |u|) (hu1 : |u| < 1) : eChar u ≠ 1 := by
  intro heq
  have : Complex.exp ((u : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) = 1 := by
    simpa [eChar, mul_comm, mul_left_comm, mul_assoc] using heq
  rw [Complex.exp_eq_one_iff] at this
  rcases this with ⟨n, hn⟩
  have hne : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hu_eq : (u : ℂ) = (n : ℂ) := mul_right_cancel₀ hne hn
  have hur : u = (n : ℝ) := by exact_mod_cast hu_eq
  rw [hur, ← Int.cast_abs] at hu hu1
  have h1 : (0 : ℤ) < |n| := by exact_mod_cast hu
  have h2 : |n| < (1 : ℤ) := by exact_mod_cast hu1
  omega

private lemma norm_exp_I_sub_one_eq (s : ℝ) :
    ‖Complex.exp ((s : ℂ) * Complex.I) - 1‖ = 2 * |Real.sin (s / 2)| := by
  have hsq : ‖Complex.exp ((s : ℂ) * Complex.I) - 1‖ ^ 2 = (2 * |Real.sin (s / 2)|) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, Complex.one_re, Complex.one_im, sub_zero]
    have hsc := Real.sin_sq_add_cos_sq s
    have hcd : Real.cos s = 1 - 2 * Real.sin (s / 2) ^ 2 := by
      have h1 := Real.cos_two_mul (s / 2)
      have h2 := Real.sin_sq_add_cos_sq (s / 2)
      rw [show 2 * (s / 2) = s by ring] at h1
      linarith
    rw [mul_pow, sq_abs]
    nlinarith
  have hnn : 0 ≤ 2 * |Real.sin (s / 2)| := by positivity
  nlinarith [sq_nonneg (‖Complex.exp ((s : ℂ) * Complex.I) - 1‖ - 2 * |Real.sin (s / 2)|),
    norm_nonneg (Complex.exp ((s : ℂ) * Complex.I) - 1)]

private lemma norm_exp_I_sub_one_le (s : ℝ) :
    ‖Complex.exp ((s : ℂ) * Complex.I) - 1‖ ≤ |s| := by
  rw [norm_exp_I_sub_one_eq]
  have h : |Real.sin (s / 2)| ≤ |s / 2| := Real.abs_sin_le_abs
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h
  linarith

/-- Local step multiplier `phiMult t s = exp(-I * s * t) * ((1 - t) + t * exp(I * s))`. -/
private noncomputable def phiMult (t s : ℝ) : ℂ :=
  Complex.exp (-Complex.I * (s : ℂ) * (t : ℂ)) *
    (((1 - t : ℝ) : ℂ) + (t : ℂ) * Complex.exp (Complex.I * (s : ℂ)))

private noncomputable def phiMultD1 (t s : ℝ) : ℂ :=
  Complex.I * ((t * (1 - t) : ℝ) : ℂ) * Complex.exp (-Complex.I * (s : ℂ) * (t : ℂ)) *
    (Complex.exp (Complex.I * (s : ℂ)) - 1)

private noncomputable def phiMultD2 (t s : ℝ) : ℂ :=
  -((t * (1 - t) : ℝ) : ℂ) * Complex.exp (-Complex.I * (s : ℂ) * (t : ℂ)) *
    (((1 - t : ℝ) : ℂ) * Complex.exp (Complex.I * (s : ℂ)) + (t : ℂ))

private noncomputable def phiMultD3 (t s : ℝ) : ℂ :=
  -Complex.I * ((t * (1 - t) : ℝ) : ℂ) * Complex.exp (-Complex.I * (s : ℂ) * (t : ℂ)) *
    ((((1 - t) ^ 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (s : ℂ)) - ((t ^ 2 : ℝ) : ℂ))

private lemma hasDerivAt_exp_c_mul (c : ℂ) (s : ℝ) :
    HasDerivAt (fun x : ℝ ↦ Complex.exp (c * (x : ℂ))) (c * Complex.exp (c * (s : ℂ))) s := by
  have h1 : HasDerivAt (fun x : ℝ ↦ c * (x : ℂ)) c s := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul c
  simpa [mul_comm] using h1.cexp

private lemma hasDerivAt_phiMult (t s : ℝ) :
    HasDerivAt (phiMult t) (phiMultD1 t s) s := by
  have ha : HasDerivAt (fun x : ℝ ↦ Complex.exp (-Complex.I * (x : ℂ) * (t : ℂ)))
      ((-Complex.I * (t : ℂ)) * Complex.exp (-Complex.I * (s : ℂ) * (t : ℂ))) s := by
    simpa [mul_assoc, mul_left_comm, mul_comm] using
      hasDerivAt_exp_c_mul (-Complex.I * (t : ℂ)) s
  have hb : HasDerivAt
      (fun x : ℝ ↦ (((1 - t : ℝ) : ℂ) + (t : ℂ) * Complex.exp (Complex.I * (x : ℂ))))
      ((t : ℂ) * (Complex.I * Complex.exp (Complex.I * (s : ℂ)))) s := by
    simpa using ((hasDerivAt_exp_c_mul Complex.I s).const_mul (t : ℂ)).const_add
      (((1 - t : ℝ) : ℂ))
  refine (ha.mul hb).congr_deriv ?_
  unfold phiMultD1; push_cast; ring

private lemma hasDerivAt_phiMultD1 (t s : ℝ) :
    HasDerivAt (phiMultD1 t) (phiMultD2 t s) s := by
  have ha : HasDerivAt (fun x : ℝ ↦ Complex.exp (-Complex.I * (x : ℂ) * (t : ℂ)))
      ((-Complex.I * (t : ℂ)) * Complex.exp (-Complex.I * (s : ℂ) * (t : ℂ))) s := by
    simpa [mul_assoc, mul_left_comm, mul_comm] using
      hasDerivAt_exp_c_mul (-Complex.I * (t : ℂ)) s
  have hb : HasDerivAt (fun x : ℝ ↦ Complex.exp (Complex.I * (x : ℂ)) - 1)
      (Complex.I * Complex.exp (Complex.I * (s : ℂ))) s := by
    simpa using (hasDerivAt_exp_c_mul Complex.I s).sub_const (1 : ℂ)
  have h := (ha.mul hb).const_mul (Complex.I * ((t * (1 - t) : ℝ) : ℂ))
  have hfn : (fun x : ℝ ↦ Complex.I * ((t * (1 - t) : ℝ) : ℂ) *
      (Complex.exp (-Complex.I * (x : ℂ) * (t : ℂ)) *
        (Complex.exp (Complex.I * (x : ℂ)) - 1))) = phiMultD1 t := by
    funext x; unfold phiMultD1; ring
  have h' : HasDerivAt (phiMultD1 t) _ s := hfn ▸ h
  convert h' using 1
  dsimp only [phiMultD2]; push_cast
  linear_combination (-(t : ℂ) ^ 2 * (1 - (t : ℂ)) * Complex.exp (-Complex.I * (s : ℂ) * (t : ℂ)) -
    (t : ℂ) * (1 - (t : ℂ)) ^ 2 * Complex.exp (-Complex.I * (s : ℂ) * (t : ℂ)) *
      Complex.exp (Complex.I * (s : ℂ))) * Complex.I_sq

private lemma hasDerivAt_phiMultD2 (t s : ℝ) :
    HasDerivAt (phiMultD2 t) (phiMultD3 t s) s := by
  have ha : HasDerivAt (fun x : ℝ ↦ Complex.exp (-Complex.I * (x : ℂ) * (t : ℂ)))
      ((-Complex.I * (t : ℂ)) * Complex.exp (-Complex.I * (s : ℂ) * (t : ℂ))) s := by
    simpa [mul_assoc, mul_left_comm, mul_comm] using
      hasDerivAt_exp_c_mul (-Complex.I * (t : ℂ)) s
  have hb : HasDerivAt
      (fun x : ℝ ↦ (((1 - t : ℝ) : ℂ) * Complex.exp (Complex.I * (x : ℂ)) + (t : ℂ)))
      (((1 - t : ℝ) : ℂ) * (Complex.I * Complex.exp (Complex.I * (s : ℂ)))) s := by
    simpa using ((hasDerivAt_exp_c_mul Complex.I s).const_mul (((1 - t : ℝ) : ℂ))).add_const
      (t : ℂ)
  have h := (ha.mul hb).const_mul (-((t * (1 - t) : ℝ) : ℂ))
  have hfn : (fun x : ℝ ↦ -((t * (1 - t) : ℝ) : ℂ) *
      (Complex.exp (-Complex.I * (x : ℂ) * (t : ℂ)) *
        (((1 - t : ℝ) : ℂ) * Complex.exp (Complex.I * (x : ℂ)) + (t : ℂ)))) = phiMultD2 t := by
    funext x; unfold phiMultD2; ring
  have h' : HasDerivAt (phiMultD2 t) _ s := hfn ▸ h
  convert h' using 1
  dsimp only [phiMultD3]; push_cast; ring

private lemma norm_exp_neg_I_mul (s t : ℝ) :
    ‖Complex.exp (-Complex.I * (s : ℂ) * (t : ℂ))‖ = 1 := by
  have : -Complex.I * (s : ℂ) * (t : ℂ) = ((-s * t : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

private lemma norm_phiMult_sub_one_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (θ : ℝ) :
    ‖phiMult t θ - 1‖ ≤ θ ^ 2 / 8 := by
  have hd1_bound : ∀ s : ℝ, ‖phiMultD1 t s‖ ≤ |s| / 4 := by
    intro s
    have hprod : t * (1 - t) ≤ 1 / 4 := by nlinarith [sq_nonneg (t - 1 / 2)]
    have hprod0 : 0 ≤ t * (1 - t) := by nlinarith
    simp only [phiMultD1, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg hprod0, norm_exp_neg_I_mul, mul_one]
    have hexp : ‖Complex.exp (Complex.I * (s : ℂ)) - 1‖ ≤ |s| := by
      simpa [mul_comm] using norm_exp_I_sub_one_le s
    calc
      t * (1 - t) * ‖Complex.exp (Complex.I * (s : ℂ)) - 1‖
          ≤ (1 / 4) * |s| := mul_le_mul hprod hexp (norm_nonneg _) (by norm_num)
      _ = |s| / 4 := by ring
  have hcont : Continuous (phiMultD1 t) := by
    unfold phiMultD1; fun_prop
  have hftc : ∫ s in (0 : ℝ)..θ, phiMultD1 t s = phiMult t θ - 1 := by
    have h0 : phiMult t 0 = 1 := by simp [phiMult]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hasDerivAt_phiMult t s)
      (hcont.intervalIntegrable 0 θ), h0]
  rw [← hftc]
  by_cases hθ : 0 ≤ θ
  · calc
      ‖∫ s in (0 : ℝ)..θ, phiMultD1 t s‖
          ≤ ∫ s in (0 : ℝ)..θ, s / 4 := by
        refine intervalIntegral.norm_integral_le_of_norm_le hθ ?_
          ((continuous_id.div_const 4).intervalIntegrable 0 θ)
        filter_upwards with s hs
        rw [Set.mem_Ioc] at hs
        exact (hd1_bound s).trans (by rw [abs_of_pos hs.1])
      _ = θ ^ 2 / 8 := by
        have hd : ∀ s ∈ Set.uIcc (0 : ℝ) θ, HasDerivAt (fun x : ℝ ↦ x ^ 2 / 8) (s / 4) s := by
          intro s _
          have h := (hasDerivAt_pow 2 s).div_const (8 : ℝ)
          rwa [show ((2 : ℕ) : ℝ) * s ^ (2 - 1) / 8 = s / 4 by norm_num; ring] at h
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          ((continuous_id.div_const 4).intervalIntegrable 0 θ)]
        ring
  · have hθ' : θ ≤ 0 := le_of_not_ge hθ
    rw [intervalIntegral.integral_symm, norm_neg]
    calc
      ‖∫ s in θ..(0 : ℝ), phiMultD1 t s‖
          ≤ ∫ s in θ..(0 : ℝ), (-s) / 4 := by
        refine intervalIntegral.norm_integral_le_of_norm_le hθ' ?_
          ((continuous_neg.div_const 4).intervalIntegrable θ 0)
        filter_upwards with s hs
        rw [Set.mem_Ioc] at hs
        exact (hd1_bound s).trans (by rw [abs_of_nonpos hs.2])
      _ = θ ^ 2 / 8 := by
        have hd : ∀ s ∈ Set.uIcc θ (0 : ℝ),
            HasDerivAt (fun x : ℝ ↦ -(x ^ 2 / 8)) ((-s) / 4) s := by
          intro s _
          have h := ((hasDerivAt_pow 2 s).div_const (8 : ℝ)).neg
          rwa [show -(((2 : ℕ) : ℝ) * s ^ (2 - 1) / 8) = (-s) / 4 by norm_num; ring] at h
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          ((continuous_neg.div_const 4).intervalIntegrable θ 0)]
        ring

private lemma norm_phiMult_centered_le {t θ : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hθ : 0 ≤ θ) :
    ‖phiMult t θ - (((1 - θ ^ 2 / 16 : ℝ) : ℂ))‖ ≤ θ ^ 2 / 16 + θ ^ 3 / 48 := by
  set u := t * (1 - t)
  have hu0 : 0 ≤ u := by nlinarith
  have hu4 : u ≤ 1 / 4 := by nlinarith [sq_nonneg (t - 1 / 2)]
  have hd3_bound : ∀ s : ℝ, ‖phiMultD3 t s‖ ≤ 1 / 8 := by
    intro s
    unfold phiMultD3
    rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg hu0, norm_exp_neg_I_mul, mul_one]
    have htri : ‖(((1 - t) ^ 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (s : ℂ)) -
        ((t ^ 2 : ℝ) : ℂ)‖ ≤ (1 - t) ^ 2 + t ^ 2 := by
      refine (norm_sub_le _ _).trans ?_
      have hexp : ‖Complex.exp (Complex.I * (s : ℂ))‖ = 1 := by
        rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I s
      rw [norm_mul, hexp, mul_one, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
    calc
      u * ‖(((1 - t) ^ 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (s : ℂ)) - ((t ^ 2 : ℝ) : ℂ)‖
          ≤ u * ((1 - t) ^ 2 + t ^ 2) := mul_le_mul_of_nonneg_left htri hu0
      _ = 1 / 8 - 2 * (u - 1 / 4) ^ 2 := by simp only [u]; ring
      _ ≤ 1 / 8 := by nlinarith [sq_nonneg (u - 1 / 4)]
  have hcont3 : Continuous (phiMultD3 t) := by unfold phiMultD3; fun_prop
  have hd2_bound : ∀ s : ℝ, 0 ≤ s → ‖phiMultD2 t s + (u : ℂ)‖ ≤ s / 8 := by
    intro s hs
    have hftc : ∫ r in (0 : ℝ)..s, phiMultD3 t r = phiMultD2 t s + (u : ℂ) := by
      have h0 : phiMultD2 t 0 = -(u : ℂ) := by
        simp [phiMultD2, u, Complex.ofReal_sub, Complex.ofReal_mul]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hasDerivAt_phiMultD2 t r)
        (hcont3.intervalIntegrable 0 s), h0, sub_neg_eq_add]
    rw [← hftc]
    calc
      ‖∫ r in (0 : ℝ)..s, phiMultD3 t r‖ ≤ ∫ _r in (0 : ℝ)..s, (1 / 8 : ℝ) := by
        refine intervalIntegral.norm_integral_le_of_norm_le hs ?_
          (continuous_const.intervalIntegrable 0 s)
        filter_upwards with r _; exact hd3_bound r
      _ = s / 8 := by simp; ring
  have hcont2 : Continuous (fun s : ℝ ↦ phiMultD2 t s + (u : ℂ)) := by
    unfold phiMultD2; fun_prop
  have hd1_bound : ∀ s : ℝ, 0 ≤ s → ‖phiMultD1 t s + ((u * s : ℝ) : ℂ)‖ ≤ s ^ 2 / 16 := by
    intro s hs
    have hftc : ∫ r in (0 : ℝ)..s, (phiMultD2 t r + (u : ℂ)) =
        phiMultD1 t s + ((u * s : ℝ) : ℂ) := by
      have hd : ∀ r ∈ Set.uIcc (0 : ℝ) s,
          HasDerivAt (fun x : ℝ ↦ phiMultD1 t x + (u : ℂ) * (x : ℂ))
            (phiMultD2 t r + (u : ℂ)) r := by
        intro r _
        have hc : HasDerivAt (fun x : ℝ ↦ (u : ℂ) * (x : ℂ)) (u : ℂ) r := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := r)).const_mul (u : ℂ)
        exact (hasDerivAt_phiMultD1 t r).add hc
      have h0 : phiMultD1 t 0 = 0 := by simp [phiMultD1]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont2.intervalIntegrable 0 s),
        h0]
      simp [Complex.ofReal_mul]
    rw [← hftc]
    calc
      ‖∫ r in (0 : ℝ)..s, (phiMultD2 t r + (u : ℂ))‖ ≤ ∫ r in (0 : ℝ)..s, r / 8 := by
        refine intervalIntegral.norm_integral_le_of_norm_le hs ?_
          ((continuous_id.div_const 8).intervalIntegrable 0 s)
        filter_upwards with r hr; exact hd2_bound r (Set.mem_Ioc.mp hr).1.le
      _ = s ^ 2 / 16 := by
        have hd : ∀ r ∈ Set.uIcc (0 : ℝ) s, HasDerivAt (fun x : ℝ ↦ x ^ 2 / 16) (r / 8) r := by
          intro r _
          have h := (hasDerivAt_pow 2 r).div_const (16 : ℝ)
          rwa [show ((2 : ℕ) : ℝ) * r ^ (2 - 1) / 16 = r / 8 by norm_num; ring] at h
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          ((continuous_id.div_const 8).intervalIntegrable 0 s)]
        ring
  have hcont1 : Continuous (fun s : ℝ ↦ phiMultD1 t s + ((u * s : ℝ) : ℂ)) := by
    unfold phiMultD1; fun_prop
  have hrem : ‖phiMult t θ - (((1 - u * θ ^ 2 / 2 : ℝ) : ℂ))‖ ≤ θ ^ 3 / 48 := by
    have hftc : ∫ s in (0 : ℝ)..θ, (phiMultD1 t s + ((u * s : ℝ) : ℂ)) =
        phiMult t θ - (((1 - u * θ ^ 2 / 2 : ℝ) : ℂ)) := by
      have hd : ∀ s ∈ Set.uIcc (0 : ℝ) θ,
          HasDerivAt (fun x : ℝ ↦ phiMult t x + (u : ℂ) * ((x : ℂ) ^ 2 / 2))
            (phiMultD1 t s + ((u * s : ℝ) : ℂ)) s := by
        intro s _
        have hc : HasDerivAt (fun x : ℝ ↦ (u : ℂ) * ((x : ℂ) ^ 2 / 2))
            (((u * s : ℝ) : ℂ)) s := by
          have h1 : HasDerivAt (fun x : ℝ ↦ ((x ^ 2 / 2 : ℝ) : ℂ)) (s : ℂ) s := by
            have hr : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) s s := by
              refine ((hasDerivAt_pow 2 s).div_const (2 : ℝ)).congr_deriv ?_
              norm_num
            exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s hr).congr_deriv (by simp)
          have h2 : HasDerivAt (fun x : ℝ ↦ (u : ℂ) * ((x ^ 2 / 2 : ℝ) : ℂ))
              (((u * s : ℝ) : ℂ)) s := by
            simpa [Complex.ofReal_mul] using h1.const_mul (u : ℂ)
          simpa [Complex.ofReal_div, Complex.ofReal_pow] using h2
        exact (hasDerivAt_phiMult t s).add hc
      have h0 : phiMult t 0 = 1 := by simp [phiMult]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont1.intervalIntegrable 0 θ), h0]
      push_cast; ring
    rw [← hftc]
    calc
      ‖∫ s in (0 : ℝ)..θ, (phiMultD1 t s + ((u * s : ℝ) : ℂ))‖
          ≤ ∫ s in (0 : ℝ)..θ, s ^ 2 / 16 := by
        refine intervalIntegral.norm_integral_le_of_norm_le hθ ?_
          (((continuous_pow 2).div_const 16).intervalIntegrable 0 θ)
        filter_upwards with s hs; exact hd1_bound s (Set.mem_Ioc.mp hs).1.le
      _ = θ ^ 3 / 48 := by
        have hd : ∀ s ∈ Set.uIcc (0 : ℝ) θ,
            HasDerivAt (fun x : ℝ ↦ x ^ 3 / 48) (s ^ 2 / 16) s := by
          intro s _
          have h := (hasDerivAt_pow 3 s).div_const (48 : ℝ)
          rwa [show ((3 : ℕ) : ℝ) * s ^ (3 - 1) / 48 = s ^ 2 / 16 by norm_num; ring] at h
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          (((continuous_pow 2).div_const 16).intervalIntegrable 0 θ)]
        ring
  have hmid : ‖(((1 - u * θ ^ 2 / 2 : ℝ) : ℂ)) - (((1 - θ ^ 2 / 16 : ℝ) : ℂ))‖ ≤ θ ^ 2 / 16 := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      show (1 - u * θ ^ 2 / 2) - (1 - θ ^ 2 / 16) = (1 / 16 - u / 2) * θ ^ 2 by ring,
      abs_mul, abs_of_nonneg (sq_nonneg θ)]
    have : |1 / 16 - u / 2| ≤ 1 / 16 := by rw [abs_le]; constructor <;> linarith
    calc
      |1 / 16 - u / 2| * θ ^ 2 ≤ (1 / 16) * θ ^ 2 :=
        mul_le_mul_of_nonneg_right this (sq_nonneg θ)
      _ = θ ^ 2 / 16 := by ring
  calc
    ‖phiMult t θ - (((1 - θ ^ 2 / 16 : ℝ) : ℂ))‖
        = ‖(phiMult t θ - (((1 - u * θ ^ 2 / 2 : ℝ) : ℂ))) +
            ((((1 - u * θ ^ 2 / 2 : ℝ) : ℂ)) - (((1 - θ ^ 2 / 16 : ℝ) : ℂ)))‖ := by ring_nf
    _ ≤ θ ^ 3 / 48 + θ ^ 2 / 16 := (norm_add_le _ _).trans (add_le_add hrem hmid)
    _ = θ ^ 2 / 16 + θ ^ 3 / 48 := add_comm _ _

/-- Discrete `k`-th Fourier mode `fourierW k m = ∑_{r=0}^{m-1} W m r * exp(2πi k r / m)`. -/
private noncomputable def fourierW (k : ℤ) (m : ℕ) : ℂ :=
  ∑ r ∈ Finset.range m, (W m r : ℂ) * eChar ((k : ℝ) * (r : ℝ) / (m : ℝ))

/-- Harmonic sum `harmSum n = ∑_{j=1}^n 1 / j`. -/
private noncomputable def harmSum (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range n, (1 : ℝ) / ((j + 1 : ℕ) : ℝ)

private lemma harmSum_succ (n : ℕ) :
    harmSum (n + 1) = harmSum n + 1 / ((n + 1 : ℕ) : ℝ) :=
  Finset.sum_range_succ _ n

/-- Phase-compensated Fourier mode `rotFourier k m = eChar (-k * H_{m-1}) * fourierW k m`. -/
private noncomputable def rotFourier (k : ℤ) (m : ℕ) : ℂ :=
  eChar (-(k : ℝ) * harmSum (m - 1)) * fourierW k m

/-- Exact one-step recurrence for the `k`-th discrete Fourier mode `fourierW k m`. -/
private lemma fourierW_step_identity (k : ℤ) {m : ℕ} (hm : 2 ≤ m) :
    fourierW k m = eChar ((k : ℝ) / ((m - 1 : ℕ) : ℝ)) *
      ∑ u ∈ Finset.range (m - 1),
        (W (m - 1) u : ℂ) * eChar ((k : ℝ) * (u : ℝ) / ((m - 1 : ℕ) : ℝ)) *
          phiMult (((u + 1 : ℕ) : ℝ) / ((m - 1 : ℕ) : ℝ))
            (2 * Real.pi * (k : ℝ) / (m : ℝ)) := by
  obtain ⟨q, rfl⟩ : ∃ q, m = q + 1 := ⟨m - 1, by omega⟩
  obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
  set M : ℕ := q' + 1
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  have hmpos : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
  simp only [Nat.add_sub_cancel]
  unfold fourierW
  rw [show q' + 1 + 1 = M + 1 from rfl, Finset.sum_range_succ' _ M]
  simp only [Nat.cast_zero, mul_zero, zero_div, eChar_zero, mul_one,
    W_zero (show 2 ≤ M + 1 by omega), Nat.add_sub_cancel, show M + 1 - 2 = q' by omega]
  have hpos_terms : ∑ j ∈ Finset.range M,
      (W (M + 1) (j + 1) : ℂ) * eChar ((k : ℝ) * ((j + 1 : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ)) =
      (∑ u ∈ Finset.range M, (W M u : ℂ) *
        ((((M - 1 - u : ℕ) : ℝ) / (M : ℝ) : ℝ) : ℂ) *
        eChar ((k : ℝ) * ((u + 1 : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ))) +
      (∑ u ∈ Finset.range q', (W M u : ℂ) *
        ((((u + 1 : ℕ) : ℝ) / (M : ℝ) : ℝ) : ℂ) *
        eChar ((k : ℝ) * ((u + 2 : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ))) := by
    have hexp : ∀ j ∈ Finset.range M,
        (W (M + 1) (j + 1) : ℂ) * eChar ((k : ℝ) * ((j + 1 : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ)) =
          (W M j : ℂ) * ((((M - 1 - j : ℕ) : ℝ) / (M : ℝ) : ℝ) : ℂ) *
            eChar ((k : ℝ) * ((j + 1 : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ)) +
          (W M (j - 1) : ℂ) * (((j : ℝ) / (M : ℝ) : ℝ) : ℂ) *
            eChar ((k : ℝ) * ((j + 1 : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ)) := by
      intro j hj
      rw [Finset.mem_range] at hj
      rw [W_pos_idx (show 2 ≤ M + 1 by omega) (by omega) (by omega), Nat.add_sub_cancel,
        show M - (j + 1) = M - 1 - j by omega]
      by_cases hj0 : j = 0
      · subst hj0; push_cast; ring
      · rw [show j + 1 - 2 = j - 1 by omega]; push_cast; ring
    rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib]
    congr 1
    change ∑ j ∈ Finset.range (q' + 1), _ = _
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_div, Complex.ofReal_zero, mul_zero, zero_mul, add_zero,
      Nat.add_sub_cancel]
  rw [hpos_terms]
  have hlast : (W M q' : ℂ) =
      (W M q' : ℂ) * ((((q' + 1 : ℕ) : ℝ) / (M : ℝ) : ℝ) : ℂ) *
        eChar ((k : ℝ) * ((q' + 2 : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ)) := by
    have h1 : ((q' + 1 : ℕ) : ℝ) / (M : ℝ) = 1 := div_self hMpos.ne'
    have h2 : (k : ℝ) * ((q' + 2 : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ) = (k : ℝ) := by
      have : ((q' + 2 : ℕ) : ℝ) = ((M + 1 : ℕ) : ℝ) := by simp [M, Nat.cast_add]; ring
      rw [this, mul_div_cancel_right₀ _ hmpos.ne']
    rw [h1, h2, eChar_int, Complex.ofReal_one, mul_one, mul_one]
  conv_lhs => rw [hlast]
  rw [add_assoc, ← Finset.sum_range_succ (fun u ↦ (W M u : ℂ) *
      ((((u + 1 : ℕ) : ℝ) / (M : ℝ) : ℝ) : ℂ) *
      eChar ((k : ℝ) * ((u + 2 : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ))) q',
    show q' + 1 = M from rfl, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  rw [Finset.mem_range] at hu
  set t : ℝ := ((u + 1 : ℕ) : ℝ) / (M : ℝ)
  set θ : ℝ := 2 * Real.pi * (k : ℝ) / ((M + 1 : ℕ) : ℝ)
  have h1mt : 1 - t = ((M - 1 - u : ℕ) : ℝ) / (M : ℝ) := by
    simp only [t, one_sub_div hMpos.ne']
    congr 1
    rw [Nat.cast_sub (by omega : u ≤ M - 1), Nat.cast_sub (by omega : 1 ≤ M)]
    push_cast; ring
  have hphase1 : eChar ((k : ℝ) / (M : ℝ)) * eChar ((k : ℝ) * (u : ℝ) / (M : ℝ)) *
      Complex.exp (-Complex.I * (θ : ℂ) * (t : ℂ)) =
      eChar ((k : ℝ) * ((u + 1 : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ)) := by
    rw [← eChar_add]
    simp only [eChar, ← Complex.exp_add, t, θ]
    congr 1
    have hMne : ((M : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hMpos.ne'
    have hmne : ((M + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hmpos.ne'
    push_cast
    field_simp [hMne, hmne]
    ring
  have hphase2 : eChar ((k : ℝ) * ((u + 1 : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ)) *
      Complex.exp (Complex.I * (θ : ℂ)) =
      eChar ((k : ℝ) * ((u + 2 : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ)) := by
    simp only [eChar, ← Complex.exp_add, θ]
    congr 1
    have hmne : ((M + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hmpos.ne'
    push_cast; field_simp [hmne]; ring
  simp only [phiMult, ← h1mt]
  calc
    (W M u : ℂ) * ((1 - t : ℝ) : ℂ) *
        eChar ((k : ℝ) * ((u + 1 : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ)) +
      (W M u : ℂ) * (t : ℂ) *
        eChar ((k : ℝ) * ((u + 2 : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ))
        = (W M u : ℂ) * eChar ((k : ℝ) * ((u + 1 : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ)) *
          (((1 - t : ℝ) : ℂ) + (t : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) := by
      rw [← hphase2]; ring
    _ = eChar ((k : ℝ) / (M : ℝ)) *
        ((W M u : ℂ) * eChar ((k : ℝ) * (u : ℝ) / (M : ℝ)) *
          (Complex.exp (-Complex.I * (θ : ℂ) * (t : ℂ)) *
            (((1 - t : ℝ) : ℂ) + (t : ℂ) * Complex.exp (Complex.I * (θ : ℂ))))) := by
      rw [← hphase1]; ring

private lemma norm_fourierW_step_le (k : ℤ) {m : ℕ} (hm : 2 ≤ m) :
    ‖fourierW k m - eChar ((k : ℝ) / ((m - 1 : ℕ) : ℝ)) * fourierW k (m - 1)‖ ≤
      Real.pi ^ 2 * (k : ℝ) ^ 2 / (2 * (m : ℝ) ^ 2) := by
  set θ : ℝ := 2 * Real.pi * (k : ℝ) / (m : ℝ)
  have hdiff : fourierW k m - eChar ((k : ℝ) / ((m - 1 : ℕ) : ℝ)) * fourierW k (m - 1) =
      eChar ((k : ℝ) / ((m - 1 : ℕ) : ℝ)) *
        ∑ u ∈ Finset.range (m - 1),
          (W (m - 1) u : ℂ) * eChar ((k : ℝ) * (u : ℝ) / ((m - 1 : ℕ) : ℝ)) *
            (phiMult (((u + 1 : ℕ) : ℝ) / ((m - 1 : ℕ) : ℝ)) θ - 1) := by
    rw [fourierW_step_identity k hm, fourierW, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun u _ ↦ by ring
  rw [hdiff, norm_mul, norm_eChar, one_mul]
  calc
    ‖∑ u ∈ Finset.range (m - 1),
        (W (m - 1) u : ℂ) * eChar ((k : ℝ) * (u : ℝ) / ((m - 1 : ℕ) : ℝ)) *
          (phiMult (((u + 1 : ℕ) : ℝ) / ((m - 1 : ℕ) : ℝ)) θ - 1)‖
        ≤ ∑ u ∈ Finset.range (m - 1), W (m - 1) u * (θ ^ 2 / 8) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun u hu ↦ ?_)
      rw [Finset.mem_range] at hu
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (W_nonneg _ _),
        norm_eChar, mul_one]
      have hq : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < m - 1 by omega)
      have ht0 : 0 ≤ ((u + 1 : ℕ) : ℝ) / ((m - 1 : ℕ) : ℝ) := by positivity
      have ht1 : ((u + 1 : ℕ) : ℝ) / ((m - 1 : ℕ) : ℝ) ≤ 1 :=
        (div_le_one hq).mpr (by exact_mod_cast (show u + 1 ≤ m - 1 by omega))
      exact mul_le_mul_of_nonneg_left (norm_phiMult_sub_one_le ht0 ht1 θ) (W_nonneg _ _)
    _ = θ ^ 2 / 8 := by rw [← Finset.sum_mul, sum_W_eq_one (by omega), one_mul]
    _ = Real.pi ^ 2 * (k : ℝ) ^ 2 / (2 * (m : ℝ) ^ 2) := by
      have hmne : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
      simp only [θ]; field_simp [hmne]; ring

private lemma norm_rotFourier_step_le (k : ℤ) {m : ℕ} (hm : 2 ≤ m) :
    ‖rotFourier k m - rotFourier k (m - 1)‖ ≤
      Real.pi ^ 2 * (k : ℝ) ^ 2 / (2 * (m : ℝ) ^ 2) := by
  have hharm : harmSum (m - 1) = harmSum (m - 2) + 1 / ((m - 1 : ℕ) : ℝ) := by
    have h1 : m - 1 = (m - 2) + 1 := by omega
    conv_lhs => rw [h1, harmSum_succ]
    rw [← h1]
  have hfac : rotFourier k m - rotFourier k (m - 1) =
      eChar (-(k : ℝ) * harmSum (m - 1)) *
        (fourierW k m - eChar ((k : ℝ) / ((m - 1 : ℕ) : ℝ)) * fourierW k (m - 1)) := by
    simp only [rotFourier, show m - 1 - 1 = m - 2 by omega, mul_sub, ← mul_assoc]
    congr 2
    rw [← eChar_add, hharm]
    congr 1; ring
  rw [hfac, norm_mul, norm_eChar, one_mul]
  exact norm_fourierW_step_le k hm

/-- Cauchy criterion for sequences with `O(1 / m^2)` increments. -/
private lemma cauchySeq_of_dist_succ_inv_sq {E : Type*} [SeminormedAddCommGroup E]
    {f : ℕ → E} {C : ℝ} (hC : 0 ≤ C)
    (hstep : ∀ m : ℕ, 2 ≤ m → dist (f (m + 1)) (f m) ≤ C / ((m + 1 : ℕ) : ℝ) ^ 2) :
    CauchySeq f := by
  have hrange : ∀ a d : ℕ, 2 ≤ a →
      dist (f (a + d)) (f a) ≤ C * (1 / (a : ℝ) - 1 / ((a + d : ℕ) : ℝ)) := by
    intro a d ha
    induction d with
    | zero => simp
    | succ d ih =>
      have hs := hstep (a + d) (by omega)
      have ha1 : (0 : ℝ) < ((a + d : ℕ) : ℝ) := by exact_mod_cast (show 0 < a + d by omega)
      have ha2 : (0 : ℝ) < ((a + d + 1 : ℕ) : ℝ) := by positivity
      have hinv : 1 / ((a + d + 1 : ℕ) : ℝ) ^ 2 ≤
          1 / ((a + d : ℕ) : ℝ) - 1 / ((a + d + 1 : ℕ) : ℝ) := by
        have hsub : 1 / ((a + d : ℕ) : ℝ) - 1 / ((a + d + 1 : ℕ) : ℝ) =
            1 / (((a + d : ℕ) : ℝ) * ((a + d + 1 : ℕ) : ℝ)) := by
          field_simp [ha1.ne', ha2.ne']; push_cast; ring
        rw [hsub]
        refine div_le_div_of_nonneg_left zero_le_one (mul_pos ha1 ha2) ?_
        have : ((a + d : ℕ) : ℝ) ≤ ((a + d + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega)
        nlinarith
      calc
        dist (f (a + (d + 1))) (f a)
            ≤ dist (f (a + d + 1)) (f (a + d)) + dist (f (a + d)) (f a) :=
          dist_triangle _ _ _
        _ ≤ C * (1 / ((a + d + 1 : ℕ) : ℝ) ^ 2) +
            C * (1 / (a : ℝ) - 1 / ((a + d : ℕ) : ℝ)) := by
          refine add_le_add ?_ ih
          simpa [div_eq_mul_inv] using hs
        _ ≤ C * (1 / ((a + d : ℕ) : ℝ) - 1 / ((a + d + 1 : ℕ) : ℝ)) +
            C * (1 / (a : ℝ) - 1 / ((a + d : ℕ) : ℝ)) :=
          add_le_add (mul_le_mul_of_nonneg_left hinv hC) le_rfl
        _ = C * (1 / (a : ℝ) - 1 / ((a + d + 1 : ℕ) : ℝ)) := by ring
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * (C + 1) / ε)
  refine ⟨max N 2, fun m hm n hn ↦ ?_⟩
  have hbound : ∀ k, max N 2 ≤ k → dist (f k) (f (max N 2)) ≤ C / ((max N 2 : ℕ) : ℝ) := by
    intro k hk
    have h := hrange (max N 2) (k - max N 2) (le_max_right _ _)
    rw [show max N 2 + (k - max N 2) = k by omega] at h
    have : 0 ≤ 1 / (k : ℝ) := by positivity
    calc
      dist (f k) (f (max N 2)) ≤ C * (1 / ((max N 2 : ℕ) : ℝ)) := by nlinarith
      _ = C / ((max N 2 : ℕ) : ℝ) := by ring
  have hMpos : (0 : ℝ) < ((max N 2 : ℕ) : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 2) (le_max_right N 2))
  have hlt : C / ((max N 2 : ℕ) : ℝ) < ε / 2 := by
    have hMN : 2 * (C + 1) / ε < ((max N 2 : ℕ) : ℝ) :=
      lt_of_lt_of_le hN (by exact_mod_cast le_max_left N 2)
    rw [div_lt_div_iff₀ hMpos (by norm_num)]
    have h1 := (div_lt_iff₀ hε).mp hMN
    linarith
  calc
    dist (f m) (f n) ≤ dist (f m) (f (max N 2)) + dist (f n) (f (max N 2)) :=
      dist_triangle_right _ _ _
    _ ≤ C / ((max N 2 : ℕ) : ℝ) + C / ((max N 2 : ℕ) : ℝ) :=
      add_le_add (hbound m hm) (hbound n hn)
    _ < ε / 2 + ε / 2 := add_lt_add hlt hlt
    _ = ε := add_halves ε

/-- Limiting `k`-th Fourier coefficient `cLim k = lim_{m → ∞} rotFourier k m`. -/
private lemma exists_rotFourier_limit (k : ℤ) :
    ∃ c : ℂ, Tendsto (rotFourier k) atTop (𝓝 c) := by
  have hcauchy : CauchySeq (rotFourier k) := by
    refine cauchySeq_of_dist_succ_inv_sq (C := Real.pi ^ 2 * (k : ℝ) ^ 2 / 2)
      (by positivity) fun m _ ↦ ?_
    rw [dist_eq_norm]
    simpa [Nat.add_sub_cancel, div_div, mul_comm (2 : ℝ)] using
      norm_rotFourier_step_le k (show 2 ≤ m + 1 by omega)
  exact cauchySeq_tendsto_of_complete hcauchy

private noncomputable def cLim (k : ℤ) : ℂ := (exists_rotFourier_limit k).choose

private lemma tendsto_rotFourier (k : ℤ) : Tendsto (rotFourier k) atTop (𝓝 (cLim k)) :=
  (exists_rotFourier_limit k).choose_spec

private lemma cLim_zero : cLim 0 = 1 := by
  have hev : ∀ᶠ m : ℕ in atTop, rotFourier 0 m = 1 := by
    filter_upwards [Filter.eventually_ge_atTop 1] with m hm
    simp only [rotFourier, fourierW, Int.cast_zero, neg_zero, zero_mul, eChar_zero, one_mul,
      zero_div, mul_one]
    exact_mod_cast sum_W_eq_one hm
  exact tendsto_nhds_unique (tendsto_rotFourier 0)
    (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))

private lemma cLim_neg (k : ℤ) : cLim (-k) = starRingEnd ℂ (cLim k) := by
  have hconj : ∀ m : ℕ, rotFourier (-k) m = starRingEnd ℂ (rotFourier k m) := by
    intro m
    simp only [rotFourier, fourierW, map_mul, map_sum, Complex.conj_ofReal, eChar_conj,
      Int.cast_neg, neg_neg, neg_mul, neg_div]
  have ht : Tendsto (fun m ↦ starRingEnd ℂ (rotFourier k m)) atTop
      (𝓝 (starRingEnd ℂ (cLim k))) :=
    (Complex.continuous_conj.continuousAt (x := cLim k)).tendsto.comp (tendsto_rotFourier k)
  exact tendsto_nhds_unique (tendsto_rotFourier (-k)) (ht.congr fun m ↦ (hconj m).symm)

/-- Explicit rational table `wTab m r = W m r` for `1 ≤ m ≤ 12` (verified against `W`). -/
private lemma W_twelve_values :
    W 12 0 = 5919 / 44800 ∧
    W 12 1 = 6763 / 49896 ∧
    W 12 2 = 4985753 / 39916800 ∧
    W 12 3 = 671959 / 6652800 ∧
    W 12 4 = 2801033 / 39916800 ∧
    W 12 5 = 446801 / 9979200 ∧
    W 12 6 = 263839 / 7983360 ∧
    W 12 7 = 726409 / 19958400 ∧
    W 12 8 = 509081 / 9979200 ∧
    W 12 9 = 157667 / 2217600 ∧
    W 12 10 = 260761 / 2851200 ∧
    W 12 11 = 432983 / 3991680 := by
  have step0 : ∀ m, 2 ≤ m → W m 0 = W (m - 1) (m - 2) := fun m hm ↦ W_zero hm
  have stepR : ∀ m r, 2 ≤ m → 1 ≤ r → r < m →
      W m r = (((m - 1 - r : ℕ) : ℝ) * W (m - 1) (r - 1) +
        ((r - 1 : ℕ) : ℝ) * W (m - 1) (r - 2)) / ((m - 1 : ℕ) : ℝ) :=
    fun m r hm hr1 hr2 ↦ W_pos_idx hm hr1 hr2
  have h1_0 : W 1 0 = 1 := W_one
  have h2_0 : W 2 0 = 1 := by rw [step0 2 (by omega)]; norm_num [h1_0]
  have h2_1 : W 2 1 = 0 := by rw [stepR 2 1 (by omega) (by omega) (by omega)]; norm_num [h1_0]
  have h3_0 : W 3 0 = 0 := by rw [step0 3 (by omega)]; norm_num [h2_1]
  have h3_1 : W 3 1 = 1 / 2 := by rw [stepR 3 1 (by omega) (by omega) (by omega)]; norm_num [h2_0]
  have h3_2 : W 3 2 = 1 / 2 := by
    rw [stepR 3 2 (by omega) (by omega) (by omega)]; norm_num [h2_0, h2_1]
  have h4 : W 4 0 = 1 / 2 ∧ W 4 1 = 0 ∧ W 4 2 = 1 / 6 ∧ W 4 3 = 1 / 3 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      first | (rw [step0 _ (by omega)]; norm_num [h3_0, h3_1, h3_2])
            | (rw [stepR _ _ (by omega) (by omega) (by omega)]; norm_num [h3_0, h3_1, h3_2])
  rcases h4 with ⟨h4_0, h4_1, h4_2, h4_3⟩
  have h5 : W 5 0 = 1 / 3 ∧ W 5 1 = 3 / 8 ∧ W 5 2 = 1 / 8 ∧ W 5 3 = 1 / 24 ∧ W 5 4 = 1 / 8 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      first | (rw [step0 5 (by omega)]; norm_num [h4_0, h4_1, h4_2, h4_3])
            | (rw [stepR _ _ (by omega) (by omega) (by omega)]; norm_num [h4_0, h4_1, h4_2, h4_3])
  rcases h5 with ⟨h5_0, h5_1, h5_2, h5_3, h5_4⟩
  have h6 : W 6 0 = 1 / 8 ∧ W 6 1 = 4 / 15 ∧ W 6 2 = 7 / 24 ∧ W 6 3 = 1 / 5 ∧
      W 6 4 = 1 / 12 ∧ W 6 5 = 1 / 30 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      first | (rw [step0 6 (by omega)]; norm_num [h5_0, h5_1, h5_2, h5_3, h5_4])
            | (rw [stepR 6 _ (by omega) (by omega) (by omega)]
               norm_num [h5_0, h5_1, h5_2, h5_3, h5_4])
  rcases h6 with ⟨h6_0, h6_1, h6_2, h6_3, h6_4, h6_5⟩
  have h7 : W 7 0 = 1 / 30 ∧ W 7 1 = 5 / 48 ∧ W 7 2 = 143 / 720 ∧ W 7 3 = 169 / 720 ∧
      W 7 4 = 17 / 80 ∧ W 7 5 = 53 / 360 ∧ W 7 6 = 5 / 72 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      first | (rw [step0 7 (by omega)]; norm_num [h6_0, h6_1, h6_2, h6_3, h6_4, h6_5])
            | (rw [stepR 7 _ (by omega) (by omega) (by omega)]
               norm_num [h6_0, h6_1, h6_2, h6_3, h6_4, h6_5])
  rcases h7 with ⟨h7_0, h7_1, h7_2, h7_3, h7_4, h7_5, h7_6⟩
  have h8 : W 8 0 = 5 / 72 ∧ W 8 1 = 1 / 35 ∧ W 8 2 = 19 / 240 ∧ W 8 3 = 361 / 2520 ∧
      W 8 4 = 13 / 70 ∧ W 8 5 = 491 / 2520 ∧ W 8 6 = 871 / 5040 ∧ W 8 7 = 53 / 420 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      first | (rw [step0 8 (by omega)]; norm_num [h7_0, h7_1, h7_2, h7_3, h7_4, h7_5, h7_6])
            | (rw [stepR 8 _ (by omega) (by omega) (by omega)]
               norm_num [h7_0, h7_1, h7_2, h7_3, h7_4, h7_5, h7_6])
  rcases h8 with ⟨h8_0, h8_1, h8_2, h8_3, h8_4, h8_5, h8_6, h8_7⟩
  have h9 : W 9 0 = 53 / 420 ∧ W 9 1 = 35 / 576 ∧ W 9 2 = 607 / 20160 ∧ W 9 3 = 761 / 13440 ∧
      W 9 4 = 817 / 8064 ∧ W 9 5 = 89 / 630 ∧ W 9 6 = 1661 / 10080 ∧ W 9 7 = 6763 / 40320 ∧
      W 9 8 = 871 / 5760 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      first | (rw [step0 9 (by omega)]; norm_num [h8_0, h8_1, h8_2, h8_3, h8_4, h8_5, h8_6, h8_7])
            | (rw [stepR 9 _ (by omega) (by omega) (by omega)]
               norm_num [h8_0, h8_1, h8_2, h8_3, h8_4, h8_5, h8_6, h8_7])
  rcases h9 with ⟨h9_0, h9_1, h9_2, h9_3, h9_4, h9_5, h9_6, h9_7, h9_8⟩
  have h10 : W 10 0 = 871 / 5760 ∧ W 10 1 = 106 / 945 ∧ W 10 2 = 11119 / 181440 ∧
      W 10 3 = 1523 / 45360 ∧ W 10 4 = 239 / 5760 ∧ W 10 5 = 199 / 2835 ∧
      W 10 6 = 5359 / 51840 ∧ W 10 7 = 5933 / 45360 ∧ W 10 8 = 1973 / 13440 ∧
      W 10 9 = 6763 / 45360 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      first
      | (rw [step0 10 (by omega)]
         norm_num [h9_0, h9_1, h9_2, h9_3, h9_4, h9_5, h9_6, h9_7, h9_8])
      | (rw [stepR 10 _ (by omega) (by omega) (by omega)]
         norm_num [h9_0, h9_1, h9_2, h9_3, h9_4, h9_5, h9_6, h9_7, h9_8])
  rcases h10 with ⟨h10_0, h10_1, h10_2, h10_3, h10_4, h10_5, h10_6, h10_7, h10_8, h10_9⟩
  have h11 : W 11 0 = 6763 / 45360 ∧ W 11 1 = 871 / 6400 ∧ W 11 2 = 25367 / 241920 ∧
      W 11 3 = 118537 / 1814400 ∧ W 11 4 = 3329 / 86400 ∧ W 11 5 = 124021 / 3628800 ∧
      W 11 6 = 177173 / 3628800 ∧ W 11 7 = 88457 / 1209600 ∧ W 11 8 = 119173 / 1209600 ∧
      W 11 9 = 432983 / 3628800 ∧ W 11 10 = 5919 / 44800 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      first
      | (rw [step0 11 (by omega)]
         norm_num [h10_0, h10_1, h10_2, h10_3, h10_4, h10_5, h10_6, h10_7, h10_8, h10_9])
      | (rw [stepR 11 _ (by omega) (by omega) (by omega)]
         norm_num [h10_0, h10_1, h10_2, h10_3, h10_4, h10_5, h10_6, h10_7, h10_8, h10_9])
  rcases h11 with ⟨h11_0, h11_1, h11_2, h11_3, h11_4, h11_5, h11_6, h11_7, h11_8, h11_9, h11_10⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    first
    | (rw [step0 12 (by omega)]
       norm_num [h11_0, h11_1, h11_2, h11_3, h11_4, h11_5, h11_6, h11_7, h11_8,
         h11_9, h11_10])
    | (rw [stepR 12 _ (by omega) (by omega) (by omega)]
       norm_num [h11_0, h11_1, h11_2, h11_3, h11_4, h11_5, h11_6, h11_7, h11_8,
         h11_9, h11_10])

private lemma norm_fourierW_one_twelve : (302 : ℝ) / 1000 ≤ ‖fourierW 1 12‖ := by
  obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11⟩ := W_twelve_values
  have hre_e : ∀ r : ℕ, (eChar ((1 : ℝ) * (r : ℝ) / 12)).re = Real.cos ((r : ℝ) * Real.pi / 6) := by
    intro r
    have : eChar ((1 : ℝ) * (r : ℝ) / 12) =
        Complex.exp ((((r : ℝ) * Real.pi / 6 : ℝ) : ℂ) * Complex.I) := by
      simp only [eChar]; push_cast; ring_nf
    rw [this, Complex.exp_ofReal_mul_I_re]
  have him_e : ∀ r : ℕ, (eChar ((1 : ℝ) * (r : ℝ) / 12)).im = Real.sin ((r : ℝ) * Real.pi / 6) := by
    intro r
    have : eChar ((1 : ℝ) * (r : ℝ) / 12) =
        Complex.exp ((((r : ℝ) * Real.pi / 6 : ℝ) : ℂ) * Complex.I) := by
      simp only [eChar]; push_cast; ring_nf
    rw [this, Complex.exp_ofReal_mul_I_im]
  have hc : ∀ r : ℕ, ((W 12 r : ℂ) * eChar ((1 : ℝ) * (r : ℝ) / 12)).re =
      W 12 r * Real.cos ((r : ℝ) * Real.pi / 6) := by
    intro r; rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hre_e]
  have hs : ∀ r : ℕ, ((W 12 r : ℂ) * eChar ((1 : ℝ) * (r : ℝ) / 12)).im =
      W 12 r * Real.sin ((r : ℝ) * Real.pi / 6) := by
    intro r; rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, him_e]
  have cos_vals :
      Real.cos (0 * Real.pi / 6) = 1 ∧
      Real.cos (1 * Real.pi / 6) = Real.sqrt 3 / 2 ∧
      Real.cos (2 * Real.pi / 6) = 1 / 2 ∧
      Real.cos (3 * Real.pi / 6) = 0 ∧
      Real.cos (4 * Real.pi / 6) = -(1 / 2) ∧
      Real.cos (5 * Real.pi / 6) = -(Real.sqrt 3 / 2) ∧
      Real.cos (6 * Real.pi / 6) = -1 ∧
      Real.cos (7 * Real.pi / 6) = -(Real.sqrt 3 / 2) ∧
      Real.cos (8 * Real.pi / 6) = -(1 / 2) ∧
      Real.cos (9 * Real.pi / 6) = 0 ∧
      Real.cos (10 * Real.pi / 6) = 1 / 2 ∧
      Real.cos (11 * Real.pi / 6) = Real.sqrt 3 / 2 := by
    refine ⟨by simp, by simp [Real.cos_pi_div_six],
      by rw [show 2 * Real.pi / 6 = Real.pi / 3 by ring, Real.cos_pi_div_three],
      by rw [show 3 * Real.pi / 6 = Real.pi / 2 by ring, Real.cos_pi_div_two],
      by rw [show 4 * Real.pi / 6 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
           Real.cos_pi_div_three],
      by rw [show 5 * Real.pi / 6 = Real.pi - Real.pi / 6 by ring, Real.cos_pi_sub,
           Real.cos_pi_div_six],
      by rw [show 6 * Real.pi / 6 = Real.pi by ring, Real.cos_pi],
      by rw [show 7 * Real.pi / 6 = Real.pi / 6 + Real.pi by ring, Real.cos_add_pi,
           Real.cos_pi_div_six],
      by rw [show 8 * Real.pi / 6 = Real.pi / 3 + Real.pi by ring, Real.cos_add_pi,
           Real.cos_pi_div_three],
      by rw [show 9 * Real.pi / 6 = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi,
           Real.cos_pi_div_two, neg_zero],
      by rw [show 10 * Real.pi / 6 = 2 * Real.pi - Real.pi / 3 by ring,
           Real.cos_two_pi_sub, Real.cos_pi_div_three],
      by rw [show 11 * Real.pi / 6 = 2 * Real.pi - Real.pi / 6 by ring,
           Real.cos_two_pi_sub, Real.cos_pi_div_six]⟩
  have sin_vals :
      Real.sin (0 * Real.pi / 6) = 0 ∧
      Real.sin (1 * Real.pi / 6) = 1 / 2 ∧
      Real.sin (2 * Real.pi / 6) = Real.sqrt 3 / 2 ∧
      Real.sin (3 * Real.pi / 6) = 1 ∧
      Real.sin (4 * Real.pi / 6) = Real.sqrt 3 / 2 ∧
      Real.sin (5 * Real.pi / 6) = 1 / 2 ∧
      Real.sin (6 * Real.pi / 6) = 0 ∧
      Real.sin (7 * Real.pi / 6) = -(1 / 2) ∧
      Real.sin (8 * Real.pi / 6) = -(Real.sqrt 3 / 2) ∧
      Real.sin (9 * Real.pi / 6) = -1 ∧
      Real.sin (10 * Real.pi / 6) = -(Real.sqrt 3 / 2) ∧
      Real.sin (11 * Real.pi / 6) = -(1 / 2) := by
    refine ⟨by simp, by simp [Real.sin_pi_div_six],
      by rw [show 2 * Real.pi / 6 = Real.pi / 3 by ring, Real.sin_pi_div_three],
      by rw [show 3 * Real.pi / 6 = Real.pi / 2 by ring, Real.sin_pi_div_two],
      by rw [show 4 * Real.pi / 6 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
           Real.sin_pi_div_three],
      by rw [show 5 * Real.pi / 6 = Real.pi - Real.pi / 6 by ring, Real.sin_pi_sub,
           Real.sin_pi_div_six],
      by rw [show 6 * Real.pi / 6 = Real.pi by ring, Real.sin_pi],
      by rw [show 7 * Real.pi / 6 = Real.pi / 6 + Real.pi by ring, Real.sin_add_pi,
           Real.sin_pi_div_six],
      by rw [show 8 * Real.pi / 6 = Real.pi / 3 + Real.pi by ring, Real.sin_add_pi,
           Real.sin_pi_div_three],
      by rw [show 9 * Real.pi / 6 = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi,
           Real.sin_pi_div_two],
      by rw [show 10 * Real.pi / 6 = -(Real.pi / 3) + 2 * Real.pi by ring,
           Real.sin_add_two_pi, Real.sin_neg, Real.sin_pi_div_three],
      by rw [show 11 * Real.pi / 6 = -(Real.pi / 6) + 2 * Real.pi by ring,
           Real.sin_add_two_pi, Real.sin_neg, Real.sin_pi_div_six]⟩
  have hre : (fourierW 1 12).re = 5854159 / 39916800 + (12311 / 151200) * Real.sqrt 3 := by
    rcases cos_vals with ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11⟩
    have hsum : (fourierW 1 12).re =
        ∑ r ∈ Finset.range 12, ((W 12 r : ℂ) * eChar ((1 : ℝ) * (r : ℝ) / 12)).re := by
      simp [fourierW]
    rw [hsum]
    simp only [hc, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    rw [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11]
    norm_num only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
    rw [show (0 : ℝ) * Real.pi / 6 = 0 * Real.pi / 6 from rfl, c0, c1, c2, c3, c4,
      c5, c6, c7, c8, c9, c10, c11]
    ring
  have him : (fourierW 1 12).im = 316871 / 6652800 + (7291 / 277200) * Real.sqrt 3 := by
    rcases sin_vals with ⟨s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11⟩
    have hsum : (fourierW 1 12).im =
        ∑ r ∈ Finset.range 12, ((W 12 r : ℂ) * eChar ((1 : ℝ) * (r : ℝ) / 12)).im := by
      simp [fourierW]
    rw [hsum]
    simp only [hs, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    rw [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11]
    norm_num only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
    rw [show (0 : ℝ) * Real.pi / 6 = 0 * Real.pi / 6 from rfl, s0, s1, s2, s3, s4,
      s5, s6, s7, s8, s9, s10, s11]
    ring
  have hs3 : (1732 : ℝ) / 1000 ≤ Real.sqrt 3 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hre_lb : (2876 : ℝ) / 10000 ≤ (fourierW 1 12).re := by rw [hre]; linarith
  have him_lb : (931 : ℝ) / 10000 ≤ (fourierW 1 12).im := by rw [him]; linarith
  have hsq : ((302 : ℝ) / 1000) ^ 2 ≤ ‖fourierW 1 12‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    nlinarith
  exact le_of_sq_le_sq hsq (norm_nonneg _)

/-- Strict positivity of the fundamental log-periodic Fourier coefficient: `‖cLim 1‖ ≥ 1 / 50`. -/
private lemma norm_cLim_one_ge : (1 : ℝ) / 50 ≤ ‖cLim 1‖ := by
  have hpi : Real.pi < 3.1445 := by
    by_contra hge
    have hge' : (3.1445 : ℝ) ≤ Real.pi := le_of_not_gt hge
    have hx_pos : (0 : ℝ) < Real.pi / 6 := by linarith [Real.pi_pos]
    have hx_le : Real.pi / 6 ≤ 1 := by linarith [Real.pi_le_four]
    have hcos_lb : ∀ t : ℝ, 0 ≤ t → 1 - t ^ 2 / 2 ≤ Real.cos t := by
      intro t ht
      have hftc : ∫ u in (0 : ℝ)..t, (u - Real.sin u) =
          Real.cos t - (1 - t ^ 2 / 2) := by
        have hd : ∀ u ∈ Set.uIcc (0 : ℝ) t,
            HasDerivAt (fun x : ℝ ↦ Real.cos x - (1 - x ^ 2 / 2)) (u - Real.sin u) u := by
          intro u _
          have hp : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) u u :=
            ((hasDerivAt_pow 2 u).div_const (2 : ℝ)).congr_deriv (by norm_num)
          exact (Real.hasDerivAt_cos u).sub (hp.const_sub 1) |>.congr_deriv (by ring)
        have hci : Continuous (fun u : ℝ ↦ u - Real.sin u) := by fun_prop
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hci.intervalIntegrable 0 t)]
        simp
      have hnn : 0 ≤ ∫ u in (0 : ℝ)..t, (u - Real.sin u) := by
        refine intervalIntegral.integral_nonneg ht fun u hu ↦ ?_
        have hs : |Real.sin u| ≤ |u| := Real.abs_sin_le_abs
        rw [abs_of_nonneg hu.1] at hs
        linarith [(abs_le.mp hs).2]
      linarith
    have hcube : Real.pi / 6 - (Real.pi / 6) ^ 3 / 6 ≤ Real.sin (Real.pi / 6) := by
      set t : ℝ := Real.pi / 6
      have hftc : ∫ u in (0 : ℝ)..t, (Real.cos u - (1 - u ^ 2 / 2)) =
          Real.sin t - (t - t ^ 3 / 6) := by
        have hd : ∀ u ∈ Set.uIcc (0 : ℝ) t,
            HasDerivAt (fun x : ℝ ↦ Real.sin x - (x - x ^ 3 / 6))
              (Real.cos u - (1 - u ^ 2 / 2)) u := by
          intro u _
          have hp : HasDerivAt (fun x : ℝ ↦ x ^ 3 / 6) (u ^ 2 / 2) u :=
            ((hasDerivAt_pow 3 u).div_const (6 : ℝ)).congr_deriv (by norm_num; ring)
          exact ((Real.hasDerivAt_sin u).sub ((hasDerivAt_id u).sub hp)).congr_deriv (by ring)
        have hci : Continuous (fun u : ℝ ↦ Real.cos u - (1 - u ^ 2 / 2)) := by fun_prop
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hci.intervalIntegrable 0 t)]
        simp
      have hnn : 0 ≤ ∫ u in (0 : ℝ)..t, (Real.cos u - (1 - u ^ 2 / 2)) :=
        intervalIntegral.integral_nonneg hx_pos.le fun u hu ↦ sub_nonneg.mpr (hcos_lb u hu.1)
      linarith
    rw [Real.sin_pi_div_six] at hcube
    set y : ℝ := Real.pi / 6
    have hy_lo : (3.1445 : ℝ) / 6 ≤ y := by simp only [y]; linarith
    have hy_hi : y ≤ 1 := hx_le
    have hmono : (3.1445 : ℝ) / 6 - ((3.1445 : ℝ) / 6) ^ 3 / 6 ≤ y - y ^ 3 / 6 := by
      have hfac : (y - y ^ 3 / 6) - ((3.1445 : ℝ) / 6 - ((3.1445 : ℝ) / 6) ^ 3 / 6) =
          (y - (3.1445 : ℝ) / 6) *
            (1 - (y ^ 2 + y * ((3.1445 : ℝ) / 6) + ((3.1445 : ℝ) / 6) ^ 2) / 6) := by ring
      have h2 : y ^ 2 + y * ((3.1445 : ℝ) / 6) + ((3.1445 : ℝ) / 6) ^ 2 ≤ 3 := by nlinarith
      nlinarith [mul_nonneg (show 0 ≤ y - (3.1445 : ℝ) / 6 by linarith)
        (show 0 ≤ 1 - (y ^ 2 + y * ((3.1445 : ℝ) / 6) + ((3.1445 : ℝ) / 6) ^ 2) / 6 by linarith)]
    linarith [show (1 / 2 : ℝ) < (3.1445 : ℝ) / 6 - ((3.1445 : ℝ) / 6) ^ 3 / 6 by norm_num]
  have hpi0 : 0 < Real.pi := Real.pi_pos
  have hpi2 : Real.pi ^ 2 / 4 ≤ 5 / 2 := by nlinarith
  have hpi3 : Real.pi ^ 3 / 6 ≤ 26 / 5 := by nlinarith [sq_nonneg Real.pi]
  have hstep : ∀ m : ℕ, 13 ≤ m →
      ‖fourierW 1 m‖ ≥
        (1 - (5 / 2 : ℝ) / (m : ℝ) ^ 2) * ‖fourierW 1 (m - 1)‖ -
          (5 / 2 : ℝ) / (m : ℝ) ^ 2 - (26 / 5 : ℝ) / (m : ℝ) ^ 3 := by
    intro m hm
    set θ : ℝ := 2 * Real.pi / (m : ℝ)
    have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    have hθ0 : 0 ≤ θ := by positivity
    set c : ℝ := 1 - θ ^ 2 / 16
    have hc_eq : θ ^ 2 / 16 = Real.pi ^ 2 / (4 * (m : ℝ) ^ 2) := by
      simp only [θ]; field_simp [hmpos.ne']; ring
    have hc3_eq : θ ^ 3 / 48 = Real.pi ^ 3 / (6 * (m : ℝ) ^ 3) := by
      simp only [θ]; field_simp [hmpos.ne']; ring
    have hc_pos : 0 ≤ c := by
      simp only [c, hc_eq]
      have : Real.pi ^ 2 / (4 * (m : ℝ) ^ 2) ≤ (5 / 2) / (m : ℝ) ^ 2 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [sq_nonneg (m : ℝ)]
      have hm13 : (13 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have : (5 / 2 : ℝ) / (m : ℝ) ^ 2 ≤ 1 := by
        rw [div_le_one (by positivity)]; nlinarith
      linarith
    have hdiff : fourierW 1 m -
        eChar ((1 : ℝ) / ((m - 1 : ℕ) : ℝ)) * ((c : ℂ) * fourierW 1 (m - 1)) =
        eChar ((1 : ℝ) / ((m - 1 : ℕ) : ℝ)) *
          ∑ u ∈ Finset.range (m - 1),
            (W (m - 1) u : ℂ) * eChar ((1 : ℝ) * (u : ℝ) / ((m - 1 : ℕ) : ℝ)) *
              (phiMult (((u + 1 : ℕ) : ℝ) / ((m - 1 : ℕ) : ℝ)) θ - (c : ℂ)) := by
      have hid := fourierW_step_identity 1 (show 2 ≤ m by omega)
      simp only [Int.cast_one] at hid
      rw [hid, fourierW, ← mul_sub, Finset.mul_sum, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      simp only [Int.cast_one, mul_one, θ]; ring
    have herr : ‖fourierW 1 m -
        eChar ((1 : ℝ) / ((m - 1 : ℕ) : ℝ)) * ((c : ℂ) * fourierW 1 (m - 1))‖ ≤
        θ ^ 2 / 16 + θ ^ 3 / 48 := by
      rw [hdiff, norm_mul, norm_eChar, one_mul]
      calc
        ‖∑ u ∈ Finset.range (m - 1), _‖
            ≤ ∑ u ∈ Finset.range (m - 1), W (m - 1) u * (θ ^ 2 / 16 + θ ^ 3 / 48) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun u hu ↦ ?_)
          rw [Finset.mem_range] at hu
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (W_nonneg _ _),
            norm_eChar, mul_one]
          have hq : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < m - 1 by omega)
          have ht0 : 0 ≤ ((u + 1 : ℕ) : ℝ) / ((m - 1 : ℕ) : ℝ) := by positivity
          have ht1 : ((u + 1 : ℕ) : ℝ) / ((m - 1 : ℕ) : ℝ) ≤ 1 :=
            (div_le_one hq).mpr (by exact_mod_cast (show u + 1 ≤ m - 1 by omega))
          exact mul_le_mul_of_nonneg_left (norm_phiMult_centered_le ht0 ht1 hθ0) (W_nonneg _ _)
        _ = θ ^ 2 / 16 + θ ^ 3 / 48 := by
          rw [← Finset.sum_mul, sum_W_eq_one (by omega), one_mul]
    have hmain_norm : ‖eChar ((1 : ℝ) / ((m - 1 : ℕ) : ℝ)) * ((c : ℂ) * fourierW 1 (m - 1))‖ =
        c * ‖fourierW 1 (m - 1)‖ := by
      rw [norm_mul, norm_mul, norm_eChar, one_mul, Complex.norm_real, Real.norm_of_nonneg hc_pos]
    have htri : c * ‖fourierW 1 (m - 1)‖ ≤ ‖fourierW 1 m‖ + (θ ^ 2 / 16 + θ ^ 3 / 48) := by
      set A := fourierW 1 m
      set B := eChar ((1 : ℝ) / ((m - 1 : ℕ) : ℝ)) * ((c : ℂ) * fourierW 1 (m - 1))
      have : ‖B‖ ≤ ‖A‖ + ‖A - B‖ := by
        calc
          ‖B‖ = ‖A - (A - B)‖ := by ring_nf
          _ ≤ ‖A‖ + ‖A - B‖ := norm_sub_le _ _
      linarith
    have ha : θ ^ 2 / 16 ≤ (5 / 2 : ℝ) / (m : ℝ) ^ 2 := by
      rw [hc_eq, show Real.pi ^ 2 / (4 * (m : ℝ) ^ 2) = (Real.pi ^ 2 / 4) / (m : ℝ) ^ 2 by ring]
      exact div_le_div_of_nonneg_right hpi2 (sq_nonneg _)
    have hb : θ ^ 3 / 48 ≤ (26 / 5 : ℝ) / (m : ℝ) ^ 3 := by
      rw [hc3_eq, show Real.pi ^ 3 / (6 * (m : ℝ) ^ 3) = (Real.pi ^ 3 / 6) / (m : ℝ) ^ 3 by ring]
      exact div_le_div_of_nonneg_right hpi3 (by positivity)
    have hca : (1 - (5 / 2 : ℝ) / (m : ℝ) ^ 2) * ‖fourierW 1 (m - 1)‖ ≤
        c * ‖fourierW 1 (m - 1)‖ :=
      mul_le_mul_of_nonneg_right (by simp only [c]; linarith) (norm_nonneg _)
    linarith
  have hind : ∀ k : ℕ,
      (1 : ℝ) / 50 + 32 / (10 * ((k + 12 : ℕ) : ℝ) - 5) ≤ ‖fourierW 1 (k + 12)‖ := by
    intro k
    induction k with
    | zero =>
      refine le_trans ?_ norm_fourierW_one_twelve
      norm_num
    | succ k ih =>
      set m : ℕ := k + 1 + 12
      have hm13 : 13 ≤ m := by omega
      have hs := hstep m hm13
      rw [show m - 1 = k + 12 by omega] at hs
      set x : ℝ := (m : ℝ)
      have hx13 : (13 : ℝ) ≤ x := Nat.cast_le.mpr hm13
      have hxm1 : ((k + 12 : ℕ) : ℝ) = x - 1 := by
        simp only [x, m]; push_cast; ring
      rw [hxm1] at ih
      have h1ma : 0 ≤ 1 - (5 / 2 : ℝ) / x ^ 2 := by
        have : (5 / 2 : ℝ) / x ^ 2 ≤ 1 := (div_le_one (by positivity)).mpr (by nlinarith)
        linarith
      have hmono := mul_le_mul_of_nonneg_left ih h1ma
      have halg : (1 : ℝ) / 50 + 32 / (10 * x - 5) ≤
          (1 - (5 / 2 : ℝ) / x ^ 2) * ((1 : ℝ) / 50 + 32 / (10 * (x - 1) - 5)) -
            (5 / 2 : ℝ) / x ^ 2 - (26 / 5 : ℝ) / x ^ 3 := by
        have hd1 : 0 < 2 * x - 1 := by linarith
        have hd2 : 0 < 2 * x - 3 := by linarith
        have hx3 : 0 < x ^ 3 := by positivity
        suffices h : 0 ≤ ((1 - (5 / 2 : ℝ) / x ^ 2) * ((1 : ℝ) / 50 + 32 / (10 * (x - 1) - 5)) -
            (5 / 2 : ℝ) / x ^ 2 - (26 / 5 : ℝ) / x ^ 3 -
            ((1 : ℝ) / 50 + 32 / (10 * x - 5))) * (100 * x ^ 3 * (2 * x - 1) * (2 * x - 3)) by
          have hpos : 0 < 100 * x ^ 3 * (2 * x - 1) * (2 * x - 3) := by positivity
          exact sub_nonneg.mp (nonneg_of_mul_nonneg_left h hpos)
        have h10a : 10 * x - 5 = 5 * (2 * x - 1) := by ring
        have h10b : 10 * (x - 1) - 5 = 5 * (2 * x - 3) := by ring
        rw [h10a, h10b]
        have hpoly : ((1 - (5 / 2 : ℝ) / x ^ 2) * ((1 : ℝ) / 50 + 32 / (5 * (2 * x - 3))) -
            (5 / 2 : ℝ) / x ^ 2 - (26 / 5 : ℝ) / x ^ 3 -
            ((1 : ℝ) / 50 + 32 / (5 * (2 * x - 1)))) *
            (100 * x ^ 3 * (2 * x - 1) * (2 * x - 3)) =
            260 * (x - 13) ^ 3 + 6900 * (x - 13) ^ 2 + 52575 * (x - 13) + 87035 := by
          have hx0 : x ≠ 0 := by linarith
          have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx0
          have hx3' : x ^ 3 ≠ 0 := pow_ne_zero 3 hx0
          have hd1' : 5 * (2 * x - 1) ≠ 0 := by linarith
          have hd2' : 5 * (2 * x - 3) ≠ 0 := by linarith
          have t1 : (5 / 2 : ℝ) / x ^ 2 * (100 * x ^ 3 * (2 * x - 1) * (2 * x - 3)) =
              250 * x * (2 * x - 1) * (2 * x - 3) := by field_simp [hx0]; ring
          have t2 : (32 : ℝ) / (5 * (2 * x - 3)) * (100 * x ^ 3 * (2 * x - 1) * (2 * x - 3)) =
              640 * x ^ 3 * (2 * x - 1) := by field_simp [hd2']; ring
          have t3 : (5 / 2 : ℝ) / x ^ 2 * ((32 : ℝ) / (5 * (2 * x - 3))) *
              (100 * x ^ 3 * (2 * x - 1) * (2 * x - 3)) =
              1600 * x * (2 * x - 1) := by field_simp [hx0, hd2']; ring
          have t4 : (26 / 5 : ℝ) / x ^ 3 * (100 * x ^ 3 * (2 * x - 1) * (2 * x - 3)) =
              520 * (2 * x - 1) * (2 * x - 3) := by field_simp [hx0]; ring
          have t5 : (32 : ℝ) / (5 * (2 * x - 1)) * (100 * x ^ 3 * (2 * x - 1) * (2 * x - 3)) =
              640 * x ^ 3 * (2 * x - 3) := by field_simp [hd1']; ring
          linear_combination -(1 / 50 : ℝ) * t1 + t2 - t3 - t1 - t4 - t5
        rw [hpoly]
        have hy : 0 ≤ x - 13 := by linarith
        positivity
      linarith
  have hev : ∀ᶠ m : ℕ in atTop, (1 : ℝ) / 50 ≤ ‖rotFourier 1 m‖ := by
    filter_upwards [Filter.eventually_ge_atTop 12] with m hm
    rw [rotFourier, norm_mul, norm_eChar, one_mul]
    have h := hind (m - 12)
    rw [show m - 12 + 12 = m by omega] at h
    have : (0 : ℝ) < 32 / (10 * (m : ℝ) - 5) := by
      apply div_pos (by norm_num)
      have : (12 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith
    linarith
  exact ge_of_tendsto ((tendsto_rotFourier 1).norm) hev

/-- Existence of Euler-Mascheroni constant `γ = lim_{n → ∞} (harmSum (n - 1) - log n)`. -/
private lemma exists_euler_gamma :
    ∃ γ : ℝ, Tendsto (fun n : ℕ ↦ harmSum (n - 1) - Real.log (n : ℝ)) atTop (𝓝 γ) := by
  let u : ℕ → ℝ := fun n ↦ harmSum (n - 1) - Real.log (n : ℝ)
  have hcauchy : CauchySeq u := by
    refine cauchySeq_of_dist_succ_inv_sq (C := 4) (by norm_num) fun m hm ↦ ?_
    have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    have hm1pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hdiff : u (m + 1) - u m =
        1 / (m : ℝ) - (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ)) := by
      simp only [u, Nat.add_sub_cancel]
      have hh : harmSum m = harmSum (m - 1) + 1 / (m : ℝ) := by
        conv_lhs => rw [show m = (m - 1) + 1 by omega, harmSum_succ]
        rw [show m - 1 + 1 = m by omega]
      rw [hh]; ring
    have hlog : Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) =
        Real.log (1 + 1 / (m : ℝ)) := by
      rw [← Real.log_div hm1pos.ne' hmpos.ne']
      congr 1; push_cast; field_simp [hmpos.ne']
    have hup : Real.log (1 + 1 / (m : ℝ)) ≤ 1 / (m : ℝ) := by
      linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + 1 / (m : ℝ) by positivity)]
    have hlo : 1 / ((m + 1 : ℕ) : ℝ) ≤ Real.log (1 + 1 / (m : ℝ)) := by
      have h1 : (1 + 1 / (m : ℝ))⁻¹ = (m : ℝ) / ((m + 1 : ℕ) : ℝ) := by
        push_cast; field_simp [hmpos.ne', hm1pos.ne']
      have h2 := Real.log_le_sub_one_of_pos (show 0 < (m : ℝ) / ((m + 1 : ℕ) : ℝ) by positivity)
      rw [← h1, Real.log_inv] at h2
      have h3 : 1 - (m : ℝ) / ((m + 1 : ℕ) : ℝ) = 1 / ((m + 1 : ℕ) : ℝ) := by
        push_cast; field_simp [hm1pos.ne']; ring
      linarith
    rw [Real.dist_eq, hdiff, hlog, abs_of_nonneg (by linarith)]
    have hsub : 1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) =
        1 / ((m : ℝ) * ((m + 1 : ℕ) : ℝ)) := by
      field_simp [hmpos.ne', hm1pos.ne']; push_cast; ring
    have h4 : 1 / ((m : ℝ) * ((m + 1 : ℕ) : ℝ)) ≤ 4 / ((m + 1 : ℕ) : ℝ) ^ 2 := by
      rw [div_le_div_iff₀ (mul_pos hmpos hm1pos) (by positivity)]
      have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
      nlinarith
    calc
      1 / (m : ℝ) - Real.log (1 + 1 / (m : ℝ))
          ≤ 1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) := by linarith
      _ = 1 / ((m : ℝ) * ((m + 1 : ℕ) : ℝ)) := hsub
      _ ≤ 4 / ((m + 1 : ℕ) : ℝ) ^ 2 := h4
  exact cauchySeq_tendsto_of_complete hcauchy

/-! ## Section 4: Discrete Fejer approximation and uniform log-periodic continuum limit -/

/-- Complex Fejer kernel `fejerC N u = ∑_{k=-N}^N (1 - |k|/(N+1)) eChar (k * u)`. -/
private noncomputable def fejerC (N : ℕ) (u : ℝ) : ℂ :=
  ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
    (((1 - (|k| : ℝ) / ((N + 1 : ℕ) : ℝ) : ℝ) : ℂ)) * eChar ((k : ℝ) * u)

/-- Real Fejer kernel `fejerR N u = (fejerC N u).re`. -/
private noncomputable def fejerR (N : ℕ) (u : ℝ) : ℝ := (fejerC N u).re

private lemma fejerC_eq_norm_sq (N : ℕ) (u : ℝ) :
    (((N + 1 : ℕ) : ℝ) : ℂ) * fejerC N u =
      ((‖∑ j ∈ Finset.range (N + 1), eChar ((j : ℝ) * u)‖ ^ 2 : ℝ) : ℂ) := by
  have hsq : ((‖∑ j ∈ Finset.range (N + 1), eChar ((j : ℝ) * u)‖ ^ 2 : ℝ) : ℂ) =
      ∑ a ∈ Finset.range (N + 1), ∑ b ∈ Finset.range (N + 1),
        eChar ((((a : ℤ) - (b : ℤ) : ℤ) : ℝ) * u) := by
    have hnc : ((‖∑ j ∈ Finset.range (N + 1), eChar ((j : ℝ) * u)‖ ^ 2 : ℝ) : ℂ) =
        (∑ j ∈ Finset.range (N + 1), eChar ((j : ℝ) * u)) *
          starRingEnd ℂ (∑ j ∈ Finset.range (N + 1), eChar ((j : ℝ) * u)) := by
      rw [Complex.mul_conj, Complex.sq_norm]
    rw [hnc, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [eChar_conj, ← eChar_add]
    congr 1; push_cast; ring
  rw [hsq, fejerC, Finset.mul_sum]
  have hfiber : ∀ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      ((Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter
        fun p : ℕ × ℕ ↦ (p.1 : ℤ) - (p.2 : ℤ) = k).card = N + 1 - k.natAbs := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    by_cases hk0 : 0 ≤ k
    · have hbij : ((Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter
          fun p : ℕ × ℕ ↦ (p.1 : ℤ) - (p.2 : ℤ) = k) =
          (Finset.range (N + 1 - k.natAbs)).image fun b ↦ (b + k.natAbs, b) := by
        ext ⟨a, b⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_image,
          Prod.mk.injEq]
        have hkn : (k.natAbs : ℤ) = k := Int.natAbs_of_nonneg hk0
        constructor
        · rintro ⟨⟨ha, hb⟩, hab⟩; refine ⟨b, by omega, by omega, rfl⟩
        · rintro ⟨b', hb', rfl, rfl⟩; refine ⟨⟨by omega, by omega⟩, by omega⟩
      rw [hbij, Finset.card_image_of_injective _ (fun x y h ↦ (Prod.mk.inj h).2),
        Finset.card_range]
    · have hbij : ((Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter
          fun p : ℕ × ℕ ↦ (p.1 : ℤ) - (p.2 : ℤ) = k) =
          (Finset.range (N + 1 - k.natAbs)).image fun a ↦ (a, a + k.natAbs) := by
        ext ⟨a, b⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_image,
          Prod.mk.injEq]
        have hkn : (k.natAbs : ℤ) = -k := Int.ofNat_natAbs_of_nonpos (by omega)
        constructor
        · rintro ⟨⟨ha, hb⟩, hab⟩; refine ⟨a, by omega, rfl, by omega⟩
        · rintro ⟨a', ha', rfl, rfl⟩; refine ⟨⟨by omega, by omega⟩, by omega⟩
      rw [hbij, Finset.card_image_of_injective _ (fun x y h ↦ (Prod.mk.inj h).1),
        Finset.card_range]
  rw [← Finset.sum_product']
  have hmaps : ∀ p ∈ Finset.range (N + 1) ×ˢ Finset.range (N + 1),
      (p.1 : ℤ) - (p.2 : ℤ) ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
    rintro ⟨a, b⟩ hp
    simp only [Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at hp ⊢
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hconst : ∑ p ∈ (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter
      (fun p : ℕ × ℕ ↦ (p.1 : ℤ) - (p.2 : ℤ) = k),
      eChar ((((p.1 : ℤ) - (p.2 : ℤ) : ℤ) : ℝ) * u) =
      (((N + 1 - k.natAbs : ℕ) : ℝ) : ℂ) * eChar ((k : ℝ) * u) := by
    calc
      _ = ∑ _p ∈ (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter
            (fun p : ℕ × ℕ ↦ (p.1 : ℤ) - (p.2 : ℤ) = k), eChar ((k : ℝ) * u) := by
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        rw [(Finset.mem_filter.mp hp).2]
      _ = _ := by rw [Finset.sum_const, hfiber k hk, nsmul_eq_mul, Complex.ofReal_natCast]
  rw [hconst, ← mul_assoc]
  congr 1
  rw [Finset.mem_Icc] at hk
  have hNpos : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have habs : (|k| : ℝ) = (k.natAbs : ℝ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have hle : k.natAbs ≤ N + 1 := by omega
  rw [← Complex.ofReal_mul]
  congr 1
  rw [habs, Nat.cast_sub hle]
  field_simp [hNpos]

private lemma fejerR_eq_norm_sq (N : ℕ) (u : ℝ) :
    fejerR N u = ‖∑ j ∈ Finset.range (N + 1), eChar ((j : ℝ) * u)‖ ^ 2 / ((N + 1 : ℕ) : ℝ) := by
  have h := congr_arg Complex.re (fejerC_eq_norm_sq N u)
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at h
  have hN : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
  unfold fejerR
  rw [eq_div_iff hN.ne', mul_comm]
  exact h

private lemma fejerR_nonneg (N : ℕ) (u : ℝ) : 0 ≤ fejerR N u := by
  rw [fejerR_eq_norm_sq]; positivity

private lemma fejerR_periodic (N : ℕ) (u : ℝ) (k : ℤ) :
    fejerR N (u + (k : ℝ)) = fejerR N u := by
  simp only [fejerR, fejerC]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  rw [mul_add, ← Int.cast_mul, eChar_add_int]

private lemma fejerR_tail_le (N : ℕ) {u : ℝ} (hu0 : 0 < |u|) (hu1 : |u| ≤ 1 / 2) :
    fejerR N u ≤ 1 / (4 * ((N + 1 : ℕ) : ℝ) * u ^ 2) := by
  have hne : eChar u ≠ 1 := eChar_ne_one_of_mem hu0 (by linarith)
  have hgeom : (∑ j ∈ Finset.range (N + 1), eChar ((j : ℝ) * u)) * (eChar u - 1) =
      eChar u ^ (N + 1) - 1 := by
    simp_rw [eChar_nat_mul]
    exact geom_sum_mul (eChar u) (N + 1)
  have hsin_norm : ‖eChar u - 1‖ = 2 * |Real.sin (Real.pi * u)| := by
    have : eChar u = Complex.exp (((2 * Real.pi * u : ℝ) : ℂ) * Complex.I) := by
      simp only [eChar]; push_cast; ring_nf
    rw [this, norm_exp_I_sub_one_eq,
      show 2 * Real.pi * u / 2 = Real.pi * u by ring]
  have hsin_lb : 2 * |u| ≤ |Real.sin (Real.pi * u)| := by
    have h1 : |Real.sin (Real.pi * u)| = Real.sin (Real.pi * |u|) := by
      have hu_b := abs_le.mp hu1
      rcases le_or_gt 0 u with h | h
      · rw [abs_of_nonneg h, abs_of_nonneg]
        exact Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos])
      · rw [abs_of_neg h, show Real.pi * u = -(Real.pi * (-u)) by ring, Real.sin_neg, abs_neg,
          abs_of_nonneg]
        exact Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos])
          (by nlinarith [Real.pi_pos])
    rw [h1]
    have h2 := Real.mul_le_sin (show 0 ≤ Real.pi * |u| by positivity)
      (show Real.pi * |u| ≤ Real.pi / 2 by nlinarith [Real.pi_pos])
    have : 2 / Real.pi * (Real.pi * |u|) = 2 * |u| := by field_simp [Real.pi_ne_zero]
    rwa [this] at h2
  have hden : 4 * |u| ≤ ‖eChar u - 1‖ := by linarith
  have hsum_le : ‖∑ j ∈ Finset.range (N + 1), eChar ((j : ℝ) * u)‖ ≤ 1 / (2 * |u|) := by
    have h1 : ‖∑ j ∈ Finset.range (N + 1), eChar ((j : ℝ) * u)‖ * (4 * |u|) ≤ 2 := by
      calc
        ‖∑ j ∈ Finset.range (N + 1), eChar ((j : ℝ) * u)‖ * (4 * |u|)
            ≤ ‖∑ j ∈ Finset.range (N + 1), eChar ((j : ℝ) * u)‖ * ‖eChar u - 1‖ :=
          mul_le_mul_of_nonneg_left hden (norm_nonneg _)
        _ = ‖eChar u ^ (N + 1) - 1‖ := by rw [← norm_mul, hgeom]
        _ ≤ ‖eChar u ^ (N + 1)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = 2 := by rw [norm_pow, norm_eChar, one_pow, norm_one]; norm_num
    rw [le_div_iff₀ (by positivity)]
    linarith
  rw [fejerR_eq_norm_sq]
  have hN : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
  calc
    ‖∑ j ∈ Finset.range (N + 1), eChar ((j : ℝ) * u)‖ ^ 2 / ((N + 1 : ℕ) : ℝ)
        ≤ (1 / (2 * |u|)) ^ 2 / ((N + 1 : ℕ) : ℝ) :=
      div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) hsum_le 2) hN.le
    _ = 1 / (4 * ((N + 1 : ℕ) : ℝ) * u ^ 2) := by
      rw [div_pow, mul_pow, sq_abs, one_pow, div_div]; congr 1; ring

private lemma fejerR_discrete_avg {N m : ℕ} (hm : N < m) (u : ℝ) :
    (1 / (m : ℝ)) * ∑ r ∈ Finset.range m, fejerR N (u + (r : ℝ) / (m : ℝ)) = 1 := by
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hc : ∑ r ∈ Finset.range m, fejerC N (u + (r : ℝ) / (m : ℝ)) = (m : ℂ) := by
    simp only [fejerC]
    rw [Finset.sum_comm]
    have hterm : ∀ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        ∑ r ∈ Finset.range m,
          (((1 - (|k| : ℝ) / ((N + 1 : ℕ) : ℝ) : ℝ) : ℂ)) *
            eChar ((k : ℝ) * (u + (r : ℝ) / (m : ℝ))) =
          if k = 0 then (m : ℂ) else 0 := by
      intro k hk
      by_cases hk0 : k = 0
      · subst hk0; simp [eChar_zero]
      · rw [if_neg hk0, ← Finset.mul_sum]
        suffices h0 : ∑ r ∈ Finset.range m, eChar ((k : ℝ) * (u + (r : ℝ) / (m : ℝ))) = 0 by
          rw [h0, mul_zero]
        have hfac : ∀ r : ℕ, eChar ((k : ℝ) * (u + (r : ℝ) / (m : ℝ))) =
            eChar ((k : ℝ) * u) * eChar ((k : ℝ) / (m : ℝ)) ^ r := by
          intro r
          rw [mul_add, eChar_add, ← eChar_nat_mul]
          congr 2; ring
        simp_rw [hfac, ← Finset.mul_sum]
        rw [Finset.mem_Icc] at hk
        have habs_pos : 0 < |(k : ℝ) / (m : ℝ)| := by
          rw [abs_div, abs_of_pos hmpos]
          apply div_pos
          · exact_mod_cast abs_pos.mpr hk0
          · exact hmpos
        have habs_lt : |(k : ℝ) / (m : ℝ)| < 1 := by
          rw [abs_div, abs_of_pos hmpos, div_lt_one hmpos, ← Int.cast_abs]
          have : |k| ≤ (N : ℤ) := abs_le.mpr hk
          have : |k| < (m : ℤ) := lt_of_le_of_lt this (by exact_mod_cast hm)
          exact_mod_cast this
        have hne : eChar ((k : ℝ) / (m : ℝ)) ≠ 1 := eChar_ne_one_of_mem habs_pos habs_lt
        have hpow : eChar ((k : ℝ) / (m : ℝ)) ^ m = 1 := by
          rw [← eChar_nat_mul, mul_div_cancel₀ _ hmpos.ne', eChar_int]
        have hgs := geom_sum_mul (eChar ((k : ℝ) / (m : ℝ))) m
        rw [hpow, sub_self] at hgs
        have hz : ∑ i ∈ Finset.range m, eChar ((k : ℝ) / (m : ℝ)) ^ i = 0 :=
          (mul_eq_zero.mp hgs).resolve_right (sub_ne_zero.mpr hne)
        rw [hz, mul_zero]
    rw [Finset.sum_congr rfl hterm]
    simp [show (0 : ℤ) ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) by simp]
  have hre := congr_arg Complex.re hc
  simp only [Complex.re_sum, Complex.natCast_re] at hre
  change (1 / (m : ℝ)) * ∑ r ∈ Finset.range m, (fejerC N (u + (r : ℝ) / (m : ℝ))).re = 1
  rw [hre, one_div_mul_cancel hmpos.ne']

/-- Discrete Fejer average of the `m`-player profile and its limit trigonometric polynomial. -/
private noncomputable def fejerApprox (N m : ℕ) (z : ℝ) : ℝ :=
  (∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
    (((1 - (|k| : ℝ) / ((N + 1 : ℕ) : ℝ) : ℝ) : ℂ)) *
      rotFourier k m * eChar ((k : ℝ) * z)).re

private noncomputable def fejerLimit (N : ℕ) (z : ℝ) : ℝ :=
  (∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
    (((1 - (|k| : ℝ) / ((N + 1 : ℕ) : ℝ) : ℝ) : ℂ)) *
      cLim k * eChar ((k : ℝ) * z)).re

private lemma fejerApprox_eq_conv (N m : ℕ) (z : ℝ) :
    fejerApprox N m z =
      (1 / (m : ℝ)) * ∑ r ∈ Finset.range m,
        ((m : ℝ) * W m r) * fejerR N (z - harmSum (m - 1) + (r : ℝ) / (m : ℝ)) := by
  by_cases hm0 : m = 0
  · subst hm0; simp [fejerApprox, rotFourier, fourierW]
  · have hmne : (m : ℝ) ≠ 0 := by exact_mod_cast hm0
    have hcancel : (1 / (m : ℝ)) * ∑ r ∈ Finset.range m,
        ((m : ℝ) * W m r) * fejerR N (z - harmSum (m - 1) + (r : ℝ) / (m : ℝ)) =
        ∑ r ∈ Finset.range m, W m r * fejerR N (z - harmSum (m - 1) + (r : ℝ) / (m : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ by field_simp [hmne]
    rw [hcancel]
    have hc : ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        (((1 - (|k| : ℝ) / ((N + 1 : ℕ) : ℝ) : ℝ) : ℂ)) *
          rotFourier k m * eChar ((k : ℝ) * z) =
        ∑ r ∈ Finset.range m,
          (W m r : ℂ) * fejerC N (z - harmSum (m - 1) + (r : ℝ) / (m : ℝ)) := by
      simp only [rotFourier, fourierW, fejerC, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      have hp : eChar (-(k : ℝ) * harmSum (m - 1)) *
          eChar ((k : ℝ) * (r : ℝ) / (m : ℝ)) * eChar ((k : ℝ) * z) =
          eChar ((k : ℝ) * (z - harmSum (m - 1) + (r : ℝ) / (m : ℝ))) := by
        rw [← eChar_add, ← eChar_add]; congr 1; ring
      rw [← hp]; ring
    have hre := congr_arg Complex.re hc
    simp only [fejerApprox, fejerR, Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero] at hre ⊢
    exact hre

/-- Piecewise-linear `1`-periodic interpolant of `m * W m r` at nodes `harmSum (m - 1) - r / m`. -/
private noncomputable def phiInterp (m : ℕ) (z : ℝ) : ℝ :=
  if m = 0 then 0
  else
    let u : ℝ := (m : ℝ) * Int.fract (harmSum (m - 1) - z)
    let r : ℕ := ⌊u⌋₊
    let s : ℝ := u - (r : ℝ)
    (1 - s) * ((m : ℝ) * W m (r % m)) + s * ((m : ℝ) * W m ((r + 1) % m))

private lemma phiInterp_periodic (m : ℕ) : Function.Periodic (phiInterp m) 1 := by
  intro z
  by_cases hm : m = 0
  · simp [phiInterp, hm]
  · simp only [phiInterp, if_neg hm]
    have : Int.fract (harmSum (m - 1) - (z + 1)) = Int.fract (harmSum (m - 1) - z) := by
      rw [show harmSum (m - 1) - (z + 1) = (harmSum (m - 1) - z) - (1 : ℤ) by push_cast; ring,
        Int.fract_sub_intCast]
    simp only [this]

private lemma phiInterp_node {m r : ℕ} (hm : 1 ≤ m) (hr : r < m) :
    phiInterp m (harmSum (m - 1) - (r : ℝ) / (m : ℝ)) = (m : ℝ) * W m r := by
  have hm0 : m ≠ 0 := by omega
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hfr : Int.fract (harmSum (m - 1) - (harmSum (m - 1) - (r : ℝ) / (m : ℝ))) =
      (r : ℝ) / (m : ℝ) := by
    rw [sub_sub_cancel]
    exact Int.fract_eq_iff.mpr ⟨by positivity, (div_lt_one hmpos).mpr (by exact_mod_cast hr),
      ⟨0, by simp⟩⟩
  have hmul : (m : ℝ) * ((r : ℝ) / (m : ℝ)) = (r : ℝ) := mul_div_cancel₀ _ hmpos.ne'
  simp only [phiInterp, if_neg hm0, hfr, hmul, Nat.floor_natCast, sub_self, sub_zero,
    one_mul, zero_mul, add_zero, Nat.mod_eq_of_lt hr]

private lemma phiInterp_bounds_and_lip {C_sup C_Lip : ℝ} (_hCs : 0 < C_sup) (hCl : 0 < C_Lip)
    (hsup : ∀ m : ℕ, 2 ≤ m → ∀ r : ℕ, r < m → (m : ℝ) * W m r ≤ C_sup)
    (hlip : ∀ m : ℕ, 2 ≤ m → ∀ r : ℕ, r < m →
      |(m : ℝ) * W m r - (m : ℝ) * W m ((r + m - 1) % m)| ≤ C_Lip / (m : ℝ))
    {m : ℕ} (hm : 2 ≤ m) :
    (∀ z : ℝ, 0 ≤ phiInterp m z ∧ phiInterp m z ≤ C_sup) ∧
      (∀ x y : ℝ, |phiInterp m x - phiInterp m y| ≤ C_Lip * |x - y|) := by
  have hm0 : m ≠ 0 := by omega
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  let a : ℤ → ℝ := fun k ↦ (m : ℝ) * W m (k.emod (m : ℤ)).toNat
  have ha_mod : ∀ r : ℕ, a (r : ℤ) = (m : ℝ) * W m (r % m) := by
    intro r
    simp only [a]
    congr 2
  have ha_per : ∀ k : ℤ, a (k + (m : ℤ)) = a k := by
    intro k; dsimp only [a]; congr 3; exact Int.add_emod_right k (m : ℤ)
  have ha_step : ∀ k : ℤ, |a (k + 1) - a k| ≤ C_Lip / (m : ℝ) := by
    intro k
    set r1 : ℕ := ((k + 1).emod (m : ℤ)).toNat
    have hnn1 : 0 ≤ (k + 1).emod (m : ℤ) := Int.emod_nonneg _ (by omega)
    have hlt1 : (k + 1).emod (m : ℤ) < (m : ℤ) := Int.emod_lt_of_pos _ (by omega)
    have hr1 : r1 < m := by
      have : (r1 : ℤ) = (k + 1).emod (m : ℤ) := Int.toNat_of_nonneg hnn1
      omega
    have hr0 : (k.emod (m : ℤ)).toNat = (r1 + m - 1) % m := by
      have h1 : (r1 : ℤ) = (k + 1).emod (m : ℤ) := Int.toNat_of_nonneg hnn1
      have h2 : (((r1 + m - 1) % m : ℕ) : ℤ) = k.emod (m : ℤ) := by
        change (((r1 + m - 1) % m : ℕ) : ℤ) = k % (m : ℤ)
        have h1' : (r1 : ℤ) = (k + 1) % (m : ℤ) := h1
        rw [Int.natCast_mod, show ((r1 + m - 1 : ℕ) : ℤ) = (r1 : ℤ) + ((m : ℤ) - 1) by omega,
          h1', Int.emod_add_emod, show k + 1 + ((m : ℤ) - 1) = k + (m : ℤ) by ring,
          Int.add_emod_right]
      have h3 : (((k.emod (m : ℤ)).toNat : ℕ) : ℤ) = k.emod (m : ℤ) :=
        Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
      exact_mod_cast h3.trans h2.symm
    change |(m : ℝ) * W m r1 - (m : ℝ) * W m (k.emod (m : ℤ)).toNat| ≤ C_Lip / (m : ℝ)
    rw [hr0]
    exact hlip m hm r1 hr1
  let F : ℝ → ℝ := fun u ↦
    let k : ℤ := ⌊u⌋
    let s : ℝ := u - (k : ℝ)
    (1 - s) * a k + s * a (k + 1)
  have hF_per : ∀ u : ℝ, F (u + (m : ℝ)) = F u := by
    intro u
    simp only [F, show (m : ℝ) = ((m : ℤ) : ℝ) by simp, Int.floor_add_intCast, Int.cast_add,
      show u + ((m : ℤ) : ℝ) - ((⌊u⌋ : ℝ) + ((m : ℤ) : ℝ)) = u - (⌊u⌋ : ℝ) by ring,
      show ⌊u⌋ + (m : ℤ) + 1 = (⌊u⌋ + 1) + (m : ℤ) by ring, ha_per]
  have hphi_eq : ∀ z : ℝ, phiInterp m z = F ((m : ℝ) * (harmSum (m - 1) - z)) := by
    intro z
    set w := harmSum (m - 1) - z
    have hw : (m : ℝ) * Int.fract w = (m : ℝ) * w + (-(⌊w⌋ * (m : ℤ)) : ℤ) * 1 := by
      simp only [Int.fract]; push_cast; ring
    have hFshift : F ((m : ℝ) * Int.fract w) = F ((m : ℝ) * w) := by
      have hiter : ∀ q : ℤ, ∀ v : ℝ, F (v + (q : ℤ) * (m : ℝ)) = F v := by
        intro q
        induction q using Int.induction_on with
        | zero => intro v; simp
        | succ q ih =>
          intro v
          rw [show v + ((q + 1 : ℤ) : ℝ) * (m : ℝ) = (v + (q : ℤ) * (m : ℝ)) + (m : ℝ) by
            push_cast; ring, hF_per, ih]
        | pred q ih =>
          intro v
          have h := hF_per (v + ((-((q : ℤ)) - 1 : ℤ) : ℝ) * (m : ℝ))
          have harg : v + ((-((q : ℤ)) - 1 : ℤ) : ℝ) * (m : ℝ) + (m : ℝ) =
              v + ((-(q : ℤ) : ℤ) : ℝ) * (m : ℝ) := by push_cast; ring
          rw [harg] at h
          exact h.symm.trans (ih v)
      have : (m : ℝ) * Int.fract w = (m : ℝ) * w + (-⌊w⌋ : ℤ) * (m : ℝ) := by
        simp only [Int.fract]; push_cast; ring
      rw [this, hiter]
    rw [← hFshift]
    set u := (m : ℝ) * Int.fract w
    have hu0 : 0 ≤ u := mul_nonneg hmpos.le (Int.fract_nonneg w)
    have hfl : ⌊u⌋ = (⌊u⌋₊ : ℤ) :=
      Int.floor_eq_iff.mpr ⟨by exact_mod_cast Nat.floor_le hu0,
        by exact_mod_cast Nat.lt_floor_add_one u⟩
    simp only [phiInterp, if_neg hm0, F, u, w, hfl, Int.cast_natCast,
      show ((⌊(m : ℝ) * Int.fract (harmSum (m - 1) - z)⌋₊ : ℤ) + 1) =
        ((⌊(m : ℝ) * Int.fract (harmSum (m - 1) - z)⌋₊ + 1 : ℕ) : ℤ) by push_cast; ring,
      ha_mod]
  have hF_lip : ∀ u v : ℝ, |F u - F v| ≤ (C_Lip / (m : ℝ)) * |u - v| := by
    have hsame : ∀ k : ℤ, ∀ u v : ℝ, (k : ℝ) ≤ u → u ≤ v → v ≤ ((k + 1 : ℤ) : ℝ) →
        |F u - F v| ≤ (C_Lip / (m : ℝ)) * (v - u) := by
      intro k u v hku huv hvk
      have hval : ∀ t : ℝ, (k : ℝ) ≤ t → t ≤ ((k + 1 : ℤ) : ℝ) →
          F t = (1 - (t - (k : ℝ))) * a k + (t - (k : ℝ)) * a (k + 1) := by
        intro t h1 h2
        rcases eq_or_lt_of_le h2 with rfl | hlt
        · simp [F]
        · have hfk : ⌊t⌋ = k := Int.floor_eq_iff.mpr ⟨h1, by simpa [Int.cast_add] using hlt⟩
          dsimp only [F]; rw [hfk]
      rw [hval u hku (huv.trans hvk), hval v (hku.trans huv) hvk,
        show ((1 - (u - (k : ℝ))) * a k + (u - (k : ℝ)) * a (k + 1)) -
          ((1 - (v - (k : ℝ))) * a k + (v - (k : ℝ)) * a (k + 1)) =
          -(a (k + 1) - a k) * (v - u) by ring,
        abs_mul, abs_neg, abs_of_nonneg (sub_nonneg.mpr huv)]
      exact mul_le_mul_of_nonneg_right (ha_step k) (sub_nonneg.mpr huv)
    have hord : ∀ u v : ℝ, u ≤ v → |F u - F v| ≤ (C_Lip / (m : ℝ)) * (v - u) := by
      intro u v huv
      have hd : 0 ≤ ⌊v⌋ - ⌊u⌋ := sub_nonneg.mpr (Int.floor_mono huv)
      obtain ⟨n, hn⟩ : ∃ n : ℕ, ⌊v⌋ - ⌊u⌋ = (n : ℤ) := Int.eq_ofNat_of_zero_le hd
      induction n generalizing u with
      | zero =>
        have hfeq : ⌊v⌋ = ⌊u⌋ := by omega
        exact hsame ⌊u⌋ u v (Int.floor_le u) huv
          (by rw [← hfeq, Int.cast_add, Int.cast_one]; exact (Int.lt_floor_add_one v).le)
      | succ n ih =>
        set mid : ℝ := ((⌊u⌋ + 1 : ℤ) : ℝ)
        have humid : u ≤ mid := by
          simp only [mid, Int.cast_add, Int.cast_one]; exact (Int.lt_floor_add_one u).le
        have hmidv : mid ≤ v := by
          have : ⌊u⌋ + 1 ≤ ⌊v⌋ := by omega
          calc
            mid ≤ (⌊v⌋ : ℝ) := Int.cast_le.mpr this
            _ ≤ v := Int.floor_le v
        have hfmid : ⌊mid⌋ = ⌊u⌋ + 1 := Int.floor_intCast _
        have h1 := hsame ⌊u⌋ u mid (Int.floor_le u) humid le_rfl
        have hmid_n : ⌊v⌋ - ⌊mid⌋ = (n : ℤ) := by rw [hfmid]; omega
        have h2 : |F mid - F v| ≤ C_Lip / (m : ℝ) * (v - mid) := ih mid hmidv (by omega) hmid_n
        calc
          |F u - F v| ≤ |F u - F mid| + |F mid - F v| := abs_sub_le _ _ _
          _ ≤ (C_Lip / (m : ℝ)) * (mid - u) + (C_Lip / (m : ℝ)) * (v - mid) := add_le_add h1 h2
          _ = (C_Lip / (m : ℝ)) * (v - u) := by ring
    intro u v
    rcases le_total u v with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h), neg_sub]; exact hord u v h
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]; exact hord v u h
  refine ⟨?_, ?_⟩
  · intro z
    simp only [phiInterp, if_neg hm0]
    set u := (m : ℝ) * Int.fract (harmSum (m - 1) - z)
    set r := ⌊u⌋₊
    set s := u - (r : ℝ)
    have hu0 : 0 ≤ u := mul_nonneg hmpos.le (Int.fract_nonneg _)
    have hs0 : 0 ≤ s := sub_nonneg.mpr (Nat.floor_le hu0)
    have hs1 : s ≤ 1 := by linarith [Nat.lt_floor_add_one u]
    have hw1 : 0 ≤ (m : ℝ) * W m (r % m) := mul_nonneg hmpos.le (W_nonneg _ _)
    have hw2 : 0 ≤ (m : ℝ) * W m ((r + 1) % m) := mul_nonneg hmpos.le (W_nonneg _ _)
    have hu1 : (m : ℝ) * W m (r % m) ≤ C_sup := hsup m hm _ (Nat.mod_lt _ (by omega))
    have hu2 : (m : ℝ) * W m ((r + 1) % m) ≤ C_sup := hsup m hm _ (Nat.mod_lt _ (by omega))
    refine ⟨by nlinarith, ?_⟩
    calc
      (1 - s) * ((m : ℝ) * W m (r % m)) + s * ((m : ℝ) * W m ((r + 1) % m))
          ≤ (1 - s) * C_sup + s * C_sup :=
        add_le_add (mul_le_mul_of_nonneg_left hu1 (by linarith))
          (mul_le_mul_of_nonneg_left hu2 hs0)
      _ = C_sup := by ring
  · intro x y
    rw [hphi_eq x, hphi_eq y]
    calc
      |F ((m : ℝ) * (harmSum (m - 1) - x)) - F ((m : ℝ) * (harmSum (m - 1) - y))|
          ≤ (C_Lip / (m : ℝ)) * |(m : ℝ) * (harmSum (m - 1) - x) -
              (m : ℝ) * (harmSum (m - 1) - y)| := hF_lip _ _
      _ = C_Lip * |x - y| := by
        rw [show (m : ℝ) * (harmSum (m - 1) - x) - (m : ℝ) * (harmSum (m - 1) - y) =
            (m : ℝ) * (y - x) by ring, abs_mul, abs_of_pos hmpos, abs_sub_comm]
        field_simp [hmpos.ne']

/-- Uniform quantitative Fejer approximation of `phiInterp m` for all `m > N` and `δ ∈ (0, 1/2]`. -/
private lemma abs_fejerApprox_sub_phiInterp_le {C_sup C_Lip : ℝ} (hCs : 0 < C_sup)
    (hCl : 0 < C_Lip)
    (hsup : ∀ m : ℕ, 2 ≤ m → ∀ r : ℕ, r < m → (m : ℝ) * W m r ≤ C_sup)
    (hlip : ∀ m : ℕ, 2 ≤ m → ∀ r : ℕ, r < m →
      |(m : ℝ) * W m r - (m : ℝ) * W m ((r + m - 1) % m)| ≤ C_Lip / (m : ℝ))
    {N m : ℕ} (hm2 : 2 ≤ m) (hNm : N < m) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) (z : ℝ) :
    |fejerApprox N m z - phiInterp m z| ≤
      C_Lip * δ + C_sup / (4 * ((N + 1 : ℕ) : ℝ) * δ ^ 2) := by
  obtain ⟨hbds, hplip⟩ := phiInterp_bounds_and_lip hCs hCl hsup hlip hm2
  have hper := phiInterp_periodic m
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have havg : (1 / (m : ℝ)) *
      ∑ r ∈ Finset.range m, fejerR N (z - harmSum (m - 1) + (r : ℝ) / (m : ℝ)) = 1 :=
    fejerR_discrete_avg hNm (z - harmSum (m - 1))
  have hdiff : fejerApprox N m z - phiInterp m z =
      (1 / (m : ℝ)) * ∑ r ∈ Finset.range m,
        (((m : ℝ) * W m r) - phiInterp m z) *
          fejerR N (z - harmSum (m - 1) + (r : ℝ) / (m : ℝ)) := by
    have h1 : phiInterp m z = (1 / (m : ℝ)) *
        ∑ r ∈ Finset.range m, phiInterp m z *
          fejerR N (z - harmSum (m - 1) + (r : ℝ) / (m : ℝ)) := by
      rw [← Finset.mul_sum, ← mul_assoc, mul_comm (1 / (m : ℝ)) (phiInterp m z), mul_assoc,
        havg, mul_one]
    calc
      fejerApprox N m z - phiInterp m z
          = (1 / (m : ℝ)) * ∑ r ∈ Finset.range m,
              ((m : ℝ) * W m r) * fejerR N (z - harmSum (m - 1) + (r : ℝ) / (m : ℝ)) -
            (1 / (m : ℝ)) * ∑ r ∈ Finset.range m,
              phiInterp m z * fejerR N (z - harmSum (m - 1) + (r : ℝ) / (m : ℝ)) := by
        rw [fejerApprox_eq_conv, ← h1]
      _ = _ := by
        rw [← mul_sub, ← Finset.sum_sub_distrib]
        congr 1; refine Finset.sum_congr rfl fun r _ ↦ by ring
  have hpoint : ∀ r ∈ Finset.range m,
      |(((m : ℝ) * W m r) - phiInterp m z) *
        fejerR N (z - harmSum (m - 1) + (r : ℝ) / (m : ℝ))| ≤
        C_Lip * δ * fejerR N (z - harmSum (m - 1) + (r : ℝ) / (m : ℝ)) +
          C_sup / (4 * ((N + 1 : ℕ) : ℝ) * δ ^ 2) := by
    intro r hr
    rw [Finset.mem_range] at hr
    set u : ℝ := z - harmSum (m - 1) + (r : ℝ) / (m : ℝ)
    let q : ℤ := ⌊u + 1 / 2⌋
    set v : ℝ := u - (q : ℝ)
    have hv_lo : -(1 / 2 : ℝ) ≤ v := by
      have : (q : ℝ) ≤ u + 1 / 2 := Int.floor_le (u + 1 / 2)
      simp only [v]; linarith
    have hv_hi : v ≤ 1 / 2 := by
      have : u + 1 / 2 < (q : ℝ) + 1 := Int.lt_floor_add_one (u + 1 / 2)
      simp only [v]; linarith
    have hv_abs : |v| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, hv_hi⟩
    have hf_eq : fejerR N u = fejerR N v := by
      have : u = v + (q : ℤ) := by simp [v]
      rw [this, fejerR_periodic]
    have hnode : (m : ℝ) * W m r = phiInterp m (z - v) := by
      rw [← phiInterp_node (by omega) hr]
      have : z - v = (harmSum (m - 1) - (r : ℝ) / (m : ℝ)) + (q : ℝ) := by simp only [v, u]; ring
      rw [this]
      have hp := hper.int_mul q (harmSum (m - 1) - (r : ℝ) / (m : ℝ))
      rw [mul_one] at hp
      exact hp.symm
    have hf0 : 0 ≤ fejerR N u := fejerR_nonneg N u
    rw [abs_mul, abs_of_nonneg hf0]
    by_cases hvδ : |v| ≤ δ
    · have hl : |(m : ℝ) * W m r - phiInterp m z| ≤ C_Lip * δ := by
        rw [hnode]
        calc
          |phiInterp m (z - v) - phiInterp m z| ≤ C_Lip * |(z - v) - z| := hplip _ _
          _ = C_Lip * |v| := by rw [sub_sub_cancel_left, abs_neg]
          _ ≤ C_Lip * δ := mul_le_mul_of_nonneg_left hvδ hCl.le
      calc
        |(m : ℝ) * W m r - phiInterp m z| * fejerR N u
            ≤ C_Lip * δ * fejerR N u := mul_le_mul_of_nonneg_right hl hf0
        _ ≤ C_Lip * δ * fejerR N u + C_sup / (4 * ((N + 1 : ℕ) : ℝ) * δ ^ 2) := by
          have : 0 ≤ C_sup / (4 * ((N + 1 : ℕ) : ℝ) * δ ^ 2) := by positivity
          linarith
    · have hvδ' : δ < |v| := lt_of_not_ge hvδ
      have hsup_diff : |(m : ℝ) * W m r - phiInterp m z| ≤ C_sup := by
        have h10 : 0 ≤ (m : ℝ) * W m r := mul_nonneg hmpos.le (W_nonneg _ _)
        have h11 : (m : ℝ) * W m r ≤ C_sup := hsup m hm2 r hr
        obtain ⟨h20, h21⟩ := hbds z
        rw [abs_le]; constructor <;> linarith
      have htail : fejerR N u ≤ 1 / (4 * ((N + 1 : ℕ) : ℝ) * δ ^ 2) := by
        rw [hf_eq]
        refine (fejerR_tail_le N (lt_trans hδ0 hvδ') hv_abs).trans ?_
        refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
        have : δ ^ 2 ≤ v ^ 2 := by rw [← sq_abs v]; nlinarith
        have hN1 : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
        nlinarith
      calc
        |(m : ℝ) * W m r - phiInterp m z| * fejerR N u
            ≤ C_sup * (1 / (4 * ((N + 1 : ℕ) : ℝ) * δ ^ 2)) :=
          mul_le_mul hsup_diff htail hf0 hCs.le
        _ = C_sup / (4 * ((N + 1 : ℕ) : ℝ) * δ ^ 2) := by ring
        _ ≤ C_Lip * δ * fejerR N u + C_sup / (4 * ((N + 1 : ℕ) : ℝ) * δ ^ 2) := by
          have : 0 ≤ C_Lip * δ * fejerR N u := by positivity
          linarith
  rw [hdiff, abs_mul, abs_of_pos (by positivity)]
  calc
    1 / (m : ℝ) * |∑ r ∈ Finset.range m,
        (((m : ℝ) * W m r) - phiInterp m z) *
          fejerR N (z - harmSum (m - 1) + (r : ℝ) / (m : ℝ))|
        ≤ 1 / (m : ℝ) * ∑ r ∈ Finset.range m,
          (C_Lip * δ * fejerR N (z - harmSum (m - 1) + (r : ℝ) / (m : ℝ)) +
            C_sup / (4 * ((N + 1 : ℕ) : ℝ) * δ ^ 2)) :=
      mul_le_mul_of_nonneg_left
        ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hpoint)) (by positivity)
    _ = C_Lip * δ * ((1 / (m : ℝ)) * ∑ r ∈ Finset.range m,
          fejerR N (z - harmSum (m - 1) + (r : ℝ) / (m : ℝ))) +
        C_sup / (4 * ((N + 1 : ℕ) : ℝ) * δ ^ 2) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul]
      field_simp [hmpos.ne']
    _ = C_Lip * δ + C_sup / (4 * ((N + 1 : ℕ) : ℝ) * δ ^ 2) := by rw [havg, mul_one]

private lemma fejerApprox_tendsto_uniform (N : ℕ) :
    ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ m, M ≤ m → ∀ z : ℝ,
      |fejerApprox N m z - fejerLimit N z| < ε := by
  intro ε hε
  have hcard : 0 < (Finset.Icc (-(N : ℤ)) (N : ℤ)).card :=
    Finset.card_pos.mpr ⟨0, by simp⟩
  have hcard_r : (0 : ℝ) < ((Finset.Icc (-(N : ℤ)) (N : ℤ)).card : ℝ) := by
    exact_mod_cast hcard
  have hev : ∀ᶠ m : ℕ in atTop, ∀ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      ‖rotFourier k m - cLim k‖ < ε / ((Finset.Icc (-(N : ℤ)) (N : ℤ)).card : ℝ) := by
    rw [Filter.eventually_all_finset]
    intro k _
    exact Filter.eventually_atTop.mpr (by
      simpa [dist_eq_norm] using
        Metric.tendsto_atTop.mp (tendsto_rotFourier k) _ (div_pos hε hcard_r))
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp hev
  refine ⟨M, fun m hm z ↦ ?_⟩
  have hle : |fejerApprox N m z - fejerLimit N z| ≤
      ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ‖rotFourier k m - cLim k‖ := by
    simp only [fejerApprox, fejerLimit, ← Complex.sub_re, ← Finset.sum_sub_distrib]
    refine (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans (Finset.sum_le_sum ?_))
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hsub : (((1 - (|k| : ℝ) / ((N + 1 : ℕ) : ℝ) : ℝ) : ℂ)) * rotFourier k m *
        eChar ((k : ℝ) * z) -
        (((1 - (|k| : ℝ) / ((N + 1 : ℕ) : ℝ) : ℝ) : ℂ)) * cLim k *
        eChar ((k : ℝ) * z) =
        (((1 - (|k| : ℝ) / ((N + 1 : ℕ) : ℝ) : ℝ) : ℂ)) * (rotFourier k m - cLim k) *
        eChar ((k : ℝ) * z) := by ring
    rw [hsub, norm_mul, norm_mul, norm_eChar, mul_one, Complex.norm_real, Real.norm_eq_abs]
    have hk_le : (|k| : ℝ) ≤ (N : ℝ) := by exact_mod_cast (abs_le.mpr hk)
    have hdiv0 : 0 ≤ (|k| : ℝ) / ((N + 1 : ℕ) : ℝ) := by positivity
    have hdiv1 : (|k| : ℝ) / ((N + 1 : ℕ) : ℝ) ≤ 1 :=
      (div_le_one (by positivity)).mpr (by push_cast; linarith)
    have hw : |1 - (|k| : ℝ) / ((N + 1 : ℕ) : ℝ)| ≤ 1 := by
      rw [abs_of_nonneg (by linarith)]; linarith
    simpa using mul_le_mul_of_nonneg_right hw (norm_nonneg (rotFourier k m - cLim k))
  refine lt_of_le_of_lt hle ?_
  calc
    ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ‖rotFourier k m - cLim k‖
        < ∑ _k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          (ε / ((Finset.Icc (-(N : ℤ)) (N : ℤ)).card : ℝ)) :=
      Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp hcard) (fun k hk ↦ hM m hm k hk)
    _ = ε := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hcard_r.ne']

private lemma periodic_one_integral_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : Function.Periodic f 1) (hc : Continuous f) (a : ℝ) :
    (∫ x in a..(a + 1), f x) = ∫ x in (0 : ℝ)..1, f x := by
  have hstep : ∀ b : ℝ, (∫ x in (b + 1)..(b + 2), f x) = ∫ x in b..(b + 1), f x := by
    intro b
    have h1 := intervalIntegral.integral_comp_add_right f (1 : ℝ) (a := b) (b := b + 1)
    rw [show b + 1 + 1 = b + 2 by ring] at h1
    rw [← h1]
    exact intervalIntegral.integral_congr fun x _ ↦ hf x
  have hint_shift : ∀ k : ℤ, (∫ x in (k : ℝ)..((k : ℝ) + 1), f x) = ∫ x in (0 : ℝ)..1, f x := by
    intro k
    induction k using Int.induction_on with
    | zero => simp
    | succ k ih =>
      rw [show (((k : ℤ) + 1 : ℤ) : ℝ) + 1 = ((k : ℤ) : ℝ) + 2 by push_cast; ring,
        show (((k : ℤ) + 1 : ℤ) : ℝ) = ((k : ℤ) : ℝ) + 1 by push_cast; ring, hstep, ih]
    | pred k ih =>
      rw [← hstep ((-(k : ℤ) - 1 : ℤ) : ℝ),
        show ((-(k : ℤ) - 1 : ℤ) : ℝ) + 2 = ((-(k : ℤ) : ℤ) : ℝ) + 1 by push_cast; ring,
        show ((-(k : ℤ) - 1 : ℤ) : ℝ) + 1 = ((-(k : ℤ) : ℤ) : ℝ) by push_cast; ring, ih]
  set k : ℤ := ⌊a⌋
  have h1 := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := MeasureTheory.volume) (k : ℝ) a)
    (hc.intervalIntegrable (μ := MeasureTheory.volume) a ((k : ℝ) + 1))
  have h2 := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := MeasureTheory.volume) a ((k : ℝ) + 1))
    (hc.intervalIntegrable (μ := MeasureTheory.volume) ((k : ℝ) + 1) (a + 1))
  have h3 : (∫ x in ((k : ℝ) + 1)..(a + 1), f x) = ∫ x in (k : ℝ)..a, f x := by
    have hc3 := intervalIntegral.integral_comp_add_right f (1 : ℝ) (a := (k : ℝ)) (b := a)
    rw [← hc3]
    exact intervalIntegral.integral_congr fun x _ ↦ hf x
  rw [← h2, h3, add_comm, h1, hint_shift k]

/-- Exact uniform log-periodic continuum limit of the `n`-player cyclic random-target duel at
`p = 1`: `n * s(1, n, k) = Ψ(log n - (k - 1) / n) + o(1)` uniformly over `1 ≤ k ≤ n`, where `Ψ`
is Lipschitz continuous, `1`-periodic, nonnegative, of unit mean, and strictly non-constant with
fundamental Fourier mode `‖∫_0^1 Ψ(z) exp(2πi z) dz‖ ≥ 1 / 50`. -/
theorem uniform_log_periodic_profile :
    ∃ (Ψ : ℝ → ℝ) (L : ℝ),
      0 < L ∧
      (∀ x y : ℝ, |Ψ x - Ψ y| ≤ L * |x - y|) ∧
      Continuous Ψ ∧
      Function.Periodic Ψ 1 ∧
      (∀ z : ℝ, 0 ≤ Ψ z) ∧
      (∫ z in (0 : ℝ)..1, Ψ z) = 1 ∧
      (1 : ℝ) / 50 ≤
        ‖∫ z in (0 : ℝ)..1, (Ψ z : ℂ) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (z : ℂ))‖ ∧
      (∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ n, N₀ ≤ n → ∀ k, 1 ≤ k → k ≤ n →
        |(n : ℝ) * s 1 n k - Ψ (Real.log (n : ℝ) - ((k - 1 : ℕ) : ℝ) / (n : ℝ))| < ε) := by
  obtain ⟨C_sup, C_Lip, hCs, hCl, hsup, hlip⟩ := mul_W_sup_and_lipschitz
  obtain ⟨γ, hγ⟩ := exists_euler_gamma
  have hunif_cauchy : ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ m₁, M ≤ m₁ → ∀ m₂, M ≤ m₂ → ∀ z : ℝ,
      |phiInterp m₁ z - phiInterp m₂ z| < ε := by
    intro ε hε
    let δ : ℝ := min (1 / 2) (ε / (8 * C_Lip))
    have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
    have hδ1 : δ ≤ 1 / 2 := min_le_left _ _
    have hδL : C_Lip * δ ≤ ε / 8 := by
      calc
        C_Lip * δ ≤ C_Lip * (ε / (8 * C_Lip)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) hCl.le
        _ = ε / 8 := by field_simp [hCl.ne']
    obtain ⟨N, hN⟩ := exists_nat_gt (2 * C_sup / (ε * δ ^ 2))
    have htail : C_sup / (4 * ((N + 1 : ℕ) : ℝ) * δ ^ 2) < ε / 8 := by
      have hN1 : 2 * C_sup / (ε * δ ^ 2) < ((N + 1 : ℕ) : ℝ) := by
        have : (N : ℝ) < ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self N
        linarith
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      have hN2 : 2 * C_sup < ((N + 1 : ℕ) : ℝ) * (ε * δ ^ 2) :=
        (div_lt_iff₀ (by positivity)).mp hN1
      nlinarith
    obtain ⟨M₀, hM₀⟩ := fejerApprox_tendsto_uniform N (ε / 4) (by linarith)
    refine ⟨max M₀ (max (N + 1) 2), fun m₁ hm₁ m₂ hm₂ z ↦ ?_⟩
    have hm₁2 : 2 ≤ m₁ := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hm₁)
    have hm₂2 : 2 ≤ m₂ := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hm₂)
    have hm₁N : N < m₁ := lt_of_lt_of_le (Nat.lt_succ_self N)
      (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hm₁))
    have hm₂N : N < m₂ := lt_of_lt_of_le (Nat.lt_succ_self N)
      (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hm₂))
    have ha1 := abs_fejerApprox_sub_phiInterp_le hCs hCl hsup hlip hm₁2 hm₁N hδ0 hδ1 z
    have ha2 := abs_fejerApprox_sub_phiInterp_le hCs hCl hsup hlip hm₂2 hm₂N hδ0 hδ1 z
    have hb1 := hM₀ m₁ (le_trans (le_max_left _ _) hm₁) z
    have hb2 := hM₀ m₂ (le_trans (le_max_left _ _) hm₂) z
    have htri : |phiInterp m₁ z - phiInterp m₂ z| ≤
        |fejerApprox N m₁ z - phiInterp m₁ z| + |fejerApprox N m₁ z - fejerLimit N z| +
        |fejerApprox N m₂ z - fejerLimit N z| + |fejerApprox N m₂ z - phiInterp m₂ z| := by
      have h1 := abs_sub_le (phiInterp m₁ z) (fejerApprox N m₁ z) (phiInterp m₂ z)
      have h2 := abs_sub_le (fejerApprox N m₁ z) (fejerLimit N z) (phiInterp m₂ z)
      have h3 := abs_sub_le (fejerLimit N z) (fejerApprox N m₂ z) (phiInterp m₂ z)
      have h1' : |phiInterp m₁ z - fejerApprox N m₁ z| =
          |fejerApprox N m₁ z - phiInterp m₁ z| := abs_sub_comm _ _
      have h3' : |fejerLimit N z - fejerApprox N m₂ z| =
          |fejerApprox N m₂ z - fejerLimit N z| := abs_sub_comm _ _
      linarith
    linarith
  have hpt : ∀ z : ℝ, ∃ y : ℝ, Tendsto (fun m ↦ phiInterp m z) atTop (𝓝 y) := by
    intro z
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_)
    obtain ⟨M, hM⟩ := hunif_cauchy ε hε
    exact ⟨M, fun m₁ hm₁ m₂ hm₂ ↦ by simpa [Real.dist_eq] using hM m₁ hm₁ m₂ hm₂ z⟩
  let Φ : ℝ → ℝ := fun z ↦ (hpt z).choose
  have hΦ_pt : ∀ z : ℝ, Tendsto (fun m ↦ phiInterp m z) atTop (𝓝 (Φ z)) :=
    fun z ↦ (hpt z).choose_spec
  have hΦ_unif : ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ m, M ≤ m → ∀ z : ℝ,
      |phiInterp m z - Φ z| < ε := by
    intro ε hε
    obtain ⟨M, hM⟩ := hunif_cauchy (ε / 2) (by linarith)
    refine ⟨M, fun m hm z ↦ ?_⟩
    have hle : |phiInterp m z - Φ z| ≤ ε / 2 := by
      refine le_of_tendsto ((tendsto_const_nhds.sub (hΦ_pt z)).abs) ?_
      filter_upwards [Filter.eventually_ge_atTop M] with m' hm'
      exact (hM m hm m' hm' z).le
    linarith
  have hΦ_lip : ∀ x y : ℝ, |Φ x - Φ y| ≤ C_Lip * |x - y| := by
    intro x y
    refine le_of_tendsto (((hΦ_pt x).sub (hΦ_pt y)).abs) ?_
    filter_upwards [Filter.eventually_ge_atTop 2] with m hm
    exact (phiInterp_bounds_and_lip hCs hCl hsup hlip hm).2 x y
  have hΦ_cont : Continuous Φ := by
    rw [Metric.continuous_iff]
    intro x ε hε
    refine ⟨ε / (C_Lip + 1), by positivity, fun y hy ↦ ?_⟩
    rw [Real.dist_eq] at hy ⊢
    calc
      |Φ y - Φ x| ≤ C_Lip * |y - x| := hΦ_lip y x
      _ < (C_Lip + 1) * (ε / (C_Lip + 1)) :=
        mul_lt_mul_of_le_of_lt_of_nonneg_of_pos (by linarith) hy (abs_nonneg _) (by positivity)
      _ = ε := mul_div_cancel₀ _ (by positivity)
  have hΦ_per : Function.Periodic Φ 1 := by
    intro z
    exact tendsto_nhds_unique (hΦ_pt (z + 1))
      ((hΦ_pt z).congr fun m ↦ (phiInterp_periodic m z).symm)
  have hΦ_nonneg : ∀ z : ℝ, 0 ≤ Φ z := by
    intro z
    refine ge_of_tendsto (hΦ_pt z) ?_
    filter_upwards [Filter.eventually_ge_atTop 2] with m hm
    exact ((phiInterp_bounds_and_lip hCs hCl hsup hlip hm).1 z).1
  have hΦ_mean : (∫ z in (0 : ℝ)..1, Φ z) = 1 := by
    have hstep_int : ∀ m : ℕ, 2 ≤ m → (∫ z in (0 : ℝ)..1, phiInterp m z) = 1 := by
      intro m hm
      have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
      have hpm_cont : Continuous (phiInterp m) := by
        have hml := (phiInterp_bounds_and_lip hCs hCl hsup hlip hm).2
        rw [Metric.continuous_iff]
        intro x ε hε
        refine ⟨ε / (C_Lip + 1), by positivity, fun y hy ↦ ?_⟩
        rw [Real.dist_eq] at hy ⊢
        calc
          |phiInterp m y - phiInterp m x| ≤ C_Lip * |y - x| := hml y x
          _ < (C_Lip + 1) * (ε / (C_Lip + 1)) :=
            mul_lt_mul_of_le_of_lt_of_nonneg_of_pos (by linarith) hy (abs_nonneg _) (by positivity)
          _ = ε := mul_div_cancel₀ _ (by positivity)
      have hshift : (∫ z in (0 : ℝ)..1, phiInterp m z) =
          ∫ u in (0 : ℝ)..1, phiInterp m (harmSum (m - 1) - u) := by
        have h1 : ∫ u in (0 : ℝ)..1, phiInterp m (harmSum (m - 1) - u) =
            ∫ z in (harmSum (m - 1) - 1)..(harmSum (m - 1)), phiInterp m z := by
          simpa [sub_eq_add_neg, add_comm] using
            intervalIntegral.integral_comp_sub_left (fun z ↦ phiInterp m z) (harmSum (m - 1))
              (a := (0 : ℝ)) (b := 1)
        rw [h1]
        simpa [sub_add_cancel] using
          (periodic_one_integral_eq (phiInterp_periodic m) hpm_cont (harmSum (m - 1) - 1)).symm
      rw [hshift]
      have hpart : ∀ k : ℕ, k ≤ m →
          ∫ u in (0 : ℝ)..((k : ℝ) / (m : ℝ)), phiInterp m (harmSum (m - 1) - u) =
            (1 / (m : ℝ)) * ∑ r ∈ Finset.range k,
              (((m : ℝ) * W m r + (m : ℝ) * W m ((r + 1) % m)) / 2) := by
        intro k hk
        induction k with
        | zero => simp
        | succ k ih =>
          have ha_int : IntervalIntegrable (fun u ↦ phiInterp m (harmSum (m - 1) - u))
              MeasureTheory.volume 0 ((k : ℝ) / (m : ℝ)) :=
            (hpm_cont.comp (continuous_const.sub continuous_id)).intervalIntegrable _ _
          have hb_int : IntervalIntegrable (fun u ↦ phiInterp m (harmSum (m - 1) - u))
              MeasureTheory.volume ((k : ℝ) / (m : ℝ)) (((k + 1 : ℕ) : ℝ) / (m : ℝ)) :=
            (hpm_cont.comp (continuous_const.sub continuous_id)).intervalIntegrable _ _
          rw [← intervalIntegral.integral_add_adjacent_intervals ha_int hb_int,
            ih (by omega), Finset.sum_range_succ, mul_add]
          congr 1
          set A : ℝ := (m : ℝ) * W m k
          set B : ℝ := (m : ℝ) * W m ((k + 1) % m)

          have hseg : ∀ u ∈ Set.Ico ((k : ℝ) / (m : ℝ)) (((k + 1 : ℕ) : ℝ) / (m : ℝ)),
              phiInterp m (harmSum (m - 1) - u) =
                (1 - ((m : ℝ) * u - (k : ℝ))) * A + ((m : ℝ) * u - (k : ℝ)) * B := by
            intro u hu
            rw [Set.mem_Ico] at hu
            have hu0 : 0 ≤ u := le_trans (by positivity) hu.1
            have hu1 : u < 1 := lt_of_lt_of_le hu.2
              ((div_le_one hmpos).mpr (by exact_mod_cast hk))
            have hfr : Int.fract (harmSum (m - 1) - (harmSum (m - 1) - u)) = u := by
              rw [sub_sub_cancel]; exact Int.fract_eq_iff.mpr ⟨hu0, hu1, ⟨0, by simp⟩⟩
            have hfl : ⌊(m : ℝ) * u⌋₊ = k := by
              rw [Nat.floor_eq_iff (by positivity)]
              refine ⟨by rw [mul_comm]; exact (div_le_iff₀ hmpos).mp hu.1, ?_⟩
              have hu2 : u < ((k : ℝ) + 1) / (m : ℝ) := by
                simpa [Nat.cast_add, Nat.cast_one] using hu.2
              rw [mul_comm]
              exact (lt_div_iff₀ hmpos).mp hu2
            simp only [phiInterp, if_neg (show m ≠ 0 by omega), hfr, hfl,
              Nat.mod_eq_of_lt (show k < m by omega), A, B]
          have hcongr : ∫ u in ((k : ℝ) / (m : ℝ))..(((k + 1 : ℕ) : ℝ) / (m : ℝ)),
              phiInterp m (harmSum (m - 1) - u) =
              ∫ u in ((k : ℝ) / (m : ℝ))..(((k + 1 : ℕ) : ℝ) / (m : ℝ)),
                ((1 - ((m : ℝ) * u - (k : ℝ))) * A + ((m : ℝ) * u - (k : ℝ)) * B) := by
            refine intervalIntegral.integral_congr_ae ?_
            have hle : (k : ℝ) / (m : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / (m : ℝ) :=
              div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hmpos.le
            have hne_ae : ∀ᵐ u ∂MeasureTheory.volume, u ≠ ((k + 1 : ℕ) : ℝ) / (m : ℝ) := by
              rw [MeasureTheory.ae_iff]
              simp
            filter_upwards [hne_ae] with u hune hu
            rw [Set.uIoc_of_le hle, Set.mem_Ioc] at hu
            exact hseg u ⟨hu.1.le, lt_of_le_of_ne hu.2 hune⟩
          rw [hcongr]
          let G : ℝ → ℝ := fun u ↦
            (1 / (m : ℝ)) * (A * ((m : ℝ) * u - (k : ℝ)) +
              (B - A) * (((m : ℝ) * u - (k : ℝ)) ^ 2 / 2))
          have hGd : ∀ u ∈ Set.uIcc ((k : ℝ) / (m : ℝ)) (((k + 1 : ℕ) : ℝ) / (m : ℝ)),
              HasDerivAt G ((1 - ((m : ℝ) * u - (k : ℝ))) * A + ((m : ℝ) * u - (k : ℝ)) * B) u := by
            intro u _
            have hs : HasDerivAt (fun x : ℝ ↦ (m : ℝ) * x - (k : ℝ)) (m : ℝ) u := by
              simpa using ((hasDerivAt_id u).const_mul (m : ℝ)).sub_const (k : ℝ)
            have h1 := hs.const_mul A
            have h2 := ((hs.pow 2).div_const (2 : ℝ)).const_mul (B - A)
            refine ((h1.add h2).const_mul (1 / (m : ℝ))).congr_deriv ?_
            have h2c : ((2 : ℕ) : ℝ) = 2 := by norm_num
            rw [h2c, show 2 - 1 = 1 by rfl, pow_one]; field_simp [hmpos.ne']; ring
          have hci : Continuous (fun u : ℝ ↦
              (1 - ((m : ℝ) * u - (k : ℝ))) * A + ((m : ℝ) * u - (k : ℝ)) * B) := by fun_prop
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hGd (hci.intervalIntegrable _ _)]
          simp only [G, mul_div_cancel₀ _ hmpos.ne']
          push_cast; ring
      have hfull := hpart m le_rfl
      rw [div_self hmpos.ne'] at hfull
      rw [hfull]
      have hsum_shift : ∑ r ∈ Finset.range m, W m ((r + 1) % m) =
          ∑ r ∈ Finset.range m, W m r := by
        refine Finset.sum_bij (fun r _ ↦ (r + 1) % m) ?_ ?_ ?_ (fun _ _ ↦ rfl)
        · intro r _; exact Finset.mem_range.mpr (Nat.mod_lt _ (by omega))
        · intro r₁ hr₁ r₂ hr₂ heq
          rw [Finset.mem_range] at hr₁ hr₂
          have h1 : ((r₁ + 1) % m + (m - 1)) % m = ((r₂ + 1) % m + (m - 1)) % m := by rw [heq]
          simp only [Nat.mod_add_mod, show ∀ x, x + 1 + (m - 1) = x + m from fun x ↦ by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hr₁, Nat.mod_eq_of_lt hr₂] at h1
          exact h1
        · intro b hb
          rw [Finset.mem_range] at hb
          refine ⟨(b + m - 1) % m, Finset.mem_range.mpr (Nat.mod_lt _ (by omega)), ?_⟩
          rw [Nat.mod_add_mod, show b + m - 1 + 1 = b + m by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt hb]
      have hsimp : ∑ r ∈ Finset.range m, (((m : ℝ) * W m r + (m : ℝ) * W m ((r + 1) % m)) / 2) =
          (m : ℝ) := by
        rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          hsum_shift, sum_W_eq_one (show 1 ≤ m by omega)]
        ring
      rw [hsimp, one_div_mul_cancel hmpos.ne']
    apply eq_of_abs_sub_nonpos
    by_contra hpos
    have hε : 0 < |(∫ z in (0 : ℝ)..1, Φ z) - 1| := lt_of_not_ge hpos
    obtain ⟨M, hM⟩ := hΦ_unif (|(∫ z in (0 : ℝ)..1, Φ z) - 1| / 2) (by linarith)
    set m := max M 2
    have hmM : M ≤ m := le_max_left _ _
    have hm2 : 2 ≤ m := le_max_right _ _
    have hpm_cont : Continuous (phiInterp m) := by
      have hml := (phiInterp_bounds_and_lip hCs hCl hsup hlip hm2).2
      rw [Metric.continuous_iff]
      intro x δ hδ
      refine ⟨δ / (C_Lip + 1), by positivity, fun y hy ↦ ?_⟩
      rw [Real.dist_eq] at hy ⊢
      calc
        |phiInterp m y - phiInterp m x| ≤ C_Lip * |y - x| := hml y x
        _ < (C_Lip + 1) * (δ / (C_Lip + 1)) :=
          mul_lt_mul_of_le_of_lt_of_nonneg_of_pos (by linarith) hy (abs_nonneg _) (by positivity)
        _ = δ := mul_div_cancel₀ _ (by positivity)
    have hint_diff : |(∫ z in (0 : ℝ)..1, phiInterp m z) - (∫ z in (0 : ℝ)..1, Φ z)| ≤
        |(∫ z in (0 : ℝ)..1, Φ z) - 1| / 2 := by
      rw [← intervalIntegral.integral_sub (hpm_cont.intervalIntegrable 0 1)
        (hΦ_cont.intervalIntegrable 0 1)]
      rw [← Real.norm_eq_abs]
      calc
        ‖∫ z in (0 : ℝ)..1, (phiInterp m z - Φ z)‖
            ≤ ∫ _z in (0 : ℝ)..1, (|(∫ z in (0 : ℝ)..1, Φ z) - 1| / 2) := by
          refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one ?_
            (continuous_const.intervalIntegrable 0 1)
          filter_upwards with z _; exact (hM m hmM z).le
        _ = |(∫ z in (0 : ℝ)..1, Φ z) - 1| / 2 := by simp
    rw [hstep_int m hm2, abs_sub_comm] at hint_diff
    linarith
  have hΦ_mode1 : (∫ z in (0 : ℝ)..1, (Φ z : ℂ) * eChar z) = cLim (-1) := by
    let g : ℝ → ℂ := fun z ↦ (Φ z : ℂ) * eChar z
    have hg_cont : Continuous g := by simp only [g, eChar]; fun_prop
    have hg_per : Function.Periodic g 1 := by
      intro z; dsimp only [g]; rw [hΦ_per z, ← Int.cast_one, eChar_add_int]
    have hΦ_sup : ∀ z : ℝ, Φ z ≤ C_sup := by
      intro z
      refine le_of_tendsto (hΦ_pt z) ?_
      filter_upwards [Filter.eventually_ge_atTop 2] with k hk
      exact ((phiInterp_bounds_and_lip hCs hCl hsup hlip hk).1 z).2
    set Lg : ℝ := C_Lip + 2 * Real.pi * (C_sup + 1)
    have hLg : 0 < Lg := by positivity
    have hg_lip : ∀ x y : ℝ, ‖g x - g y‖ ≤ Lg * |x - y| := by
      intro x y
      have hsplit : g x - g y =
          (((Φ x - Φ y : ℝ) : ℂ)) * eChar x + (Φ y : ℂ) * (eChar x - eChar y) := by
        simp only [g, Complex.ofReal_sub]; ring
      have he_lip : ‖eChar x - eChar y‖ ≤ 2 * Real.pi * |x - y| := by
        have : eChar x - eChar y = eChar y * (eChar (x - y) - 1) := by
          rw [mul_sub, mul_one, ← eChar_add, add_sub_cancel]
        rw [this, norm_mul, norm_eChar, one_mul]
        have he2 : eChar (x - y) =
            Complex.exp (((2 * Real.pi * (x - y) : ℝ) : ℂ) * Complex.I) := by
          simp only [eChar]; push_cast; ring_nf
        rw [he2]
        exact (norm_exp_I_sub_one_le _).trans (by
          rw [abs_mul, abs_of_pos (by positivity)])
      rw [hsplit]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, norm_eChar, mul_one, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_real, Real.norm_of_nonneg (hΦ_nonneg y)]
      have h1 := hΦ_lip x y
      have h2 : Φ y * ‖eChar x - eChar y‖ ≤ (C_sup + 1) * (2 * Real.pi * |x - y|) :=
        mul_le_mul (by linarith [hΦ_sup y]) he_lip (norm_nonneg _) (by positivity)
      simp only [Lg]; linarith
    have hriem : Tendsto (rotFourier (-1)) atTop (𝓝 (∫ z in (0 : ℝ)..1, g z)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨M₁, hM₁⟩ := hΦ_unif (ε / 2) (by linarith)
      obtain ⟨M₂, hM₂⟩ := exists_nat_gt (2 * Lg / ε)
      refine ⟨max (max M₁ M₂) 2, fun m hm ↦ ?_⟩
      have hmM₁ : M₁ ≤ m := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hm)
      have hmM₂ : M₂ ≤ m := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hm)
      have hm2 : 2 ≤ m := le_trans (le_max_right _ _) hm
      have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
      set H := harmSum (m - 1)
      have hrot_eq : rotFourier (-1) m =
          ∑ r ∈ Finset.range m, ((1 / (m : ℝ) : ℝ) : ℂ) *
            ((phiInterp m (H - (r : ℝ) / (m : ℝ)) : ℝ) : ℂ) *
            eChar (H - (r : ℝ) / (m : ℝ)) := by
        simp only [rotFourier, fourierW, Int.cast_neg, Int.cast_one, neg_neg, one_mul,
          neg_one_mul, Finset.mul_sum, H]
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        rw [Finset.mem_range] at hr
        rw [phiInterp_node (by omega) hr]
        have hmne : ((m : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hmpos.ne'
        have h1 : ((1 / (m : ℝ) : ℝ) : ℂ) * (((m : ℝ) * W m r : ℝ) : ℂ) = (W m r : ℂ) := by
          rw [← Complex.ofReal_mul]; congr 1; field_simp [hmpos.ne']
        rw [h1, mul_comm (eChar (harmSum (m - 1))), mul_assoc, ← eChar_add]
        congr 2; ring
      let rsum : ℂ := ∑ r ∈ Finset.range m,
        ((1 / (m : ℝ) : ℝ) : ℂ) * g (H - (r : ℝ) / (m : ℝ))
      have hd1 : ‖rotFourier (-1) m - rsum‖ < ε / 2 := by
        have hsub_eq : rotFourier (-1) m - rsum = ∑ r ∈ Finset.range m,
            (((1 / (m : ℝ) : ℝ) : ℂ) *
              ((phiInterp m (H - (r : ℝ) / (m : ℝ)) : ℝ) : ℂ) *
              eChar (H - (r : ℝ) / (m : ℝ)) -
            ((1 / (m : ℝ) : ℝ) : ℂ) *
              ((Φ (H - (r : ℝ) / (m : ℝ)) : ℝ) : ℂ) *
              eChar (H - (r : ℝ) / (m : ℝ))) := by
          rw [hrot_eq]; simp only [rsum, g, ← Finset.sum_sub_distrib, mul_assoc]
        rw [hsub_eq]
        calc
          ‖∑ r ∈ Finset.range m,
              (((1 / (m : ℝ) : ℝ) : ℂ) *
                ((phiInterp m (H - (r : ℝ) / (m : ℝ)) : ℝ) : ℂ) *
                eChar (H - (r : ℝ) / (m : ℝ)) -
              ((1 / (m : ℝ) : ℝ) : ℂ) *
                ((Φ (H - (r : ℝ) / (m : ℝ)) : ℝ) : ℂ) *
                eChar (H - (r : ℝ) / (m : ℝ)))‖
              ≤ ∑ r ∈ Finset.range m, (1 / (m : ℝ)) *
                |phiInterp m (H - (r : ℝ) / (m : ℝ)) - Φ (H - (r : ℝ) / (m : ℝ))| := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
            have hfac : ((1 / (m : ℝ) : ℝ) : ℂ) *
                ((phiInterp m (H - (r : ℝ) / (m : ℝ)) : ℝ) : ℂ) *
                eChar (H - (r : ℝ) / (m : ℝ)) -
                ((1 / (m : ℝ) : ℝ) : ℂ) * ((Φ (H - (r : ℝ) / (m : ℝ)) : ℝ) : ℂ) *
                eChar (H - (r : ℝ) / (m : ℝ)) =
                ((1 / (m : ℝ) : ℝ) : ℂ) *
                  (((phiInterp m (H - (r : ℝ) / (m : ℝ)) -
                    Φ (H - (r : ℝ) / (m : ℝ)) : ℝ) : ℂ)) *
                  eChar (H - (r : ℝ) / (m : ℝ)) := by push_cast; ring
            rw [hfac, norm_mul, norm_mul, norm_eChar, mul_one, Complex.norm_real,
              Real.norm_of_nonneg (by positivity), Complex.norm_real, Real.norm_eq_abs]
          _ < ∑ _r ∈ Finset.range m, (1 / (m : ℝ)) * (ε / 2) := by
            refine Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega))
              fun r _ ↦ mul_lt_mul_of_pos_left (hM₁ m hmM₁ _) (by positivity)
          _ = ε / 2 := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            field_simp [hmpos.ne']
      have hint_eq : (∫ z in (0 : ℝ)..1, g z) =
          ∑ r ∈ Finset.range m,
            ∫ u in ((r : ℝ) / (m : ℝ))..(((r + 1 : ℕ) : ℝ) / (m : ℝ)), g (H - u) := by
        have hsh : (∫ z in (0 : ℝ)..1, g z) = ∫ u in (0 : ℝ)..1, g (H - u) := by
          rw [intervalIntegral.integral_comp_sub_left g H, sub_zero]
          simpa [sub_add_cancel] using (periodic_one_integral_eq hg_per hg_cont (H - 1)).symm
        rw [hsh]
        have hpart : ∀ k : ℕ, (∫ u in (0 : ℝ)..((k : ℝ) / (m : ℝ)), g (H - u)) =
            ∑ r ∈ Finset.range k,
              ∫ u in ((r : ℝ) / (m : ℝ))..(((r + 1 : ℕ) : ℝ) / (m : ℝ)), g (H - u) := by
          intro k
          induction k with
          | zero => simp
          | succ k ih =>
            have hadj := intervalIntegral.integral_add_adjacent_intervals
              (f := fun u ↦ g (H - u)) (a := (0 : ℝ)) (b := (k : ℝ) / (m : ℝ))
              (c := ((k + 1 : ℕ) : ℝ) / (m : ℝ)) (μ := MeasureTheory.volume)
              ((hg_cont.comp (continuous_const.sub continuous_id)).intervalIntegrable _ _)
              ((hg_cont.comp (continuous_const.sub continuous_id)).intervalIntegrable _ _)
            rw [Finset.sum_range_succ, ← ih, hadj]
        simpa [div_self hmpos.ne'] using hpart m
      have hd2 : ‖rsum - ∫ z in (0 : ℝ)..1, g z‖ < ε / 2 := by
        rw [hint_eq]
        have hconst_int : ∀ r : ℕ,
            ((1 / (m : ℝ) : ℝ) : ℂ) * g (H - (r : ℝ) / (m : ℝ)) =
              ∫ _u in ((r : ℝ) / (m : ℝ))..(((r + 1 : ℕ) : ℝ) / (m : ℝ)),
                g (H - (r : ℝ) / (m : ℝ)) := by
          intro r
          rw [intervalIntegral.integral_const, Complex.real_smul]
          congr 2; push_cast; field_simp [hmpos.ne']; ring
        simp only [rsum, hconst_int, ← Finset.sum_sub_distrib]
        have hLinv : Lg / (m : ℝ) < ε / 2 := by
          have : 2 * Lg / ε < (m : ℝ) := lt_of_lt_of_le hM₂ (by exact_mod_cast hmM₂)
          rw [div_lt_div_iff₀ hmpos (by norm_num)]
          have h' := (div_lt_iff₀ hε).mp this
          linarith
        calc
          ‖∑ r ∈ Finset.range m,
              ((∫ _u in ((r : ℝ) / (m : ℝ))..(((r + 1 : ℕ) : ℝ) / (m : ℝ)),
                  g (H - (r : ℝ) / (m : ℝ))) -
                ∫ u in ((r : ℝ) / (m : ℝ))..(((r + 1 : ℕ) : ℝ) / (m : ℝ)), g (H - u))‖
              ≤ ∑ r ∈ Finset.range m, (1 / (m : ℝ)) * (Lg / (m : ℝ)) := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
            have hsub_i := (intervalIntegral.integral_sub
              (a := (r : ℝ) / (m : ℝ)) (b := ((r + 1 : ℕ) : ℝ) / (m : ℝ))
              (μ := MeasureTheory.volume)
              (f := fun _ ↦ g (H - (r : ℝ) / (m : ℝ))) (g := fun u ↦ g (H - u))
              (continuous_const.intervalIntegrable _ _)
              ((hg_cont.comp (continuous_const.sub continuous_id)).intervalIntegrable _ _)).symm
            rw [hsub_i]
            have hle_ab : (r : ℝ) / (m : ℝ) ≤ ((r + 1 : ℕ) : ℝ) / (m : ℝ) :=
              div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ r) hmpos.le
            calc
              ‖∫ u in ((r : ℝ) / (m : ℝ))..(((r + 1 : ℕ) : ℝ) / (m : ℝ)),
                  (g (H - (r : ℝ) / (m : ℝ)) - g (H - u))‖
                  ≤ ∫ _u in ((r : ℝ) / (m : ℝ))..(((r + 1 : ℕ) : ℝ) / (m : ℝ)),
                      (Lg / (m : ℝ)) := by
                refine intervalIntegral.norm_integral_le_of_norm_le hle_ab ?_
                  (continuous_const.intervalIntegrable _ _)
                filter_upwards with u hu
                rw [Set.mem_Ioc] at hu
                have hud : |(H - (r : ℝ) / (m : ℝ)) - (H - u)| ≤ 1 / (m : ℝ) := by
                  rw [show (H - (r : ℝ) / (m : ℝ)) - (H - u) = u - (r : ℝ) / (m : ℝ) by ring,
                    abs_of_pos (sub_pos.mpr hu.1)]
                  have : ((r + 1 : ℕ) : ℝ) / (m : ℝ) - (r : ℝ) / (m : ℝ) = 1 / (m : ℝ) := by
                    push_cast; field_simp [hmpos.ne']; ring
                  linarith [hu.2]
                calc
                  ‖g (H - (r : ℝ) / (m : ℝ)) - g (H - u)‖
                      ≤ Lg * (1 / (m : ℝ)) :=
                    (hg_lip _ _).trans (mul_le_mul_of_nonneg_left hud hLg.le)
                  _ = Lg / (m : ℝ) := by ring
              _ = (1 / (m : ℝ)) * (Lg / (m : ℝ)) := by
                rw [intervalIntegral.integral_const, smul_eq_mul]
                congr 1; push_cast; field_simp [hmpos.ne']; ring
          _ = Lg / (m : ℝ) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            field_simp [hmpos.ne']
          _ < ε / 2 := hLinv
      rw [dist_eq_norm]
      calc
        ‖rotFourier (-1) m - ∫ z in (0 : ℝ)..1, g z‖
            = ‖(rotFourier (-1) m - rsum) + (rsum - ∫ z in (0 : ℝ)..1, g z)‖ := by ring_nf
        _ ≤ ‖rotFourier (-1) m - rsum‖ + ‖rsum - ∫ z in (0 : ℝ)..1, g z‖ := norm_add_le _ _
        _ < ε / 2 + ε / 2 := add_lt_add hd1 hd2
        _ = ε := add_halves ε
    exact tendsto_nhds_unique hriem (tendsto_rotFourier (-1))
  let Ψ : ℝ → ℝ := fun z ↦ Φ (z + γ)
  have hΨ_lip : ∀ x y : ℝ, |Ψ x - Ψ y| ≤ C_Lip * |x - y| := by
    intro x y; simpa [Ψ] using hΦ_lip (x + γ) (y + γ)
  have hΨ_cont : Continuous Ψ := hΦ_cont.comp (continuous_id.add continuous_const)
  have hΨ_per : Function.Periodic Ψ 1 := by
    intro z; simp only [Ψ, show z + 1 + γ = (z + γ) + 1 by ring, hΦ_per _]
  have hΨ_nonneg : ∀ z : ℝ, 0 ≤ Ψ z := fun z ↦ hΦ_nonneg (z + γ)
  have hΨ_mean : (∫ z in (0 : ℝ)..1, Ψ z) = 1 := by
    simp only [Ψ]
    rw [intervalIntegral.integral_comp_add_right Φ γ, zero_add, add_comm 1 γ,
      periodic_one_integral_eq hΦ_per hΦ_cont γ, hΦ_mean]
  have hΨ_mode : (1 : ℝ) / 50 ≤
      ‖∫ z in (0 : ℝ)..1, (Ψ z : ℂ) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (z : ℂ))‖ := by
    have heq : (∫ z in (0 : ℝ)..1,
        (Ψ z : ℂ) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (z : ℂ))) =
        eChar (-γ) * ∫ u in (0 : ℝ)..1, (Φ u : ℂ) * eChar u := by
      have h1 : ∀ z : ℝ, (Ψ z : ℂ) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (z : ℂ)) =
          eChar (-γ) * ((Φ (z + γ) : ℂ) * eChar (z + γ)) := by
        intro z
        change (Φ (z + γ) : ℂ) * eChar z = eChar (-γ) * ((Φ (z + γ) : ℂ) * eChar (z + γ))
        rw [← mul_left_comm, ← eChar_add, show -γ + (z + γ) = z by ring, mul_comm]
      simp_rw [h1, intervalIntegral.integral_const_mul]
      congr 1
      let f : ℝ → ℂ := fun u ↦ (Φ u : ℂ) * eChar u
      have hf_per : Function.Periodic f 1 := by
        intro u; dsimp only [f]; rw [hΦ_per u, ← Int.cast_one, eChar_add_int]
      change (∫ z in (0 : ℝ)..1, f (z + γ)) = ∫ u in (0 : ℝ)..1, f u
      have hf_cont : Continuous f := by simp only [f, eChar]; fun_prop
      rw [intervalIntegral.integral_comp_add_right f γ, zero_add, add_comm 1 γ,
        periodic_one_integral_eq hf_per hf_cont γ]
    rw [heq, norm_mul, norm_eChar, one_mul, hΦ_mode1, cLim_neg, RCLike.norm_conj]
    exact norm_cLim_one_ge
  have hΨ_unif : ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ n, N₀ ≤ n → ∀ k, 1 ≤ k → k ≤ n →
      |(n : ℝ) * s 1 n k - Ψ (Real.log (n : ℝ) - ((k - 1 : ℕ) : ℝ) / (n : ℝ))| < ε := by
    intro ε hε
    obtain ⟨M₁, hM₁⟩ := hΦ_unif (ε / 2) (by linarith)
    obtain ⟨M₂, hM₂⟩ := Metric.tendsto_atTop.mp hγ (ε / (2 * C_Lip)) (by positivity)
    refine ⟨max (max M₁ M₂) 1, fun n hn k hk1 hk2 ↦ ?_⟩
    have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
    have hnM₁ : M₁ ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hn)
    have hnM₂ : M₂ ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hn)
    rw [s_one_eq_W hk1 hk2, ← phiInterp_node hn1 (by omega : k - 1 < n)]
    set z₁ := harmSum (n - 1) - ((k - 1 : ℕ) : ℝ) / (n : ℝ)
    set z₂ := Real.log (n : ℝ) - ((k - 1 : ℕ) : ℝ) / (n : ℝ) + γ
    have h1 : |phiInterp n z₁ - Φ z₁| < ε / 2 := hM₁ n hnM₁ z₁
    have h2 : |Φ z₁ - Φ z₂| < ε / 2 := by
      have hg : |(harmSum (n - 1) - Real.log (n : ℝ)) - γ| < ε / (2 * C_Lip) := by
        have h := hM₂ n hnM₂; rwa [Real.dist_eq] at h
      have hsub : z₁ - z₂ = (harmSum (n - 1) - Real.log (n : ℝ)) - γ := by
        simp only [z₁, z₂]; ring
      calc
        |Φ z₁ - Φ z₂| ≤ C_Lip * |z₁ - z₂| := hΦ_lip z₁ z₂
        _ < C_Lip * (ε / (2 * C_Lip)) := by rw [hsub]; exact mul_lt_mul_of_pos_left hg hCl
        _ = ε / 2 := by field_simp [hCl.ne']
    have htri := abs_sub_le (phiInterp n z₁) (Φ z₁) (Φ z₂)
    change |phiInterp n z₁ - Φ z₂| < ε
    linarith
  exact ⟨Ψ, C_Lip, hCl, hΨ_lip, hΨ_cont, hΨ_per, hΨ_nonneg, hΨ_mean, hΨ_mode, hΨ_unif⟩

/-! ## Section 5: Asymptotic dynamics of `B(n)`, oscillation, and resolution of MO 363032 -/

private lemma periodic_exists_lt_one_and_gt_one {Ψ : ℝ → ℝ} (hcont : Continuous Ψ)
    (hper : Function.Periodic Ψ 1) (hmean : (∫ z in (0 : ℝ)..1, Ψ z) = 1)
    (hmode : (1 : ℝ) / 50 ≤
      ‖∫ z in (0 : ℝ)..1, (Ψ z : ℂ) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (z : ℂ))‖) :
    (∃ zmin : ℝ, Ψ zmin < 1) ∧ BddAbove (Set.range Ψ) ∧ 1 < sSup (Set.range Ψ) := by
  have hne_const : ∃ z₀ ∈ Set.Icc (0 : ℝ) 1, Ψ z₀ ≠ 1 := by
    by_contra hall
    have heq : ∀ z ∈ Set.Icc (0 : ℝ) 1, Ψ z = 1 := by
      intro z hz; by_contra h; exact hall ⟨z, hz, h⟩
    have hint0 : (∫ z in (0 : ℝ)..1,
        (Ψ z : ℂ) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (z : ℂ))) = 0 := by
      have hcongr : (∫ z in (0 : ℝ)..1,
          (Ψ z : ℂ) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (z : ℂ))) =
          ∫ z in (0 : ℝ)..1, Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (z : ℂ)) := by
        refine intervalIntegral.integral_congr fun z hz ↦ ?_
        rw [Set.uIcc_of_le zero_le_one] at hz
        rw [heq z hz, Complex.ofReal_one, one_mul]
      rw [hcongr]
      set c : ℂ := 2 * (Real.pi : ℂ) * Complex.I
      have hc : c ≠ 0 := by simp [c, Real.pi_ne_zero, Complex.I_ne_zero]
      have hd : ∀ z ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun x : ℝ ↦ Complex.exp (c * (x : ℂ)) / c)
            (Complex.exp (c * (z : ℂ))) z := by
        intro z _
        simpa [mul_div_cancel_left₀ _ hc] using (hasDerivAt_exp_c_mul c z).div_const c
      have hce : Continuous (fun x : ℝ ↦ Complex.exp (c * (x : ℂ))) := by fun_prop
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hce.intervalIntegrable 0 1)]
      simp [c, Complex.exp_two_pi_mul_I]
    rw [hint0, norm_zero] at hmode
    linarith
  obtain ⟨Mmax, hMmax_mem, hMmax⟩ :=
    isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr zero_le_one) hcont.continuousOn
  obtain ⟨Mmin, hMmin_mem, hMmin⟩ :=
    isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr zero_le_one) hcont.continuousOn
  have hall_le : ∀ z : ℝ, Ψ z ≤ Ψ Mmax := by
    intro z
    have hfr : Int.fract z ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨Int.fract_nonneg z, (Int.fract_lt_one z).le⟩
    have hz : Ψ z = Ψ (Int.fract z) := by
      conv_lhs => rw [(Int.fract_add_floor z).symm]
      have hp := hper.int_mul ⌊z⌋ (Int.fract z); rwa [mul_one] at hp
    rw [hz]; exact hMmax hfr
  have hbdd : BddAbove (Set.range Ψ) := ⟨Ψ Mmax, by rintro _ ⟨z, rfl⟩; exact hall_le z⟩
  have hsup_eq : sSup (Set.range Ψ) = Ψ Mmax :=
    le_antisymm (csSup_le (Set.range_nonempty Ψ) (by rintro _ ⟨z, rfl⟩; exact hall_le z))
      (le_csSup hbdd ⟨Mmax, rfl⟩)
  have hmin_lt : Ψ Mmin < 1 := by
    by_contra hge
    have hge1 : ∀ z ∈ Set.Icc (0 : ℝ) 1, 1 ≤ Ψ z := fun z hz ↦
      le_trans (le_of_not_gt hge) (hMmin hz)
    obtain ⟨z₀, hz₀, hne⟩ := hne_const
    have hgt : 1 < Ψ z₀ := lt_of_le_of_ne (hge1 z₀ hz₀) hne.symm
    have hsub_int : 0 < ∫ z in (0 : ℝ)..1, (Ψ z - 1) := by
      rw [intervalIntegral.integral_of_le zero_le_one]
      have hpos_open : ∃ δ > 0, ∀ z ∈ Set.Icc (0 : ℝ) 1, |z - z₀| < δ →
          (Ψ z₀ - 1) / 2 ≤ Ψ z - 1 := by
        obtain ⟨δ, hδ, hd⟩ := Metric.continuous_iff.mp hcont z₀ ((Ψ z₀ - 1) / 2) (by linarith)
        refine ⟨δ, hδ, fun z _ hz ↦ ?_⟩
        have := hd z (by rwa [Real.dist_eq])
        rw [Real.dist_eq] at this; linarith [abs_lt.mp this]
      obtain ⟨δ, hδ, hd⟩ := hpos_open
      set a := max (0 : ℝ) (z₀ - δ / 2)
      set b := min (1 : ℝ) (z₀ + δ / 2)
      have hab : a < b := by
        rw [Set.mem_Icc] at hz₀
        simp only [a, b, lt_min_iff, max_lt_iff]
        exact ⟨⟨by norm_num, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      have hsub : Set.Ioc a b ⊆ Set.Ioc (0 : ℝ) 1 := fun z hz ↦
        ⟨lt_of_le_of_lt (le_max_left _ _) hz.1, le_trans hz.2 (min_le_left _ _)⟩
      have hint_full : MeasureTheory.IntegrableOn (fun z ↦ Ψ z - 1) (Set.Ioc 0 1) :=
        ((hcont.sub continuous_const).intervalIntegrable 0 1).1
      calc
        0 < ((Ψ z₀ - 1) / 2) * (b - a) := by positivity
        _ = ∫ _z in Set.Ioc a b, (Ψ z₀ - 1) / 2 := by
          rw [MeasureTheory.setIntegral_const, Real.volume_real_Ioc_of_le hab.le, smul_eq_mul,
            mul_comm]
        _ ≤ ∫ z in Set.Ioc a b, (Ψ z - 1) := by
          refine MeasureTheory.setIntegral_mono_on
            (MeasureTheory.integrableOn_const (by simp)) (hint_full.mono_set hsub)
            measurableSet_Ioc fun z hz ↦ ?_
          have hz1 : z ∈ Set.Icc (0 : ℝ) 1 := ⟨(hsub hz).1.le, (hsub hz).2⟩
          have habs : |z - z₀| < δ := by
            rw [abs_lt]
            have : z₀ - δ / 2 < z := lt_of_le_of_lt (le_max_right _ _) hz.1
            have : z ≤ z₀ + δ / 2 := le_trans hz.2 (min_le_right _ _)
            constructor <;> linarith
          exact hd z hz1 habs
        _ ≤ ∫ z in Set.Ioc (0 : ℝ) 1, (Ψ z - 1) :=
          MeasureTheory.setIntegral_mono_set hint_full
            ((MeasureTheory.ae_restrict_iff' measurableSet_Ioc).mpr
              (Filter.Eventually.of_forall fun z hz ↦
                sub_nonneg.mpr (hge1 z ⟨hz.1.le, hz.2⟩)))
            (Filter.Eventually.of_forall hsub)
    rw [intervalIntegral.integral_sub (hcont.intervalIntegrable 0 1)
      (continuous_const.intervalIntegrable 0 1), hmean] at hsub_int
    simp at hsub_int
  have hmax_gt : 1 < Ψ Mmax := by
    by_contra hle
    have hle1 : ∀ z ∈ Set.Icc (0 : ℝ) 1, Ψ z ≤ 1 := fun z hz ↦
      le_trans (hMmax hz) (le_of_not_gt hle)
    have hsub_int : 0 < ∫ z in (0 : ℝ)..1, (1 - Ψ z) := by
      rw [intervalIntegral.integral_of_le zero_le_one]
      obtain ⟨δ, hδ, hd⟩ := Metric.continuous_iff.mp hcont Mmin ((1 - Ψ Mmin) / 2) (by linarith)
      set a := max (0 : ℝ) (Mmin - δ / 2)
      set b := min (1 : ℝ) (Mmin + δ / 2)
      have hab : a < b := by
        rw [Set.mem_Icc] at hMmin_mem
        simp only [a, b, lt_min_iff, max_lt_iff]
        exact ⟨⟨by norm_num, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      have hsub : Set.Ioc a b ⊆ Set.Ioc (0 : ℝ) 1 := fun z hz ↦
        ⟨lt_of_le_of_lt (le_max_left _ _) hz.1, le_trans hz.2 (min_le_left _ _)⟩
      have hint_full : MeasureTheory.IntegrableOn (fun z ↦ 1 - Ψ z) (Set.Ioc 0 1) :=
        ((continuous_const.sub hcont).intervalIntegrable 0 1).1
      calc
        0 < ((1 - Ψ Mmin) / 2) * (b - a) := by positivity
        _ = ∫ _z in Set.Ioc a b, (1 - Ψ Mmin) / 2 := by
          rw [MeasureTheory.setIntegral_const, Real.volume_real_Ioc_of_le hab.le, smul_eq_mul,
            mul_comm]
        _ ≤ ∫ z in Set.Ioc a b, (1 - Ψ z) := by
          refine MeasureTheory.setIntegral_mono_on
            (MeasureTheory.integrableOn_const (by simp)) (hint_full.mono_set hsub)
            measurableSet_Ioc fun z hz ↦ ?_
          have habs : dist z Mmin < δ := by
            rw [Real.dist_eq, abs_lt]
            have : Mmin - δ / 2 < z := lt_of_le_of_lt (le_max_right _ _) hz.1
            have : z ≤ Mmin + δ / 2 := le_trans hz.2 (min_le_right _ _)
            constructor <;> linarith
          have := hd z habs
          rw [Real.dist_eq] at this; linarith [abs_lt.mp this]
        _ ≤ ∫ z in Set.Ioc (0 : ℝ) 1, (1 - Ψ z) :=
          MeasureTheory.setIntegral_mono_set hint_full
            ((MeasureTheory.ae_restrict_iff' measurableSet_Ioc).mpr
              (Filter.Eventually.of_forall fun z hz ↦
                sub_nonneg.mpr (hle1 z ⟨hz.1.le, hz.2⟩)))
            (Filter.Eventually.of_forall hsub)
    rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable 0 1)
      (hcont.intervalIntegrable 0 1), hmean] at hsub_int
    simp at hsub_int
  exact ⟨⟨Mmin, hmin_lt⟩, hbdd, hsup_eq ▸ hmax_gt⟩

/-- Modulo-`1` density of `Real.log n`: for every target `θ : ℝ`, `δ > 0`, and `N : ℕ`, there is
`n ≥ N` with `Int.fract (Real.log n - θ) < δ`. -/
private lemma exists_nat_log_mod_one (θ : ℝ) {δ : ℝ} (hδ : 0 < δ) (N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ 1 ≤ n ∧ ∃ m : ℤ, |Real.log (n : ℝ) - θ - (m : ℝ)| < δ := by
  obtain ⟨K, hK⟩ := exists_nat_gt (max (max (N : ℝ) 1) (1 / δ))
  have hKpos : 1 ≤ K := by
    have : (1 : ℝ) < (K : ℝ) := lt_of_le_of_lt (le_max_of_le_left (le_max_right _ _)) hK
    exact_mod_cast this.le
  obtain ⟨m, hm⟩ := exists_int_gt (Real.log (K : ℝ) - θ)
  let target : ℝ := θ + (m : ℝ)
  have hKt : Real.log (K : ℝ) < target := by simp only [target]; linarith
  let n : ℕ := ⌈Real.exp target⌉₊
  have hexp_le : Real.exp target ≤ (n : ℝ) := Nat.le_ceil _
  have hKn : K ≤ n := by
    have : (K : ℝ) < Real.exp target := by
      rw [← Real.log_lt_iff_lt_exp (by exact_mod_cast (show 0 < K by omega))]; exact hKt
    have : (K : ℝ) < (n : ℝ) := lt_of_lt_of_le this hexp_le
    exact_mod_cast this.le
  have hnN : N ≤ n := by
    have : (N : ℝ) < (K : ℝ) := lt_of_le_of_lt (le_max_of_le_left (le_max_left _ _)) hK
    have : N ≤ K := by exact_mod_cast this.le
    omega
  have hn1 : 1 ≤ n := le_trans hKpos hKn
  have hlt : (n : ℝ) < Real.exp target + 1 := Nat.ceil_lt_add_one (Real.exp_pos target).le
  have hlog_ge : target ≤ Real.log (n : ℝ) := by
    rw [← Real.log_exp target]
    exact Real.log_le_log (Real.exp_pos target) hexp_le
  have hlog_lt : Real.log (n : ℝ) < target + δ := by
    have hK_exp : (K : ℝ) < Real.exp target :=
      (Real.log_lt_iff_lt_exp (by exact_mod_cast (show 0 < K by omega))).mp hKt
    have hinv : 1 / Real.exp target < δ := by
      have : 1 / δ < (K : ℝ) := lt_of_le_of_lt (le_max_right _ _) hK
      have : 1 / δ < Real.exp target := lt_trans this hK_exp
      rw [div_lt_iff₀ (Real.exp_pos target)]
      have h2 := (div_lt_iff₀ hδ).mp this
      linarith [mul_comm δ (Real.exp target)]
    have h1 : Real.log (n : ℝ) - target < Real.log (1 + 1 / Real.exp target) := by
      have hlt' : (n : ℝ) / Real.exp target < 1 + 1 / Real.exp target := by
        rw [div_lt_iff₀ (Real.exp_pos target), add_mul, one_mul,
          one_div_mul_cancel (Real.exp_pos target).ne']
        exact hlt
      have hlogd : Real.log ((n : ℝ) / Real.exp target) = Real.log (n : ℝ) - target := by
        rw [Real.log_div (by positivity) (Real.exp_pos target).ne', Real.log_exp]
      rw [← hlogd]
      exact Real.log_lt_log (by positivity) hlt'
    have h2 : Real.log (1 + 1 / Real.exp target) ≤ 1 / Real.exp target := by
      linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + 1 / Real.exp target by positivity)]
    linarith
  refine ⟨n, hnN, hn1, m, ?_⟩
  rw [show Real.log (n : ℝ) - θ - (m : ℝ) = Real.log (n : ℝ) - target by simp [target]; ring,
    abs_of_nonneg (by linarith)]
  linarith

/-- At `p = 1`, for every maximizer sequence `B(n)` (`∀ n ≥ 1, IsBest 1 n (B n)`), the maximum
scaled winning probability `n * s(1, n, B(n))` converges to `M_* = sSup (range Ψ) > 1`. -/
theorem best_scaled_prob_tendsto :
    ∃ Mstar : ℝ, 1 < Mstar ∧
      ∀ B : ℕ → ℕ, (∀ n, 1 ≤ n → IsBest 1 n (B n)) →
        Tendsto (fun n : ℕ ↦ (n : ℝ) * s 1 n (B n)) atTop (𝓝 Mstar) := by
  obtain ⟨Ψ, L, hL, hlip, hcont, hper, _, hmean, hmode, hunif⟩ := uniform_log_periodic_profile
  obtain ⟨_, hbdd, hgt1⟩ := periodic_exists_lt_one_and_gt_one hcont hper hmean hmode
  obtain ⟨zstar, _, hzmax⟩ :=
    isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr zero_le_one) hcont.continuousOn
  have hall_le : ∀ z : ℝ, Ψ z ≤ Ψ zstar := by
    intro z
    have hz : Ψ z = Ψ (Int.fract z) := by
      conv_lhs => rw [(Int.fract_add_floor z).symm]
      have hp := hper.int_mul ⌊z⌋ (Int.fract z); rwa [mul_one] at hp
    rw [hz]; exact hzmax ⟨Int.fract_nonneg z, (Int.fract_lt_one z).le⟩
  have hsup_eq : sSup (Set.range Ψ) = Ψ zstar :=
    le_antisymm (csSup_le (Set.range_nonempty Ψ) (by rintro _ ⟨z, rfl⟩; exact hall_le z))
      (le_csSup hbdd ⟨zstar, rfl⟩)
  refine ⟨Ψ zstar, hsup_eq ▸ hgt1, fun B hB ↦ ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := hunif (ε / 2) (by linarith)
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (2 * L / ε)
  refine ⟨max (max N₁ N₂) 1, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hnN₁ : N₁ ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hn)
  have hnN₂ : N₂ ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hn)
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  obtain ⟨hb1, hb2, hbmax⟩ := hB n hn1
  have hupper : (n : ℝ) * s 1 n (B n) < Ψ zstar + ε := by
    have h1 := (abs_lt.mp (hN₁ n hnN₁ (B n) hb1 hb2)).2
    have h2 := hall_le (Real.log (n : ℝ) - ((B n - 1 : ℕ) : ℝ) / (n : ℝ))
    linarith
  have hlower : Ψ zstar - ε < (n : ℝ) * s 1 n (B n) := by
    set t : ℝ := Int.fract (Real.log (n : ℝ) - zstar)
    let r : ℕ := ⌊(n : ℝ) * t⌋₊
    have ht0 : 0 ≤ t := Int.fract_nonneg _
    have ht1 : t < 1 := Int.fract_lt_one _
    have hr_lt : r < n := (Nat.floor_lt (by positivity)).mpr (by nlinarith)
    have hdist : |t - (r : ℝ) / (n : ℝ)| ≤ 1 / (n : ℝ) := by
      have h1 : (r : ℝ) ≤ (n : ℝ) * t := Nat.floor_le (by positivity)
      have h2 : (n : ℝ) * t < (r : ℝ) + 1 := Nat.lt_floor_add_one _
      rw [abs_of_nonneg (by rw [sub_nonneg, div_le_iff₀ hnpos]; linarith)]
      rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hnpos]; linarith
    have hΨ_val : Ψ (Real.log (n : ℝ) - (r : ℝ) / (n : ℝ)) =
        Ψ (zstar + (t - (r : ℝ) / (n : ℝ))) := by
      set q : ℤ := ⌊Real.log (n : ℝ) - zstar⌋
      have : Real.log (n : ℝ) - (r : ℝ) / (n : ℝ) =
          (zstar + (t - (r : ℝ) / (n : ℝ))) + (q : ℝ) := by
        simp only [t, q, Int.fract]; ring
      rw [this]
      have hp := hper.int_mul q (zstar + (t - (r : ℝ) / (n : ℝ))); rwa [mul_one] at hp
    have hΨ_close : |Ψ (Real.log (n : ℝ) - (r : ℝ) / (n : ℝ)) - Ψ zstar| < ε / 2 := by
      rw [hΨ_val]
      have hLinv : L / (n : ℝ) < ε / 2 := by
        have : 2 * L / ε < (n : ℝ) := lt_of_lt_of_le hN₂ (by exact_mod_cast hnN₂)
        rw [div_lt_div_iff₀ hnpos (by norm_num)]
        have h' := (div_lt_iff₀ hε).mp this
        linarith
      calc
        |Ψ (zstar + (t - (r : ℝ) / (n : ℝ))) - Ψ zstar|
            ≤ L * |t - (r : ℝ) / (n : ℝ)| := by
          simpa [add_sub_cancel_left] using hlip (zstar + (t - (r : ℝ) / (n : ℝ))) zstar
        _ ≤ L * (1 / (n : ℝ)) := mul_le_mul_of_nonneg_left hdist hL.le
        _ = L / (n : ℝ) := by ring
        _ < ε / 2 := hLinv
    have h1 := (abs_lt.mp (hN₁ n hnN₁ (r + 1) (by omega) (by omega))).1
    rw [Nat.add_sub_cancel] at h1
    have h2 : (n : ℝ) * s 1 n (r + 1) ≤ (n : ℝ) * s 1 n (B n) :=
      mul_le_mul_of_nonneg_left (hbmax (r + 1) (by omega) (by omega)) hnpos.le
    have h3 := (abs_lt.mp hΨ_close).1
    linarith
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- Persistent macroscopic oscillation at `p = 1` (and for OEIS A336233): for every maximizer
sequence `B(n)` (`∀ n ≥ 1, IsBest 1 n (B n)`), `liminf (B(n) / n) < limsup (B(n) / n)`. -/
theorem liminf_lt_limsup_best_ratio_one (B : ℕ → ℕ)
    (hB : ∀ n, 1 ≤ n → IsBest 1 n (B n)) :
    Filter.liminf (fun n : ℕ ↦ (B n : ℝ) / (n : ℝ)) atTop <
      Filter.limsup (fun n : ℕ ↦ (B n : ℝ) / (n : ℝ)) atTop := by
  let f : ℕ → ℝ := fun n ↦ (B n : ℝ) / (n : ℝ)
  have hf_bdd_up : Filter.IsBoundedUnder (· ≤ ·) atTop f := by
    refine ⟨1, Filter.eventually_map.mpr (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)⟩
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    exact (div_le_one hnpos).mpr (by exact_mod_cast (hB n hn).2.1)
  have hf_bdd_lo : Filter.IsBoundedUnder (· ≥ ·) atTop f :=
    ⟨0, Filter.eventually_map.mpr (Filter.Eventually.of_forall fun _ ↦
      div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))⟩
  have hle : Filter.liminf f atTop ≤ Filter.limsup f atTop :=
    Filter.liminf_le_limsup hf_bdd_up hf_bdd_lo
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have htend : Tendsto f atTop (𝓝 (Filter.liminf f atTop)) :=
    tendsto_of_le_liminf_of_limsup_le le_rfl heq.symm.le hf_bdd_up hf_bdd_lo
  obtain ⟨Ψ, L, hL, hlip, hcont, hper, _, hmean, hmode, hunif⟩ := uniform_log_periodic_profile
  obtain ⟨⟨zmin, hzmin⟩, _, _⟩ := periodic_exists_lt_one_and_gt_one hcont hper hmean hmode
  set gap : ℝ := 1 - Ψ zmin
  have hgap : 0 < gap := by simp only [gap]; linarith
  set Llim : ℝ := Filter.liminf f atTop
  obtain ⟨N₁, hN₁⟩ := hunif (gap / 3) (by linarith)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp htend (gap / (9 * L)) (by positivity)
  obtain ⟨N₃, hN₃⟩ := exists_nat_gt (9 * L / gap)
  obtain ⟨n, hn, hn1, m, hm⟩ :=
    exists_nat_log_mod_one (zmin + Llim) (show 0 < gap / (9 * L) by positivity)
      (max (max N₁ N₂) N₃)
  have hnN₁ : N₁ ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hn)
  have hnN₂ : N₂ ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hn)
  have hnN₃ : N₃ ≤ n := le_trans (le_max_right _ _) hn
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  obtain ⟨hb1, hb2, hbmax⟩ := hB n hn1
  have havg_ge : 1 ≤ (n : ℝ) * s 1 n (B n) := by
    have := sum_s_eq_one (p := 1) zero_lt_one le_rfl hn1
    have hle_sum : ∑ k ∈ Finset.Icc 1 n, s 1 n k ≤ ∑ _k ∈ Finset.Icc 1 n, s 1 n (B n) :=
      Finset.sum_le_sum fun k hk ↦ hbmax k (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2
    rw [this, Finset.sum_const, Nat.card_Icc, show n + 1 - 1 = n by omega,
      nsmul_eq_mul] at hle_sum
    exact hle_sum
  have hclose1 : |(n : ℝ) * s 1 n (B n) -
      Ψ (Real.log (n : ℝ) - ((B n - 1 : ℕ) : ℝ) / (n : ℝ))| < gap / 3 :=
    hN₁ n hnN₁ (B n) hb1 hb2
  have hΨ_per_m : Ψ (zmin + (m : ℝ)) = Ψ zmin := by
    have hp := hper.int_mul m zmin; rwa [mul_one] at hp
  have hphase : |(Real.log (n : ℝ) - ((B n - 1 : ℕ) : ℝ) / (n : ℝ)) - (zmin + (m : ℝ))| <
      gap / (3 * L) := by
    have hsplit : (Real.log (n : ℝ) - ((B n - 1 : ℕ) : ℝ) / (n : ℝ)) - (zmin + (m : ℝ)) =
        (Real.log (n : ℝ) - (zmin + Llim) - (m : ℝ)) - (f n - Llim) + 1 / (n : ℝ) := by
      simp only [f, Nat.cast_sub hb1, Nat.cast_one]; field_simp [hnpos.ne']; ring
    have hf_d : |f n - Llim| < gap / (9 * L) := by simpa [Real.dist_eq] using hN₂ n hnN₂
    have hinv_d : 1 / (n : ℝ) < gap / (9 * L) := by
      have : 9 * L / gap < (n : ℝ) := lt_of_lt_of_le hN₃ (by exact_mod_cast hnN₃)
      rw [div_lt_div_iff₀ hnpos (by positivity)]
      have h' := (div_lt_iff₀ hgap).mp this
      linarith
    rw [hsplit]
    have ht1 : |((Real.log (n : ℝ) - (zmin + Llim) - (m : ℝ)) - (f n - Llim)) + 1 / (n : ℝ)| ≤
        |(Real.log (n : ℝ) - (zmin + Llim) - (m : ℝ)) - (f n - Llim)| + |1 / (n : ℝ)| :=
      abs_add_le _ _
    have ht2 : |(Real.log (n : ℝ) - (zmin + Llim) - (m : ℝ)) - (f n - Llim)| ≤
        |Real.log (n : ℝ) - (zmin + Llim) - (m : ℝ)| + |f n - Llim| := abs_sub _ _
    rw [abs_of_pos (one_div_pos.mpr hnpos)] at ht1
    have hsum3 : gap / (9 * L) + gap / (9 * L) + gap / (9 * L) = gap / (3 * L) := by ring
    linarith
  have hclose2 : |Ψ (Real.log (n : ℝ) - ((B n - 1 : ℕ) : ℝ) / (n : ℝ)) - Ψ zmin| < gap / 3 := by
    rw [← hΨ_per_m]
    calc
      |Ψ (Real.log (n : ℝ) - ((B n - 1 : ℕ) : ℝ) / (n : ℝ)) - Ψ (zmin + (m : ℝ))|
          ≤ L * |(Real.log (n : ℝ) - ((B n - 1 : ℕ) : ℝ) / (n : ℝ)) - (zmin + (m : ℝ))| :=
        hlip _ _
      _ < L * (gap / (3 * L)) := mul_lt_mul_of_pos_left hphase hL
      _ = gap / 3 := by field_simp [hL.ne']
  have hlt1 : (n : ℝ) * s 1 n (B n) < 1 := by
    have h1 := (abs_lt.mp hclose1).2
    have h2 := (abs_lt.mp hclose2).2
    simp only [gap] at h1 h2
    linarith
  linarith

/-- Disproof of the first question of MathOverflow 363032: at `p = 1`, for every choice `B(n)` of
a player with maximum winning probability in the `n`-player game, `B(n) / n` fails to converge. -/
theorem not_tendsto_best_ratio_one (B : ℕ → ℕ)
    (hB : ∀ n, 1 ≤ n → IsBest 1 n (B n)) :
    ¬ ∃ L : ℝ, Tendsto (fun n : ℕ ↦ (B n : ℝ) / (n : ℝ)) atTop (𝓝 L) := by
  rintro ⟨L, hL⟩
  have hlt := liminf_lt_limsup_best_ratio_one B hB
  rw [hL.liminf_eq, hL.limsup_eq] at hlt
  exact lt_irrefl L hlt

/-- Every finite `n`-player game (`n ≥ 1`) has a player with maximum winning probability. -/
theorem exists_best_seq (p : ℝ) : ∃ B : ℕ → ℕ, ∀ n, 1 ≤ n → IsBest p n (B n) := by
  have hex : ∀ n : ℕ, ∃ b : ℕ, 1 ≤ n → IsBest p n b := by
    intro n
    by_cases hn : 1 ≤ n
    · obtain ⟨b, hb, hbmax⟩ :=
        Finset.exists_max_image (Finset.Icc 1 n) (s p n) (Finset.nonempty_Icc.mpr hn)
      rw [Finset.mem_Icc] at hb
      exact ⟨b, fun _ ↦ ⟨hb.1, hb.2, fun k hk1 hk2 ↦ hbmax k (Finset.mem_Icc.mpr ⟨hk1, hk2⟩)⟩⟩
    · exact ⟨0, fun h ↦ absurd h hn⟩
  exact ⟨fun n ↦ (hex n).choose, fun n hn ↦ (hex n).choose_spec hn⟩

/-- Canonical negative resolution of MathOverflow 363032 (pure-ASCII namespace and theorem). -/
theorem mathoverflow_363032 :
    ¬ ((∀ p : ℝ, 0 < p → p ≤ 1 → ∀ B : ℕ → ℕ, (∀ n, 1 ≤ n → IsBest p n (B n)) →
          ∃ L : ℝ, Tendsto (fun n : ℕ ↦ (B n : ℝ) / n) atTop (𝓝 L)) ∧
        ∃ p₀ : ℝ, 0 < p₀ ∧ ∀ p : ℝ, 0 < p → p ≤ p₀ → ∀ B : ℕ → ℕ,
          (∀ n, 1 ≤ n → IsBest p n (B n)) → Tendsto (fun n : ℕ ↦ (B n : ℝ)) atTop (𝓝 1)) := by
  rintro ⟨hq1, _⟩
  obtain ⟨B, hB⟩ := exists_best_seq 1
  exact not_tendsto_best_ratio_one B hB (hq1 1 zero_lt_one le_rfl B hB)

end Mathoverflow363032



/-- Disproof of the universal convergence conjunction in MathOverflow 363032. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_363032.main) :=
  Mathoverflow363032.mathoverflow_363032
