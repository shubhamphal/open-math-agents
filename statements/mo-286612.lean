import Mathlib.Analysis.Complex.CauchyIntegral

namespace OMA.S_mo_286612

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

/-- The three-factor denominator of the dual `q_1 -> 0^+` asymptotic in property (4). -/
noncomputable def dualAsympDen (q₁ : ℝ) (x y z : ℂ) : ℂ :=
  (1 - (q₁ : ℂ) ^ ((x - y) / (2 * (Real.pi : ℂ) * Complex.I))) *
    (1 - (q₁ : ℂ) ^ ((z - x) / (2 * (Real.pi : ℂ) * Complex.I))) *
    (1 - (q₁ : ℂ) ^ ((y - z) / (2 * (Real.pi : ℂ) * Complex.I)))

/-- The full leading dual asymptotic expression of property (4). -/
noncomputable def dualAsympLeading (q₁ : ℝ) (x y z : ℂ) : ℂ :=
  Complex.exp (-((Real.pi : ℂ) * Complex.I) / 3) * (q₁ : ℂ) ^ (-2 / 9 : ℂ) *
    (dualAsympNum q₁ x y z / dualAsympDen q₁ x y z)

/-- The integrand of the `q`-analog of F. A. Smirnov's integral in equation (5). -/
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

/-- MathOverflow 286612: does there exist a closed-form finite rational combination `f_q(x, y, z)`
of modified Jacobi theta functions `theta_q` (with `q` entering solely as the base of `theta_q`)
that is symmetric in `(x, y, z)` and satisfies properties (1)--(4) together with the `q`-analog
(5) of F. A. Smirnov's integral? -/
theorem main :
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
  sorry

end OMA.S_mo_286612
