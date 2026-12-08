import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Ring.SumsOfSquares
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Asymptotics.Defs

open MvPolynomial Filter
open scoped BigOperators Topology

abbrev BKPoly (n : ℕ) := MvPolynomial (Fin n) ℝ
abbrev BKPoint (n : ℕ) := Fin n → ℝ

def bkFeasible {n m : ℕ} (g : Fin m → BKPoly n) (x : BKPoint n) : Prop :=
  ∀ j, 0 ≤ eval x (g j)

def bkZeros {n m : ℕ} (g : Fin m → BKPoly n) (p : BKPoly n) : Set (BKPoint n) :=
  {x | bkFeasible g x ∧ eval x p = 0}

def bkPutinarAtMost {n m : ℕ} (g : Fin m → BKPoly n) (d : ℕ) (p : BKPoly n) : Prop :=
  ∃ (s₀ : BKPoly n) (s : Fin m → BKPoly n),
    IsSumSq s₀ ∧ (∀ j, IsSumSq (s j)) ∧
      s₀.totalDegree ≤ d ∧ (∀ j, (s j * g j).totalDegree ≤ d) ∧
      p = s₀ + ∑ j, s j * g j

noncomputable def bkCoeffL1 {n : ℕ} (p : BKPoly n) : ℝ :=
  ∑ α ∈ p.support, |p.coeff α|

noncomputable def bkGradient {n : ℕ} (p : BKPoly n) (x : BKPoint n) : BKPoint n :=
  fun i => deriv (fun t => eval (Function.update x i t) p) (x i)

noncomputable def bkHessian {n : ℕ} (p : BKPoly n) (x : BKPoint n) (i j : Fin n) : ℝ :=
  deriv (fun t => bkGradient p (Function.update x i t) j) (x i)

noncomputable def bkLagrangian {n m : ℕ} (g : Fin m → BKPoly n) (p : BKPoly n)
    (J : Finset (Fin m)) (multiplier : BKPoint m) : BKPoly n :=
  p - ∑ j ∈ J, C (multiplier j) * g j

def bkSupported {m : ℕ} (J : Finset (Fin m)) (w : BKPoint m) : Prop :=
  ∀ j ∉ J, w j = 0

noncomputable def bkNormal {n m : ℕ} (g : Fin m → BKPoly n) (x : BKPoint n)
    (J : Finset (Fin m)) (w : BKPoint m) : BKPoint n :=
  ∑ j ∈ J, w j • bkGradient (g j) x

def bkAdmissible {n m : ℕ} (g : Fin m → BKPoly n) (p : BKPoly n) (x : BKPoint n)
    (J : Finset (Fin m)) (multiplier : BKPoint m) : Prop :=
  (∀ j ∈ J, eval x (g j) = 0) ∧
    (∀ w, bkSupported J w → bkNormal g x J w = 0 → w = 0) ∧
    bkSupported J multiplier ∧ (∀ j ∈ J, 0 < multiplier j) ∧ bkNormal g x J multiplier = bkGradient p x

def bkTangent {n m : ℕ} (g : Fin m → BKPoly n) (x : BKPoint n)
    (J : Finset (Fin m)) (v : BKPoint n) : Prop :=
  ∀ j ∈ J, (∑ i, bkGradient (g j) x i * v i) = 0

noncomputable def bkHessianForm {n : ℕ} (p : BKPoly n) (x v : BKPoint n) : ℝ :=
  ∑ i, ∑ j, v i * bkHessian p x i j * v j

def bkBoundaryHessian {n m : ℕ} (g : Fin m → BKPoly n) (p : BKPoly n) : Prop :=
  (∀ x, bkFeasible g x → 0 ≤ eval x p) ∧
    ∀ x ∈ bkZeros g p, ∃ J multiplier, bkAdmissible g p x J multiplier ∧
      ∀ v, bkTangent g x J v → v ≠ 0 → 0 < bkHessianForm (bkLagrangian g p J multiplier) x v

noncomputable def bkSquaredNorm {n : ℕ} (v : BKPoint n) : ℝ :=
  ∑ i, v i ^ 2

/-- A common lower bound for the four local margins at an admissible subset.
Empty unit spheres and minima impose no bound. -/
def bkLocalMarginAtLeast {n m : ℕ} (g : Fin m → BKPoly n) (p : BKPoly n)
    (x : BKPoint n) (J : Finset (Fin m)) (multiplier : BKPoint m) (b : ℝ) : Prop :=
  (∀ w, bkSupported J w → bkSquaredNorm w = 1 →
    b ≤ Real.sqrt (bkSquaredNorm (bkNormal g x J w))) ∧
  (∀ j ∈ J, b * bkCoeffL1 p ≤ multiplier j) ∧
  (∀ v, bkTangent g x J v → bkSquaredNorm v = 1 →
    b * bkCoeffL1 p ≤ bkHessianForm (bkLagrangian g p J multiplier) x v) ∧
  (∀ j, eval x (g j) ≠ 0 → b ≤ eval x (g j))

def bkMarginBounds {n m : ℕ} (g : Fin m → BKPoly n) (p : BKPoly n) : Set ℝ :=
  {b | 0 ≤ b ∧ b ≤ 1 ∧
    ∀ x ∈ bkZeros g p, ∃ J multiplier, bkAdmissible g p x J multiplier ∧
      bkLocalMarginAtLeast g p x J multiplier b}

/-- The capped BHC margin as the supremum of simultaneous lower bounds. -/
noncomputable def bkBeta {n m : ℕ} (g : Fin m → BKPoly n) (p : BKPoly n) : ℝ :=
  sSup (insert 0 (bkMarginBounds g p))

noncomputable def bkKappa {n m : ℕ} (g : Fin m → BKPoly n) (p : BKPoly n) : ℝ :=
  1 / bkBeta g p

/-- Baldi–Kočvara Conjecture 3. On the domain of the SOS degree, record its
values by the least-cap relation. The right filter uses only positive parameters. -/
def wishpool_target_prop : Prop :=
  ∀ (n m : ℕ) (g : Fin m → BKPoly n) (f : ℝ → BKPoly n) (degree : ℝ → ℕ),
    (∀ ε : ℝ, 0 < ε → bkBoundaryHessian g (f ε) ∧
      IsLeast {d : ℕ | bkPutinarAtMost g d (f ε)} (degree ε)) →
    Tendsto (fun ε => bkKappa g (f ε)) (𝓝[>] (0 : ℝ)) atTop →
    ∃ a : ℝ, 0 < a ∧
      Asymptotics.IsBigO (𝓝[>] (0 : ℝ)) (fun ε => (degree ε : ℝ))
        (fun ε => bkKappa g (f ε) ^ a)
