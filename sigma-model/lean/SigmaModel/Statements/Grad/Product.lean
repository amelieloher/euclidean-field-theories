module

public import SigmaModel.Defs.Grad.Weights

/-!
# u.grad.partialSums, p.grad.product/trace, p.grad.product/product
P2:L3467–3492. The trace prefix estimate and clock increment are the two
analytic inputs. The interval estimates are elementary summation lemmas.
-/

@[expose] public section

open SigmaModel.Grad
open scoped BigOperators

namespace SigmaModel

/-- The free trace is the spatial average of Paper 1's torus prediction variance.
P2:L3478–3481. The free covariance carrier is the actual ordinary free tower. -/
def GradTracePrefixes.Stmt : Prop :=
  ∀ φ, IsBump φ → ∀ F : FormClass,
    ∃ L₀ : ℕ, 2 ≤ L₀ ∧ ∀ L ≥ L₀,
    ∃ B : ℝ, 0 < B ∧
    ∀ (κ : ℕ → Lattice → ℝ) (C : ℕ → Lattice → Lattice → ℝ),
      (∀ j, IsForm F (κ j)) → IsFreeTower (fun _ => ordinaryGrid φ L) κ C →
    ∀ (J R : ℕ) [NeZero R], 0 < R → L^J ∣ R →
    ∀ m ≤ J,
      |(∑ j ∈ Finset.range m,
        (∑ x : Site R R, torusPredVar (fun _ => ordinaryGrid φ L) C 0 j
          (Periods.square R R) x) / (R : ℝ)^2) -
        m * Real.log L / (2 * Real.pi)| ≤ B

/-- The clock estimates of P2:L2959–2970 in the exact finite-sequence form
needed for the two product lemmas. The constants are fixed before J and H. -/
def GradClockBounds (n L J : ℕ) (H B ρ a : ℝ) (b : ℕ → ℝ) (Rbar : ℕ → ℕ) : Prop :=
  (∀ j ≤ J, H ≤ b j ∧ (H + (J-j : ℕ))/B ≤ b j ∧ b j ≤ B*(H+(J-j : ℕ))) ∧
  (∀ j < J, |b (j+1)-b j| ≤ B) ∧
  (∀ j < J, |b (j+1)-b j + stiffGamma n L +
      stiffGamma n L / (2*Real.pi*b j)| ≤
      B*(ρ^j + b j ^ (-(3/2 : ℝ)) + Real.exp (-a * Rbar (j+1)))) ∧
  ∃ m : ℕ, 0 < m ∧ ∀ j ≤ J, Rbar j = m * L^(J-j)

/-- P2:L3482–3486. No monotonicity of the stiffness sequence is needed. -/
def GradReciprocalSums.Stmt : Prop :=
  ∀ B p : ℝ, 1 ≤ B → 1 < p →
    ∃ C : ℝ, 0 < C ∧
    ∀ (J : ℕ) (H : ℝ) (b : ℕ → ℝ), 1 ≤ H →
      (∀ j ≤ J, (H + (J-j : ℕ))/B ≤ b j ∧ b j ≤ B*(H+(J-j : ℕ))) →
      (∀ j < J, |b (j+1)-b j| ≤ B) →
      ∀ i ≤ J,
        (∑ j ∈ Finset.range i, b j ^ (-p)) ≤ C*b i ^ (1-p) ∧
        (∑ j ∈ Finset.range i, |(b (j+1))⁻¹-(b j)⁻¹|) ≤ C/b i

/-- P2:L3469–3471, L3487–3490. Prefix errors of the reference free
trace suffice; all subintervals, including empty ones, are covered. -/
def GradTraceSum.Stmt : Prop :=
  ∀ (n L : ℕ), 3 ≤ n → 2 ≤ L →
    ∀ B ρ a : ℝ, 1 ≤ B → 0 < ρ → ρ < 1 → 0 < a →
    ∃ C H₀ : ℝ, 0 < C ∧ 1 ≤ H₀ ∧
    ∀ (J : ℕ) (H : ℝ) (b c c₀ : ℕ → ℝ) (Rbar : ℕ → ℕ), H₀ ≤ H →
      GradClockBounds n L J H B ρ a b Rbar →
      (∀ j < J, 0 ≤ c j ∧ c j ≤ B ∧ |c j-c₀ j| ≤ B/b j) →
      (∀ i ≤ J, |∑ j ∈ Finset.range i, (((n : ℝ)-2)*c₀ j-stiffGamma n L)| ≤ B) →
      ∀ l i : ℕ, l ≤ i → i ≤ J →
        |((n : ℝ)-2)*(∑ j ∈ Finset.Ico l i, c j/b j) -
          Real.log (b l/b i)| ≤ C/b i

/-- P2:L3472–3474, L3491. The enlargement E is fixed before H.
The inequality with an absolute logarithmic error is equivalent to the
printed exponential factor, since the multipliers and the strengths are positive. -/
def GradMultiplierProduct.Stmt : Prop :=
  ∀ (n L : ℕ), 3 ≤ n → 2 ≤ L →
    ∀ B E : ℝ, 1 ≤ B → 0 ≤ E →
    ∃ C H₀ : ℝ, 0 < C ∧ 1 ≤ H₀ ∧
    ∀ (J : ℕ) (H : ℝ) (b c : ℕ → ℝ), H₀ ≤ H →
      (∀ j ≤ J, H ≤ b j ∧ (H+(J-j : ℕ))/B ≤ b j ∧ b j ≤ B*(H+(J-j : ℕ))) →
      (∀ j < J, 0 ≤ c j ∧ c j ≤ B) →
      (∀ l i : ℕ, l ≤ i → i ≤ J →
        |((n : ℝ)-2)*(∑ j ∈ Finset.Ico l i, c j/b j) -
          Real.log (b l/b i)| ≤ B/b i) →
      let A := fun j => multiplier n L (b j) (c j) E
      let G := multiplierProduct A
      (∀ j < J, 0 < A j) ∧
      ∀ l i : ℕ, l ≤ i → i ≤ J →
        0 < G l ∧ 0 < G i ∧
        |Real.log (G i/G l / ((L : ℝ)^(2*(i-l)) * (b i/b l)))| ≤
          C*b i ^ (-(1/4 : ℝ))

/-- Both conclusions of p.grad.product with the same constants and the
same enlargement fixed before H. P2:L3467–3474. -/
def GradProductResult.Stmt : Prop :=
  ∀ (n L : ℕ), 3 ≤ n → 2 ≤ L →
    ∀ B ρ a E : ℝ, 1 ≤ B → 0 < ρ → ρ < 1 → 0 < a → 0 ≤ E →
    ∃ C H₀ : ℝ, 0 < C ∧ 1 ≤ H₀ ∧
    ∀ (J : ℕ) (H : ℝ) (b c c₀ : ℕ → ℝ) (Rbar : ℕ → ℕ), H₀ ≤ H →
      GradClockBounds n L J H B ρ a b Rbar →
      (∀ j < J, 0 ≤ c j ∧ c j ≤ B ∧ |c j-c₀ j| ≤ B/b j) →
      (∀ i ≤ J, |∑ j ∈ Finset.range i, (((n : ℝ)-2)*c₀ j-stiffGamma n L)| ≤ B) →
      let A := fun j => multiplier n L (b j) (c j) E
      let G := multiplierProduct A
      (∀ j < J, 0 < A j) ∧
      ∀ l i : ℕ, l ≤ i → i ≤ J →
        |((n : ℝ)-2)*(∑ j ∈ Finset.Ico l i, c j/b j) -
          Real.log (b l/b i)| ≤ C/b i ∧
        0 < G l ∧ 0 < G i ∧
        |Real.log (G i/G l / ((L : ℝ)^(2*(i-l)) * (b i/b l)))| ≤
          C*b i ^ (-(1/4 : ℝ))

end SigmaModel
