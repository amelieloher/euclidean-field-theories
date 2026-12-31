module

public import SigmaModel.Defs.Compact.Grid
public import SigmaModel.Defs.Grad.Weights

/-!
# u.gap.summability, u.gap.insert-product, u.gap.cost-absorb
P2:L6246–6327. Scalar inequalities on finite level sequences.
The constants of the normalized recurrences are independent of H.
-/

@[expose] public section

namespace SigmaModel

open Compact

/-- The common clock and positive gradient-product comparison. P2:L6246–6254.
B is fixed before H, beta, and the length of the sequence. -/
def GapScaleControl (n L J : ℕ) (B H β : ℝ) (b G : ℕ → ℝ) : Prop :=
  (∃ D₀ : ℝ, 0 ≤ D₀ ∧ D₀ ≤ B ∧ J = top n L H β D₀) ∧ b 0 = β ∧ G 0 = 1 ∧ b J ≤ H+B ∧
  (∀ i ≤ J, H ≤ b i ∧ 0 < G i ∧
    |logLength n (b i) - logLength n β + i*Real.log L| ≤ B) ∧
  ∀ l i, l ≤ i → i ≤ J →
    ((L:ℝ)^(2*(i-l))*(b i/b l))/B ≤ G i/G l ∧
    G i/G l ≤ B*((L:ℝ)^(2*(i-l))*(b i/b l))

/-- Uniform exponential summation, stiff increments and inverse-stiffness sum.
P2:L6246–6254,L6260. -/
def GapScaleSums.Stmt : Prop :=
  ∀ n L : ℕ, 3 ≤ n → 2 ≤ L → ∀ B s : ℝ, 1 ≤ B → 0 < s →
  ∃ C H₀ : ℝ, 0 < C ∧ 1 ≤ H₀ ∧
    ∀ H ≥ H₀, ∀ β ≥ H, ∀ J b G, GapScaleControl n L J B H β b G →
      (∀ i < J, |b (i+1)-b i| ≤ C) ∧
      (∑ i ∈ Finset.range (J+1), Real.exp (-s*b i)) ≤ C*Real.exp (-s*H) ∧
      (∑ i ∈ Finset.range J, G i/b i) ≤ C*(L:ℝ)^(2*J)/β

/-- Terminal factor and geometric variance sum. Constants may depend on H.
P2:L6254,L6262–6264,L6318–6327. -/
def GapTerminalScale.Stmt : Prop :=
  ∀ n L : ℕ, 3 ≤ n → 2 ≤ L → ∀ B : ℝ, 1 ≤ B →
  ∃ H₀ : ℝ, 1 ≤ H₀ ∧ ∀ H ≥ H₀, ∃ C > (0 : ℝ),
    ∀ β ≥ H, ∀ J b G, GapScaleControl n L J B H β b G →
      G J ≤ C*tBeta n β ∧ tBeta n β ≤ C*G J ∧
      β⁻¹ + (L:ℝ)^(2*J)/β ≤ C*tBeta n β

/-- Three-component geometric insertion products, P2:L6277–6290.
The inverse gradient-product ratio is retained in the exact multiplier. -/
noncomputable def gapInsertionFactor (L : ℕ) (η : ℝ) (b G : ℕ → ℝ) (i : ℕ) : ℝ :=
  (2/(L:ℝ)^2)*Real.exp ((4*Real.pi+2*η)*(b i-b (i+1)))*G i/G (i+1)

def GapInsertionProduct.Stmt : Prop :=
  ∀ L : ℕ, 10 ≤ L → ∀ B η ρ : ℝ, 1 ≤ B → 0 < η → η < 1/10 →
    2*(L:ℝ)^(-2+η/Real.pi) < ρ → ρ < 1 →
    ∃ C H₀ : ℝ, 0 < C ∧ 1 ≤ H₀ ∧
    ∀ H ≥ H₀, ∀ β ≥ H, ∀ J b G, GapScaleControl 3 L J B H β b G →
      ∀ l t, l ≤ t → t ≤ J →
        (∏ i ∈ Finset.Ico l t, gapInsertionFactor L η b G i) ≤ C*ρ^(t-l)

/-- The final weighted sum includes full removal costs, without the small
projection factor. P2:L6318–6327. -/
def GapThreeWeightedSum.Stmt : Prop :=
  ∀ L : ℕ, 10 ≤ L → ∀ B η : ℝ, 1 ≤ B → 0 < η → 3*η < 4*Real.pi →
    ∃ H₀ : ℝ, 1 ≤ H₀ ∧ ∀ H ≥ H₀, ∃ C > (0 : ℝ),
    ∀ β ≥ H, ∀ J b G, GapScaleControl 3 L J B H β b G →
      (∑ i ∈ Finset.range (J+1), G i*Real.exp (3*η*b i)) ≤ C*G J

/-- Iteration of a nonnegative recurrence with summable losses. P2:L6256–6260.
There is no division by the microscopic energy, which may vanish. -/
def GapHigherRecurrence.Stmt : Prop :=
  ∀ B : ℝ, 1 ≤ B → ∃ C > (0 : ℝ),
    ∀ J : ℕ, ∀ E : ℝ, 0 ≤ E → ∀ p d : ℕ → ℝ,
      (∀ i ≤ J, 0 ≤ p i) → (∀ i < J, 0 ≤ d i) →
      (∑ i ∈ Finset.range J, d i) ≤ B →
      p 0 ≤ B*E → (∀ i < J, p (i+1) ≤ (1+B*d i)*p i) →
      ∀ i ≤ J, p i ≤ C*E

/-- P2:L6292–6316. Normalized costs p,j,q and u=Udel/G.
The radius and all window constants, represented by B,k, precede the absorption
threshold H₀. Nonnegative real costs are read only after their finiteness.
The window bound is the normalized consequence of the two branches of p.del.disk.
-/
def GapCostAbsorb.Stmt : Prop :=
  ∀ B ρ cη : ℝ, 1 ≤ B → 0 < ρ → ρ < 1 → 0 < cη → ∀ k : ℕ, 1 ≤ k →
  ∃ C H₀ : ℝ, 0 < C ∧ 1 ≤ H₀ ∧
    ∀ H ≥ H₀, ∀ J : ℕ, ∀ E : ℝ, 0 ≤ E →
    ∀ b p j q u a : ℕ → ℝ,
      (∀ i ≤ J, H ≤ b i ∧ 0 ≤ p i ∧ 0 ≤ j i ∧ 0 ≤ q i) →
      (∀ i < J, 0 ≤ u i ∧ 0 ≤ a i) →
      (∑ i ∈ Finset.range (J+1), Real.exp (-cη*b i)) ≤ B*Real.exp (-cη*H) →
      (∀ l t, l ≤ t → t ≤ J → (∏ i ∈ Finset.Ico l t, a i) ≤ B*ρ^(t-l)) →
      p 0 ≤ B*E → j 0 ≤ B*E →
      (∀ i < J, p (i+1) ≤ p i+B*Real.exp (-cη*b i)*q i) →
      (∀ i < J, u i ≤ p i+B*Real.exp (-cη*b i)*q i) →
      (∀ i < J, j (i+1) ≤ a i*j i+B*u i) →
      (∀ i ≤ J, q i ≤ B*(E+p (i-k)+j (i-k)+∑ l ∈ Finset.Ico (i-k) i, u l)) →
      ∀ i ≤ J, p i ≤ C*E ∧ j i ≤ C*E ∧ q i ≤ C*E

/-- The three-component scalar normalization of the actual projection, removal,
insertion and k-step disk estimates. P2:L6271–6279,L6308–6312.
D bounds each clock increment; B is enlarged before H. -/
def GapNormalizeThree.Stmt : Prop :=
  ∀ L : ℕ, 10 ≤ L → ∀ B D η c : ℝ, 1 ≤ B → 0 ≤ D →
    0 < η → η < min (c/10) (1/10) → ∀ k : ℕ, 1 ≤ k →
  ∃ B' : ℝ, 1 ≤ B' ∧
    ∀ H ≥ 1, ∀ β ≥ H, ∀ J b G, GapScaleControl 3 L J B H β b G →
      (∀ i < J, |b (i+1)-b i| ≤ D) →
      ∀ E : ℝ, 0 ≤ E → ∀ P R Q I U : ℕ → ℝ,
      (∀ i ≤ J, 0 ≤ P i ∧ 0 ≤ Q i ∧ 0 ≤ I i) →
      (∀ i < J, 0 ≤ R i) →
      P 0 ≤ B*E → I 0 ≤ B*Real.exp ((4*Real.pi+η)*β)*E →
      (∀ i < J, P (i+1) ≤ G (i+1)/G i*P i + B*Real.exp (-c*b i)*R i) →
      (∀ i < J, R i ≤ B*Q i) →
      (∀ i < J, U i = P i+Real.exp (-c*b i)*R i) →
      (∀ i < J, I (i+1) ≤ (2/(L:ℝ)^2)*I i +
        B*Real.exp ((4*Real.pi+η)*b i)*U i) →
      (∀ i ≤ J, Q i ≤ B*Real.exp (η*b i)*
        ((∑ l ∈ Finset.Ico (i-k) i, U l) + if i < k then E else
          P (i-k)+Real.exp (-4*Real.pi*b (i-k))*I (i-k))) →
      let p := fun i => P i/G i
      let j := fun i => Real.exp (-(4*Real.pi+2*η)*b i)*I i/G i
      let q := fun i => Real.exp (-3*η*b i)*Q i/G i
      let u := fun i => U i/G i
      let a := gapInsertionFactor L η b G
      (∀ i ≤ J, 0 ≤ p i ∧ 0 ≤ j i ∧ 0 ≤ q i) ∧
      (∀ i < J, 0 ≤ u i ∧ 0 ≤ a i) ∧
      p 0 ≤ B'*E ∧ j 0 ≤ B'*E ∧
      (∀ i < J, p (i+1) ≤ p i+B'*Real.exp (-(c-3*η)*b i)*q i) ∧
      (∀ i < J, u i ≤ p i+B'*Real.exp (-(c-3*η)*b i)*q i) ∧
      (∀ i < J, j (i+1) ≤ a i*j i+B'*u i) ∧
      ∀ i ≤ J, q i ≤ B'*(E+p (i-k)+j (i-k)+∑ l ∈ Finset.Ico (i-k) i, u l)

/-- Normalized higher-component recurrence from the same projection and the
regular removal estimate. P2:L6256–6260. -/
def GapNormalizeHigher.Stmt : Prop :=
  ∀ n L : ℕ, 4 ≤ n → 2 ≤ L → ∀ B D c : ℝ, 1 ≤ B → 0 ≤ D → 0 < c →
  ∃ B' : ℝ, 1 ≤ B' ∧
    ∀ H ≥ 1, ∀ β ≥ H, ∀ J b G, GapScaleControl n L J B H β b G →
      (∀ i < J, |b (i+1)-b i| ≤ D) →
      ∀ E : ℝ, 0 ≤ E → ∀ P R : ℕ → ℝ,
      (∀ i ≤ J, 0 ≤ P i) → P 0 ≤ B*E →
      (∀ i < J, P (i+1) ≤ G (i+1)/G i*P i + B*Real.exp (-c*b i)*R i) →
      (∀ i < J, R i ≤ B*P i/b i) →
      let p := fun i => P i/G i
      p 0 ≤ B'*E ∧ (∀ i ≤ J, 0 ≤ p i) ∧
      ∀ i < J, p (i+1) ≤ (1+B'*Real.exp (-c*b i))*p i

end SigmaModel
