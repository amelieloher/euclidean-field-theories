module

public import SigmaModel.Proofs.Exp.WeightLaw.QuadraticJets
public import SigmaModel.Proofs.Tools.Jet.Conversions

/-! # Common polynomial log-density jet bounds (L7085–L7092). -/

public section

namespace SigmaModel.WeightLaw

open Bg DensityTransferBound
open scoped Matrix
local notation "PointJet" => LiftFlatScore.JetAt

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type} [Fintype ι] [DecidableEq ι]

/-- With bounded inverse, log determinant and chart jets, and linearly growing
standardized-coordinate jets, the two centered log jets and their difference have
quadratic growth in the reference-coordinate norm. -/
theorem log_jet_budget (r : ℕ) (B M L : ℝ) (hB : 0 ≤ B) (_hM : 0 ≤ M) (hL : 0 ≤ L) :
    ∃ K : ℝ, 0 < K ∧ ∀ (G G' : E → Matrix ι ι ℝ) (y y' : E → ι → ℝ)
      (q : E → ℝ) (x : E) (s t : ℝ), 0 ≤ s → 0 ≤ t →
      PointJet r (fun z => Real.log (G z).det) x B →
      PointJet r (fun z => Real.log (G' z).det) x B →
      PointJet r (fun z => Real.log (G z).det-Real.log (G' z).det) x (B*t) →
      (∀ i j, PointJet r (fun z => (G z)⁻¹ i j) x B) →
      (∀ i j, PointJet r (fun z => (G' z)⁻¹ i j) x B) →
      (∀ i j, PointJet r (fun z => (G z)⁻¹ i j-(G' z)⁻¹ i j) x (B*t)) →
      (∀ i, PointJet r (fun z => y z i) x (M*(1+s))) →
      (∀ i, PointJet r (fun z => y' z i) x (M*(1+s))) →
      (∀ i, PointJet r (fun z => y z i-y' z i) x (M*t)) →
      PointJet r q x L →
      let f := fun z => -(1/2:ℝ)*(Real.log (G z).det+y z ⬝ᵥ ((G z)⁻¹ *ᵥ y z))+q z
      let f' := fun z => -(1/2:ℝ)*(Real.log (G' z).det+y' z ⬝ᵥ ((G' z)⁻¹ *ᵥ y' z))+q z
      ContDiffAt ℝ r f x ∧ ContDiffAt ℝ r f' x ∧
      jetNorm r (fun z => f z-f x) x ≤ K*(1+s^2) ∧
      jetNorm r (fun z => f' z-f' x) x ≤ K*(1+s^2) ∧
      jetNorm r (fun z => f z-f' z) x ≤ K*t*(1+s^2) := by
  let N := (Fintype.card ι : ℝ)^2 * (2:ℝ)^(2*r)*M^2*B
  have hN : 0 ≤ N := by dsimp [N]; positivity
  let K₀ := B+2*N+L
  let K := 1+Real.exp 1*(2*K₀+B+6*N)
  have hK₀ : 0 ≤ K₀ := by dsimp [K₀]; positivity
  refine ⟨K,by dsimp [K]; positivity,?_⟩
  intro G G' y y' q x s t hs ht hl hl' hd hi hi' hdi hy hy' hdy hq f f'
  have hsq : (1+s)^2 ≤ 2*(1+s^2) := by nlinarith [sq_nonneg (1-s)]
  have hsingle (H : E → Matrix ι ι ℝ) (w : E → ι → ℝ)
      (hl : PointJet r (fun z => Real.log (H z).det) x B)
      (hi : ∀ i j, PointJet r (fun z => (H z)⁻¹ i j) x B)
      (hw : ∀ i, PointJet r (fun z => w z i) x (M*(1+s))) :
      PointJet r (fun z => -(1/2:ℝ)*(Real.log (H z).det+w z ⬝ᵥ ((H z)⁻¹ *ᵥ w z))+q z)
        x (K₀*(1+s^2)) := by
    have h := gaussian_log_pointJet H w q x B B (M*(1+s)) L hl hi hw hq
    have hh := h.mono (show _ ≤ K₀*(1+s^2) by
      calc
        _ = (B+N*(1+s)^2)/2+L := by
          dsimp [N]
          rw [show 2*r = r+r by omega,pow_add]
          ring
        _ ≤ (B+N*(2*(1+s^2)))/2+L := by gcongr
        _ ≤ K₀*(1+s^2) := by
          dsimp [K₀]
          nlinarith [mul_nonneg hB (sq_nonneg s),mul_nonneg hL (sq_nonneg s),
            mul_nonneg hN (sq_nonneg s)])
    apply hh.congr
    exact Filter.Eventually.of_forall fun z => by
      simp only [dotProduct,Matrix.mulVec,Finset.mul_sum,mul_assoc]
  have hf := hsingle G y hl hi hy
  have hf' := hsingle G' y' hl' hi' hy'
  have hc {a : E → ℝ} (h : PointJet r a x (K₀*(1+s^2))) :
      jetNorm r (fun z => a z-a x) x ≤ K*(1+s^2) := by
    have hv : ‖a x‖ ≤ K₀*(1+s^2) := by
      simpa only [norm_iteratedFDeriv_zero] using h.norm_le 0 (Nat.zero_le r)
    have hh := (h.sub (LiftFlatScore.JetAt.const r (a x) x)).mono
      (show K₀*(1+s^2)+‖a x‖ ≤ 2*K₀*(1+s^2) by linarith)
    refine (Tools.jetAt_jetNorm_le hh).trans ?_
    dsimp [K]
    have h := mul_nonneg (Real.exp_pos 1).le (show 0 ≤ B+6*N by positivity)
    nlinarith [mul_nonneg (sq_nonneg s) (show 0 ≤ Real.exp 1*(B+6*N) by positivity)]
  refine ⟨hf.smooth,hf'.smooth,hc hf,hc hf',?_⟩
  have h := quadratic_log_difference (fun z => (G z)⁻¹) (fun z => (G' z)⁻¹)
    y y' (fun z => Real.log (G z).det) (fun z => Real.log (G' z).det) q x
    B (M*(1+s)) (B*t) (M*t) (B*t) hd hi hi' hdi hy hy' hdy
  have h' : PointJet r (fun z => f z-f' z) x (t*(B+6*N)*(1+s^2)) := by
    refine h.mono ?_
    have h₁ : 1+s ≤ 2*(1+s^2) := by nlinarith [sq_nonneg (s-1)]
    have h₂ := mul_le_mul_of_nonneg_left hsq (mul_nonneg ht hN)
    have h₃ := mul_le_mul_of_nonneg_left h₁ (mul_nonneg ht hN)
    dsimp [N] at *
    nlinarith only [h₂,h₃,mul_nonneg (mul_nonneg ht hB) (sq_nonneg s),
      mul_nonneg ht hB, mul_nonneg (mul_nonneg ht (by positivity : 0 ≤
        (Fintype.card ι : ℝ)^2*(2:ℝ)^(2*r)*M^2*B)) (sq_nonneg s)]
  refine (Tools.jetAt_jetNorm_le h').trans ?_
  dsimp [K]
  nlinarith [mul_nonneg (mul_nonneg ht (show 0 ≤ 1+Real.exp 1*(2*K₀) by positivity))
    (show 0 ≤ 1+s^2 by positivity)]

end SigmaModel.WeightLaw
