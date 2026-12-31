module

public import SigmaModel.Proofs.Step.WindowRetained.ProductJets
public import SigmaModel.Proofs.Step.WindowRetained.CovarianceSum

/-! Comparing the integrated connected pair through the retained orders,
LowWindowRetainedBound, L2036–L2048. -/

public section

namespace SigmaModel.WindowRetained

open MeasureTheory

variable {Ω G 𝕜 : Type} [MeasurableSpace Ω] [AddCommGroup G] [RCLike 𝕜]
  {n r : ℕ} {T : Periods G} {u : ℝ} {o : G} {E : Finset (EdgeOf G)}

/-- Multiplication by a scalar preserves smoothness and scales the rotation-jet budget. -/
theorem smoothLe_const_mul (k : 𝕜) {f : Config G n → 𝕜} {N : ℝ}
    (h : T.SmoothLe r u o E f N) :
    T.SmoothLe r u o E (fun V => k * f V) (‖k‖ * N) :=
  ⟨fun V hV m A => contDiffAt_const.mul (h.1 V hV m A),
    Tools.jetLe_const_mul k h.2 h.1⟩

/-- The difference of two smooth terms has the sum of their budgets. -/
theorem smoothLe_sub {f g : Config G n → 𝕜} {N M : ℝ}
    (hf : T.SmoothLe r u o E f N) (hg : T.SmoothLe r u o E g M) :
    T.SmoothLe r u o E (fun V => f V - g V) (N + M) := by
  have hneg := smoothLe_const_mul (-1 : 𝕜) hg
  simp only [norm_neg,norm_one,one_mul,neg_mul,one_mul] at hneg
  convert hf.add hneg using 1
  funext V
  simp [sub_eq_add_neg, Pi.add_apply]

/-- Joint and individual mean estimates give the retained covariance error.
In particular orders four and two in the last two products give order six. -/
theorem covariance_jet_error (μ : Measure Ω)
    (f g F H : Config G n → Ω → 𝕜) (A B J N M : ℝ) (hu : 0 < u)
    (hf : T.SmoothLe r u o E (fun V => (∫ z, f V z ∂μ) - ∫ z, F V z ∂μ) A)
    (hg : T.SmoothLe r u o E (fun V => (∫ z, g V z ∂μ) - ∫ z, H V z ∂μ) B)
    (hF : T.SmoothLe r u o E (fun V => ∫ z, F V z ∂μ) N)
    (hG : T.SmoothLe r u o E (fun V => ∫ z, g V z ∂μ) M)
    (hj : T.SmoothLe r u o E (fun V =>
      (∫ z, f V z * g V z ∂μ) - ∫ z, F V z * H V z ∂μ) J) :
    T.SmoothLe r u o E (fun V =>
      integralCovariance μ (f V) (g V) - integralCovariance μ (F V) (H V))
      (J + (((r + 1 : ℝ) ^ (r + 3) * (r.factorial : ℝ)) * A * M +
        ((r + 1 : ℝ) ^ (r + 3) * (r.factorial : ℝ)) * N * B)) := by
  have hp := smoothLe_product_error hu hG hF hf hg
  have he : (fun V => integralCovariance μ (f V) (g V) -
      integralCovariance μ (F V) (H V)) = fun V =>
      ((∫ z, f V z * g V z ∂μ) - ∫ z, F V z * H V z ∂μ) -
        ((∫ z, f V z ∂μ) * (∫ z, g V z ∂μ) -
          (∫ z, F V z ∂μ) * (∫ z, H V z ∂μ)) := by
    funext V
    unfold integralCovariance
    ring
  rw [he]
  exact smoothLe_sub hj hp

end SigmaModel.WindowRetained
