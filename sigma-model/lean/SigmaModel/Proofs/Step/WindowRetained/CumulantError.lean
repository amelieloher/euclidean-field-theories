module

public import SigmaModel.Proofs.Step.WindowRetained.CovarianceJets
public import SigmaModel.Proofs.Step.Contraction.JetSums

/-! Assemble the singleton, connected pair and repetition errors,
LowWindowRetainedBound, L2012–L2048. -/

public section

namespace SigmaModel.WindowRetained

variable {G 𝕜 : Type} [AddCommGroup G] [RCLike 𝕜] {n r : ℕ}
  {T : Periods G} {u : ℝ} {o : G} {E : Finset (EdgeOf G)}

/-- The integrated covariance contributes one half, including on the diagonal.
The additional diagonal contribution is the cutoff correction. -/
theorem cumulant_error {f g F H R x y : Config G n → 𝕜} {A B C : ℝ}
    (hu : 0 < u)
    (hf : T.SmoothLe r u o E (fun V => f V - F V) A)
    (hg : T.SmoothLe r u o E (fun V => g V - H V) B)
    (hR : T.SmoothLe r u o E R C)
    (hx : ∀ V, (∀ e ∈ E, ‖T.diff V e‖ < 4 * u) →
      -x V = f V + (2 : 𝕜)⁻¹ * g V + (2 : 𝕜)⁻¹ * R V)
    (hy : ∀ V, (∀ e ∈ E, ‖T.diff V e‖ < 4 * u) →
      -y V = F V + (2 : 𝕜)⁻¹ * H V) :
    T.SmoothLe r u o E (fun V => x V - y V) (A + B / 2 + C / 2) := by
  have hhalf : ‖(2 : 𝕜)⁻¹‖ = (2 : ℝ)⁻¹ := by
    rw [norm_inv]
    norm_num
  have hb := smoothLe_const_mul ((2 : 𝕜)⁻¹) hg
  have hc := smoothLe_const_mul ((2 : 𝕜)⁻¹) hR
  rw [hhalf] at hb hc
  have hs := (hf.add hb).add hc
  have h := smoothLe_const_mul (-1 : 𝕜) hs
  simp only [norm_neg,norm_one,one_mul] at h
  rw [show A + (2 : ℝ)⁻¹ * B + (2 : ℝ)⁻¹ * C = A + B / 2 + C / 2 by ring] at h
  apply Tools.smoothLe_congr_test hu h
  intro V hV
  have hx' := hx V hV
  have hy' := hy V hV
  simp only [Pi.add_apply]
  linear_combination hx' - hy'

end SigmaModel.WindowRetained
