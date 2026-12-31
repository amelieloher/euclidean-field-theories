module

public import Phi44Eps.Proofs.S17.Sharp.MeanKernel
public import Phi44Eps.Proofs.S17.TestVectors.Heat
import Phi44Eps.Proofs.S16.Fast.Sites
import Phi44Eps.Proofs.S16.Form.Bilinear
import Phi44Eps.Proofs.S16.Identity.Main
import Phi44Eps.Proofs.S16.MobilityBounds.Convolution
import Phi44Eps.Proofs.S16.Noise.Kernels
import Phi44Eps.Proofs.S16.Response.Conditional
import Phi44Eps.Proofs.S16.SmoothGradient.Kernels
import Phi44Eps.Proofs.S17.Sharp.Joint
import Phi44Eps.Proofs.S17.Sharp.Schur
import Phi44Eps.Proofs.S17.Sharp.Visible
import Phi44Eps.Proofs.S17.TestVectors.Jensen

/-!
# The two-scale identity for the visible flux

Paper `paper/phi44eps.tex`, Step 3 of the proof of Proposition 17.6, lines 7234–7243. For `b = K_ρ^{1/2} β` and `u = u(h_s)` in `L²`, with `ρ ≤ s ≤ R`, `ρ < R`: `E[⟨u(h_s), K_s^{1/2} E[J_b | h_s]⟩]` is
`κ E[⟨e^{(s²-ρ²)Δ/2} u(h_s), E_{s,h_s}[Γ̃_κ^{ρ,h_ρ}] β⟩] + I_mob - I_noise` (`flux_identity`), for the vector `v(h_ρ) = E[K_s^{1/2} u(h_s) | h_ρ]`.
-/

public section

open MeasureTheory
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs.Sharp

variable {c₁ D E Rmax κ ρ s R : ℝ} {J : JunctionConstants} {M : ObsModel} {h : M.Fld} {u : M.Fld → M.Fld}

private theorem dot_mulVec {X : Type*} [Fintype X] (w β : X → ℝ) (A : Matrix X X ℝ) : w ⬝ᵥ (A *ᵥ β) = ∑ x, ∑ y, w x * A x y * β y := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]

private theorem memLp_coord {μ : Measure M.Fld} (hu : Measurable u) (hfin : ∫⁻ k, .ofReal (sqNorm (u k)) ∂μ ≠ ⊤) (y : TorusSite M.N) : MemLp (fun k => u k y) 2 μ := by
  have hm : Measurable fun k => u k y := (measurable_pi_apply y).comp hu
  refine (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2 ⟨(hm.pow_const 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (.of_forall fun _ => sq_nonneg _)]
  exact (lintegral_mono fun k => ENNReal.ofReal_le_ofReal (Finset.single_le_sum (f := fun y => u k y ^ 2) (fun y _ => sq_nonneg _) (Finset.mem_univ y))).trans_lt (lt_top_iff_ne_top.2 hfin)

private theorem memLp_mulVec {μ : Measure M.Fld} (hu : ∀ y, MemLp (fun k => u k y) 2 μ) (A : M.Mat) (x : TorusSite M.N) : MemLp (fun k => (A *ᵥ u k) x) 2 μ :=
  memLp_finsetSum _ fun y _ => (hu y).const_mul _

/-- `K_s^{1/2} = K_ρ^{1/2} 𝒦`, on the other side of the pairing: `⟨u, K_s^{1/2} K_ρ^{1/2} β⟩ = ⟨𝒦 u, K_ρ β⟩`. -/
theorem smooth_pairing (M : ObsModel) (ρ s : ℝ) (hρ : 0 ≤ ρ) (hρs : ρ ≤ s) (v β : M.Fld) : v ⬝ᵥ (M.smooth s *ᵥ (M.smooth ρ *ᵥ β)) = (TestVector.gapKernel M ρ s *ᵥ v) ⬝ᵥ ((M.smooth ρ * M.smooth ρ) *ᵥ β) := by
  have h0 : 0 ≤ s ^ 2 - ρ ^ 2 := by nlinarith
  have e : TestVector.gapKernel M ρ s = M.smooth √(s ^ 2 - ρ ^ 2) := by
    change _ = Matrix.circulant (torusHeatKernel M.N (√(s ^ 2 - ρ ^ 2) ^ 2 / 2))
    rw [Real.sq_sqrt h0]
    rfl
  have hc : M.smooth ρ * M.smooth √(s ^ 2 - ρ ^ 2) = M.smooth √(s ^ 2 - ρ ^ 2) * M.smooth ρ :=
    (MobilityBounds.isConv_heat (N := M.N) (ρ ^ 2 / 2)).commute (MobilityBounds.isConv_heat (√(s ^ 2 - ρ ^ 2) ^ 2 / 2))
  rw [TestVector.smooth_eq M ρ s, e, SmoothGrad.smooth_dotProduct, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hc, Matrix.mul_assoc]

/-- The mean of `⟨E[f(h_s) | h_ρ], Γ̃_κ^{ρ,h_ρ} β⟩`, as a mean over `h_s`. -/
private theorem response_swap (I : Inputs c₁ D E J M Rmax) (hρ : 4 * M.s₀ ≤ ρ) (hκ : 0 < κ) (hρs : ρ ≤ s) (hsR : s ≤ R) (hρR : ρ < R) (hR : R ≤ Rmax)
    {f : M.Fld → M.Fld} (hf : ∀ x, MemLp (fun k => f k x) 2 (M.obsLaw s (.ofReal R) h)) (β : M.Fld) :
    Integrable (fun k => f k ⬝ᵥ (meanResponse M ρ s κ k *ᵥ β)) (M.obsLaw s (.ofReal R) h) ∧
      ∫ k, (fun x => ∫ k', f k' x ∂M.coarseLaw s ρ R h k) ⬝ᵥ (M.smoothResponse ρ k κ *ᵥ β) ∂M.obsLaw ρ (.ofReal R) h = ∫ k, f k ⬝ᵥ (meanResponse M ρ s κ k *ᵥ β) ∂M.obsLaw s (.ofReal R) h := by
  have hM := I.adm
  have hρ0 : 0 < ρ := by linarith [hM.s₀_pos]
  have hP := NoiseLayer.isProbabilityMeasure_obsLaw hM ρ (.ofReal R) h
  have hg (x y : TorusSite M.N) : MemLp (fun q => M.smoothResponse ρ q κ x y) 2 (M.obsLaw ρ (.ofReal R) h) := by
    refine MemLp.of_bound ((I.forget ρ R hρ hρR.le hR κ hκ).1 h x y).aestronglyMeasurable (D * ρ ^ (M.α - 3) * decayWeight c₁ ρ (x - y)) (.of_forall fun q => ?_)
    have h1 := I.kernel ρ hρ (hρR.le.trans hR) κ hκ q x y
    rw [Real.norm_eq_abs, abs_of_nonneg h1.1]
    exact h1.2
  have H (x y : TorusSite M.N) := swap (h := h) hM hρ0 hρs hsR hρR (hf x) (hg x y)
  simp only [dot_mulVec]
  refine ⟨integrable_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => (H x y).1.mul_const _, ?_⟩
  rw [integral_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => (H x y).2.1.mul_const _]
  refine Eq.trans (Finset.sum_congr rfl fun x _ => ?_) (integral_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => (H x y).1.mul_const _).symm
  rw [integral_finsetSum _ fun y _ => (H x y).2.1.mul_const _]
  refine Eq.trans (Finset.sum_congr rfl fun y _ => ?_) (integral_finsetSum _ fun y _ => (H x y).1.mul_const _).symm
  rw [integral_mul_const, integral_mul_const]
  exact congrArg (· * β y) (H x y).2.2.symm

/-- **The two-scale identity for the visible flux** (line 7240). -/
theorem flux_identity (I : Inputs c₁ D E J M Rmax) (hρ : 4 * M.s₀ ≤ ρ) (hκ : 0 < κ) (hρs : ρ ≤ s) (hsR : s ≤ R) (hρR : ρ < R) (hR : R ≤ Rmax) (hu : Measurable u)
    (hfin : ∫⁻ k, .ofReal (sqNorm (u k)) ∂M.obsLaw s (.ofReal R) h ≠ ⊤) (hv : M.IsTestVector ρ (.ofReal R) h (M.testVector s s ρ R h u)) (β : M.Fld) :
    let b := M.smooth ρ *ᵥ β
    let v := M.testVector s s ρ R h u
    Integrable (fun k => u k ⬝ᵥ (M.smooth s *ᵥ M.condGrad s (M.flux (.ofReal R) h κ b) k)) (M.obsLaw s (.ofReal R) h) ∧
      Integrable (fun k => (TestVector.gapKernel M ρ s *ᵥ u k) ⬝ᵥ (meanResponse M ρ s κ k *ᵥ β)) (M.obsLaw s (.ofReal R) h) ∧
      ∫ k, u k ⬝ᵥ (M.smooth s *ᵥ M.condGrad s (M.flux (.ofReal R) h κ b) k) ∂M.obsLaw s (.ofReal R) h =
        κ * ∫ k, (TestVector.gapKernel M ρ s *ᵥ u k) ⬝ᵥ (meanResponse M ρ s κ k *ᵥ β) ∂M.obsLaw s (.ofReal R) h + M.mobTerm ρ (.ofReal R) h κ κ v b - M.noiseTerm ρ (.ofReal R) h κ v (M.slowGrad (.ofReal R) h κ b) := by
  intro b v
  have hM := I.adm
  have hs0 := hM.s₀_pos
  have hρ0 : 0 < ρ := by linarith
  have hR4 : 4 * M.s₀ ≤ R := by linarith
  have hu2 := memLp_coord hu hfin
  obtain ⟨i1, e1⟩ := response_swap (h := h) (κ := κ) I hρ hκ hρs hsR hρR hR (f := fun k => TestVector.gapKernel M ρ s *ᵥ u k) (memLp_mulVec hu2 _) β
  have hJ := memLp_flux (h := h) (b := b) hM hR4 hκ
  have hB : IsChainBase (.ofReal R) h := ⟨ENNReal.ofReal_pos.2 (by linarith), fun e => absurd e ENNReal.ofReal_ne_top⟩
  have i0 : Integrable (fun k => u k ⬝ᵥ (M.smooth s *ᵥ M.condGrad s (M.flux (.ofReal R) h κ b) k)) (M.obsLaw s (.ofReal R) h) := by
    simp only [← SmoothGrad.smooth_dotProduct]
    exact integrable_finsetSum _ fun x _ => (memLp_mulVec hu2 (M.smooth s) x).integrable_mul (memLp_condMean hM hB (by linarith) (ENNReal.ofReal_le_ofReal hsR) (hJ x))
  refine ⟨i0, i1, ?_⟩
  have e2 : ∫ k, u k ⬝ᵥ (M.smooth s *ᵥ M.condGrad s (M.flux (.ofReal R) h κ b) k) ∂M.obsLaw s (.ofReal R) h = ∫ k, v k ⬝ᵥ M.condGrad ρ (M.flux (.ofReal R) h κ b) k ∂M.obsLaw ρ (.ofReal R) h := by
    simp only [← SmoothGrad.smooth_dotProduct]
    exact pairing_swap hM (by linarith) hρs hsR hρR (memLp_mulVec hu2 (M.smooth s)) hJ
  obtain ⟨-, -, -, -, -, -, e3, -⟩ := twoScaleIdentity M hM (.ofReal R) h (FastPart.isLongBase hM hR4 h) ρ hρ ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 hρR) κ κ hκ hκ b v hv
  rw [div_self hκ.ne', sub_self, zero_mul, add_zero, towerMean_pairing hM (by linarith) hρR.le hJ v] at e3
  rw [e2, e3, ← e1]
  congr 3
  refine integral_congr_ae ?_
  filter_upwards [TestVector.testVector_eq (h := h) hM hρ0 hρs hsR hρR (TestVector.smooth_eq M ρ s) hu hfin] with k hk
  have h1 := (responseBilinear M hM _ k (ObsResponse.isBase_ofReal hM (s := ρ) (by linarith) k) κ hκ).1 (v k) b
  change M.response (.ofReal ρ) k κ (v k) b = _
  rw [h1]
  change M.testVector s s ρ R h u k ⬝ᵥ _ = _
  rw [hk, SmoothGrad.smooth_dotProduct, Matrix.mulVec_mulVec, ObsModel.smoothResponse, Matrix.mulVec_mulVec]
  rfl

/-- **The identity after the subtraction of `κL b`**, for `b = K_r^{1/2} b̂`, `ρ ≤ r` and a number `L` (line 7240). -/
theorem flux_split (I : Inputs c₁ D E J M Rmax) (hρ : 4 * M.s₀ ≤ ρ) (hκ : 0 < κ) (hρs : ρ ≤ s) (hsR : s ≤ R) (hρR : ρ < R) (hR : R ≤ Rmax) (hu : Measurable u)
    (hfin : ∫⁻ k, .ofReal (sqNorm (u k)) ∂M.obsLaw s (.ofReal R) h ≠ ⊤) (hv : M.IsTestVector ρ (.ofReal R) h (M.testVector s s ρ R h u)) {r : ℝ} (hρr : ρ ^ 2 ≤ r ^ 2) (b' : M.Fld) (L : ℝ) :
    let b := M.smooth r *ᵥ b'
    let v := M.testVector s s ρ R h u
    ∫ k, u k ⬝ᵥ (M.smooth s *ᵥ (M.condGrad s (M.flux (.ofReal R) h κ b) k - (κ * L) • b)) ∂M.obsLaw s (.ofReal R) h =
      κ * ∫ k, (TestVector.gapKernel M ρ s *ᵥ u k) ⬝ᵥ ((meanResponse M ρ s κ k - L • (M.smooth ρ * M.smooth ρ)) *ᵥ (M.smooth √(r ^ 2 - ρ ^ 2) *ᵥ b')) ∂M.obsLaw s (.ofReal R) h +
        (M.mobTerm ρ (.ofReal R) h κ κ v b - M.noiseTerm ρ (.ofReal R) h κ v (M.slowGrad (.ofReal R) h κ b)) := by
  intro b v
  have hρ0 : 0 < ρ := by linarith [I.adm.s₀_pos]
  have hP := NoiseLayer.isProbabilityMeasure_obsLaw I.adm s (.ofReal R) h
  set β := M.smooth √(r ^ 2 - ρ ^ 2) *ᵥ b' with hβ
  have hb : b = M.smooth ρ *ᵥ β := by
    have e : TestVector.gapKernel M ρ r = M.smooth √(r ^ 2 - ρ ^ 2) := by
      change _ = Matrix.circulant (torusHeatKernel M.N (√(r ^ 2 - ρ ^ 2) ^ 2 / 2))
      rw [Real.sq_sqrt (by linarith)]
      rfl
    rw [hβ, Matrix.mulVec_mulVec, ← e, ← TestVector.smooth_eq]
  obtain ⟨i0, i1, e1⟩ := flux_identity (h := h) (κ := κ) I hρ hκ hρs hsR hρR hR hu hfin hv β
  rw [← hb] at e1 i0
  have i2 : Integrable (fun k => (TestVector.gapKernel M ρ s *ᵥ u k) ⬝ᵥ ((M.smooth ρ * M.smooth ρ) *ᵥ β)) (M.obsLaw s (.ofReal R) h) :=
    integrable_finsetSum _ fun x _ => ((memLp_mulVec (memLp_coord hu hfin) (TestVector.gapKernel M ρ s) x).integrable one_le_two).mul_const _
  have e4 (k : M.Fld) : u k ⬝ᵥ (M.smooth s *ᵥ (M.condGrad s (M.flux (.ofReal R) h κ b) k - (κ * L) • b)) =
      u k ⬝ᵥ (M.smooth s *ᵥ M.condGrad s (M.flux (.ofReal R) h κ b) k) - κ * L * ((TestVector.gapKernel M ρ s *ᵥ u k) ⬝ᵥ ((M.smooth ρ * M.smooth ρ) *ᵥ β)) := by
    rw [Matrix.mulVec_sub, dotProduct_sub, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
    congr 2
    rw [hb, smooth_pairing M ρ s hρ0.le hρs]
  have e5 (k : M.Fld) : (TestVector.gapKernel M ρ s *ᵥ u k) ⬝ᵥ ((meanResponse M ρ s κ k - L • (M.smooth ρ * M.smooth ρ)) *ᵥ β) =
      (TestVector.gapKernel M ρ s *ᵥ u k) ⬝ᵥ (meanResponse M ρ s κ k *ᵥ β) - L * ((TestVector.gapKernel M ρ s *ᵥ u k) ⬝ᵥ ((M.smooth ρ * M.smooth ρ) *ᵥ β)) := by
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  simp only [e4, e5]
  rw [integral_sub i0 (i2.const_mul _), integral_sub i1 (i2.const_mul _), integral_const_mul, integral_const_mul, e1]
  ring

end Phi44Eps.Proofs.Sharp
