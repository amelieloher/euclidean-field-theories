module

public import Phi44Eps.Proofs.S17.Upper.CellDerivative
import Phi44Eps.Proofs.S16.Laws.Matrices
import Phi44Eps.Proofs.S16.Laws.Joint
import Phi44Eps.Proofs.S16.MobilityBounds.Convolution

/-! # Static terms after subtracting the noise

Paper lines 7444 and 7449. Differentiating the noise subtracts a constant
linear test and adds a linear test of the mean of the spins. Commuting the
zero-field convolution matrices gives the three static terms.
-/

public section

open MeasureTheory
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs.Upper

variable {M : ObsModel}

private theorem gradient_dot (b q : M.Fld) : DifferentiableAt ℝ (fun k => b ⬝ᵥ k) q ∧
    spinGradient (fun k => b ⬝ᵥ k) q = b := by
  let L : M.Fld →L[ℝ] ℝ := ∑ x, b x • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : TorusSite M.N => ℝ) x
  have e : (fun k => b ⬝ᵥ k) = L := by funext k; simp [L, dotProduct]
  rw [e]
  refine ⟨L.differentiableAt, ?_⟩
  funext x
  rw [spinGradient, L.fderiv]
  simp [L, Pi.single_apply]

/-- The derivative at long lengths, after subtracting the explicit noise
from the fast part (line 7444). -/
theorem long_cellDerivative (ha : M.IsAdmissible) (J : JunctionConstants) (T : ℝ)
    {κ : ℝ} (hκ : 0 < κ) (hℓ : 0 < M.length (.ofReal T) κ) {s : ℝ}
    (hs : M.s₀ < s) (hsR : s ≤ M.farLength J T κ) (h u q : M.Fld)
    (hf : Differentiable ℝ (M.fastMinusNoise T (M.farLength J T κ) h κ s
      (M.smooth (M.midLength J T κ) *ᵥ M.cellWave J T κ u))) :
    let R := M.farLength J T κ
    let b := M.smooth (M.midLength J T κ) *ᵥ M.cellWave J T κ u
    let v := M.smooth R *ᵥ u + M.window s (.ofReal R) *ᵥ b
    M.meanGrad (.ofReal s) (M.cellRemainder J T κ h u) q =
      M.covAt (.ofReal s) q *ᵥ v - b -
      M.length (.ofReal T) κ ^ (-M.α) • spinGradient (M.fastMinusNoise T R h κ s b) q := by
  dsimp only
  let R := M.farLength J T κ
  let b := M.smooth (M.midLength J T κ) *ᵥ M.cellWave J T κ u
  let a := M.smooth R *ᵥ u
  let D := M.window s (.ofReal R)
  let ℓ := M.length (.ofReal T) κ
  let c := ℓ ^ (-M.α)
  let F := M.fastMinusNoise T R h κ s b
  let C := ∫ η, a ⬝ᵥ M.mean (.ofReal M.s₀) η ∂M.etaLaw (.ofReal R) h
  have hs0 := ha.s₀_pos.trans hs
  have hD : Dᵀ = D := by
    have h := (ObsLaws.posSemidef_window (N := M.N) ha.ε_nonneg ha.ε_le hs0 (ENNReal.ofReal_le_ofReal hsR)).isHermitian.eq
    simpa only [D, R, ObsModel.window, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hpow : c * ℓ ^ M.α = 1 := by
    dsimp [c]
    rw [← Real.rpow_add hℓ, neg_add_cancel, Real.rpow_zero]
  have he : (fun k => ∫ η, M.cellRemainder J T κ h u η ∂M.etaLaw (.ofReal s) k) =
      fun k => (a + D *ᵥ b) ⬝ᵥ M.mean (.ofReal s) k - b ⬝ᵥ k + (b ⬝ᵥ h - C) - c * F k := by
    funext k
    have hP : IsProbabilityMeasure (M.etaLaw (.ofReal s) k) := ObsLaws.isProbabilityMeasure_obsLaw (N := M.N) (ε := M.ε) (lam := M.lam) ha.param.1 M.s₀ (.ofReal s) k
    have h1 := (memLp_linearPart ha hs R h u k).integrable one_le_two
    have h2 := ((fast_memLp ha hs hsR h k hκ b).integrable one_le_two).const_mul c
    change (∫ η, M.linearPart R h u η - c * M.fast (.ofReal R) h κ b η ∂M.etaLaw (.ofReal s) k) = _
    rw [integral_sub h1 h2, integral_const_mul, mean_linearPart ha hs]
    have he' : b ⬝ᵥ (D *ᵥ M.mean (.ofReal s) k) = (D *ᵥ b) ⬝ᵥ M.mean (.ofReal s) k := by
      calc _ = b ⬝ᵥ (Dᵀ *ᵥ M.mean (.ofReal s) k) := by rw [hD]
        _ = _ := by rw [Matrix.dotProduct_transpose_mulVec, dotProduct_comm]
    dsimp only [F, ObsModel.fastMinusNoise]
    change a ⬝ᵥ M.mean (.ofReal s) k - C - c * (∫ η, M.fast (.ofReal R) h κ b η ∂M.etaLaw (.ofReal s) k) = _
    rw [dotProduct_sub, dotProduct_sub, add_dotProduct, he', mul_sub, ← mul_assoc, hpow, one_mul]
    ring
  have hd := gradient_mean ha hs (a + D *ᵥ b) q
  have hb := gradient_dot b q
  have hF : DifferentiableAt ℝ F q := hf q
  have eF : (fun k => (a + D *ᵥ b) ⬝ᵥ M.mean (.ofReal s) k - b ⬝ᵥ k + (b ⬝ᵥ h - C) - c * F k) =
      ((fun k => (a + D *ᵥ b) ⬝ᵥ M.mean (.ofReal s) k - b ⬝ᵥ k + (b ⬝ᵥ h - C)) - fun k => c * F k) := by
    funext k; simp only [Pi.sub_apply]
  unfold ObsModel.meanGrad
  rw [he, eF]
  funext x
  unfold spinGradient
  have eG := congrFun hd.2 x
  have eB := congrFun hb.2 x
  unfold spinGradient at eG eB
  have hd' : DifferentiableAt ℝ (fun k => (a + D *ᵥ b) ⬝ᵥ M.mean (.ofReal s) k - b ⬝ᵥ k + (b ⬝ᵥ h - C)) q := by
    exact (hd.1.sub hb.1).add_const (b ⬝ᵥ h - C)
  rw [fderiv_sub hd' (hF.const_mul c), fderiv_add_const]
  have e : (fun k => (a + D *ᵥ b) ⬝ᵥ M.mean (.ofReal s) k - b ⬝ᵥ k) =
      (fun k => (a + D *ᵥ b) ⬝ᵥ M.mean (.ofReal s) k) - (fun k => b ⬝ᵥ k) := by funext k; simp only [Pi.sub_apply]
  rw [e, fderiv_sub hd.1 hb.1, fderiv_const_mul hF]
  simp only [sub_apply, smul_apply, smul_eq_mul, Pi.sub_apply, Pi.smul_apply]
  rw [eG, eB]

/-- The algebraic decomposition (7449). All commutations are between
zero-source convolution matrices. -/
theorem static_decomposition (M : ObsModel) (s R r : ℝ) (u q : M.Fld) :
    let G := M.cov (.ofReal s)
    let GR := M.cov (.ofReal R)
    let Q := M.smooth r * M.smooth r
    let D := M.window s (.ofReal R)
    let a := M.smooth R *ᵥ u
    let b := Q *ᵥ (GR *ᵥ a)
    let v := a + D *ᵥ b
    M.covAt (.ofReal s) q *ᵥ v - b =
      -((G - M.covAt (.ofReal s) q) *ᵥ v) +
      (Q * (G * (1 + D * GR) - GR)) *ᵥ a + ((1 - Q) * G) *ᵥ a := by
  dsimp only
  let G := M.cov (.ofReal s)
  let GR := M.cov (.ofReal R)
  let Q := M.smooth r * M.smooth r
  let D := M.window s (.ofReal R)
  let a := M.smooth R *ᵥ u
  let b := Q *ᵥ (GR *ᵥ a)
  let v := a + D *ᵥ b
  let H := M.covAt (.ofReal s) q
  have hQ : MobilityBounds.IsConv Q := (MobilityBounds.isConv_heat _).mul (MobilityBounds.isConv_heat _)
  have hG := MobilityBounds.isConv_cov M (.ofReal s)
  have hD := MobilityBounds.isConv_window M s (.ofReal R)
  have hc : G * D * Q = Q * (G * D) := (hG.mul hD).commute hQ |>.eq
  have h' : G *ᵥ v - b = (Q * (G * (1 + D * GR) - GR)) *ᵥ a + ((1 - Q) * G) *ᵥ a := by
    have hMat : G * (1 + D * Q * GR) - Q * GR = Q * (G * (1 + D * GR) - GR) + (1 - Q) * G := by
      rw [mul_add, mul_one, mul_add, mul_one, mul_sub, mul_add, sub_mul, one_mul]
      have e : G * (D * Q * GR) = Q * (G * (D * GR)) := by
        rw [← mul_assoc, ← mul_assoc, hc, mul_assoc Q, mul_assoc G]
      rw [e]
      noncomm_ring
    have hv : v = (1 + D * Q * GR) *ᵥ a := by
      change a + D *ᵥ (Q *ᵥ (GR *ᵥ a)) = _
      simp only [Matrix.add_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec]
    have hb' : b = (Q * GR) *ᵥ a := by
      change Q *ᵥ (GR *ᵥ a) = _
      rw [Matrix.mulVec_mulVec]
    rw [hv, hb', Matrix.mulVec_mulVec, ← Matrix.sub_mulVec, hMat, Matrix.add_mulVec]
  change H *ᵥ v - b = -((G - H) *ᵥ v) + (Q * (G * (1 + D * GR) - GR)) *ᵥ a + ((1 - Q) * G) *ᵥ a
  rw [Matrix.sub_mulVec, add_assoc, ← h']
  abel

end Phi44Eps.Proofs.Upper
