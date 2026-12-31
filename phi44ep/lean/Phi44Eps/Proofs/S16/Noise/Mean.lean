module

public import Phi44Eps.Statements.S16.DiffusionFacts
import Phi44Eps.Proofs.Foundations.GaussianParts.ByParts
import Phi44Eps.Proofs.Foundations.ObservationEnergy.Window
import Phi44Eps.Proofs.S9.Chain.Coarse
import Phi44Eps.Proofs.S16.Form.Law
import Phi44Eps.Proofs.S16.Identity.Score
import Phi44Eps.Proofs.S16.Laws.Covariance
import Phi44Eps.Proofs.S16.Laws.Density
import Phi44Eps.Proofs.S16.Laws.Matrices
import Phi44Eps.Proofs.S16.MeanDerivative.ByParts
import Phi44Eps.Proofs.S16.MeanDerivative.Laws
import Phi44Eps.Proofs.S16.MeanDerivative.Main

/-!
# The functions `f_i` are smooth

Paper `paper/phi44eps.tex`, line 6418: "The function `f_i` is smooth in `h_s`, because the law `E_{s,h_s}` of `η` has a bounded density with respect to `E_{ρ,h_ρ}`." For `s₀ < s < ρ` the density is bounded for every pair of
observations, so a function in `L^p(ρ,k)` lies in `L^p(s,q)` for every `q` (`memLp_of_finer`), and its mean is a function of class `C¹` of `q` if `F` and `η F` are square integrable (`contDiff_mean`).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs.NoiseLayer

variable {M : ObsModel}

private theorem window_posDef (hM : M.IsAdmissible) {s t : ℝ} (hs : 0 < s) (hst : s < t) : (M.window s (.ofReal t)).PosDef :=
  ObsEnergy.torusWindowMatrix_posDef hM.ε_nonneg (by linarith [hM.ε_le]) hs ((ENNReal.ofReal_lt_ofReal_iff (hs.trans hst)).2 hst)

/-- **The density of the law `E_{s,q}` of `η` with respect to `E_{ρ,k}` is bounded** (line 6418). -/
theorem exists_etaLaw_le (hM : M.IsAdmissible) {s ρ : ℝ} (hs : M.s₀ < s) (hsρ : s < ρ) (k q : M.Fld) : ∃ K : ℝ, M.etaLaw (.ofReal s) q ≤ ENNReal.ofReal K • M.etaLaw (.ofReal ρ) k := by
  have h0 := hM.s₀_pos
  have hs0 := h0.trans hs
  obtain ⟨hZ, hZ₀, c, hc, e⟩ := obsEtaDensity M hM _ q (MeanDeriv.isBase_ofReal hM hs q)
  obtain ⟨-, -, c', hc', e'⟩ := obsEtaDensity M hM _ k (MeanDeriv.isBase_ofReal hM (hs.trans hsρ) k)
  have hθ (R : ℝ≥0∞) : M.θ • M.mobility R = M.window M.s₀ R := M.θ_smul_mobility (ObsLaws.θ_pos hM).ne' R
  rw [hθ] at e e'
  obtain ⟨K, hK⟩ := TwoScale.exists_bound_quotient (window_posDef hM h0 hs) (window_posDef hM hs0 hsρ) (window_posDef hM h0 (hs.trans hsρ)) (Chain.window_add M.ε M.s₀ hs0 (.ofReal ρ))
    (ObsLaws.commute_window _ _ _ _) k q 0
  have hZm := hZ.continuous.measurable
  refine ⟨K * c / c', ?_⟩
  rw [e, e', ← withDensity_smul _ (by fun_prop)]
  refine withDensity_mono (.of_forall fun η => ?_)
  set A := (η - k) ⬝ᵥ ((M.window M.s₀ (.ofReal ρ))⁻¹ *ᵥ (η - k))
  set B := (η - q) ⬝ᵥ ((M.window M.s₀ (.ofReal s))⁻¹ *ᵥ (η - q))
  have h1 : Real.exp (0 + 1 / 2 * A - 1 / 2 * B) ≤ K := by
    refine le_trans (le_mul_of_one_le_right (Real.exp_pos _).le ?_) (hK η)
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun x _ => sq_nonneg _)
  have hK0 : 0 ≤ K := (Real.exp_pos _).le.trans h1
  have h2 : Real.exp (-(1 / 2 * B)) ≤ K * Real.exp (-(1 / 2 * A)) := by
    have h3 : Real.exp (-(1 / 2 * B)) = Real.exp (0 + 1 / 2 * A - 1 / 2 * B) * Real.exp (-(1 / 2 * A)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [h3]
    exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
  rw [Pi.smul_apply, smul_eq_mul, ← ENNReal.ofReal_mul (div_nonneg (mul_nonneg hK0 hc.le) hc'.le)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc c * (torusZ M.N M.ε M.g M.lam M.s₀ η * Real.exp (-(1 / 2 * B))) ≤ c * (torusZ M.N M.ε M.g M.lam M.s₀ η * (K * Real.exp (-(1 / 2 * A)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (hZ₀ η).le) hc.le
    _ = K * c / c' * (c' * (torusZ M.N M.ε M.g M.lam M.s₀ η * Real.exp (-(1 / 2 * A)))) := by field_simp

theorem memLp_of_finer (hM : M.IsAdmissible) {s ρ : ℝ} (hs : M.s₀ < s) (hsρ : s < ρ) {k : M.Fld} {F : M.Fld → ℝ} {p : ℝ≥0∞} (hF : MemLp F p (M.etaLaw (.ofReal ρ) k)) (q : M.Fld) :
    MemLp F p (M.etaLaw (.ofReal s) q) := by
  obtain ⟨K, hK⟩ := exists_etaLaw_le hM hs hsρ k q
  exact hF.of_measure_le_smul ENNReal.ofReal_ne_top hK

/-- The field `η(x)` has all moments. -/
theorem memLp_eta (hM : M.IsAdmissible) {R : ℝ≥0∞} {h : M.Fld} (hb : M.IsBase R h) {p : ℝ≥0∞} (hp : p ≠ ⊤) (x : TorusSite M.N) : MemLp (fun η : M.Fld => η x) p (M.etaLaw R h) := by
  have hθ := ObsLaws.θ_pos hM
  have h1 := ((obsCovariance M hM R h hb).1 (Pi.single x 1) p hp).const_mul M.θ
  have e : (fun η : M.Fld => M.θ * M.obs (Pi.single x 1) η) = fun η => η x := by
    funext η
    rw [ObsModel.obs, single_one_dotProduct, mul_inv_cancel_left₀ hθ.ne']
  rwa [e] at h1

/-- Products with `η(x)`: if `F ∈ L⁴` then `η(x) F ∈ L²`. -/
theorem memLp_eta_mul (hM : M.IsAdmissible) {R : ℝ≥0∞} {h : M.Fld} (hb : M.IsBase R h) {F : M.Fld → ℝ} (hF : MemLp F 4 (M.etaLaw R h)) (x : TorusSite M.N) :
    MemLp (fun η : M.Fld => η x * F η) 2 (M.etaLaw R h) := by
  have : ENNReal.HolderTriple 4 4 2 := ⟨by
    rw [← two_mul, show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ENNReal.mul_inv (by simp) (by simp), ← mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]⟩
  exact MemLp.mul (p := 4) (q := 4) (r := 2) (memLp_eta hM hb (by simp) x) hF

/-- **The mean is of class `C¹` in the observation** (line 6418). -/
theorem contDiff_mean (hM : M.IsAdmissible) {s : ℝ} (hs : M.s₀ < s) {F : M.Fld → ℝ} (hF : ∀ q, MemLp F 2 (M.etaLaw (.ofReal s) q))
    (hF' : ∀ q x, MemLp (fun η : M.Fld => η x * F η) 2 (M.etaLaw (.ofReal s) q)) : ContDiff ℝ 1 fun q => ∫ η, F η ∂M.etaLaw (.ofReal s) q := by
  have hcont {G : M.Fld → ℝ} (hG : ∀ q, MemLp G 2 (M.etaLaw (.ofReal s) q)) : Differentiable ℝ fun q => ∫ η, G η ∂M.etaLaw (.ofReal s) q := fun q => ((meanDerivative M hM s q hs).2.1 G (hG q)).1
  have hη (q : M.Fld) (x : TorusSite M.N) : MemLp (fun η : M.Fld => η x) 2 (M.etaLaw (.ofReal s) q) := memLp_eta hM (MeanDeriv.isBase_ofReal hM hs q) (by simp) x
  refine contDiff_one_iff_fderiv.2 ⟨hcont hF, ?_⟩
  set g : M.Fld → ℝ := fun q => ∫ η, F η ∂M.etaLaw (.ofReal s) q with hg
  have hgrad (q : M.Fld) : spinGradient g q = (M.θ • M.mobility (.ofReal s))⁻¹ *ᵥ fun x => ∫ η, η x * F η ∂M.etaLaw (.ofReal s) q - (∫ η, η x ∂M.etaLaw (.ofReal s) q) * g q := by
    have hP := ObsForm.isProbabilityMeasure_etaLaw hM (.ofReal s) q
    refine ((meanDerivative M hM s q hs).2.1 F (hF q)).2.1.trans ?_
    congr 1
    funext x
    exact covariance_eq_sub (hη q x) (hF q)
  have hgc : Continuous (spinGradient g) := by
    rw [funext hgrad]
    refine Continuous.matrix_mulVec continuous_const (continuous_pi fun x => ?_)
    exact (hcont fun q => hF' q x).continuous.sub ((hcont fun q => hη q x).continuous.mul (hcont hF).continuous)
  have e (q : M.Fld) : fderiv ℝ g q = ∑ x, spinGradient g q x • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : TorusSite M.N => ℝ) x := by
    ext v
    rw [← GaussianParts.dotProduct_spinGradient]
    simp [dotProduct, mul_comm]
  rw [funext e]
  exact continuous_finsetSum _ fun x _ => ((continuous_apply x).comp hgc).smul continuous_const

end Phi44Eps.Proofs.NoiseLayer
