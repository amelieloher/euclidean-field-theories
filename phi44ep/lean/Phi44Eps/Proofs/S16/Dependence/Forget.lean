module

public import Phi44Eps.Statements.S16.Dependence
import Phi44Eps.Proofs.S16.Dependence.Compare
import Phi44Eps.Proofs.S16.Dependence.Coupling
import Phi44Eps.Proofs.S16.Dependence.Kernel
import Phi44Eps.Proofs.S16.Dependence.Weights
import Phi44Eps.Proofs.S16.Laws.Joint
import Phi44Eps.Proofs.S16.MobilityBounds.Setting
import Phi44Eps.Proofs.S16.Size.Laws
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-!
# Lemma 16.12, a source is forgotten

Paper `paper/phi44eps.tex`, e.obs.forget, lines 6666–6670, proof lines 6695–6700, and line 6703 for the kernel. The targets are `responseDependenceForget` and `responseDependenceForgetKernel`. Both are the
statement `forget_family` for finitely many functions `F_y` with weights `w_y > 0` and `∑_y |F_y(h) - F_y(h')| w_y ≤ K Θ_x(h,h')^{1/6}`: the coupling of the two observations bounds the mean of `Θ_x`, and
Jensen's inequality for the power `1/6` gives the claim.
-/

public section

open MeasureTheory
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs

namespace Dependence

variable {M : ObsModel}

/-- `Θ_x` is continuous. -/
private theorem continuous_obsDist (c₁ ρ : ℝ) (x : TorusSite M.N) : Continuous fun p : M.Fld × M.Fld => M.obsDist c₁ ρ x p.1 p.2 := by
  unfold ObsModel.obsDist
  fun_prop

/-- A function with the modulus `K Θ_x^{1/6}` is continuous. -/
private theorem continuous_of_modulus {c₁ ρ K : ℝ} {x : TorusSite M.N} {F : M.Fld → ℝ} (hF : ∀ h h', |F h - F h'| ≤ K * M.obsDist c₁ ρ x h h' ^ (1 / 6 : ℝ)) : Continuous F := by
  refine continuous_iff_continuousAt.2 fun h => ?_
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have h1 : Continuous fun q : M.Fld => K * M.obsDist c₁ ρ x q h ^ (1 / 6 : ℝ) :=
    continuous_const.mul (((continuous_obsDist c₁ ρ x).comp (continuous_id.prodMk continuous_const)).rpow_const fun _ => Or.inr (by norm_num))
  have h2 := h1.tendsto h
  have h3 : K * M.obsDist c₁ ρ x h h ^ (1 / 6 : ℝ) = 0 := by
    have : M.obsDist c₁ ρ x h h = 0 := by simp [ObsModel.obsDist]
    rw [this, Real.zero_rpow (by norm_num), mul_zero]
  rw [h3] at h2
  exact squeeze_zero (fun _ => dist_nonneg) (fun q => hF q h) h2

/-- Such a function has a mean under the law of every observation. -/
private theorem integrable_of_modulus (hM : M.IsAdmissible) {c₁ ρ K : ℝ} (hρ : 0 ≤ ρ) (hK : 0 ≤ K) {x : TorusSite M.N} {F : M.Fld → ℝ}
    (hF : ∀ h h', |F h - F h'| ≤ K * M.obsDist c₁ ρ x h h' ^ (1 / 6 : ℝ)) (r : ℝ) (R : ℝ≥0∞) (k : M.Fld) : Integrable F (M.obsLaw r R k) := by
  have hP : IsProbabilityMeasure (M.obsLaw r R k) := ObsLaws.isProbabilityMeasure_obsLaw hM.param.1 r R k
  have h1 (z : TorusSite M.N) := (NaturalSize.obs_mean hM r R k).1 z
  have h2 : Integrable (fun q => M.obsDist c₁ ρ x q 0) (M.obsLaw r R k) := by
    refine (integrable_finsetSum _ fun z _ => ?_).const_mul _
    simpa using (h1 z).abs.const_mul (decayWeight c₁ ρ (x - z))
  refine Integrable.mono' ((((integrable_const 1).add h2).const_mul K).add (integrable_const |F 0|)) (continuous_of_modulus hF).aestronglyMeasurable (ae_of_all _ fun q => ?_)
  have h3 := hF q 0
  have h4 := obsDist_nonneg (c₁ := c₁) hρ x q 0
  have h5 : M.obsDist c₁ ρ x q 0 ^ (1 / 6 : ℝ) ≤ 1 + M.obsDist c₁ ρ x q 0 := by
    rcases le_total (M.obsDist c₁ ρ x q 0) 1 with h | h
    · exact (Real.rpow_le_one h4 h (by norm_num)).trans (le_add_of_nonneg_right h4)
    · exact (Real.rpow_le_self_of_one_le h (by norm_num)).trans (le_add_of_nonneg_left zero_le_one)
  have h6 : |F q| ≤ |F q - F 0| + |F 0| := by simpa using abs_add_le (F q - F 0) (F 0)
  change |F q| ≤ K * (1 + M.obsDist c₁ ρ x q 0) + |F 0|
  linarith [mul_le_mul_of_nonneg_left h5 hK]

/-- Jensen's inequality for the power `1/6`. -/
private theorem integral_rpow_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → ℝ} (h0 : ∀ ω, 0 ≤ f ω) (hf : Integrable f P) :
    Integrable (fun ω => f ω ^ (1 / 6 : ℝ)) P ∧ ∫ ω, f ω ^ (1 / 6 : ℝ) ∂P ≤ (∫ ω, f ω ∂P) ^ (1 / 6 : ℝ) := by
  have hi : Integrable (fun ω => f ω ^ (1 / 6 : ℝ)) P := by
    refine Integrable.mono' ((integrable_const 1).add hf) (hf.aestronglyMeasurable.aemeasurable.pow_const _).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (h0 ω) _)]
    change _ ≤ 1 + f ω
    rcases le_total (f ω) 1 with h | h
    · exact (Real.rpow_le_one (h0 ω) h (by norm_num)).trans (le_add_of_nonneg_right (h0 ω))
    · exact (Real.rpow_le_self_of_one_le h (by norm_num)).trans (le_add_of_nonneg_left zero_le_one)
  exact ⟨hi, (Real.concaveOn_rpow (by norm_num) (by norm_num)).le_map_integral (Real.continuous_rpow_const (by norm_num)).continuousOn isClosed_Ici (ae_of_all _ h0) hf hi⟩

/-- **A source is forgotten**, for finitely many functions with weights. -/
theorem forget_family : ForObsSettings fun c₁ C M _ Rmax => ∀ ρ s : ℝ, 4 * M.s₀ ≤ ρ → ρ ≤ s → s ≤ Rmax →
    ∀ (ι : Type) [Fintype ι] (x : TorusSite M.N) (F : ι → M.Fld → ℝ) (w : ι → ℝ) (K : ℝ), 0 ≤ K → (∀ i, 0 < w i) →
      (∀ h h', ∑ i, |F i h - F i h'| * w i ≤ K * M.obsDist c₁ ρ x h h' ^ (1 / 6 : ℝ)) →
      (∀ i k, Integrable (F i) (M.obsLaw ρ (.ofReal s) k)) ∧
      ∀ k k', ∑ i, |∫ q, F i q ∂M.obsLaw ρ (.ofReal s) k - ∫ q, F i q ∂M.obsLaw ρ (.ofReal s) k'| * w i ≤
        C * K * ((ρ / s) ^ ((3 - M.α) / 2) * M.size s x (k - k')) ^ (1 / 6 : ℝ) := by
  refine MobilityBounds.forObsSettings_of exists_source_coupling exists_source_coupling fun c₁ C _ _ _ hC _ => ?_
  refine ⟨C ^ (1 / 6 : ℝ), by positivity, fun M _ Rmax hM hs2 _ hcoup _ ρ s hρ hρs hs ι _ x F w K hK hw hF => ?_⟩
  have hρ0 : 0 < ρ := by linarith
  have hs0 : 0 < s := by linarith
  have hmod (i : ι) (h h' : M.Fld) : |F i h - F i h'| ≤ K / w i * M.obsDist c₁ ρ x h h' ^ (1 / 6 : ℝ) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (hw i)]
    exact (Finset.single_le_sum (f := fun i => |F i h - F i h'| * w i) (fun j _ => mul_nonneg (abs_nonneg _) (hw j).le) (Finset.mem_univ i)).trans (hF h h')
  have hint (i : ι) (k : M.Fld) : Integrable (F i) (M.obsLaw ρ (.ofReal s) k) := integrable_of_modulus hM hρ0.le (div_nonneg hK (hw i).le) (hmod i) _ _ _
  refine ⟨hint, fun k k' => ?_⟩
  obtain ⟨Ω, _, P, Z, Z', hP, hZ, hZ', lZ, lZ', hd⟩ := hcoup ρ s hρ hρs hs k k'
  obtain ⟨d1, d2⟩ := hd x
  have hc (i : ι) : Continuous (F i) := continuous_of_modulus (hmod i)
  have i1 (i : ι) : Integrable (fun ω => F i (Z ω)) P := by
    have h1 := hint i k
    rw [← lZ] at h1
    exact h1.comp_measurable hZ
  have i2 (i : ι) : Integrable (fun ω => F i (Z' ω)) P := by
    have h1 := hint i k'
    rw [← lZ'] at h1
    exact h1.comp_measurable hZ'
  have e1 (i : ι) : ∫ q, F i q ∂M.obsLaw ρ (.ofReal s) k - ∫ q, F i q ∂M.obsLaw ρ (.ofReal s) k' = ∫ ω, (F i (Z ω) - F i (Z' ω)) ∂P := by
    rw [integral_sub (i1 i) (i2 i), ← lZ, ← lZ', integral_map hZ.aemeasurable (hc i).aestronglyMeasurable, integral_map hZ'.aemeasurable (hc i).aestronglyMeasurable]
  have i3 (i : ι) : Integrable (fun ω => |F i (Z ω) - F i (Z' ω)| * w i) P := ((i1 i).sub (i2 i)).abs.mul_const _
  have h0 (ω : Ω) := obsDist_nonneg (c₁ := c₁) hρ0.le x (Z ω) (Z' ω)
  obtain ⟨j1, j2⟩ := integral_rpow_le h0 d1
  have hς : 0 ≤ (ρ / s) ^ ((3 - M.α) / 2) * M.size s x (k - k') := mul_nonneg (by positivity) (zero_le_one.trans (one_le_obsSize hs0.le x _))
  calc _ ≤ ∑ i, ∫ ω, |F i (Z ω) - F i (Z' ω)| * w i ∂P := Finset.sum_le_sum fun i _ => by
        rw [e1, integral_mul_const]
        exact mul_le_mul_of_nonneg_right abs_integral_le_integral_abs (hw i).le
    _ = ∫ ω, ∑ i, |F i (Z ω) - F i (Z' ω)| * w i ∂P := (integral_finsetSum _ fun i _ => i3 i).symm
    _ ≤ ∫ ω, K * M.obsDist c₁ ρ x (Z ω) (Z' ω) ^ (1 / 6 : ℝ) ∂P := integral_mono (integrable_finsetSum _ fun i _ => i3 i) (j1.const_mul K) fun ω => hF _ _
    _ = K * ∫ ω, M.obsDist c₁ ρ x (Z ω) (Z' ω) ^ (1 / 6 : ℝ) ∂P := integral_const_mul _ _
    _ ≤ K * (C * ((ρ / s) ^ ((3 - M.α) / 2) * M.size s x (k - k'))) ^ (1 / 6 : ℝ) :=
        mul_le_mul_of_nonneg_left (j2.trans (Real.rpow_le_rpow (integral_nonneg h0) d2 (by norm_num))) hK
    _ = _ := by rw [Real.mul_rpow hC.le hς]; ring

end Dependence

open Dependence

/-- **Lemma 16.12, a source is forgotten** (`Phi44Eps.ResponseDependence.partForget.Stmt`, line 6666). -/
theorem responseDependenceForget : Phi44Eps.ResponseDependence.partForget.Stmt := by
  refine MobilityBounds.forObsSettings_of forget_family forget_family fun c₁ C _ _ _ hC _ => ⟨C, hC, fun M _ Rmax hM hs2 _ H _ ρ s hρ hρs hs x F hF => ?_⟩
  have hρ0 : 0 < ρ := by linarith
  obtain ⟨h1, h2⟩ := H ρ s hρ hρs hs Unit x (fun _ => F) (fun _ => 1) (ρ ^ M.α) (Real.rpow_nonneg hρ0.le _) (fun _ => one_pos) fun h h' => by simpa using hF h h'
  exact ⟨fun k => h1 () k, fun k k' => by simpa using h2 k k'⟩

/-- **The mean kernel forgets a source** (`Phi44Eps.ResponseDependence.partForgetKernel.Stmt`, line 6703). -/
theorem responseDependenceForgetKernel : Phi44Eps.ResponseDependence.partForgetKernel.Stmt := by
  refine MobilityBounds.forObsSettings_of responseDependenceKernel forget_family fun c₁ A C _ _ hA hC => ⟨C * A, by positivity, fun M _ Rmax hM hs2 _ hker H ρ s hρ hρs hs κ hκ => ?_⟩
  have hρ0 : 0 < ρ := by linarith
  have h1 (x : TorusSite M.N) := H ρ s hρ hρs hs (TorusSite M.N) x (fun y q => M.smoothResponse ρ q κ x y) (fun y => decayWeight c₁ ρ (x - y) ^ (-(1 / 4) : ℝ)) (A * ρ ^ M.α)
    (by positivity) (fun y => Real.rpow_pos_of_pos (decayWeight_pos _ _ _) _) fun h h' => (hker ρ hρ (hρs.trans hs) κ hκ h h').2 x
  exact ⟨fun k x y => (h1 x).1 y k, fun k k' x => ((h1 x).2 k k').trans_eq (by ring)⟩

end Phi44Eps.Proofs
