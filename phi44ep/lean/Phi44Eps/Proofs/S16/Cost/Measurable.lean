module

public import Phi44Eps.Statements.S16.DiffusionFacts
import Phi44Eps.Proofs.Foundations.ObservationEnergy.Gaussian
import Phi44Eps.Proofs.Foundations.ObservationEnergy.Law
import Phi44Eps.Proofs.Foundations.ObservationEnergy.Window
import Phi44Eps.Proofs.Foundations.Partition.Torus
import Phi44Eps.Proofs.S16.Laws.Covariance
import Phi44Eps.Proofs.S16.Laws.Joint
import Phi44Eps.Proofs.S16.MeanDerivative.Laws
import Phi44Eps.Proofs.S16.MeanDerivative.Main

/-!
# Joint measurability in the length and the observation

Paper `paper/phi44eps.tex`, line 5992 and Proposition 16.8(ii). For `s₀ ≤ a < b` the law of `h_a` under `E_{b,k}` has the density `Z_a(q)/Z_b(k)` times a Gaussian density with the covariance matrix `D_{a,b}`. This density is a
measurable function of `(a,b,k,q)`. So the conditional means over `h_t` are measurable in the pair of `t` and the condition (`exists_measurable_mean`), and so is the gradient `∂E_{t,q}[F]` (`exists_measurable_meanGrad`). These
facts are used to exchange the integral over the lengths with that over the observations.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs.CostBounds

section Gaussian

variable {X Y : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace Y]

private theorem measurable_det {S : Y → Matrix X X ℝ} (hS : ∀ i j, Measurable fun y => S y i j) : Measurable fun y => (S y).det := by
  simp only [Matrix.det_apply]
  exact Finset.measurable_sum _ fun σ _ => (Finset.measurable_prod _ fun i _ => hS _ _).const_smul _

private theorem measurable_inv {S : Y → Matrix X X ℝ} (hS : ∀ i j, Measurable fun y => S y i j) (i j : X) : Measurable fun y => (S y)⁻¹ i j := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, Matrix.adjugate_apply]
  refine (measurable_det hS).inv.mul (measurable_det fun a b => ?_)
  by_cases h : a = j
  · subst h
    simp
  · simpa [Matrix.updateRow_ne h] using hS a b

private theorem measurable_gaussianDensity {S : Y → Matrix X X ℝ} (hS : ∀ i j, Measurable fun y => S y i j) {m k : Y → X → ℝ} (hm : Measurable m) (hk : Measurable k) :
    Measurable fun y => gaussianDensity (S y) (m y) (k y) := by
  have h1 (i : X) : Measurable fun y => (k y - m y) i := (measurable_pi_apply i).comp (hk.sub hm)
  have h2 : Measurable fun y => ((2 * Real.pi) • S y).det := measurable_det fun i j => (hS i j).const_mul _
  have h3 : Measurable fun y => (k y - m y) ⬝ᵥ ((S y)⁻¹ *ᵥ (k y - m y)) := by
    simp only [dotProduct, Matrix.mulVec]
    exact Finset.measurable_sum _ fun i _ => (h1 i).mul (Finset.measurable_sum _ fun j _ => (measurable_inv hS i j).mul (h1 j))
  exact h2.sqrt.inv.mul (h3.neg.div_const 2).exp

end Gaussian

variable {M : ObsModel}

/-- The cutoff kernel at the length `max s₀ t` is a continuous function of `t`. -/
private theorem continuous_cut (hM : M.IsAdmissible) (x : TorusSite M.N) : Continuous fun t : ℝ => torusCutKernel M.N M.ε (max M.s₀ t) x := by
  refine continuous_iff_continuousAt.2 fun t => ?_
  have h0 : 0 < max M.s₀ t := lt_max_of_lt_left hM.s₀_pos
  exact ContinuousAt.comp (f := fun t => max M.s₀ t) (Partition.hasDerivAt_torusCutKernel M.N hM.ε_nonneg (by linarith [hM.ε_le]) h0 x).continuousAt (by fun_prop)

private theorem measurable_Z (hM : M.IsAdmissible) : Measurable fun p : ℝ × M.Fld => torusZ M.N M.ε M.g M.lam (max M.s₀ p.1) p.2 := by
  have hμ : IsFiniteMeasure (torusLaw M.N M.ε M.g M.lam 0 0) := ferroLaw_isFiniteMeasure _ _ _ _
  have hc (x : TorusSite M.N) := continuous_cut hM x
  have h : Continuous fun q : (ℝ × M.Fld) × M.Fld => Real.exp (ferroExponent (-fun x y => torusCutKernel M.N M.ε (max M.s₀ q.1.1) (x - y)) q.1.2 q.2) := by
    refine Real.continuous_exp.comp ?_
    unfold ferroExponent
    refine ((continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun y _ => ?_).div_const 2).add (by fun_prop)
    exact (((hc (x - y)).comp (continuous_fst.comp continuous_fst)).neg.mul (by fun_prop)).mul (by fun_prop)
  exact (h.stronglyMeasurable.integral_prod_right (ν := torusLaw M.N M.ε M.g M.lam 0 0)).measurable

private theorem window_apply {a b : ℝ} (hb : 0 < b) (x y : TorusSite M.N) :
    M.window a (.ofReal b) x y = torusCutKernel M.N M.ε a (x - y) - torusCutKernel M.N M.ε b (x - y) := by
  change torusCutKernel M.N M.ε a (x - y) - torusCutKernelTop M.N M.ε (.ofReal b) (x - y) = _
  rw [torusCutKernelTop, ite_eq_right ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hb.le]

/-- The density of `h_a` under `E_{b,k}` at the point `q`, at the lengths `max s₀ a` and `max s₀ b`. -/
private noncomputable def dens (M : ObsModel) (a b : ℝ) (k q : M.Fld) : ℝ :=
  torusZ M.N M.ε M.g M.lam (max M.s₀ a) q / torusZ M.N M.ε M.g M.lam (max M.s₀ b) k * gaussianDensity (M.window (max M.s₀ a) (.ofReal (max M.s₀ b))) k q

private theorem measurable_dens (hM : M.IsAdmissible) : Measurable fun p : (ℝ × ℝ) × M.Fld × M.Fld => dens M p.1.1 p.1.2 p.2.1 p.2.2 := by
  have h1 := (measurable_Z hM).comp (g := fun p : ℝ × M.Fld => _) (f := fun p : (ℝ × ℝ) × M.Fld × M.Fld => (p.1.1, p.2.2)) (by fun_prop)
  have h2 := (measurable_Z hM).comp (g := fun p : ℝ × M.Fld => _) (f := fun p : (ℝ × ℝ) × M.Fld × M.Fld => (p.1.2, p.2.1)) (by fun_prop)
  refine (h1.div h2).mul (measurable_gaussianDensity (fun x y => ?_) (by fun_prop) (by fun_prop))
  simp only [window_apply (lt_max_of_lt_left hM.s₀_pos)]
  exact ((continuous_cut hM _).measurable.comp (by fun_prop)).sub ((continuous_cut hM _).measurable.comp (by fun_prop))

private theorem obsLaw_eq (hM : M.IsAdmissible) {a b : ℝ} (ha : M.s₀ ≤ a) (hab : a < b) (k : M.Fld) :
    (∀ q, 0 ≤ dens M a b k q) ∧ M.obsLaw a (.ofReal b) k = volume.withDensity fun q => .ofReal (dens M a b k q) := by
  have ha0 := hM.s₀_pos.trans_le ha
  have hb0 := ha0.trans hab
  have hg := hM.param.1
  have hS : (M.window a (.ofReal b)).PosDef := ObsEnergy.torusWindowMatrix_posDef hM.ε_nonneg (by linarith [hM.ε_le]) ha0 ((ENNReal.ofReal_lt_ofReal_iff hb0).2 hab)
  have e (q : M.Fld) : dens M a b k q = torusZ M.N M.ε M.g M.lam a q / torusZ M.N M.ε M.g M.lam b k * gaussianDensity (M.window a (.ofReal b)) k q := by
    rw [dens, max_eq_right ha, max_eq_right (ha.trans hab.le)]
  have h0 (q : M.Fld) : 0 < dens M a b k q := by
    rw [e]
    exact mul_pos (div_pos (ObsEnergy.torusZ_pos hg _ _ _ _) (ObsEnergy.torusZ_pos hg _ _ _ _)) (ObsEnergy.gaussianDensity_pos hS k q)
  refine ⟨fun q => (h0 q).le, (ObsEnergy.torusObsLaw_eq_gibbsMeasure hg M.ε M.lam a _ k hS).trans ?_⟩
  rw [gibbsMeasure]
  congr 1
  funext q
  have e2 : torusZTop M.N M.ε M.g M.lam (.ofReal b) k = torusZ M.N M.ε M.g M.lam b k := by
    simp only [torusZTop, torusZ, torusCutKernelTop, ite_eq_right ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hb0.le]
  have h1 := h0 q
  rw [e] at h1 ⊢
  rw [Phi44Eps.observationEnergy, neg_neg, e2]
  exact congrArg ENNReal.ofReal (Real.exp_log h1)

/-- The conditional mean over `h_t` given `h_s = k` is measurable in `(t,k)`, for `s₀ ≤ t < s`. -/
theorem exists_measurable_mean (hM : M.IsAdmissible) (s : ℝ) {Ψ : ℝ × M.Fld → ℝ≥0∞} (hΨ : Measurable Ψ) :
    ∃ Φ : ℝ × M.Fld → ℝ≥0∞, Measurable Φ ∧ ∀ t, M.s₀ ≤ t → t < s → ∀ k, Φ (t, k) = ∫⁻ q, Ψ (t, q) ∂M.obsLaw t (.ofReal s) k := by
  have hd : Measurable fun p : (ℝ × M.Fld) × M.Fld => ENNReal.ofReal (dens M p.1.1 s p.1.2 p.2) :=
    ((measurable_dens hM).comp (f := fun p : (ℝ × M.Fld) × M.Fld => ((p.1.1, s), p.1.2, p.2)) (by fun_prop)).ennreal_ofReal
  refine ⟨fun p => ∫⁻ q, ENNReal.ofReal (dens M p.1 s p.2 q) * Ψ (p.1, q), (hd.mul (hΨ.comp (f := fun p : (ℝ × M.Fld) × M.Fld => (p.1.1, p.2)) (by fun_prop))).lintegral_prod_right', fun t ht hts k => ?_⟩
  have h1 : Measurable fun q => ENNReal.ofReal (dens M t s k q) := ((measurable_dens hM).comp (f := fun q : M.Fld => ((t, s), k, q)) (by fun_prop)).ennreal_ofReal
  have h2 : Measurable fun q => Ψ (t, q) := hΨ.comp measurable_prodMk_left
  rw [(obsLaw_eq hM ht hts k).2]
  exact (lintegral_withDensity_eq_lintegral_mul _ h1 h2).symm

/-- The mean of a function of `η` is measurable in the length and the observation. -/
private theorem exists_measurable_integral (hM : M.IsAdmissible) {f : M.Fld → ℝ} (hf : Measurable f) :
    ∃ Φ : ℝ × M.Fld → ℝ, Measurable Φ ∧ ∀ t, M.s₀ < t → ∀ k, Φ (t, k) = ∫ η, f η ∂M.etaLaw (.ofReal t) k := by
  have hd : Measurable fun p : (ℝ × M.Fld) × M.Fld => dens M M.s₀ p.1.1 p.1.2 p.2 :=
    (measurable_dens hM).comp (f := fun p : (ℝ × M.Fld) × M.Fld => ((M.s₀, p.1.1), p.1.2, p.2)) (by fun_prop)
  refine ⟨fun p => ∫ η, dens M M.s₀ p.1 p.2 η * f η, ((hd.mul (hf.comp measurable_snd)).stronglyMeasurable.integral_prod_right (ν := volume)).measurable, fun t ht k => ?_⟩
  obtain ⟨h1, h2⟩ := obsLaw_eq hM le_rfl ht k
  have h3 : Measurable fun η => ENNReal.ofReal (dens M M.s₀ t k η) := (hd.comp (measurable_prodMk_left (x := (t, k)))).ennreal_ofReal
  rw [ObsModel.etaLaw, h2, integral_withDensity_eq_integral_toReal_smul h3 (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (.of_forall fun η => by simp only [smul_eq_mul, ENNReal.toReal_ofReal (h1 η)])

/-- **The gradient `∂E_{t,q}[F]` is measurable in `(t,q)`**, by the first formula of e.obs.deriv. -/
theorem exists_measurable_meanGrad (hM : M.IsAdmissible) {F : M.Fld → ℝ} (hF : Measurable F) :
    ∃ g : ℝ × M.Fld → M.Fld, Measurable g ∧ ∀ t, M.s₀ < t → ∀ q, MemLp F 2 (M.etaLaw (.ofReal t) q) → g (t, q) = M.meanGrad (.ofReal t) F q := by
  obtain ⟨a, ha, ea⟩ := exists_measurable_integral hM hF
  choose b hb eb using fun x => exists_measurable_integral hM (measurable_pi_apply (X := fun _ : TorusSite M.N => ℝ) x)
  choose c hc ec using fun x => exists_measurable_integral hM ((measurable_pi_apply (X := fun _ : TorusSite M.N => ℝ) x).mul hF)
  let A : ℝ → M.Mat := fun t => (M.window M.s₀ (.ofReal (max M.s₀ t)))⁻¹
  have hA (x y : TorusSite M.N) : Measurable fun p : ℝ × M.Fld => A p.1 x y := by
    refine measurable_inv (fun i j => ?_) x y
    simp only [window_apply (lt_max_of_lt_left hM.s₀_pos)]
    exact measurable_const.sub ((continuous_cut hM _).measurable.comp measurable_fst)
  refine ⟨fun p => A p.1 *ᵥ fun x => c x p - b x p * a p, ?_, fun t ht q hq => ?_⟩
  · refine measurable_pi_iff.2 fun x => ?_
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.measurable_sum _ fun y _ => (hA x y).mul ((hc y).sub ((hb y).mul ha))
  · have hP : IsProbabilityMeasure (M.etaLaw (.ofReal t) q) := ObsLaws.isProbabilityMeasure_obsLaw hM.param.1 M.s₀ _ q
    have hθ : M.θ ≠ 0 := (div_pos (Real.rpow_pos_of_pos hM.s₀_pos _) (Real.Gamma_pos_of_pos (by unfold alphaExp; linarith [hM.ε_le]))).ne'
    rw [((meanDerivative M hM t q ht).2.1 F hq).2.1, M.θ_smul_mobility hθ]
    simp only [A, max_eq_right ht.le]
    congr 1
    funext x
    have hx : MemLp (fun η : M.Fld => η x) 2 (M.etaLaw (.ofReal t) q) := by
      refine (((obsCovariance M hM _ q (MeanDeriv.isBase_ofReal hM ht q)).1 (Pi.single x 1) 2 (by simp)).const_mul M.θ).ae_eq (.of_forall fun η => ?_)
      change M.θ * M.obs (Pi.single x 1) η = η x
      rw [ObsModel.obs, single_one_dotProduct, ← mul_assoc, mul_inv_cancel₀ hθ, one_mul]
    rw [covariance_eq_sub hx hq, ec x t ht q, eb x t ht q, ea t ht q]

end Phi44Eps.Proofs.CostBounds
