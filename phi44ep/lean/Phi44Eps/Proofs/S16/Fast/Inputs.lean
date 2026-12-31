module

public import Phi44Eps.Proofs.S16.Dependence.Static
import Phi44Eps.Proofs.S16.Cost.Start
import Phi44Eps.Proofs.S16.Dependence.Weights
import Phi44Eps.Proofs.S16.Cost.Setting
import Phi44Eps.Proofs.S16.FirstMoment.Main
import Phi44Eps.Proofs.S16.Form.Gradient
import Phi44Eps.Proofs.S16.Form.Law
import Phi44Eps.Proofs.S16.Form.SlowPart
import Phi44Eps.Proofs.S16.Flux.Moments
import Phi44Eps.Proofs.S16.MobilityBounds.Setting
import Phi44Eps.Proofs.S16.Response.Conditional
import Phi44Eps.Proofs.S16.Size.Linear
import Phi44Eps.Proofs.S16.Size.Main
import Phi44Eps.Proofs.S16.SmoothGradient.Kernels
import Phi44Eps.Proofs.S16.SmoothGradient.Main

/-!
# The estimates with constants that the proof of Proposition 16.14 uses

Paper `paper/phi44eps.tex`, lines 6750–6798. The bounds of Section 16 are collected with one constant `C` (`inputs`). The constant depends on `K` and `c₁` only.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs.FastPart

/-- `K_ρ^{1/2} δ_z`. -/
@[expose] noncomputable def bump (M : ObsModel) (ρ : ℝ) (z : TorusSite M.N) : M.Fld := M.smooth ρ *ᵥ Pi.single z 1

/-- The slow part `Ũ_z = U_{K_ρ^{1/2}δ_z}` of the base `(ρ,h)` (line 6758). -/
@[expose] noncomputable def slowSite (M : ObsModel) (ρ : ℝ) (h : M.Fld) (κ : ℝ) (z : TorusSite M.N) : M.Fld → ℝ := M.slow (.ofReal ρ) h κ (bump M ρ z)

/-- The bounds that are used, with one constant. -/
structure Inputs (c₁ C : ℝ) (M : ObsModel) (Rmax : ℝ) : Prop where
  static : Dependence.StaticBounds c₁ C M Rmax
  start : ∀ (h : M.Fld) (F : M.Fld → ℝ) (V : M.Fld → M.Fld), M.HasGradient (.ofReal (4 * M.s₀)) h F V →
    Var[F; M.etaLaw (.ofReal (4 * M.s₀)) h] ≤ 10 * M.θ⁻¹ * M.energy (.ofReal (4 * M.s₀)) h V V
  first : ∀ ρ r : ℝ, 4 * M.s₀ ≤ r → r ≤ ρ → ρ ≤ Rmax → ∀ (h : M.Fld) (κ : ℝ), 0 < κ → κ ≤ M.θ → ∀ z : TorusSite M.N,
    (∀ᵐ k ∂M.obsLaw r (.ofReal ρ) h, 0 ≤ M.smooth r *ᵥ M.meanGrad (.ofReal r) (slowSite M ρ h κ z) k) ∧
    ∀ x, Integrable (fun k => (M.smooth r *ᵥ M.meanGrad (.ofReal r) (slowSite M ρ h κ z) k) x) (M.obsLaw r (.ofReal ρ) h) ∧
      ∫ k, (M.smooth r *ᵥ M.meanGrad (.ofReal r) (slowSite M ρ h κ z) k) x ∂M.obsLaw r (.ofReal ρ) h ≤ C * ρ ^ (M.α - 3) * decayWeight c₁ ρ (x - z)
  grad : ∀ (r : ℝ) (k : M.Fld), 4 * M.s₀ ≤ r → r ≤ Rmax → ∀ F : M.Fld × M.Fld → ℝ, MemLp F 2 (M.fieldEtaLaw (.ofReal r) k) →
    ∀ x, (M.smooth r *ᵥ M.meanGradPair (.ofReal r) F k) x ^ 2 ≤ C * r ^ (M.α - 3) * Var[F; M.fieldEtaLaw (.ofReal r) k]
  size : ∀ ρ r : ℝ, 4 * M.s₀ ≤ r → r ≤ ρ → ρ ≤ Rmax → ∀ (h : M.Fld) (x : TorusSite M.N),
    Integrable (fun k => M.size r x k ^ 40) (M.obsLaw r (.ofReal ρ) h) ∧ ∫ k, M.size r x k ^ 40 ∂M.obsLaw r (.ofReal ρ) h ≤ C * M.size ρ x h ^ 40
  linear : ∀ (r : ℝ) (k : M.Fld), 4 * M.s₀ ≤ r → r ≤ Rmax → ∀ b : M.Fld, Var[M.obs b; M.etaLaw (.ofReal r) k] ≤ C * r ^ M.α * sqNorm b
  d_le : ∀ r : ℝ, 0 < r → M.d r ≤ C * r ^ (-M.α)
  θ_inv_le : ∀ r : ℝ, M.s₀ ≤ r → M.θ⁻¹ ≤ C * r ^ M.α

variable {M : ObsModel}

private theorem firstInput : ForObsSettings fun c₁ C M _ Rmax => M.IsAdmissible → ∀ ρ r : ℝ, 4 * M.s₀ ≤ r → r ≤ ρ → ρ ≤ Rmax → ∀ (h : M.Fld) (κ : ℝ), 0 < κ → κ ≤ M.θ →
    ∀ z : TorusSite M.N, (∀ᵐ k ∂M.obsLaw r (.ofReal ρ) h, 0 ≤ M.smooth r *ᵥ M.meanGrad (.ofReal r) (slowSite M ρ h κ z) k) ∧
    ∀ x, Integrable (fun k => (M.smooth r *ᵥ M.meanGrad (.ofReal r) (slowSite M ρ h κ z) k) x) (M.obsLaw r (.ofReal ρ) h) ∧
      ∫ k, (M.smooth r *ᵥ M.meanGrad (.ofReal r) (slowSite M ρ h κ z) k) x ∂M.obsLaw r (.ofReal ρ) h ≤ C * ρ ^ (M.α - 3) * decayWeight c₁ ρ (x - z) :=
  gradientFirstMoment.mono fun c₁ C M _ Rmax H hM ρ r hr hrρ hρ h κ hκ hκθ z => by
    obtain ⟨k, -, h1⟩ := H ρ r hr hrρ hρ
    have hb : 0 ≤ bump M ρ z := fun x => Finset.sum_nonneg fun y _ => mul_nonneg (SmoothGrad.smooth_nonneg M ρ x y) (by
      by_cases hy : y = z
      · subst hy; simp
      · simp [hy])
    obtain ⟨a1, a2, -, a4⟩ := h1 h κ hκ hκθ (bump M ρ z) hb _ (Or.inr rfl)
    exact ⟨a1, fun x => ⟨a2 x, a4 z rfl x⟩⟩

private theorem sizeInput : ForObsSettings fun _ C M _ Rmax => M.IsAdmissible → ∀ ρ r : ℝ, 4 * M.s₀ ≤ r → r ≤ ρ → ρ ≤ Rmax → ∀ (h : M.Fld) (x : TorusSite M.N),
    Integrable (fun k => M.size r x k ^ 40) (M.obsLaw r (.ofReal ρ) h) ∧ ∫ k, M.size r x k ^ 40 ∂M.obsLaw r (.ofReal ρ) h ≤ C * 2 ^ 40 * M.size ρ x h ^ 40 := by
  refine CostBounds.forObsSettings_moment obsNaturalSizeMoments 40 fun c₁ C M _ Rmax H hM ρ r hr hrρ hρ h x => ?_
  have h0 := hM.s₀_pos
  have hr0 : 0 < r := by linarith
  have hρ0 : 0 < ρ := hr0.trans_le hrρ
  have hb : M.IsSizedBase Rmax (.ofReal ρ) h := ⟨⟨ObsResponse.isBase_ofReal hM (by linarith) h, ENNReal.ofReal_le_ofReal (hr.trans hrρ)⟩, Or.inl (ENNReal.ofReal_le_ofReal hρ)⟩
  obtain ⟨h1, h2⟩ := H (.ofReal ρ) h hb r (by linarith) (ENNReal.ofReal_le_ofReal hrρ) (hrρ.trans hρ) x 40 (by norm_num)
  have e (y : ℝ) : y ^ (40 : ℝ) = y ^ 40 := by exact_mod_cast Real.rpow_natCast y 40
  simp only [e, ENNReal.toReal_ofReal hρ0.le] at h1 h2
  refine ⟨h1, h2.trans ?_⟩
  have hX : 1 ≤ M.size ρ x h := one_le_obsSize hρ0.le x h
  have hq : (r / ρ) ^ ((3 - M.α) / 2) ≤ 1 := by
    refine Real.rpow_le_one (by positivity) ((div_le_one hρ0).2 hrρ) ?_
    have := hM.ε_le
    rw [ObsModel.α, alphaExp]
    linarith
  have hC : 0 ≤ C 40 := by
    have h3 := (integral_nonneg fun k => Even.pow_nonneg (by decide : Even 40) (M.size r x k)).trans h2
    refine nonneg_of_mul_nonneg_left h3 (pow_pos ?_ 40)
    have : 0 ≤ (r / ρ) ^ ((3 - M.α) / 2) * M.size ρ x h := by positivity
    linarith
  rw [mul_assoc, ← mul_pow]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ 40) hC
  have h4 := mul_le_mul_of_nonneg_right hq (zero_le_one.trans hX)
  linarith

/-- The variance of a linear observable (line 6756). -/
private theorem linearInput : ForObsSettings fun _ C M _ Rmax => M.IsAdmissible → ∀ (r : ℝ) (k : M.Fld), 4 * M.s₀ ≤ r → r ≤ Rmax → ∀ b : M.Fld,
    Var[M.obs b; M.etaLaw (.ofReal r) k] ≤ C ^ 2 * r ^ M.α * sqNorm b := by
  refine CostBounds.forObsSettings_moment obsNaturalSizeLinearBounds 2 fun c₁ C M _ Rmax H hM r k hr hR b => ?_
  have h0 := hM.s₀_pos
  have hr0 : 0 < r := by linarith
  have hb := ObsResponse.isBase_ofReal hM (by linarith : M.s₀ < r) k
  have hP := ObsForm.isProbabilityMeasure_etaLaw hM (.ofReal r) k
  have h1 := ((H r k hr hR 2 (by norm_num)).1 b).2
  rw [ENNReal.ofReal_ofNat] at h1
  have hm := ObsForm.memLp_centred hM (ObsForm.memLp_obs hM hb) b
  have hv : Var[M.obs b; M.etaLaw (.ofReal r) k] = ∫ η, M.centred (.ofReal r) k b η ^ 2 ∂M.etaLaw (.ofReal r) k :=
    variance_eq_integral (ObsForm.memLp_obs hM hb b).aestronglyMeasurable.aemeasurable
  have h2 : ENNReal.ofReal (∫ η, M.centred (.ofReal r) k b η ^ 2 ∂M.etaLaw (.ofReal r) k) ≤ .ofReal ((C 2 * r ^ (M.α / 2) * √(sqNorm b)) ^ 2) := by
    have h3 := ENNReal.pow_le_pow_left h1 (n := 2)
    rw [hm.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)] at h3
    have hi : 0 ≤ ∫ η, M.centred (.ofReal r) k b η ^ 2 ∂M.etaLaw (.ofReal r) k := integral_nonneg fun η => sq_nonneg _
    have e : (∫ η, ‖M.centred (.ofReal r) k b η‖ ^ (2 : ℝ≥0∞).toReal ∂M.etaLaw (.ofReal r) k) = ∫ η, M.centred (.ofReal r) k b η ^ 2 ∂M.etaLaw (.ofReal r) k := by
      refine integral_congr_ae (.of_forall fun η => ?_)
      simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat, Real.norm_eq_abs, sq_abs]
    rw [e, ← ENNReal.ofReal_pow (Real.rpow_nonneg hi _), ← Real.rpow_natCast, ← Real.rpow_mul hi] at h3
    norm_num at h3
    by_cases hC : 0 ≤ C 2 * r ^ (M.α / 2) * √(sqNorm b)
    · rwa [← ENNReal.ofReal_pow hC] at h3
    · rw [ENNReal.ofReal_of_nonpos (not_le.1 hC).le] at h3
      exact (h3.trans_eq (by simp)).trans zero_le
  have h4 := (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).1 h2
  rw [hv]
  refine h4.trans_eq ?_
  have e1 : (r ^ (M.α / 2)) ^ 2 = r ^ M.α := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr0.le]
    norm_num
  have e2 : √(sqNorm b) ^ 2 = sqNorm b := Real.sq_sqrt (Finset.sum_nonneg fun x _ => sq_nonneg _)
  rw [mul_pow, mul_pow, e1, e2]

/-- Two statements, each with its own constant below the common one. -/
private theorem pair {P Q : (c₁ C : ℝ) → ObsModel → (gbar Rmax : ℝ) → Prop} (hP : ForObsSettings P) (hQ : ForObsSettings Q) :
    ForObsSettings fun c₁ C M g R => ∃ C₁ C₂ : ℝ, (0 < C₁ ∧ C₁ ≤ C) ∧ (0 < C₂ ∧ C₂ ≤ C) ∧ P c₁ C₁ M g R ∧ Q c₁ C₂ M g R :=
  MobilityBounds.forObsSettings_of hP hQ fun _ C C' _ _ hC hC' => ⟨C + C', by positivity, fun _ _ _ _ _ _ h h' => ⟨C, C', ⟨hC, by linarith⟩, ⟨hC', by linarith⟩, h, h'⟩⟩

/-- The bounds that are used, with one constant `C ≥ 1`. -/
theorem inputs : ForObsSettings fun c₁ C M _ Rmax => M.IsAdmissible → 1 ≤ C ∧ Inputs c₁ C M Rmax := by
  obtain ⟨m, hm, D, hD, hd⟩ := SmoothGrad.exists_d_inv_bounds
  have H := pair (pair (pair Dependence.staticBounds costStart) (pair firstInput smoothGradientBound.1)) (pair sizeInput linearInput)
  refine MobilityBounds.forObsSettings_of H H fun c₁ C _ _ _ hC _ => ⟨2 ^ 40 * C + C ^ 2 + D + m⁻¹ + 1, by positivity, fun M g Rmax hM hs2 _ hall _ _ => ?_⟩
  obtain ⟨A, B, ⟨hA, hAC⟩, ⟨hB, hBC⟩, ⟨A₁, A₂, ⟨hA₁, hA₁A⟩, ⟨hA₂, hA₂A⟩, ⟨A₃, _, ⟨hA₃, hA₃A⟩, -, hstat, hstart⟩, A₅, A₆, ⟨hA₅, hA₅A⟩, ⟨hA₆, hA₆A⟩, hfirst, hgrad⟩,
    B₁, B₂, ⟨hB₁, hB₁B⟩, ⟨hB₂, hB₂B⟩, hsize, hlin⟩ := hall
  have h0 := hM.s₀_pos
  have hm' : 0 < m⁻¹ := inv_pos.2 hm
  set E : ℝ := 2 ^ 40 * C + C ^ 2 + D + m⁻¹ + 1 with hE
  have hC2 : 0 < C ^ 2 := by positivity
  have hEC (x : ℝ) (hx : x ≤ C) : x ≤ E := by
    rw [hE]
    linarith
  refine ⟨by rw [hE]; linarith, ?_, hstart.1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ρ hρ hR
    have hρ0 : 0 < ρ := by linarith
    have h1 : A₃ ≤ E := hEC _ (by linarith)
    obtain ⟨a1, a2, a3⟩ := hstat ρ hρ hR
    have hq := Real.rpow_nonneg hρ0.le (M.α - 3)
    have hq' := Real.rpow_nonneg hρ0.le (-((3 - M.α) / 2))
    refine ⟨fun x y => (a1 x y).trans ?_, fun f hf x => (a2 f hf x).trans ?_, fun h x => (a3 h x).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right h1 hq'))⟩
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hq) (Dependence.decayWeight_pos _ _ _).le
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hq) (Finset.sum_nonneg fun z _ => mul_nonneg (Dependence.decayWeight_pos _ _ _).le (hf z))
  · intro ρ r hr hrρ hρ h κ hκ hκθ z
    have hρ0 : 0 < ρ := by linarith
    obtain ⟨a1, a2⟩ := hfirst hM ρ r hr hrρ hρ h κ hκ hκθ z
    exact ⟨a1, fun x => ⟨(a2 x).1, (a2 x).2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hEC _ (by linarith)) (Real.rpow_nonneg hρ0.le _))
      (Dependence.decayWeight_pos _ _ _).le)⟩⟩
  · intro r k hr hR F hF x
    have hr0 : 0 < r := by linarith
    exact ((hgrad r k (by linarith) hR F hF).2 x).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hEC _ (by linarith)) (Real.rpow_nonneg hr0.le _)) (variance_nonneg _ _))
  · intro ρ r hr hrρ hρ h x
    obtain ⟨a1, a2⟩ := hsize hM ρ r hr hrρ hρ h x
    refine ⟨a1, a2.trans (mul_le_mul_of_nonneg_right ?_ (Even.pow_nonneg (by decide) _))⟩
    rw [hE]
    linarith
  · intro r k hr hR b
    have hr0 : 0 < r := by linarith
    refine (hlin hM r k hr hR b).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hr0.le _)) (Finset.sum_nonneg fun x _ => sq_nonneg _))
    have h1 : B₂ ^ 2 ≤ C ^ 2 := pow_le_pow_left₀ hB₂.le (by linarith) 2
    rw [hE]
    linarith
  · intro r hr
    have hp := Real.rpow_pos_of_pos hr M.α
    have hdr : 0 < (M.d r)⁻¹ := (mul_pos hm hp).trans_le (hd M hM r hr).1
    have h1 : M.d r ≤ (m * r ^ M.α)⁻¹ := by
      rw [← inv_inv (M.d r)]
      exact inv_anti₀ (mul_pos hm hp) (hd M hM r hr).1
    rw [mul_inv, ← Real.rpow_neg hr.le] at h1
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hr.le _))
    rw [hE]
    linarith
  · intro r hr
    refine (SmoothGrad.inv_θ_le hD (fun R hR => (hd M hM R hR).2) hM hr).trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (h0.le.trans hr) _))
    rw [hE]
    linarith

end Phi44Eps.Proofs.FastPart
