module

public import Phi44Eps.Statements.S20.ChainStatements
import Phi44Eps.Proofs.Foundations.FerroLaw.Probability
import Phi44Eps.Proofs.Foundations.FormDomain.Lipschitz
import Phi44Eps.Proofs.Foundations.ObservationEnergy.Law
import Phi44Eps.Proofs.Foundations.ObservationEnergy.Main
import Phi44Eps.Proofs.Foundations.SpinEnergy.Energy
import Phi44Eps.Proofs.S20.Chain.Conditional
import Phi44Eps.Proofs.S20.Chain.Path
import Phi44Eps.Proofs.S9.Chain.Coarse
import Phi44Eps.Proofs.S9.ChainExists.PairLaw
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# The gradient along the chain

Paper `paper/phi44eps.tex`, Lemma 20.2(i) (line 8664), proof lines 8681–8686. The target is `lowerChainGradient`. For `u ∈ [r,u₁]` one has `h_u = D_u D_r⁻¹ h_r + ζ'_u`, and also `h_u = D_u φ + ζ_u`. In both cases the path is `A_u W + ζ_u` with a
vector `W` whose law has a density and a Gaussian noise that is independent of `W`, and the shift of `W` by `e_y` moves `h_u` by `D_u δ_y` (`gradient_of_decomposition`). A functional `Φ` of line 8660 is a function `Ψ` on `C([0,1])` through
`pathOf`, so `condExp_lineDeriv` applies.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Matrix Topology

namespace Phi44Eps.Proofs

namespace LowerChainPath

/-! ### Functionals of a path as functions on `C([0,1])` -/

section Functional

variable {X : Type} [Fintype X] {r u₁ : ℝ}

/-- The path on the line that belongs to an element of `C([0,1])`. -/
private noncomputable def pathOf (r u₁ : ℝ) (f : C(unitInterval, X → ℝ)) (u : ℝ) : X → ℝ := f (projIcc 0 1 zero_le_one ((u - r) / (u₁ - r)))

omit [Fintype X] in
private theorem continuous_pathOf (f : C(unitInterval, X → ℝ)) : Continuous (pathOf r u₁ f) :=
  f.continuous.comp (continuous_projIcc.comp ((continuous_id.sub continuous_const).div_const _))

private theorem seg_proj {u : ℝ} (hu : u ∈ Icc r u₁) : seg r u₁ (projIcc (0 : ℝ) 1 zero_le_one ((u - r) / (u₁ - r))) = u := by
  rcases (hu.1.trans hu.2).eq_or_lt with h | h
  · subst h
    rw [seg, sub_self, mul_zero, add_zero]
    exact le_antisymm hu.1 hu.2
  · have h1 : 0 < u₁ - r := sub_pos.2 h
    have h2 : (u - r) / (u₁ - r) ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg (sub_nonneg.2 hu.1) h1.le, (div_le_one h1).2 (by linarith [hu.2])⟩
    rw [projIcc_of_mem zero_le_one h2, seg, div_mul_cancel₀ _ h1.ne', add_sub_cancel]

omit [Fintype X] in
private theorem pathOf_eq {f : C(unitInterval, X → ℝ)} {p : ℝ → X → ℝ} (h : ∀ t : unitInterval, f t = p (seg r u₁ t)) {u : ℝ} (hu : u ∈ Icc r u₁) :
    pathOf r u₁ f u = p u := by
  rw [pathOf, h, seg_proj hu]

private theorem polyLip_pathOf {Φ : (ℝ → X → ℝ) → ℝ} {C : ℝ} {m : ℕ}
    (h : ∀ p q : ℝ → X → ℝ, ContinuousOn p (Icc r u₁) → ContinuousOn q (Icc r u₁) → ∀ M D : ℝ, (∀ u ∈ Icc r u₁, ‖p u‖ ≤ M ∧ ‖q u‖ ≤ M ∧ ‖p u - q u‖ ≤ D) →
      |Φ p - Φ q| ≤ C * (1 + M) ^ m * D) : PolyLip |C| m fun f : C(unitInterval, X → ℝ) => Φ (pathOf r u₁ f) := by
  refine ⟨abs_nonneg _, fun f f' => ?_⟩
  refine (h _ _ (continuous_pathOf f).continuousOn (continuous_pathOf f').continuousOn (‖f‖ + ‖f'‖) ‖f - f'‖ fun u _ => ⟨?_, ?_, ?_⟩).trans ?_
  · exact (f.norm_coe_le_norm _).trans (le_add_of_nonneg_right (norm_nonneg _))
  · exact (f'.norm_coe_le_norm _).trans (le_add_of_nonneg_left (norm_nonneg _))
  · exact (f - f').norm_coe_le_norm _
  · rw [add_assoc]
    gcongr
    exact le_abs_self C

/-- `Φ` depends only on the values of a continuous path on `[r,u₁]`. -/
private theorem local_of_polyLipschitz {Φ : (ℝ → X → ℝ) → ℝ} (h : PathPolyLipschitz (Icc r u₁) Φ) {p q : ℝ → X → ℝ} (hp : ContinuousOn p (Icc r u₁))
    (hpq : EqOn p q (Icc r u₁)) : Φ p = Φ q := by
  obtain ⟨C, m, h⟩ := h
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hp
  have h1 := h p q hp (hp.congr hpq.symm) M 0 fun u hu => ⟨hM u hu, hpq hu ▸ hM u hu, by rw [hpq hu, sub_self, norm_zero]⟩
  rw [mul_zero] at h1
  exact sub_eq_zero.1 (abs_nonpos_iff.1 h1)

/-- The value and the derivatives of `Φ` at a path, in terms of the element of `C([0,1])`. -/
private theorem line_eq {Φ : (ℝ → X → ℝ) → ℝ} (h : PathPolyLipschitz (Icc r u₁) Φ) {p c : ℝ → X → ℝ} {f b : C(unitInterval, X → ℝ)} (hf : ∀ t : unitInterval, f t = p (seg r u₁ t))
    (hb : ∀ t : unitInterval, b t = c (seg r u₁ t)) : (fun t : ℝ => Φ (p + t • c)) = fun t : ℝ => Φ (pathOf r u₁ (f + t • b)) := by
  funext t
  refine (local_of_polyLipschitz h (continuous_pathOf (f + t • b)).continuousOn fun u hu => ?_).symm
  exact pathOf_eq (p := p + t • c) (fun s => by simp [hf, hb]) hu

end Functional

/-! ### A path with an independent Gaussian noise -/

section Decomposition

variable {N : ℕ} [NeZero N] {ε : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {H : ℝ → Ω → TorusField N} {r u₁ : ℝ}

/-- `k ↦ (t ↦ A_{r + t(u₁-r)} k)` as a linear map to `C([0,1])`. -/
private noncomputable def linPath (A : ℝ → Matrix (TorusSite N) (TorusSite N) ℝ) (hr : r ≤ u₁) (hA : ∀ x y, ContinuousOn (fun u => A u x y) (Icc r u₁)) :
    (TorusSite N → ℝ) →L[ℝ] C(unitInterval, TorusSite N → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun k => ⟨fun t => A (seg r u₁ t) *ᵥ k, continuous_pi fun x => continuous_finsetSum _ fun y _ =>
        ((hA x y).comp_continuous (continuous_seg r u₁) fun t => seg_mem hr t).mul continuous_const⟩
      map_add' := fun k k' => ContinuousMap.ext fun _ => Matrix.mulVec_add _ k k'
      map_smul' := fun a k => ContinuousMap.ext fun _ => Matrix.mulVec_smul _ a k }

private theorem linPath_apply (A : ℝ → Matrix (TorusSite N) (TorusSite N) ℝ) (hr : r ≤ u₁) (hA : ∀ x y, ContinuousOn (fun u => A u x y) (Icc r u₁)) (k : TorusField N)
    (t : unitInterval) : linPath A hr hA k t = A (seg r u₁ t) *ᵥ k := rfl

private theorem gradient_of_decomposition {S : Set ℝ} {K : ℝ → ℝ → TorusSite N → TorusSite N → ℝ} {ζ : ℝ → Ω → TorusField N} {W : Ω → TorusField N}
    {A : ℝ → Matrix (TorusSite N) (TorusSite N) ℝ} {e : TorusSite N → TorusField N} (hr : r ≤ u₁) (hn : IsGaussianNoise S K ζ P) (hm : ∀ s ∈ S, Measurable (ζ s))
    (hS : Icc r u₁ ⊆ S) (hA : ∀ x y, ContinuousOn (fun u => A u x y) (Icc r u₁)) (hW : Measurable W) (hind : IndepFun W (obsPath ζ S) P) (hac : P.map W ≪ volume)
    (hWm : ∀ n : ℕ, Integrable (fun ω => ‖W ω‖ ^ n) P) (hH : ∀ u ∈ Icc r u₁, ∀ ω, H u ω = A u *ᵥ W ω + ζ u ω) (he : ∀ u ∈ Icc r u₁, ∀ y, A u *ᵥ e y = cutColumn N ε u y)
    {Φ : (ℝ → TorusField N) → ℝ} (hΦ : PathPolyLipschitz (Icc r u₁) Φ) :
    Integrable (fun ω => Φ fun u => H u ω) P ∧
      (∀ y, Integrable (fun ω => pathGradient N ε Φ (fun u => H u ω) y) P ∧ ∀ᵐ ω ∂P, LineDifferentiableAt ℝ Φ (fun u => H u ω) fun u => cutColumn N ε u y) ∧
      ∃ G : TorusField N → ℝ, PolyLipschitz G ∧ P[fun ω => Φ fun u => H u ω | MeasurableSpace.comap W inferInstance] =ᵐ[P] (fun ω => G (W ω)) ∧
        (∀ᵐ ω ∂P, DifferentiableAt ℝ G (W ω)) ∧
        ∀ y, P[fun ω => pathGradient N ε Φ (fun u => H u ω) y | MeasurableSpace.comap W inferInstance] =ᵐ[P] fun ω => lineDeriv ℝ G (W ω) (e y) := by
  have hP := hn.gaussian.isProbabilityMeasure
  obtain ⟨V, hV, hVe, hVm, hVi⟩ := exists_path hn hm hr hS
  obtain ⟨C, m, hC⟩ := id hΦ
  let L := linPath A hr hA
  obtain ⟨hi, G, hG, hc, hd, hy⟩ := condExp_lineDeriv L hW hV (hVi hind) hac hWm hVm (polyLip_pathOf hC)
  -- the path of the observations
  have hline : ∀ᵐ ω ∂P, ∀ y, (fun t : ℝ => Φ ((fun u => H u ω) + t • fun u => cutColumn N ε u y)) =
      fun t : ℝ => Φ (pathOf r u₁ (L (W ω) + V ω + t • L (e y))) := by
    filter_upwards [hVe] with ω hω y
    refine line_eq hΦ (fun t => ?_) fun t => ?_
    · rw [hH _ (seg_mem hr t), ContinuousMap.add_apply, hω t, linPath_apply]
    · rw [linPath_apply, he _ (seg_mem hr t)]
  have hX : (fun ω => Φ (pathOf r u₁ (L (W ω) + V ω))) =ᵐ[P] fun ω => Φ fun u => H u ω := by
    filter_upwards [hline] with ω hω
    have h1 := congrFun (hω 0) 0
    simp only [zero_smul, add_zero] at h1
    exact h1.symm
  have hdX (y : TorusSite N) : (fun ω => lineDeriv ℝ (fun f => Φ (pathOf r u₁ f)) (L (W ω) + V ω) (L (e y))) =ᵐ[P] fun ω => pathGradient N ε Φ (fun u => H u ω) y := by
    filter_upwards [hline] with ω hω
    rw [pathGradient, lineDeriv, lineDeriv, hω y]
  refine ⟨hi.congr hX, fun y => ⟨(hy (e y)).1.congr (hdX y), ?_⟩, G, hG, (condExp_congr_ae hX).symm.trans hc, hd, fun y => (condExp_congr_ae (hdX y)).symm.trans (hy (e y)).2.2⟩
  filter_upwards [hline, (hy (e y)).2.1] with ω hω h2
  rw [LineDifferentiableAt, hω y]
  exact h2

end Decomposition

/-! ### The two decompositions of the chain -/

variable {N : ℕ} [NeZero N]

private theorem window_single (ε u : ℝ) (y : TorusSite N) : torusWindowMatrix N ε u ⊤ *ᵥ Pi.single y 1 = cutColumn N ε u y := by
  funext z
  rw [Matrix.mulVec_single_one]
  simp [torusWindowMatrix, torusWindowKernel, torusCutKernelTop, cutColumn]

/-- Powers of the norm are of exponential growth. -/
private theorem expBounded_norm_pow (p : ℕ) : ExpBounded fun φ : TorusField N => ‖φ‖ ^ p := by
  have hp : (1 : ℝ) ≤ p.factorial := by exact_mod_cast p.factorial_pos
  refine ⟨p.factorial, fun φ => ?_⟩
  have hS : 0 ≤ ∑ x, |φ x| := Finset.sum_nonneg fun x _ => abs_nonneg _
  have hn : ‖φ‖ ≤ ∑ x, |φ x| := (pi_norm_le_iff_of_nonneg hS).mpr fun x =>
    Finset.single_le_sum (f := fun x => |φ x|) (fun _ _ => abs_nonneg _) (Finset.mem_univ x)
  rw [abs_of_nonneg (by positivity)]
  calc ‖φ‖ ^ p ≤ (∑ x, |φ x|) ^ p := by gcongr
    _ ≤ p.factorial * Real.exp (∑ x, |φ x|) := by
      rw [← div_le_iff₀' (by positivity)]
      exact Real.pow_div_factorial_le_exp _ hS p
    _ ≤ p.factorial * Real.exp (p.factorial * ∑ x, |φ x|) := by
      gcongr
      exact le_mul_of_one_le_left hS hp

end LowerChainPath

open LowerChainPath in
/-- **Lemma 20.2(i), The gradient along the chain** (`Phi44Eps.LowerChain.partGradient.Stmt`). -/
theorem lowerChainGradient : Phi44Eps.LowerChain.partGradient.Stmt := by
  intro N _ ε g lam hε hε1 hg Ω _ P φ H hch r u₁ hr hru Φ hΦ
  have hP := hch.isProbabilityMeasure
  have hb : IsChainBase (X := TorusSite N) ⊤ 0 := ⟨ENNReal.zero_lt_top, fun _ => rfl⟩
  have hrc : r ∈ chainLengths ⊤ := ⟨hr, le_top⟩
  have hHr := hch.measurable_obs r hrc
  have hwin (x y : TorusSite N) : ContinuousOn (fun u => torusWindowMatrix N ε u ⊤ x y) (Icc r u₁) :=
    (Chain.continuousOn_window hε hε1 x y).mono fun u hu => hr.trans_le hu.1
  have h1 := by
    obtain ⟨hS, hn, hind⟩ := observationChainCoarse N ε g lam ⊤ 0 hε hε1 hg hb Ω P φ H hch r hr ENNReal.ofReal_lt_top
    have hdet : IsUnit (torusWindowMatrix N ε r ⊤).det := (Matrix.isUnit_iff_isUnit_det _).1 hS.isUnit
    have hlaw : P.map (H r) = torusObsLaw N ε g lam r ⊤ 0 := by
      rw [torusObsLaw, ← observationPairLaw N ε g lam ⊤ 0 hε hε1 hg hb Ω P φ H hch r hrc, Measure.map_map measurable_snd (hch.measurable_field.prodMk hHr)]
      rfl
    refine gradient_of_decomposition (N := N) (ε := ε) (P := P) (H := H) (W := H r) (A := fun u => torusWindowMatrix N ε u ⊤ * (torusWindowMatrix N ε r ⊤)⁻¹)
      (e := cutColumn N ε r) hru hn (fun s hs => ?_) (fun u hu => ⟨hu.1, le_top⟩) (fun x y => ?_) hHr ?_ ?_ (fun n => ?_) (fun u _ ω => ?_) (fun u _ y => ?_) hΦ
    · exact ((hch.measurable_obs s ⟨hr.trans_le hs.1, le_top⟩).sub_const 0).sub ((Chain.measurable_mulVec _).comp (hHr.sub_const 0))
    · simp only [Matrix.mul_apply]
      exact continuousOn_finsetSum _ fun z _ => (hwin x z).mul continuousOn_const
    · have hev : Measurable fun p : TorusField N × (Ioc 0 r → TorusField N) => p.2 ⟨r, hr, le_rfl⟩ := (measurable_pi_apply _).comp measurable_snd
      exact hind.comp hev measurable_id
    · rw [hlaw]
      exact observationLawDensity N ε g lam r hε hε1 hg hr
    · have h2 := ObsEnergy.integrable_norm_pow_torusObsLaw (N := N) hg.1 ε lam r ⊤ 0 n
      rw [← hlaw] at h2
      exact (integrable_map_measure (continuous_norm.pow n).aestronglyMeasurable hHr.aemeasurable).1 h2
    · rw [coarseNoise, sub_zero, sub_zero, add_sub_cancel]
    · rw [← window_single ε r, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one, window_single]
  refine ⟨h1.1, h1.2.1, ?_, fun hg' => ?_⟩
  · obtain ⟨G, hG, hc, -, hy⟩ := h1.2.2
    exact ⟨G, hG, hc, hy⟩
  · have hlaw : P.map φ = ferroLaw g (-lam) (torusMatrix N ε lam (torusCutKernelTop N ε ⊤)) 0 := hch.field_law
    have h2 := gradient_of_decomposition (N := N) (ε := ε) (P := P) (H := H) (W := φ) (A := fun u => torusWindowMatrix N ε u ⊤) (e := fun y => Pi.single y 1) hru hch.noise
      (fun s hs => Chain.measurable_chainNoise hch hs) (fun u hu => ⟨hr.trans_le hu.1, le_top⟩) hwin hch.measurable_field hch.indep
      (by rw [hlaw, ferroLaw_eq_gibbsMeasure hg.1 hg']; exact FormDomain.gibbsMeasure_ac _)
      (fun n => by
        have h3 := integrable_ferroLaw hg.1 (-lam) (torusMatrix N ε lam (torusCutKernelTop N ε ⊤)) 0 (continuous_norm.pow n) (expBounded_norm_pow n)
        rw [← hlaw] at h3
        exact (integrable_map_measure (continuous_norm.pow n).aestronglyMeasurable hch.measurable_field.aemeasurable).1 h3)
      (fun u _ ω => by
        have h3 := Chain.obs_eq_chainNoise (N := N) (ε := ε) (R := ⊤) (h := 0) (φ := φ) (H := H) u ω
        rw [zero_add] at h3
        exact h3)
      (fun u _ y => window_single ε u y) hΦ
    obtain ⟨G, hG, hc, hd, hy⟩ := h2.2.2
    refine ⟨G, hG, hc, fun y => (hy y).trans ?_⟩
    filter_upwards [hd] with ω hω
    exact hω.lineDeriv_eq_fderiv

end Phi44Eps.Proofs
