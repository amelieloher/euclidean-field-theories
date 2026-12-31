module

public import Phi44Eps.Statements.S10.FixedPoint
public import Phi44Eps.Statements.S1112.ScalingFacts
import Phi44Eps.Proofs.S1112.Limit.JointLaws
import Phi44Eps.Proofs.Foundations.Convergence.Uniqueness

/-!
# The symmetries of the scaling limit

Paper `paper/phi44eps.tex`, line 3849: "Since `W_*` is invariant under translations and orthogonal transformations (Lemma `l.fix.limits`), so is the law of `Φ`, by (e.scal.laplace). For the dilations
let `s > 0`. By definition `Φ_{sR}(f) = Φ_R(f^s)`. As `R → ∞` both sides converge, so `Φ(f)` and `Φ(f^s)` have the same law, jointly in `f`."

A joint law is determined by its Laplace transform, and the Laplace transform of `(Φ(f_i))_i` at `t` is `E[exp Φ(∑ t_i f_i)]`. So (e.scal.laplace), which concerns one function, gives the joint laws.
-/

public section

open MeasureTheory Filter Finset
open scoped ENNReal Topology

namespace Phi44Eps.Proofs

namespace ScalingSymmetry

open ScalingLimit

variable {ε : ℝ} {k : ℕ}

/-- The convergence of Proposition 11.2 for the reference coupling, for all finite families. -/
private abbrev JointLimits (ε : ℝ) : Prop := ∀ (k : ℕ) (f : Fin k → Space → ℝ), (∀ i, IsCc (f i)) →
  ConvergesWithMoments (fun R : ℝ => rescaledLaw ε 1 R f) atTop (scalingLaw ε f)

private theorem rescaled_expMoments (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) {f : Fin k → Space → ℝ} (hf : ∀ i, IsCc (f i)) {R : ℝ} (hR : 1 ≤ R) :
    HasExpMoments (rescaledLaw ε 1 R f) :=
  joint_expMoments (critical_expMoments hε one_pos) hR f hf

/-- The limits are probability measures with all exponential moments. -/
private theorem scaling_expMoments (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hJ : JointLimits ε) {f : Fin k → Space → ℝ} (hf : ∀ i, IsCc (f i)) :
    HasExpMoments (scalingLaw ε f) := by
  have hfin : IsFiniteMeasure (scalingLaw ε f) := by unfold scalingLaw; infer_instance
  refine ⟨?_, fun s C => ?_⟩
  · have h := (hJ k f hf (fun _ => 1) continuous_const ⟨1, fun z => by
      rw [abs_one, one_mul, one_mul]; exact Real.one_le_exp (sum_nonneg fun _ _ => abs_nonneg _)⟩).2.2
    have h1 : Tendsto (fun R : ℝ => ∫ _y, (1 : ℝ) ∂rescaledLaw ε 1 R f) atTop (𝓝 1) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
      have := (rescaled_expMoments hε hf hR).1
      simp
    have he := tendsto_nhds_unique h h1
    rw [integral_const, smul_eq_mul, mul_one, measureReal_def] at he
    exact ⟨(ENNReal.toReal_eq_one_iff _).1 he⟩
  · refine (hJ k f hf _ (by fun_prop) ⟨|C| + 1, fun z => ?_⟩).1
    have hS : 0 ≤ ∑ i, |z i| := sum_nonneg fun _ _ => abs_nonneg _
    have hs : ∑ x ∈ s, |z x| ≤ ∑ i, |z i| := sum_le_sum_of_subset_of_nonneg (subset_univ s) fun _ _ _ => abs_nonneg _
    have h0 : 0 ≤ ∑ x ∈ s, |z x| := sum_nonneg fun _ _ => abs_nonneg _
    rw [Real.abs_exp]
    refine (Real.exp_le_exp.2 ?_).trans (le_mul_of_one_le_left (Real.exp_pos _).le (by linarith [abs_nonneg C]))
    calc C * ∑ x ∈ s, |z x| ≤ |C| * ∑ x ∈ s, |z x| := mul_le_mul_of_nonneg_right (le_abs_self C) h0
      _ ≤ |C| * ∑ i, |z i| := mul_le_mul_of_nonneg_left hs (abs_nonneg C)
      _ ≤ (|C| + 1) * ∑ i, |z i| := mul_le_mul_of_nonneg_right (by linarith) hS

/-- The Laplace transform of the family `f` at `t` is the limit of the exponential moments of the average of `∑ t_i f_i`. -/
private theorem laplace_limit (hJ : JointLimits ε) {f : Fin k → Space → ℝ} (hf : ∀ i, IsCc (f i)) (t : Fin k → ℝ) :
    Tendsto (fun R : ℝ => ∫ φ, Real.exp (rescaledField ε R (fun x => ∑ i, t i * f i x) φ) ∂criticalLaw ε 1) atTop
      (𝓝 (∫ y, Real.exp (∑ i, t i * y i) ∂scalingLaw ε f)) := by
  refine (hJ k f hf _ (by fun_prop) (Convergence.linear_expBound t)).2.2.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
  exact laplace_map hR (criticalLaw ε 1) f hf t

/-- The same limit, read through the law of the single variable `Φ(q)`. -/
private theorem laplace_limit_one (hJ : JointLimits ε) {q : Space → ℝ} (hq : IsCc q) :
    Tendsto (fun R : ℝ => ∫ φ, Real.exp (rescaledField ε R q φ) ∂criticalLaw ε 1) atTop (𝓝 (∫ y, Real.exp y ∂scalingLaw₁ ε q)) := by
  have h := laplace_limit hJ (f := fun _ : Fin 1 => q) (fun _ => hq) fun _ => 1
  simp only [Fin.sum_univ_one, one_mul] at h
  rwa [scalingLaw₁, integral_map (measurable_pi_apply 0).aemeasurable Real.continuous_exp.aestronglyMeasurable]

/-- The joint Laplace transform in terms of the law of one variable. -/
private theorem laplace_eq (hJ : JointLimits ε) {f : Fin k → Space → ℝ} (hf : ∀ i, IsCc (f i)) (t : Fin k → ℝ) :
    ∫ y, Real.exp (∑ i, t i * y i) ∂scalingLaw ε f = ∫ y, Real.exp y ∂scalingLaw₁ ε (fun x => ∑ i, t i * f i x) :=
  tendsto_nhds_unique (laplace_limit hJ hf t) (laplace_limit_one hJ (isCc_linear f hf t))

private theorem laplace_pos (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hJ : JointLimits ε) {f : Fin k → Space → ℝ} (hf : ∀ i, IsCc (f i)) (t : Fin k → ℝ) :
    0 < ∫ y, Real.exp (∑ i, t i * y i) ∂scalingLaw ε f := by
  have hE := scaling_expMoments hε hJ hf
  have := hE.1
  exact integral_exp_pos (Convergence.integrable_exp_linear hE t)

/-- A substitution `T` of the variable that preserves `C_c` and the functional `W_*` at all small scales preserves the joint laws. -/
private theorem law_comp (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hJ : JointLimits ε)
    (hlap : ∀ q : Space → ℝ, IsCc q →
      Tendsto (fun ℓ : ℝ => fixedW ε (dilateTest ε ℓ⁻¹ q)) atTop (𝓝 (Real.log (∫ y, Real.exp y ∂scalingLaw₁ ε q))))
    (T : Space → Space) (hT : ∀ q : Space → ℝ, IsCc q → IsCc fun x => q (T x))
    (hinv : ∀ q : Space → ℝ, IsCc q → ∀ ℓ : ℝ, 0 < ℓ → fixedW ε (dilateTest ε ℓ⁻¹ fun x => q (T x)) = fixedW ε (dilateTest ε ℓ⁻¹ q))
    {f : Fin k → Space → ℝ} (hf : ∀ i, IsCc (f i)) : scalingLaw ε (fun i x => f i (T x)) = scalingLaw ε f := by
  have hf' : ∀ i, IsCc fun x => f i (T x) := fun i => hT _ (hf i)
  refine Convergence.eq_of_laplace (scaling_expMoments hε hJ hf') (scaling_expMoments hε hJ hf) fun t => ?_
  have h1 := laplace_pos hε hJ hf' t
  have h2 := laplace_pos hε hJ hf t
  have hq := isCc_linear f hf t
  rw [laplace_eq hJ hf' t] at h1 ⊢
  rw [laplace_eq hJ hf t] at h2 ⊢
  refine Real.log_injOn_pos h1 h2 (tendsto_nhds_unique (hlap _ (hT _ hq)) ((hlap _ hq).congr' ?_))
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with ℓ hℓ
  exact (hinv _ hq ℓ hℓ).symm

/-- `Φ_{sR}(f) = Φ_R(f^s)` (line 3849). -/
private theorem rescaledLaw_dilate (ε : ℝ) (f : Fin k → Space → ℝ) {R s : ℝ} (hR : 0 < R) (hs : 0 < s) :
    rescaledLaw ε 1 R (fun i => dilateTest ε s (f i)) = rescaledLaw ε 1 (s * R) f := by
  have h (i : Fin k) : unitSource ε R (dilateTest ε s (f i)) = unitSource ε (s * R) (f i) := by
    have := unitSource_dilate ε (f i) (mul_pos hs hR) (inv_pos.2 hs)
    rwa [inv_inv, inv_mul_cancel_left₀ hs.ne'] at this
  simp only [rescaledLaw, rescaledField, h]

private theorem law_dilate (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hJ : JointLimits ε) {f : Fin k → Space → ℝ} (hf : ∀ i, IsCc (f i)) {s : ℝ} (hs : 0 < s) :
    scalingLaw ε (fun i => dilateTest ε s (f i)) = scalingLaw ε f := by
  have hf' : ∀ i, IsCc (dilateTest ε s (f i)) := fun i => isCc_dilate ε (hf i) hs
  refine Convergence.eq_of_laplace (scaling_expMoments hε hJ hf') (scaling_expMoments hε hJ hf) fun t => ?_
  have hc : Continuous fun y : Fin k → ℝ => Real.exp (∑ i, t i * y i) := by fun_prop
  refine tendsto_nhds_unique (hJ k _ hf' _ hc (Convergence.linear_expBound t)).2.2
    (((hJ k f hf _ hc (Convergence.linear_expBound t)).2.2.comp (tendsto_id.const_mul_atTop hs)).congr' ?_)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  simp only [Function.comp_apply, id_eq, rescaledLaw_dilate ε f hR hs]

end ScalingSymmetry

open ScalingSymmetry ScalingLimit in
/-- The symmetries of the scaling limit (line 3849), from Proposition 11.2 and the invariance of `W_*` in Lemma 10.3. -/
theorem scalingLimitSymmetry_of (h1 : ScalingLimitExists.Stmt) (_h2 : FixedPointUniqueness.partFunctional.Stmt) (_h3 : FixedPointUniqueness.partDerivatives.Stmt)
    (h4 : FixedPointLimits.partInvariance.Stmt) (_h5 : FixedPointCumulants.Stmt) (_h6 : FixedPointRate.Stmt) : ScalingLimitSymmetry.Stmt := by
  obtain ⟨ε₁, hε₁, h1⟩ := h1
  obtain ⟨ε₂, hε₂, h4⟩ := h4
  refine ⟨min (min ε₁ ε₂) (1 / 5), by positivity, fun ε h0 hlt k f hf => ?_⟩
  have ha := hlt.trans_le (min_le_left _ _)
  have hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5) := ⟨h0.le, (hlt.trans_le (min_le_right _ _)).le⟩
  obtain ⟨-, hconv, hlap, -⟩ := h1 ε h0 (ha.trans_le (min_le_left _ _))
  have hW := h4 ε h0 (ha.trans_le (min_le_right _ _))
  have hJ : ∀ (k : ℕ) (f : Fin k → Space → ℝ), (∀ i, IsCc (f i)) →
      ConvergesWithMoments (fun R : ℝ => rescaledLaw ε 1 R f) atTop (scalingLaw ε f) := hconv 1 one_pos
  refine ⟨fun v => ?_, fun T => ?_, fun s hs => law_dilate hε hJ hf hs⟩
  · refine law_comp hε hJ hlap (fun x => x - v) (fun q hq => ⟨hq.1.comp (continuous_id.sub continuous_const), ?_⟩) (fun q hq ℓ hℓ => ?_) hf
    · exact hq.2.comp_homeomorph (Homeomorph.subRight v)
    · rw [← (hW _ (isCc_dilate ε hq (inv_pos.2 hℓ))).1 (ℓ⁻¹ • v)]
      congr 1
      funext x
      simp only [dilateTest, inv_inv, smul_sub, smul_inv_smul₀ hℓ.ne']
  · refine law_comp hε hJ hlap T (fun q hq => ⟨hq.1.comp T.continuous, ?_⟩) (fun q hq ℓ hℓ => ?_) hf
    · exact hq.2.comp_homeomorph T.toHomeomorph
    · rw [← (hW _ (isCc_dilate ε hq (inv_pos.2 hℓ))).2 T]
      congr 1
      funext x
      simp only [dilateTest, map_smul]

end Phi44Eps.Proofs
