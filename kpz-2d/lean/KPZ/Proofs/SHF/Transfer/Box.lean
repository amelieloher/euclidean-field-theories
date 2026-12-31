module

public import KPZ.Proofs.SHF.Transfer.Sequence
public import KPZ.Proofs.SHF.Transfer.Limits
import KPZ.Proofs.Strong.BoxPlane
import KPZ.Proofs.Strong.BoxPlaneSteps
import KPZ.Proofs.Strong.Velocity
import KPZ.Proofs.Strong.Size
import KPZ.Proofs.Foundations.TwoEnded.Convex
import Mathlib.Analysis.Convex.Continuous

/-!
# Proposition 2.4(vi) of the SHF paper

Source: `paper-shf/sections/02-setting.tex:194-196` (Proposition 2.4(vi)), proof at
`02-setting.tex:200` and `:211`:

"(vi) is [ALstrong, Corollary 7.3]. ... (vi) For a finite set of pairs `(x,y)` the maximum over the
set, in place of the supremum, is a continuous function of the gain, of `𝔯_v(T)` and of `γ(v)`.
By Lemma 2.3(c), (i) and (ii) it converges in law, and its norm in `L^p` is at most the lower
limit of `C(p,α)A_v(T)`, which is `C(p,α)A_*(T)`. We let the finite set increase to a countable
dense set and use that `G^*_{0,T}` is continuous."

Lean form. [ALstrong, Corollary 7.3] is `Strong.boxPlane` (window `v ≤ 1`). The finite maxima are
taken at the ends `𝔯_*(T)x, 𝔯_*(T)y` of the limit, with the numbers `γ_*` of the limit: the gain
of the equation at these ends is compared with the supremum of Corollary 7.3 (ends
`𝔯_v(T)x', 𝔯_v(T)y'`, `x' = (𝔯_*/𝔯_v)x`), which costs the factor `2^α` and an additive `1` once
`𝔯_* ≤ 2𝔯_v` and `|γ(v) - γ_*|T ≤ 1` (`quot_bound`); so the constant is `2^{α+1}C(p,α) + 1`
instead of `C(p,α)`, and no limit in law of `𝔯_v(T)`, `γ(v)` is needed. The joint law of the gains
at finitely many ends is Lemma 2.3(c) (`KernelLimit.partFunctions.Stmt`, hypothesis), evaluated at
those ends (`lawConv_heights`); the continuity of `G^*_{0,T}` comes from the convexity in
Lemma 2.3(c) (`ae_continuous_flowGain`). The supremum is written as a bound by the random variable
`M = sup_{x,y} …` (as in `Transfer.partBounds.Stmt`). For `T = 2` the gain of the limit is `0`,
and `M = 2C` with `|γ_*| ≤ C` from (ii); the constant used is `2^{α+1}C(p,α) + 1 + 2C`
(`transfer_box_of`).
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace KPZ.SHF.Transfer

/-- The heat kernel is positive at positive times. -/
theorem heatKernel_pos' {t : ℝ} (ht : 0 < t) (x : Plane) : 0 < heatKernel t x :=
  mul_pos (inv_pos.2 (by positivity)) (Real.exp_pos _)

/-- The gain of a reference limit point is continuous in the ends, almost surely (the convexity of
Lemma 2.3(c)). -/
public theorem ae_continuous_flowGain (hc : KernelLimit.partFunctions.Stmt) {η : Mollifier}
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Z : Flow Ω}
    (hZ : IsRefLimitPoint η P Z) (q : SmoothingTriple) :
    ∀ᵐ ω ∂P, Continuous fun z : Plane × Plane => flowGain Z q.1.1 q.1.2.1 q.1.2.2 z.1 z.2 ω := by
  filter_upwards [hc.1 η Ω P Z hZ q] with ω hω
  obtain ⟨hpos, hconv⟩ := hω
  have hcont : Continuous fun z : Plane × Plane =>
      Real.log (flowKernel Z q.1.1 q.1.2.1 q.1.2.2 z.1 z.2 ω).toReal +
        (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) / (2 * q.1.1) :=
    continuousOn_univ.1 (hconv.continuousOn isOpen_univ)
  have hts : 0 < q.1.2.2 - q.1.2.1 := by linarith [q.2.1, q.2.2]
  have heq : (fun z : Plane × Plane => flowGain Z q.1.1 q.1.2.1 q.1.2.2 z.1 z.2 ω) = fun z =>
      (Real.log (flowKernel Z q.1.1 q.1.2.1 q.1.2.2 z.1 z.2 ω).toReal +
        (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) / (2 * q.1.1)) - (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) / (2 * q.1.1) -
        Real.log (heatKernel (q.1.2.2 - q.1.2.1) (z.2 - z.1)) := by
    funext z
    unfold flowGain
    rw [Real.log_div (ENNReal.toReal_pos (hpos z.1 z.2).1.ne' (hpos z.1 z.2).2.ne).ne'
      (heatKernel_pos' hts _).ne']
    ring
  rw [heq]
  refine (hcont.sub (by fun_prop)).sub (Continuous.log ?_ fun z => (heatKernel_pos' hts _).ne')
  exact (continuous_heatKernel _).comp (continuous_snd.sub continuous_fst)

/-- `sliceOf f = f` for continuous `f`. -/
theorem sliceOf_apply {f : Plane × Plane → ℝ} (hf : Continuous f) (z : Plane × Plane) :
    sliceOf f z = f z := by
  simp [sliceOf, hf]

/-- **Lemma 2.3(c) at finitely many ends.** Along the sequence, the two-ended heights
`𝔉_{0,T}(z_i)` converge jointly in law to the gains `G^*_{0,T}(z_i)` of the limit. -/
public theorem lawConv_heights (hc : KernelLimit.partFunctions.Stmt) {η : Mollifier}
    {v : ℕ → ℝ} {N : NoiseSequence} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Flow Ω} (h : RefSeqLimit η v N P Z) {T : ℝ} (hT : 2 < T)
    {n : ℕ} (z : Fin n → Plane × Plane) :
    LawConv N.P (fun k ω i => twoEndedHeight η (refCutoff (v k)) (v k) (N.ξ k) 0 T (z i).1 (z i).2 ω)
      P (fun ω i => flowGain Z 1 0 T (z i).1 (z i).2 ω) := by
  have hTD := hc.2 η v h.1 h.2.1 N Ω P Z h.2.2.1 h.2.2.2 1 0 (fun _ => tripleOne T hT) Fin.elim0
  have hL := (LawConv.of_tendstoInDistribution hTD).comp
    (g := fun w : (Fin 1 → KernelSlice) × (Fin 0 → ℝ) => fun i => w.1 0 (z i))
    (continuous_pi fun i => (continuous_eval_const (z i)).comp
      ((continuous_apply 0).comp continuous_fst))
  refine hL.congr_ae (fun k => ?_) ?_
  · have hconv := Foundations.twoEndedConvex η (refCutoff (v k)) (v k) ⊤ (Real.exp_pos _)
      (h.1 k).le le_top (N.Ω k) (N.P k) (N.ξ k) (N.white k).toIsWhiteNoise 0 T (by linarith)
    filter_upwards [ae_smoothedGain_one_eq (show 0 < refCutoff (v k) from Real.exp_pos _)
      (h.1 k).le (N.white k).toIsWhiteNoise hT.le] with ω hω
    funext i
    have hf : (fun z : Plane × Plane =>
        smoothedGain η (refCutoff (v k)) (v k) (N.ξ k) 1 0 T z.1 z.2 ω) =
        fun z => twoEndedHeight η (refCutoff (v k)) (v k) (N.ξ k) 0 T z.1 z.2 ω :=
      funext fun z => hω z.1 z.2
    have hcont : Continuous fun z : Plane × Plane =>
        smoothedGain η (refCutoff (v k)) (v k) (N.ξ k) 1 0 T z.1 z.2 ω := by
      rw [hf]
      exact hconv.2.2.2 ω
    exact (sliceOf_apply hcont (z i)).trans (hω _ _)
  · filter_upwards [ae_continuous_flowGain hc h.isRefLimitPoint (tripleOne T hT)] with ω hω
    funext i
    exact sliceOf_apply hω (z i)

/-- The comparison of the quotients at the ends of the limit with those of Corollary 7.3. -/
public theorem quot_bound {a c c' w w' α : ℝ} {X : ℝ≥0∞} (hw : 1 ≤ w) (hw' : 0 < w')
    (hww : w' ≤ 2 ^ α * w) (hc : |c - c'| ≤ 1) (hX : ENNReal.ofReal (|a - c'| / w') ≤ X) :
    ENNReal.ofReal (|a - c| / w) ≤ ENNReal.ofReal (2 ^ α) * X + 1 := by
  have hw0 : 0 < w := by linarith
  have h2 : 0 < (2 : ℝ) ^ α := by positivity
  have hu : 0 ≤ |a - c'| / w' := div_nonneg (abs_nonneg _) hw'.le
  have hreal : |a - c| / w ≤ 2 ^ α * (|a - c'| / w') + 1 := by
    have htri : |a - c| ≤ |a - c'| + 1 := by
      calc |a - c| = |(a - c') + (c' - c)| := by ring_nf
        _ ≤ |a - c'| + |c' - c| := abs_add_le _ _
        _ ≤ |a - c'| + 1 := by linarith [abs_sub_comm c' c]
    have h1 : |a - c'| / w ≤ 2 ^ α * (|a - c'| / w') := by
      rw [div_le_iff₀ hw0]
      calc |a - c'| = |a - c'| / w' * w' := by field_simp
        _ ≤ |a - c'| / w' * (2 ^ α * w) := mul_le_mul_of_nonneg_left hww hu
        _ = 2 ^ α * (|a - c'| / w') * w := by ring
    have h3 : 1 / w ≤ 1 := by rw [div_le_one hw0]; exact hw
    calc |a - c| / w ≤ (|a - c'| + 1) / w := by gcongr
      _ = |a - c'| / w + 1 / w := add_div _ _ _
      _ ≤ 2 ^ α * (|a - c'| / w') + 1 := by linarith
  refine (ENNReal.ofReal_le_ofReal hreal).trans ?_
  rw [ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_mul h2.le, ENNReal.ofReal_one]
  gcongr

/-- `∫ (aX + 1)^p ≤ (aB + 1)^p` when `‖X‖_p ≤ B`, for a probability measure. -/
public theorem lintegral_affine_rpow_le {W : Type} [MeasurableSpace W] {Q : Measure W}
    [IsProbabilityMeasure Q] {X : W → ℝ≥0∞} (hX : AEMeasurable X Q) {p a B : ℝ} (hp : 1 ≤ p)
    (ha : 0 ≤ a) (hB : 0 ≤ B) (hXB : (∫⁻ ω, X ω ^ p ∂Q) ^ (1 / p) ≤ ENNReal.ofReal B) :
    ∫⁻ ω, (ENNReal.ofReal a * X ω + 1) ^ p ∂Q ≤ ENNReal.ofReal (a * B + 1) ^ p := by
  have hp0 : 0 < p := by linarith
  refine (Strong.lintegral_add_const_rpow_le (hX.const_mul _) 1 hp).trans ?_
  have hscale : (∫⁻ ω, (ENNReal.ofReal a * X ω) ^ p ∂Q) ^ (1 / p) =
      ENNReal.ofReal a * (∫⁻ ω, X ω ^ p ∂Q) ^ (1 / p) := by
    simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
    rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.ofReal_ne_top),
      ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
      mul_one_div_cancel hp0.ne', ENNReal.rpow_one]
  rw [hscale]
  refine ENNReal.rpow_le_rpow ?_ hp0.le
  rw [ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_mul ha, ENNReal.ofReal_one]
  gcongr

end KPZ.SHF.Transfer
