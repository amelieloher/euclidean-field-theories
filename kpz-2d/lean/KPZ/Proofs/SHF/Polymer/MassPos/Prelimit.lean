module

public import KPZ.Proofs.SHF.Polymer.MassPos.Compose
public import KPZ.Statements.SHF.JunctionMulti
public import KPZ.Defs.SHF.Polymer
import KPZ.Proofs.SHF.JunctionMulti
import KPZ.Proofs.SHF.Polymer.CM1.Bridge
import KPZ.Proofs.SHF.Polymer.CM1.Prelimit
import KPZ.Proofs.SHF.Polymer.PiecesMean
import KPZ.Proofs.SHF.Polymer.GapIntegrand
import KPZ.Proofs.SHF.LimitPoints.Coordinates
import KPZ.Proofs.Common.GaussianKernels
import KPZ.Proofs.Foundations.Measurability
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Normalization
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.L2Space

/-!
# The gap integrals of the mollified flow and the one-piece kernel

Source: `paper-shf/sections/07-polymer.tex:17` (the total mass of the numerator of (e.polymer) is
`∬ p_b(x) p_b(y) Z_{t_0,t_{m+1}}(dx,dy)`), `07-polymer.tex:30-33` ((e.N.junction), from
Corollary 3.5 with `f = g = p_b`).

For the plane equation in the window `𝔉(1)`, `ψ = 1` and `m + 2 ≥ 3` times with gaps `≥ Δ₀`:
`E[(N^ς(1) - K)²] ≤ A/(1 + log(2/ς))` for `0 < ς ≤ min(2Δ₀/3, 2)`, where
`N^ς(1) = gapIntegral (kernelFlow …) b ς t 1` and `K = gapIntegral (kernelFlow …) b ς ![t_0, t_{m+1}] 1`
is the one-piece integral `∬ p_b(x) p_b(y) 𝒵_{t_0,t_{m+1}}(x,y) dx dy`
(`lintegral_sq_gapIntegral_sub_pair_le`). The proof:
* almost surely `N^ς(1)` is Corollary 3.5's `𝒵^ς(p_b ⊗ 1 ⊗ p_b)` (`ae_gapIntegral_eq_multi`, the
  Fubini bridge `integral_gapIntegrand_eq` of SHF-P61a; the argument of SHF-P61a's
  `ae_gapIntegral_eq`, which is private to its module, is repeated here);
* almost surely `𝒵(p_b ⊗ 1 ⊗ p_b) = K` (`ae_multiZero_one_eq`): Chapman–Kolmogorov over the
  pieces (`ae_lintegral_prod_pieceKernel`), the one-piece integral being almost surely finite
  (its mean is at most `(2π(t_{m+1} - t_0))⁻¹`).
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal BoundedContinuousFunction

namespace KPZ.SHF.PolymerProof.MassPos

section Heat

theorem heat_nonneg {b : ℝ} (hb : 0 < b) (x : Plane) : 0 ≤ heatKernel b x :=
  (Foundations.HeightHeat.kernel_pos hb x).le

theorem heat_le {b : ℝ} (hb : 0 < b) (x : Plane) : heatKernel b x ≤ (2 * Real.pi * b)⁻¹ := by
  unfold heatKernel
  have hpos : 0 < (2 * Real.pi * b)⁻¹ := by positivity
  have : Real.exp (-‖x‖ ^ 2 / (2 * b)) ≤ 1 := Real.exp_le_one_iff.2
    (div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg ‖x‖]) (by linarith))
  calc _ ≤ (2 * Real.pi * b)⁻¹ * 1 := mul_le_mul_of_nonneg_left this hpos.le
    _ = _ := mul_one _

theorem heatKernel_neg (b : ℝ) (x : Plane) : heatKernel b (-x) = heatKernel b x := by
  unfold heatKernel
  rw [norm_neg]

theorem measurable_heat (b : ℝ) : Measurable (heatKernel b) := by
  unfold heatKernel
  fun_prop

/-- The weight `p_b(x) p_b(y)` of the ends, in `[0, ∞]`. -/
@[expose] noncomputable def endWeight (b : ℝ) (w : Plane × Plane) : ℝ≥0∞ :=
  ENNReal.ofReal (heatKernel b w.1 * heatKernel b w.2)

theorem measurable_endWeight (b : ℝ) : Measurable (endWeight b) :=
  ENNReal.measurable_ofReal.comp
    (((measurable_heat b).comp measurable_fst).mul ((measurable_heat b).comp measurable_snd))

theorem lintegral_endWeight {b : ℝ} (hb : 0 < b) : ∫⁻ w, endWeight b w = 1 := by
  have h1 : ∫⁻ x : Plane, ENNReal.ofReal (heatKernel b x) = 1 := by
    simpa only [sub_zero] using lintegral_heatKernel_sub_right hb (0 : Plane)
  have hm : Measurable fun x : Plane => ENNReal.ofReal (heatKernel b x) :=
    ENNReal.measurable_ofReal.comp (measurable_heat b)
  unfold endWeight
  simp_rw [ENNReal.ofReal_mul (heat_nonneg hb _)]
  rw [Measure.volume_eq_prod, lintegral_prod_mul hm.aemeasurable hm.aemeasurable, h1, one_mul]

/-- `∬ p_T(y - x) p_b(x) p_b(y) dx dy ≤ (2πT)⁻¹`. -/
theorem lintegral_heat_endWeight_le {b T : ℝ} (hb : 0 < b) (hT : 0 < T) :
    ∫⁻ w : Plane × Plane, ENNReal.ofReal (heatKernel T (w.2 - w.1)) * endWeight b w ≤
      ENNReal.ofReal (2 * Real.pi * T)⁻¹ := by
  calc ∫⁻ w : Plane × Plane, ENNReal.ofReal (heatKernel T (w.2 - w.1)) * endWeight b w
      ≤ ∫⁻ w : Plane × Plane, ENNReal.ofReal (2 * Real.pi * T)⁻¹ * endWeight b w :=
        lintegral_mono fun w => mul_le_mul_left (ENNReal.ofReal_le_ofReal (heat_le hT _)) _
    _ = ENNReal.ofReal (2 * Real.pi * T)⁻¹ := by
        rw [lintegral_const_mul _ (measurable_endWeight b), lintegral_endWeight hb, mul_one]

end Heat

section OnePiece

variable {Ω : Type*}

/-- **The gap integral of one piece**: `gapIntegral Z b ς ![s, u] 1 = ∬ p_b(x) p_b(y) Z_{s,u}(dx,dy)`
(no gap). -/
theorem gapIntegral_pair (Z : Flow Ω) (b ς s u : ℝ) (ω : Ω) :
    gapIntegral Z b ς ![s, u] (fun _ => 1) ω =
      ∫ w, heatKernel b w.1 * heatKernel b w.2 ∂(Z s u ω) := by
  have hpi : gapPieces Z ς ![s, u] ω = Measure.pi fun _ : Fin 1 => Z s u ω := by
    unfold gapPieces
    congr 1
    funext i
    rw [Fin.fin_one_eq_zero i]
    simp
  unfold gapIntegral
  rw [hpi, ← (measurePreserving_funUnique (Z s u ω) (Fin 1)).integral_comp']
  refine integral_congr_ae (Eventually.of_forall fun _ => ?_)
  simp [gapPositions, MeasurableEquiv.funUnique]

/-- A nonnegative integral as the real part of a Lebesgue integral. -/
theorem integral_heat_pair_eq {b : ℝ} (hb : 0 < b) (μ : Measure (Plane × Plane)) :
    ∫ w, heatKernel b w.1 * heatKernel b w.2 ∂μ = (∫⁻ w, endWeight b w ∂μ).toReal :=
  integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ =>
    mul_nonneg (heat_nonneg hb _) (heat_nonneg hb _))
    (((measurable_heat b).comp measurable_fst).mul
      ((measurable_heat b).comp measurable_snd)).aestronglyMeasurable

end OnePiece

variable (η : Mollifier) {d v : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {ξ : NoiseSpace ⊤ → Ω → ℝ}

/-- The one-piece integral of the mollified flow: `∬ p_b ⊗ p_b d𝒵_{s,u} = ∬ 𝒵_{s,u} p_b ⊗ p_b`. -/
theorem lintegral_endWeight_kernelFlow (hξ : IsWhiteNoise ⊤ ξ P) (hd : 0 < d) (hv : 0 ≤ v)
    {s u : ℝ} (hsu : s < u) (b : ℝ) (ω : Ω) :
    ∫⁻ w, endWeight b w ∂(kernelFlow η d v ξ s u ω) =
      ∫⁻ w, pieceKernel η d v ξ s u w.1 w.2 ω * endWeight b w :=
  lintegral_withDensity_eq_lintegral_mul _
    (measurable_pieceKernel η hξ hd hv hsu ω measurable_fst measurable_snd)
    (measurable_endWeight b)

/-- The mean of the kernel: `E[𝒵_{s,u}(x,y)] = p_{u-s}(y-x)` (as `PiecesMean.lintegral_kern`). -/
theorem lintegral_pieceKernel (hξ : IsWhiteNoise ⊤ ξ P) (hd : 0 < d) (hv : 0 ≤ v) {s u : ℝ}
    (hsu : s < u) (x y : Plane) :
    ∫⁻ ω, pieceKernel η d v ξ s u x y ω ∂P = ENNReal.ofReal (heatKernel (u - s) (y - x)) := by
  have hmass := Foundations.massMeanOne η d v ⊤ hd hv le_top Ω P ξ hξ (Icc s u)
    measurableSet_Icc s u hsu (Measure.dirac (x, y)) inferInstance
  have hmeas := ((Foundations.measurability η d v ⊤ hd hv le_top Ω P ξ hξ s u hsu).2
    (Icc s u) measurableSet_Icc).2.2 (Measure.dirac (x, y)) inferInstance
  have he : ∀ ω, pieceKernel η d v ξ s u x y ω =
      ENNReal.ofReal (heatKernel (u - s) (y - x)) *
        mass η d v ξ (Icc s u) s u (ProbabilityTheory.Kernel.const Ω (Measure.dirac (x, y))) ω := by
    intro ω
    simp only [pieceKernel, transitionKernel, mass, ProbabilityTheory.Kernel.const_apply,
      lintegral_dirac]
  simp_rw [he]
  rw [lintegral_const_mul _ hmeas.1, hmass.2, mul_one]

/-- The one-piece integral `∬ 𝒵_{s,u}(x,y) p_b(x) p_b(y) dx dy` is almost surely finite. -/
theorem ae_lintegral_pieceKernel_endWeight_lt_top (hξ : IsWhiteNoise ⊤ ξ P) (hd : 0 < d)
    (hv : 0 ≤ v) {s u : ℝ} (hsu : s < u) {b : ℝ} (hb : 0 < b) :
    ∀ᵐ ω ∂P, ∫⁻ w, pieceKernel η d v ξ s u w.1 w.2 ω * endWeight b w < ⊤ := by
  have hj : Measurable fun p : Ω × (Plane × Plane) =>
      pieceKernel η d v ξ s u p.2.1 p.2.2 p.1 * endWeight b p.2 :=
    ((measurable_pieceKernel_uncurry η hξ hd hv hsu).comp
      (f := fun p : Ω × (Plane × Plane) => ((p.2.1, p.2.2), p.1))
      ((((measurable_fst.comp measurable_snd)).prodMk (measurable_snd.comp measurable_snd)).prodMk
        measurable_fst)).mul ((measurable_endWeight b).comp measurable_snd)
  refine ae_lt_top hj.lintegral_prod_right' ?_
  rw [lintegral_lintegral_swap hj.aemeasurable]
  have he : ∀ w : Plane × Plane, ∫⁻ ω, pieceKernel η d v ξ s u w.1 w.2 ω * endWeight b w ∂P =
      ENNReal.ofReal (heatKernel (u - s) (w.2 - w.1)) * endWeight b w := by
    intro w
    have hm : Measurable fun ω : Ω => pieceKernel η d v ξ s u w.1 w.2 ω :=
      (measurable_pieceKernel_uncurry η hξ hd hv hsu).comp
        (f := fun ω : Ω => ((w.1, w.2), ω)) (measurable_const.prodMk measurable_id)
    rw [lintegral_mul_const _ hm, lintegral_pieceKernel η hξ hd hv hsu]
  simp_rw [he]
  exact ((lintegral_heat_endWeight_le hb (sub_pos.2 hsu)).trans_lt ENNReal.ofReal_lt_top).ne

/-- **Chapman–Kolmogorov for `ψ = 1`**: almost surely, Corollary 3.5's `𝒵(p_b ⊗ 1 ⊗ p_b)` is the
one-piece gap integral `gapIntegral (kernelFlow …) b ς ![t_0, t_{m+1}] 1`. -/
theorem ae_multiZero_one_eq (hξ : IsWhiteNoise ⊤ ξ P) (hd : 0 < d) (hv : 0 ≤ v) {m : ℕ}
    {t : Fin (m + 2) → ℝ} (hmono : StrictMono t) {b : ℝ} (hb : 0 < b) (ς : ℝ) :
    ∀ᵐ ω ∂P, (∫ x : Fin (m + 2) → Plane,
        (∏ i : Fin (m + 1), (transitionKernel η d v ξ (Icc (t i.castSucc) (t i.succ))
            (t i.castSucc) (t i.succ) (x i.castSucc) (x i.succ) ω).toReal) *
          (heatKernel b (x 0) * 1 * heatKernel b (x (Fin.last (m + 1))))) =
      gapIntegral (kernelFlow η d v ξ) b ς ![t 0, t (Fin.last (m + 1))] (fun _ => 1) ω := by
  have h0l : t 0 < t (Fin.last (m + 1)) := hmono (Fin.last_pos)
  filter_upwards [ae_lintegral_prod_pieceKernel η hξ hd hv m t hmono,
    ae_lintegral_pieceKernel_endWeight_lt_top η hξ hd hv h0l hb] with ω hCK hfin
  have hL := hCK (endWeight b) (measurable_endWeight b)
  rw [gapIntegral_pair, integral_heat_pair_eq hb, lintegral_endWeight_kernelFlow η hξ hd hv h0l,
    ← hL]
  set F : (Fin (m + 2) → Plane) → ℝ≥0∞ := fun x => (∏ i : Fin (m + 1),
    pieceKernel η d v ξ (t i.castSucc) (t i.succ) (x i.castSucc) (x i.succ) ω) *
      endWeight b (x 0, x (Fin.last (m + 1))) with hF
  have hFm : Measurable F := by
    refine Measurable.mul ?_ ((measurable_endWeight b).comp
      ((measurable_pi_apply _).prodMk (measurable_pi_apply _)))
    exact Finset.measurable_prod _ fun i _ => measurable_pieceKernel η hξ hd hv
      (hmono (Fin.castSucc_lt_succ (i := i))) ω (measurable_pi_apply _) (measurable_pi_apply _)
  have hFfin : ∫⁻ x, F x ≠ ⊤ := by
    rw [hF, hL]
    exact hfin.ne
  rw [← integral_toReal hFm.aemeasurable (ae_lt_top hFm hFfin)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [hF, endWeight, ENNReal.toReal_mul, ENNReal.toReal_prod, mul_one,
    ENNReal.toReal_ofReal (mul_nonneg (heat_nonneg hb _) (heat_nonneg hb _))]
  rfl

/-- **The bridge, almost surely** (the argument of SHF-P61a's `ae_gapIntegral_eq`): the gap
integral of the mollified flow is Corollary 3.5's `𝒵^ς(p_b ⊗ ψ ⊗ p_b)`. -/
theorem ae_gapIntegral_eq_multi (hξ : IsRegularWhiteNoise ⊤ ξ P) (hd : 0 < d) (hv : 0 ≤ v)
    {m : ℕ} {t : Fin (m + 2) → ℝ} (hmono : StrictMono t) {b ς : ℝ} (hb : 0 < b) (hς : 0 < ς)
    (hgap : ∀ i : Fin (m + 1), ς < t i.succ - t i.castSucc) (ψ : (Fin (m + 2) → Plane) →ᵇ ℝ) :
    ∀ᵐ ω ∂P, gapIntegral (kernelFlow η d v ξ) b ς t ψ ω = ∫ x : Fin (m + 2) → Plane,
      (∏ i : Fin (m + 1), if i.val = 0 then
          (transitionKernel η d v ξ (Icc (t i.castSucc) (t i.succ)) (t i.castSucc) (t i.succ)
            (x i.castSucc) (x i.succ) ω).toReal
        else ∫ x' : Plane, heatKernel ς (x' - x i.castSucc) *
          (transitionKernel η d v ξ (Icc (t i.castSucc + ς) (t i.succ)) (t i.castSucc + ς)
            (t i.succ) x' (x i.succ) ω).toReal) *
        (heatKernel b (x 0) * ψ x * heatKernel b (x (Fin.last (m + 1)))) := by
  set I := gapIntervals ς t hgap hς with hI
  have hdis := disjoint_gapIntervals ς t hgap hς hmono
  have hlf : ∀ᵐ ω ∂P, ∀ i, IsLocallyFiniteMeasure (kernelFlow η d v ξ (I i).1.1 (I i).1.2 ω) :=
    ae_all_iff.2 fun i => LimitPointsProof.ae_locallyFinite hd hv hξ.toIsWhiteNoise (I i).2
  have hchm := measurable_chainWeight m b b ς 0 0
  have hfin : ∀ᵐ ω ∂P, ∫⁻ z, chainWeight m b b ς 0 0 z
      ∂(piecesMeasure (kernelFlow η d v ξ) I ω) < ⊤ :=
    ae_lt_top' (aemeasurable_lintegral_piecesMeasure_kernelFlow η hξ hd hv hchm)
      (by rw [lintegral_piecesMeasure_kernelFlow η hξ hd hv hdis hchm,
            lintegral_chainWeight m _ (fun i => sub_pos.2 (I i).2) hb hb hς]
          exact ENNReal.ofReal_ne_top)
  filter_upwards [hlf, hfin] with ω hω hωf
  set k : Fin (m + 1) → Plane × Plane → ℝ≥0∞ := fun i z =>
    transitionKernel η d v ξ (Icc (I i).1.1 (I i).1.2) (I i).1.1 (I i).1.2 z.1 z.2 ω with hk_def
  have hk : ∀ i, Measurable (k i) := fun i =>
    (measurable_transitionKernel_uncurry η hξ.toIsWhiteNoise hd hv measurableSet_Icc (I i).2).comp
      (f := fun z : Plane × Plane => (z, ω)) (measurable_id.prodMk measurable_const)
  have : ∀ i, SigmaFinite ((volume : Measure (Plane × Plane)).withDensity (k i)) := fun i => by
    have := hω i
    exact (inferInstance : SigmaFinite (kernelFlow η d v ξ (I i).1.1 (I i).1.2 ω))
  have hpm : piecesMeasure (kernelFlow η d v ξ) I ω =
      Measure.pi fun i => (volume : Measure (Plane × Plane)).withDensity (k i) := rfl
  rw [hpm] at hωf
  rw [gapIntegral_eq, gapPieces_eq ς t hgap hς, hpm, CM1.integral_gapIntegrand_eq hb hς hk ψ hωf.ne]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  unfold CM1.multiIntegrand
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hi : i = 0
  · subst hi
    simp [k, I, gapIntervals]
  · have hv0 : i.val ≠ 0 := fun h => hi (Fin.ext h)
    simp [k, I, gapIntervals, hi, hv0]

/-- **The junction estimate against the one-piece kernel** (from Corollary 3.5 with `f = g = p_b`,
`ψ = 1`): in the window `𝔉(1)`, for `m + 3` times with gaps `≥ Δ₀` and `0 < ς ≤ min(2Δ₀/3, 2)`,
`E[(N^ς(1) - K)²] ≤ A/(1 + log(2/ς))`, `K = ∬ p_b(x) p_b(y) 𝒵_{t_0,t_{m+2}}(x,y) dx dy`, with
`A = (C (m + 1) e^{C(t_{m+2} - t_0)})² ‖p_b‖⁴_{L²}`. -/
theorem lintegral_sq_gapIntegral_sub_pair_le : ∃ C : ℝ, 0 < C ∧
    ∀ (d v : ℝ), Window 1 d v →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace ⊤ → Ω → ℝ), IsRegularWhiteNoise ⊤ ξ P →
    ∀ (b : ℝ), 0 < b → ∀ (m : ℕ) (t : Fin (m + 1 + 2) → ℝ) (Δ₀ : ℝ), 0 < Δ₀ →
      (∀ i : Fin (m + 1 + 1), Δ₀ ≤ t i.succ - t i.castSucc) →
    ∀ ς : ℝ, 0 < ς → ς ≤ 2 * Δ₀ / 3 → ς ≤ 2 →
      ∫⁻ ω, ENNReal.ofReal ((gapIntegral (kernelFlow η d v ξ) b ς t (fun _ => 1) ω -
          gapIntegral (kernelFlow η d v ξ) b ς ![t 0, t (Fin.last (m + 1 + 1))] (fun _ => 1) ω) ^ 2)
        ∂P ≤
        ENNReal.ofReal ((C * (((m + 2 : ℕ) : ℝ) - 1) *
          Real.exp (C * (t (Fin.last (m + 1 + 1)) - t 0))) ^ 2 *
          (∫ x, heatKernel b x ^ 2) * (∫ x, heatKernel b x ^ 2) / (1 + Real.log (2 / ς))) := by
  obtain ⟨C, hC, hcor⟩ := multi_partPlane η 1 le_rfl
  refine ⟨C, hC, ?_⟩
  intro d v hW Ω _ P _ ξ hξ b hb m t Δ₀ hΔ hgapΔ ς hς hς1 hς2
  have hmono : StrictMono t := Fin.strictMono_iff_lt_succ.2 fun i => by linarith [hgapΔ i]
  have hgap : ∀ i : Fin (m + 1 + 1), ς < t i.succ - t i.castSucc := fun i => by
    linarith [hgapΔ i]
  have h := hcor d v hW Ω P ξ hξ (m + 2) (by omega) t Δ₀ ς hΔ hgapΔ hς hς1 hς2
    (heatKernel b) (heatKernel b) (fun _ => 1) 1 (CM1.memLp_heatKernel hb) (CM1.memLp_heatKernel hb)
    measurable_const (fun _ => by simp)
  have hgapEq := ae_gapIntegral_eq_multi η hξ hW.d_pos hW.v_pos.le hmono hb hς hgap
    (BoundedContinuousFunction.const _ 1)
  have hone := ae_multiZero_one_eq η hξ.toIsWhiteNoise hW.d_pos hW.v_pos.le hmono hb ς
  have hc : (⇑(BoundedContinuousFunction.const (Fin (m + 1 + 2) → Plane) (1 : ℝ))) =
      fun _ => 1 := rfl
  rw [hc] at hgapEq
  refine le_trans (le_of_eq (lintegral_congr_ae ?_)) (h.trans_eq ?_)
  · filter_upwards [hgapEq, hone] with ω h1 h2
    rw [h1, ← h2, ← neg_sub, neg_sq]
  · congr 1
    ring

end KPZ.SHF.PolymerProof.MassPos
