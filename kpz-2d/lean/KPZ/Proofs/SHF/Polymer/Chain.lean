module

public import KPZ.Defs.Plane
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.WithDensity
import KPZ.Proofs.SHF.Polymer.PiLintegral
import KPZ.Proofs.Foundations.Split.Density
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Normalization
import KPZ.Proofs.Common.GaussianKernels

/-!
# The chain of heat kernels behind the pieces with gaps

Source: `paper-shf/sections/07-polymer.tex:44` (proof of Lemma 7.1): "The mean of the product
measure has … the density `p_{t_1-t_0}(x_1-x_0) ∏_{i≥2} p_{t_i-t_{i-1}-ς}(x_i-x_i')`, against which
`|Φ'|` is integrable."

* `heatMeasure l = p_l(y - x) dx dy` on `ℝ² × ℝ²`, the mean of a piece of length `l`;
* `chainWeight n b c ς x y z = p_b(x_0 - x) ∏_{i<n} p_ς(x'_{i+1} - x_i) p_c(y - x_n)` for the pairs
  `z_i = (x'_i, x_i)`, `i ≤ n`;
* `lintegral_chainWeight`: its integral against `⊗_i heatMeasure (l i)` is
  `p_{b + ∑ l_i + n ς + c}(y - x)` (Chapman–Kolmogorov, piece by piece).
-/

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.SHF.PolymerProof

/-- The mean `p_l(y - x) dx dy` of a piece of length `l`. -/
@[expose] public noncomputable def heatMeasure (l : ℝ) : Measure (Plane × Plane) :=
  volume.withDensity fun z => ENNReal.ofReal (heatKernel l (z.2 - z.1))

/-- `p_b(x_0 - x) ∏_{i<n} p_ς(x'_{i+1} - x_i) p_c(y - x_n)` for `z_i = (x'_i, x_i)`. -/
@[expose] public noncomputable def chainWeight (n : ℕ) (b c ς : ℝ) (x y : Plane)
    (z : Fin (n + 1) → Plane × Plane) : ℝ≥0∞ :=
  ENNReal.ofReal (heatKernel b ((z 0).1 - x)) *
    (∏ i : Fin n, ENNReal.ofReal (heatKernel ς ((z i.succ).1 - (z i.castSucc).2))) *
    ENNReal.ofReal (heatKernel c (y - (z (Fin.last n)).2))

/-- Chapman–Kolmogorov for the heat kernel of the plane, in `[0, ∞]`. -/
theorem lintegral_heat_mul {a c : ℝ} (ha : 0 < a) (hc : 0 < c) (x y : Plane) :
    ∫⁻ u, ENNReal.ofReal (heatKernel a (u - x) * heatKernel c (y - u)) =
      ENNReal.ofReal (heatKernel (a + c) (y - x)) := by
  have hac := Foundations.HeightHeat.kernel_pos (add_pos ha hc) (y - x)
  have he : ∀ u, heatKernel a (u - x) * heatKernel c (y - u) =
      heatKernel (a + c) (y - x) *
        heatKernel (a * c / (a + c)) (u - (x + (a / (a + c)) • (y - x))) := by
    intro u
    rw [← Foundations.split_heat_ratio a c ha hc x y u, mul_div_cancel₀ _ hac.ne']
  simp_rw [he, ENNReal.ofReal_mul hac.le]
  have hm : Measurable fun u : Plane => ENNReal.ofReal
      (heatKernel (a * c / (a + c)) (u - (x + (a / (a + c)) • (y - x)))) :=
    (measurable_ofReal_heatKernel _).comp (measurable_id.sub_const _)
  rw [lintegral_const_mul _ hm, lintegral_heatKernel_sub_right (by positivity), mul_one]

/-- `∬ p_a(x' - x) p_T(y' - x') p_c(y - y') dx' dy' = p_{a+T+c}(y - x)`. -/
theorem lintegral_heat_three {a c T : ℝ} (ha : 0 < a) (hc : 0 < c) (hT : 0 < T)
    (x y : Plane) :
    ∫⁻ z : Plane × Plane, ENNReal.ofReal (heatKernel a (z.1 - x) * heatKernel c (y - z.2)) *
        ENNReal.ofReal (heatKernel T (z.2 - z.1)) =
      ENNReal.ofReal (heatKernel (a + T + c) (y - x)) := by
  have hm : Measurable fun z : Plane × Plane =>
      ENNReal.ofReal (heatKernel a (z.1 - x) * heatKernel c (y - z.2)) *
        ENNReal.ofReal (heatKernel T (z.2 - z.1)) := by
    unfold heatKernel
    fun_prop
  rw [Measure.volume_eq_prod, lintegral_prod _ hm.aemeasurable]
  have hin : ∀ u : Plane, ∫⁻ w : Plane, ENNReal.ofReal (heatKernel a (u - x) *
      heatKernel c (y - w)) * ENNReal.ofReal (heatKernel T (w - u)) =
      ENNReal.ofReal (heatKernel a (u - x) * heatKernel (T + c) (y - u)) := by
    intro u
    have h1 := Foundations.HeightHeat.kernel_pos ha (u - x)
    have he : ∀ w : Plane, ENNReal.ofReal (heatKernel a (u - x) * heatKernel c (y - w)) *
        ENNReal.ofReal (heatKernel T (w - u)) = ENNReal.ofReal (heatKernel a (u - x)) *
          ENNReal.ofReal (heatKernel T (w - u) * heatKernel c (y - w)) := by
      intro w
      rw [ENNReal.ofReal_mul h1.le, ENNReal.ofReal_mul
        (Foundations.HeightHeat.kernel_pos hT _).le]
      ring
    simp_rw [he]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_heat_mul hT hc,
      ← ENNReal.ofReal_mul h1.le]
  simp_rw [hin]
  rw [lintegral_heat_mul ha (add_pos hT hc), add_assoc]

/-- `∫ p_a(x' - x) p_c(y - y') heatMeasure_T(dx', dy') = p_{a+T+c}(y - x)`. -/
theorem lintegral_heatMeasure {a c T : ℝ} (ha : 0 < a) (hc : 0 < c) (hT : 0 < T) (x y : Plane) :
    ∫⁻ z, ENNReal.ofReal (heatKernel a (z.1 - x)) * ENNReal.ofReal (heatKernel c (y - z.2))
        ∂(heatMeasure T) = ENNReal.ofReal (heatKernel (a + T + c) (y - x)) := by
  rw [heatMeasure, lintegral_withDensity_eq_lintegral_mul₀ (by unfold heatKernel; fun_prop)
    (by unfold heatKernel; fun_prop)]
  rw [← lintegral_heat_three ha hc hT x y]
  refine lintegral_congr fun z => ?_
  simp only [Pi.mul_apply]
  rw [ENNReal.ofReal_mul (Foundations.HeightHeat.kernel_pos ha _).le, mul_comm]

public instance (l : ℝ) : SigmaFinite (heatMeasure l) := by
  unfold heatMeasure
  exact SigmaFinite.withDensity_ofReal _

theorem measurable_heat_sub {α : Type*} [MeasurableSpace α] (t : ℝ) {f g : α → Plane}
    (hf : Measurable f) (hg : Measurable g) :
    Measurable fun z => ENNReal.ofReal (heatKernel t (f z - g z)) :=
  (measurable_ofReal_heatKernel t).comp (hf.sub hg)

/-- The chain weight is measurable. -/
public theorem measurable_chainWeight (n : ℕ) (b c ς : ℝ) (x y : Plane) :
    Measurable (chainWeight n b c ς x y) := by
  unfold chainWeight
  refine Measurable.mul (Measurable.mul ?_ (Finset.measurable_prod _ fun i _ => ?_)) ?_
  · exact (measurable_ofReal_heatKernel b).comp
      ((measurable_fst.comp (measurable_pi_apply 0)).sub_const x)
  · exact measurable_heat_sub ς (measurable_fst.comp (measurable_pi_apply i.succ))
      (measurable_snd.comp (measurable_pi_apply i.castSucc))
  · exact (measurable_ofReal_heatKernel c).comp
      (measurable_const.sub (measurable_snd.comp (measurable_pi_apply (Fin.last n))))

/-- **The chain integral**: `∫ chainWeight d(⊗_i heatMeasure (l i)) = p_{b+∑ l+nς+c}(y - x)`. -/
public theorem lintegral_chainWeight (n : ℕ) (l : Fin (n + 1) → ℝ) (hl : ∀ i, 0 < l i)
    {b c ς : ℝ} (hb : 0 < b) (hc : 0 < c) (hς : 0 < ς) (x y : Plane) :
    ∫⁻ z, chainWeight n b c ς x y z ∂(Measure.pi fun i => heatMeasure (l i)) =
      ENNReal.ofReal (heatKernel (b + ∑ i, l i + n * ς + c) (y - x)) := by
  induction n generalizing c y with
  | zero =>
    have he : chainWeight 0 b c ς x y = fun z => ∏ i : Fin 1,
        (ENNReal.ofReal (heatKernel b ((z i).1 - x)) *
          ENNReal.ofReal (heatKernel c (y - (z i).2))) := by
      funext z
      simp [chainWeight, Fin.last]
    rw [he, lintegral_fin_prod_eq_prod (fun i => heatMeasure (l i))
      (f := fun _ a => ENNReal.ofReal (heatKernel b (a.1 - x)) *
        ENNReal.ofReal (heatKernel c (y - a.2)))
      (fun i => ((measurable_ofReal_heatKernel b).comp (measurable_fst.sub_const x)).mul
        ((measurable_ofReal_heatKernel c).comp (measurable_const.sub measurable_snd)))]
    rw [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one, Fin.sum_univ_succ, Fin.sum_univ_zero,
      add_zero, CharP.cast_eq_zero, zero_mul, add_zero]
    exact lintegral_heatMeasure hb hc (hl 0) x y
  | succ n ih =>
    have hmp := measurePreserving_piFinSuccAbove (fun i => heatMeasure (l i)) (Fin.last (n + 1))
    rw [← hmp.symm.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)]
    have hsplit : ∀ (a : Plane × Plane) (w : Fin (n + 1) → Plane × Plane),
        chainWeight (n + 1) b c ς x y ((MeasurableEquiv.piFinSuccAbove (fun _ => Plane × Plane)
          (Fin.last (n + 1))).symm (a, w)) =
        (ENNReal.ofReal (heatKernel b ((w 0).1 - x)) *
          ∏ i : Fin n, ENNReal.ofReal (heatKernel ς ((w i.succ).1 - (w i.castSucc).2))) *
        (ENNReal.ofReal (heatKernel ς (a.1 - (w (Fin.last n)).2)) *
          ENNReal.ofReal (heatKernel c (y - a.2))) := by
      intro a w
      have h0 : (0 : Fin (n + 2)) = Fin.castSucc 0 := rfl
      simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Equiv.coe_fn_mk,
        Fin.insertNth_last', chainWeight, Fin.prod_univ_castSucc, Fin.snoc_castSucc,
        Fin.snoc_last, Fin.succ_castSucc, Fin.succ_last, h0]
      ring
    have hm : Measurable fun p => chainWeight (n + 1) b c ς x y
        ((MeasurableEquiv.piFinSuccAbove (fun _ => Plane × Plane) (Fin.last (n + 1))).symm p) :=
      (measurable_chainWeight _ _ _ _ _ _).comp (MeasurableEquiv.measurable _)
    rw [lintegral_prod_symm _ hm.aemeasurable]
    have hc' : 0 < ς + l (Fin.last (n + 1)) + c := by linarith [hl (Fin.last (n + 1))]
    have hin : ∀ w : Fin (n + 1) → Plane × Plane,
        ∫⁻ a, chainWeight (n + 1) b c ς x y ((MeasurableEquiv.piFinSuccAbove
          (fun _ => Plane × Plane) (Fin.last (n + 1))).symm (a, w))
            ∂(heatMeasure (l (Fin.last (n + 1)))) =
        chainWeight n b (ς + l (Fin.last (n + 1)) + c) ς x y w := by
      intro w
      simp_rw [hsplit]
      rw [lintegral_const_mul _ (f := fun a : Plane × Plane =>
          ENNReal.ofReal (heatKernel ς (a.1 - (w (Fin.last n)).2)) *
            ENNReal.ofReal (heatKernel c (y - a.2))) (by unfold heatKernel; fun_prop),
        lintegral_heatMeasure hς hc (hl _) _ y]
      rfl
    simp_rw [hin, Fin.succAbove_last]
    rw [ih (fun j => l (Fin.castSucc j)) (fun j => hl _) hc' y, Fin.sum_univ_castSucc (f := l)]
    congr 2
    push_cast
    ring

end KPZ.SHF.PolymerProof
