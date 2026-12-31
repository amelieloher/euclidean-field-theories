module

public import KPZ.Statements.Foundations.ItoMean
import KPZ.Proofs.Sec05.HelfferSjostrand.Ito.Taylor
import KPZ.Proofs.Sec05.HelfferSjostrand.Ito.Moments

/-!
# Continuity of the expected test and of the right-hand side for (2.4)
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace KPZ.Foundations.ItoMean

variable {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E]

/-- Polynomially weighted Lipschitz tests preserve continuity of expectations
under `L²` continuity and uniform bounds on higher moments. -/
public theorem expectation_continuous {Z : ℝ → Ω → E} {F : E → ℝ} {T : ℝ}
    (hF : Continuous F) {K : ℝ} (hK : 0 ≤ K) {k : ℕ} (hk : k ≠ 0)
    (hLip : ∀ x y, ‖F y - F x‖ ≤ K * (1 + ‖x‖ + ‖y‖) ^ k * ‖y - x‖)
    (hm : ∀ t ∈ Icc 0 T, Measurable (Z t))
    {B : ℝ≥0∞} (hB : B < ∞)
    (hb : ∀ t ∈ Icc 0 T, eLpNorm (Z t) ((2 * k : ℕ) : ℝ≥0∞) P ≤ B)
    (hcont : ∀ t ∈ Icc 0 T, Tendsto (fun s => (eLpNorm (Z s - Z t) 2 P).toReal)
      (𝓝[Icc 0 T] t) (𝓝 0)) :
    ContinuousOn (fun t => ∫ ω, F (Z t ω) ∂P) (Icc 0 T) := by
  let L : ℝ≥0∞ := 1 + B + B
  have hL : L ≠ ∞ := (ENNReal.add_lt_top.mpr
    ⟨ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, hB⟩, hB⟩).ne
  have hp : (1 : ℝ≥0∞) ≤ ((2 * k : ℕ) : ℝ≥0∞) := by
    exact_mod_cast (show 1 ≤ 2*k by omega)
  have hp₂ : (2 : ℝ≥0∞) ≤ ((2 * k : ℕ) : ℝ≥0∞) := by
    exact_mod_cast (show 2 ≤ 2*k by omega)
  have hz (t : ℝ) (ht : t ∈ Icc 0 T) : MemLp (Z t) 2 P :=
    memLp_iff.mpr ((eLpNorm_le_eLpNorm_of_exponent_le hp₂).trans_lt ((hb t ht).trans_lt hB))
  have hweight (u v : Ω → E) (hu : Measurable u) (hv : Measurable v)
      (hbu : eLpNorm u ((2*k : ℕ) : ℝ≥0∞) P ≤ B)
      (hbv : eLpNorm v ((2*k : ℕ) : ℝ≥0∞) P ≤ B) :
      eLpNorm (fun ω => (1 + ‖u ω‖ + ‖v ω‖) ^ k) 2 P ≤ L ^ k := by
    apply weight_lp_bound hk
    · exact ((measurable_const.add hu.norm).add hv.norm).aestronglyMeasurable
    · exact fun _ => by positivity
    · have he := size_lp (P := P) (z := fun _ : Ω => (0 : ℝ)) hp hu.aestronglyMeasurable
        hv.aestronglyMeasurable measurable_const.aestronglyMeasurable
      simp only [norm_zero, add_zero, show (fun _ : Ω => (0 : ℝ)) = 0 from rfl,
        eLpNorm_zero] at he
      exact he.trans (add_le_add (add_le_add_right hbu 1) hbv)
  have key (u v : Ω → E) (hu : Measurable u) (hv : Measurable v)
      (hbu : eLpNorm u ((2*k : ℕ) : ℝ≥0∞) P ≤ B)
      (hbv : eLpNorm v ((2*k : ℕ) : ℝ≥0∞) P ≤ B) (hd : MemLp (v-u) 2 P) :
      Integrable (fun ω => F (v ω) - F (u ω)) P ∧
        ‖∫ ω, F (v ω) - F (u ω) ∂P‖ ≤
          (ENNReal.ofReal K * L ^ k).toReal * (eLpNorm (v-u) 2 P).toReal := by
    let a (ω : Ω) : ℝ := K * (1 + ‖u ω‖ + ‖v ω‖) ^ k
    have ha : eLpNorm a 2 P ≤ ENNReal.ofReal K * L ^ k := by
      change eLpNorm (K • fun ω => (1 + ‖u ω‖ + ‖v ω‖) ^ k) 2 P ≤ _
      rw [eLpNorm_const_smul, Real.enorm_eq_ofReal hK]
      gcongr
      exact hweight u v hu hv hbu hbv
    have hfin : ENNReal.ofReal K * L ^ k ≠ ∞ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top hL)
    have ha' : MemLp a 2 P := memLp_iff.mpr (ha.trans_lt (lt_top_iff_ne_top.mpr hfin))
    have hh := weighted_integral_bound ha' hd.norm
      ((hF.measurable.comp hv).sub (hF.measurable.comp hu)).aestronglyMeasurable
      (ae_of_all _ fun ω => by
        change ‖F (v ω) - F (u ω)‖ ≤ ‖a ω‖ * ‖‖v ω - u ω‖‖
        rw [norm_norm, Real.norm_of_nonneg (show 0 ≤ a ω by dsimp [a]; positivity)]
        exact hLip (u ω) (v ω))
    rw [eLpNorm_norm _ hd.aestronglyMeasurable] at hh
    exact ⟨hh.1, hh.2.trans (mul_le_mul_of_nonneg_right
      (ENNReal.toReal_mono hfin ha) ENNReal.toReal_nonneg)⟩
  have hInt (t : ℝ) (ht : t ∈ Icc 0 T) : Integrable (fun ω => F (Z t ω)) P := by
    have hd : MemLp (Z t - (fun _ : Ω => (0 : E))) 2 P := by
      change MemLp (Z t - 0) 2 P
      rw [sub_zero]
      exact hz t ht
    have hi := (key (fun _ => 0) (Z t) measurable_const (hm t ht)
      (by change eLpNorm (0 : Ω → E) _ _ ≤ _; simp) (hb t ht) hd).1
    have hi' := hi.add (integrable_const (F (0 : E)))
    exact hi'.congr (ae_of_all _ fun ω => sub_add_cancel _ _)
  intro t ht
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  have hbound := (tendsto_const_nhds (x := (ENNReal.ofReal K * L ^ k).toReal)).mul
    (hcont t ht)
  simp only [mul_zero] at hbound
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hbound
  filter_upwards [self_mem_nhdsWithin] with s hs
  have he := (key (Z t) (Z s) (hm t ht) (hm s hs) (hb t ht) (hb s hs)
    ((hz s hs).sub (hz t ht))).2
  simpa only [integral_sub (hInt s hs) (hInt t ht)] using he

end KPZ.Foundations.ItoMean
