module

public import YMFlow.M1.Proofs.Byparts.Major
import YMFlow.Lib.Graphs.Graphs06
import YMFlow.Lib.Misc.Misc20

/-!
# Byparts, helper: the means `‖𝓔_V[X]‖_{1,𝒰}` of the majorants

By the identity of Statement 6.9 the mean of `𝓔_V[X]` is `P[𝒰]⁻¹ E[X 1_𝒰]`, linear in a Borel `X` of
`((U, ω), V)`; the majorant of the near links is a finite sum of multiples of `1_bad`, `1` and
`|∇(H - S)_{e'}|`, whose means are bounded by Statement 6.9(a), (b).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Byparts

open MeasureTheory Metric YMFlow
open scoped ENNReal

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {F : Flow K} {m : ℕ} {hm1 : F.Def (m + 1)} {c₁ : ℝ}
  {χ₀ : ℝ → ℝ} {D : ℝ} (S : EventSetting F m hm1 c₁ χ₀ D)

/-- The majorant of the near links on the joint space. -/
def Xn (T : Finset (FreeT K.b (F.side m))) (w : FreeT K.b (F.side m) → ℝ≥0∞) (a b d : ℝ≥0∞)
    (q : (F.Fine m × Ω (F.side (m + 1))) × F.Coarse m) : ℝ≥0∞ :=
  ∑ e' ∈ T, w e' * (a * S.bad.indicator (fun _ => (1 : ℝ≥0∞)) (q.1.1, q.2) + b +
    d * ‖lieGrad (fun U => F.energyAt m hm1.prev U - F.S m hm1.prev U) q.1.1 e'.1‖ₑ)

theorem measurable_bad_ind (hc : LogRadius N c₁) :
    Measurable fun q : (F.Fine m × Ω (F.side (m + 1))) × F.Coarse m =>
      S.bad.indicator (fun _ => (1 : ℝ≥0∞)) (q.1.1, q.2) :=
  (measurable_const.indicator (Lib.Misc.measurableSet_bad hc S)).comp
    (measurable_fst.fst.prodMk measurable_snd)

theorem measurable_grad_term (hG : Continuous fun U => F.energyAt m hm1.prev U - F.S m hm1.prev U)
    (e : Link (Torus (F.side m))) :
    Measurable fun q : (F.Fine m × Ω (F.side (m + 1))) × F.Coarse m =>
      ‖lieGrad (fun U => F.energyAt m hm1.prev U - F.S m hm1.prev U) q.1.1 e‖ₑ :=
  ((Lib.Graphs.measurable_lieGrad hG e).enorm).comp measurable_fst.fst

theorem mean_one (hP : ∀ V, IsProbabilityMeasure (F.condLaw m hm1 V)) :
    S.mean1U (fun V => F.condAvgNN m hm1 (fun _ => (1 : ℝ≥0∞)) V) ≤ 1 := by
  have : (fun V => F.condAvgNN m hm1 (fun _ => (1 : ℝ≥0∞)) V) = fun _ => 1 := funext fun V => by
    haveI := hP V
    simp [Flow.condAvgNN]
  unfold EventSetting.mean1U
  rw [this, setLIntegral_one]
  exact ENNReal.div_self_le_one

/-- **The mean of the near majorant.** -/
theorem mean_Xn (hId : Jensen.Identity N ε K) (hc : LogRadius N c₁)
    (hG : Continuous fun U => F.energyAt m hm1.prev U - F.S m hm1.prev U)
    (hP : ∀ V, IsProbabilityMeasure (F.condLaw m hm1 V)) (T : Finset (FreeT K.b (F.side m)))
    (w : FreeT K.b (F.side m) → ℝ≥0∞) (a b d : ℝ≥0∞) {JA JB : ℝ≥0∞}
    (hJA : S.mean1U (fun V => F.condAvgNN m hm1
      (fun q => S.bad.indicator (fun _ => (1 : ℝ≥0∞)) (q.1, V)) V) ≤ JA)
    (hJB : ∀ e, S.mean1U (fun V => F.condAvgNN m hm1
      (fun q => ‖lieGrad (fun U => F.energyAt m hm1.prev U - F.S m hm1.prev U) q.1 e‖ₑ) V) ≤ JB) :
    S.mean1U (fun V => F.condAvgNN m hm1 (fun q => Xn S T w a b d (q, V)) V) ≤
      ∑ e' ∈ T, w e' * (a * JA + b + d * JB) := by
  have hI := measurable_bad_ind S hc
  have hT : ∀ e' : FreeT K.b (F.side m), Measurable fun q : (F.Fine m × Ω (F.side (m + 1))) ×
      F.Coarse m => a * S.bad.indicator (fun _ => (1 : ℝ≥0∞)) (q.1.1, q.2) + b +
        d * ‖lieGrad (fun U => F.energyAt m hm1.prev U - F.S m hm1.prev U) q.1.1 e'.1‖ₑ :=
    fun e' => ((hI.const_mul a).add measurable_const).add
      ((measurable_grad_term (hm1 := hm1) hG e'.1).const_mul d)
  have hX : Measurable (Xn S T w a b d) :=
    Finset.measurable_sum _ fun e' _ => (hT e').const_mul (w e')
  have hId' := fun (Y : (F.Fine m × Ω (F.side (m + 1))) × F.Coarse m → ℝ≥0∞) (hY : Measurable Y) =>
    (hId c₁ χ₀ D F m hm1 S Y hY).1
  rw [hId' _ hX]
  unfold Xn
  rw [lintegral_finsetSum _ fun e' _ => (hT e').const_mul (w e'), div_eq_mul_inv,
    Finset.sum_mul]
  refine Finset.sum_le_sum fun e' _ => ?_
  rw [lintegral_const_mul _ (hT e'), mul_assoc]
  gcongr
  rw [lintegral_add_right _ ((measurable_grad_term (hm1 := hm1) hG e'.1).const_mul d),
    lintegral_add_right _ measurable_const, lintegral_const_mul _ hI, lintegral_const,
    lintegral_const_mul _ (measurable_grad_term (hm1 := hm1) hG e'.1), add_mul, add_mul, mul_assoc,
    mul_assoc, mul_assoc]
  have e1 := hId' _ hI
  have e2 := hId' _ (measurable_grad_term (hm1 := hm1) hG e'.1)
  have e3 := hId' (fun _ => 1) measurable_const
  rw [div_eq_mul_inv] at e1 e2 e3
  rw [lintegral_const, one_mul] at e3
  rw [← e1, ← e2, ← e3]
  gcongr
  all_goals first
    | exact hJA
    | exact mul_le_of_le_one_right zero_le (mean_one S hP)
    | exact hJB e'.1

/-- The norm `‖Z‖_{1,𝒰}` is at most the mean of a pointwise majorant on `𝒰` plus a constant. -/
theorem norm1U_le {Z : F.Coarse m → Lie N} {Y : F.Coarse m → ℝ≥0∞} {c : ℝ≥0∞}
    (h : ∀ V ∈ S.𝒰, ‖Z V‖ₑ ≤ Y V + c) : S.norm1U Z ≤ S.mean1U Y + c := by
  unfold EventSetting.norm1U EventSetting.mean1U
  calc (∫⁻ V in S.𝒰, ‖Z V‖ₑ ∂F.law (m + 1) hm1) / F.law (m + 1) hm1 S.𝒰
      ≤ (∫⁻ V in S.𝒰, (Y V + c) ∂F.law (m + 1) hm1) / F.law (m + 1) hm1 S.𝒰 := by
        exact ENNReal.div_le_div_right (setLIntegral_mono' S.𝒰_meas h) _
    _ = (∫⁻ V in S.𝒰, Y V ∂F.law (m + 1) hm1) / F.law (m + 1) hm1 S.𝒰 +
          c * (F.law (m + 1) hm1 S.𝒰 / F.law (m + 1) hm1 S.𝒰) := by
        rw [lintegral_add_right _ measurable_const, setLIntegral_const, ENNReal.add_div,
          mul_div_assoc]
    _ ≤ _ := by
        gcongr
        exact mul_le_of_le_one_right zero_le ENNReal.div_self_le_one

end YMFlow.M1.Byparts
