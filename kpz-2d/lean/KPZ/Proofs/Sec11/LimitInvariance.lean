module

public import KPZ.Statements.Sec11.LimitSteps
import KPZ.Statements.Sec11.LimitInstances
import KPZ.Proofs.Sec11.LimitInvariance.Evaluation
import KPZ.Proofs.Sec11.LimitInvariance.Shift
import KPZ.Proofs.Sec11.LimitInvariance.Shear

/-! The two invariances of the strong limit (Theorem 11.1(iii),
Step 4 of the proof of Theorem 11.1).
Translation uses the jointly convergent slices at the shifted times and the reference
time. The compensated shear uses the same time pairs with displaced spatial evaluations. -/

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace KPZ.Foundations

open LimitInvariance

private theorem translateLaw {η : Mollifier} {Cw : ℝ} {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → Landscape × LimitHeight}
    {S : ℕ → StationaryScale η Cw} (h : StrongLimitAlong P Z S) (a : ℝ) (b : Plane) :
    P.map (fun ω => translateLimit a b (Z ω)) = P.map Z := by
  have hc : Continuous (translateLimit a b) := by
    unfold translateLimit
    fun_prop
  apply fieldLaw_eq (hc.measurable.comp h.2.1) h.2.1
  intro k m p q
  let st (i : Fin k) := (p i).1
  let u (j : Fin m) := (q j).1
  let st' (i : Fin k) : OrderedTimes :=
    ⟨((st i).1.1 + a, (st i).1.2 + a), add_lt_add_left (st i).2 a⟩
  let u' : Fin (m + 1) → ℝ := Fin.cons a (fun j => u j + a)
  let read (R : (Fin k → KernelSlice) × (Fin m → Height)) :=
    ((fun i => R.1 i (p i).2), fun j => R.2 j (q j).2)
  let readShift (R : (Fin k → KernelSlice) × (Fin (m + 1) → Height)) :=
    ((fun i => R.1 i ((p i).2.1 + b, (p i).2.2 + b)),
      fun j => R.2 j.succ ((q j).2 + b) - R.2 0 b)
  have he : Continuous read :=
    (continuous_pi fun i => (continuous_eval_const (p i).2).comp
      ((continuous_apply i).comp continuous_fst)).prodMk
      (continuous_pi fun j => (continuous_eval_const (q j).2).comp
        ((continuous_apply j).comp continuous_snd))
  have hs : Continuous readShift :=
    (continuous_pi fun i => (continuous_eval_const _).comp
      ((continuous_apply i).comp continuous_fst)).prodMk
      (continuous_pi fun j => ((continuous_eval_const _).comp
        ((continuous_apply j.succ).comp continuous_snd)).sub
          ((continuous_eval_const b).comp ((continuous_apply 0).comp continuous_snd)))
  have ht := ((h.2.2 k (m + 1) st' u').continuous_comp hs)
  have hu := ((h.2.2 k m st u).continuous_comp he)
  have hh : ∀ᶠ n in atTop, _ := (eventually_guard st h.1.1).mono fun n hn =>
    prelimitShift (S n) a b k m st (fun i => (p i).2.1) (fun i => (p i).2.2)
      u (fun j => (q j).2) hn.2
  exact map_eq_of_distribution ht hu (by
    simpa only [Function.comp_def, readShift, read, u', Fin.cons_zero, Fin.cons_succ] using hh)

private theorem shearLaw {η : Mollifier} {Cw : ℝ} {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → Landscape × LimitHeight}
    {S : ℕ → StationaryScale η Cw} (h : StrongLimitAlong P Z S) (e : Plane) :
    P.map (fun ω => shearLandscape e (Z ω).1) = P.map (fun ω => (Z ω).1) := by
  have hc : Continuous (shearLandscape e) := by
    unfold shearLandscape
    fun_prop
  let X (ω : Ω) : Landscape × LimitHeight := (shearLandscape e (Z ω).1, 0)
  let Y (ω : Ω) : Landscape × LimitHeight := ((Z ω).1, 0)
  have hL := h.2.1.fst
  have hX : Measurable X := (hc.measurable.comp hL).prodMk measurable_const
  have hY : Measurable Y := hL.prodMk measurable_const
  have he : P.map X = P.map Y := by
    apply fieldLaw_eq hX hY
    intro k m p q
    let st (i : Fin k) := (p i).1
    let x (i : Fin k) := (p i).2.1
    let y (i : Fin k) := (p i).2.2
    let read (R : (Fin k → KernelSlice) × (Fin 0 → Height)) (i : Fin k) :=
      R.1 i (x i, y i)
    let readShear (R : (Fin k → KernelSlice) × (Fin 0 → Height)) (i : Fin k) :=
      R.1 i (x i - (st i).1.1 • e, y i - (st i).1.2 • e) + shearCorrection (st i) e (x i) (y i)
    have hread : Continuous read :=
      continuous_pi fun i => (continuous_eval_const _).comp ((continuous_apply i).comp continuous_fst)
    have hshear : Continuous readShear :=
      continuous_pi fun i => ((continuous_eval_const _).comp
        ((continuous_apply i).comp continuous_fst)).add continuous_const
    have hh : ∀ᶠ n in atTop, _ := (eventually_guard st h.1.1).mono fun n hn =>
      prelimitShear (S n).toKernelScale η e k st x y hn.1 hn.2
    have hl := map_eq_of_distribution ((h.2.2 k 0 st Fin.elim0).continuous_comp hshear)
      ((h.2.2 k 0 st Fin.elim0).continuous_comp hread) hh
    let pair (v : Fin k → ℝ) : (Fin k → ℝ) × (Fin m → ℝ) := (v, fun j => (0 : LimitHeight) (q j))
    have hm : Measurable pair := measurable_id.prodMk measurable_const
    have hv (Z' : Ω → Landscape) (hm' : Measurable Z') :
        Measurable (fun ω i => Z' ω (p i)) :=
      measurable_pi_iff.2 fun i => (ContinuousMap.measurable_eval (p i)).comp hm'
    change P.map (fun ω i => shearLandscape e (Z ω).1 (p i)) =
      P.map (fun ω i => (Z ω).1 (p i)) at hl
    have hp := congrArg (Measure.map pair) hl
    rw [Measure.map_map hm (hv (fun ω => shearLandscape e (Z ω).1) (hc.measurable.comp hL)),
      Measure.map_map hm (hv (fun ω => (Z ω).1) hL)] at hp
    exact hp
  have hf := congrArg (Measure.map Prod.fst) he
  rw [Measure.map_map measurable_fst hX, Measure.map_map measurable_fst hY] at hf
  exact hf

/-- Translations of the pair and compensated shears of the landscape preserve their laws. -/
public theorem strong_limit_invariance_holds : strong_limit_invariance.Stmt := by
  intro η Cw _ Ω _ P _ Z hZ
  obtain ⟨S, h⟩ := hZ
  exact ⟨translateLaw h, shearLaw h⟩

end KPZ.Foundations
