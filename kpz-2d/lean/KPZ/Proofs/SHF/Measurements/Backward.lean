module

public import KPZ.Defs.SHF.Stationary
import KPZ.Proofs.Foundations.StationaryShift
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Measurable

/-!
# Increments of a stationary solution at negative times

Source: (e.unif.M) of Lemma 4.3 (`paper-shf/sections/04-stationary.tex:69`), used in Steps 1-2
of the proof of Proposition 5.3 (`05-coupling.tex:89-91`) through `limit_side`, whose moment
hypothesis is stated at every real time `t`.

For `t < 0`, `F_b(H_t, y) - F_1(H_0, 0)` has, by the stationarity of the anchored increments
(`KPZ.Foundations.stationaryShift`, the shift by `t`), the law of
`(F_b(H_0, y) - F_1(H_0, 0)) - (F_1(H_{-t}, 0) - F_1(H_0, 0))`, a difference of two increments at
nonnegative times (`backward_increment_le`).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ.SHF.MeasurementsProof

variable {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {ξ : NoiseSpace l → Ω → ℝ} {H : ℝ → Ω → Height}

/-- **The increment at a negative time** (by the stationarity of the anchored increments). -/
theorem backward_increment_le (hξ : IsRegularWhiteNoise l ξ P) (hd : 0 < d) (hv : 0 ≤ v)
    (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤) {μ : Measure Height}
    (hμ : IsStationaryLaw η d v l μ) (hH : IsStationarySolution η d v ξ P H)
    (hlaw : ∀ s, P.map (fun ω => center l (H s ω)) = μ) {t : ℝ} (b : ℝ) (hb : 0 < b)
    (y : Plane) {p C : ℝ≥0∞} (hp : 1 ≤ p)
    (hA : eLpNorm (fun ω => smoothedHeight b (H 0 ω) y - smoothedHeight 1 (H 0 ω) 0) p P ≤ C)
    (hB : eLpNorm (fun ω => smoothedHeight 1 (H (-t) ω) 0 - smoothedHeight 1 (H 0 ω) 0) p P ≤
      C) :
    eLpNorm (fun ω => smoothedHeight b (H t ω) y - smoothedHeight 1 (H 0 ω) 0) p P ≤ C + C := by
  have hS := Foundations.stationaryShift η Ω P l ξ hξ d v hd hv hdl hlt μ hμ H hH hlaw t 0 0 2
    (fun i => i.elim0) ![0, -t] ![b, 1] ![y, 0] (fun j => by fin_cases j <;> simp [hb])
  set Lm := fun ω => ((fun i : Fin 0 => (center l (H (i.elim0 + t) ω)).comp
      ⟨fun z => z + (0 : Plane), by fun_prop⟩),
    (fun j => smoothedHeight (![b, 1] j) (H (![0, -t] j + t) ω) (![y, 0] j + 0) -
      smoothedHeight 1 (H t ω) 0),
    fun f : NoiseSpace l => mapNoise (l' := l) (spaceTimeShift l (-t) (fun _ => -0)) 1 ξ f ω)
    with hLm
  set Rm := fun ω => ((fun i : Fin 0 => center l (H (i.elim0) ω)),
    (fun j => smoothedHeight (![b, 1] j) (H (![0, -t] j) ω) (![y, 0] j) -
      smoothedHeight 1 (H 0 ω) 0),
    fun f : NoiseSpace l => ξ f ω) with hRm
  have hsm := Foundations.maximiserMeasurable.1
  have hsH (s c : ℝ) (z : Plane) : Measurable fun ω => smoothedHeight c (H s ω) z :=
    hsm.comp ((measurable_const.prodMk (hH.measurable s)).prodMk measurable_const)
  have hξm (g : NoiseSpace l) : Measurable (ξ g) :=
    hξ.measurable_uncurry.comp (measurable_const.prodMk measurable_id)
  have hRmeas : Measurable Rm :=
    Measurable.prodMk (Measurable.of_eval fun i => i.elim0)
      (Measurable.prodMk (Measurable.of_eval fun _ => (hsH _ _ _).sub (hsH _ _ _))
        (Measurable.of_eval fun f => hξm f))
  have hLmeas : AEMeasurable Lm P :=
    (Measurable.prodMk (Measurable.of_eval fun i => i.elim0)
      (Measurable.prodMk (Measurable.of_eval fun _ => (hsH _ _ _).sub (hsH _ _ _))
        (Measurable.of_eval fun f => hξm _))).aemeasurable
  let G : (Fin 0 → Height) × (Fin 2 → ℝ) × (NoiseSpace l → ℝ) → ℝ := fun z => z.2.1 0 - z.2.1 1
  have hG : Measurable G :=
    ((measurable_pi_apply 0).comp measurable_snd.fst).sub
      ((measurable_pi_apply 1).comp measurable_snd.fst)
  have hL : (fun ω => smoothedHeight b (H t ω) y - smoothedHeight 1 (H 0 ω) 0) = G ∘ Lm := by
    funext ω
    simp only [G, Lm, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, zero_add, add_zero, neg_add_cancel]
    ring
  have hR : G ∘ Rm = (fun ω => smoothedHeight b (H 0 ω) y - smoothedHeight 1 (H 0 ω) 0) -
      (fun ω => smoothedHeight 1 (H (-t) ω) 0 - smoothedHeight 1 (H 0 ω) 0) := by
    funext ω
    simp only [G, Rm, Function.comp_apply, Pi.sub_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [hL, ← eLpNorm_map_measure hG.aestronglyMeasurable hLmeas, hS,
    eLpNorm_map_measure hG.aestronglyMeasurable hRmeas.aemeasurable, hR]
  exact (eLpNorm_sub_le hp).trans (add_le_add hA hB)

end KPZ.SHF.MeasurementsProof
