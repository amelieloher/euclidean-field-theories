module

public import KPZ.Defs.Sec09a.Setting
import KPZ.Proofs.Sec08.Cuts
import KPZ.Proofs.Sec08.Cuts.Bridge
import KPZ.Proofs.Sec08.Cuts.Times
import KPZ.Proofs.Foundations.Measurability.Bridge
import KPZ.Proofs.Foundations.TwoEnded.Convex
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Tactic.Linarith

/-!
# Exponential cut error for one split

The cut identity with `q = q₀` used in Step 2 of the proof of Lemma 9.13.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.LongFlat

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {η : Mollifier} {d v : ℝ} {ξ : NoiseSpace ⊤ → Ω → ℝ}

private theorem sampledAbsolutelyContinuous (s : ℝ) :
    heightSampledLaw η d v P ξ s ≪ P.prod (bridge 0 s 0 0) := by
  let ν : Kernel Ω (Plane × Plane) := Kernel.const Ω (Measure.dirac (0, 0))
  have hk : bridgeKernel 0 s ∘ₖ ν = Kernel.const Ω (bridge 0 s 0 0) := by
    ext ω A hA
    rw [Kernel.comp_apply' _ _ _ hA]
    simp only [ν, Kernel.const_apply, lintegral_dirac, Foundations.Measurability.bridgeKernel_apply]
  rw [heightSampledLaw, sampledLaw]
  change ((P ⊗ₘ (bridgeKernel 0 s ∘ₖ ν)).withDensity _) ≪ _
  rw [hk, Measure.compProd_const]
  exact withDensity_absolutelyContinuous _ _

/-- The height is jointly measurable in its two endpoints and the noise. -/
private theorem measurableCutHeight (hd : 0 < d) (hv : 0 ≤ v) (hξ : IsWhiteNoise ⊤ ξ P)
    {a b : ℝ} (hab : a + 2 ≤ b) :
    Measurable (fun z : (Plane × Plane) × Ω => twoEndedHeight η d v ξ a b z.1.1 z.1.2 z.2) := by
  have h := Foundations.twoEndedConvex η d v ⊤ hd hv le_top Ω P ξ hξ a b hab
  exact measurable_uncurry_of_continuous_of_measurable h.2.2.2 (fun z => h.2.1 z.1 z.2)

private theorem measurableCutExcess (hd : 0 < d) (hv : 0 ≤ v) (hξ : IsWhiteNoise ⊤ ξ P)
    {k : ℕ} (r : Fin (k + 2) → ℝ) (hr : ∀ j : Fin (k + 1), r j.castSucc + 2 ≤ r j.succ) :
    Measurable (fun p : Ω × Path => twoEndedHeight η d v ξ (r 0) (r (Fin.last (k + 1))) 0 0 p.1 -
      (∑ j : Fin (k + 1), twoEndedHeight η d v ξ (r j.castSucc) (r j.succ)
        (p.2 (r j.castSucc)) (p.2 (r j.succ)) p.1)) := by
  have hev (u : ℝ) : Measurable fun p : Ω × Path => p.2 u :=
    (ContinuousMap.measurable_eval u).comp measurable_snd
  have h02 : r 0 + 2 ≤ r (Fin.last (k + 1)) :=
    (hr 0).trans ((CutsProof.strictMono_times r hr).monotone (Fin.le_last _))
  have hF : Measurable (fun ω : Ω =>
      twoEndedHeight η d v ξ (r 0) (r (Fin.last (k + 1))) 0 0 ω) :=
    (Foundations.twoEndedConvex η d v ⊤ hd hv le_top Ω P ξ hξ _ _ h02).2.1 0 0
  have hpiece (j : Fin (k + 1)) :
      Measurable (fun p : Ω × Path => twoEndedHeight η d v ξ (r j.castSucc) (r j.succ)
        (p.2 (r j.castSucc)) (p.2 (r j.succ)) p.1) := by
    let e : (Ω × Path) → (Plane × Plane) × Ω :=
      fun p => ((p.2 (r j.castSucc), p.2 (r j.succ)), p.1)
    have he : Measurable e := ((hev _).prodMk (hev _)).prodMk measurable_fst
    exact (measurableCutHeight (η := η) hd hv hξ (hr j)).comp he
  exact (hF.comp measurable_fst).sub (Finset.measurable_sum _ fun j _ => hpiece j)

private theorem cutExcessMoment (hd : 0 < d) (hv : 0 < v) (hξ : IsRegularWhiteNoise ⊤ ξ P)
    {k : ℕ} (hk : 1 ≤ k) (r : Fin (k + 2) → ℝ)
    (hr : ∀ j : Fin (k + 1), r j.castSucc + 2 ≤ r j.succ) :
    (∫⁻ p, ENNReal.ofReal (Real.exp (twoEndedHeight η d v ξ (r 0) (r (Fin.last (k + 1))) 0 0 p.1 -
      (∑ j : Fin (k + 1), twoEndedHeight η d v ξ (r j.castSucc) (r j.succ)
        (p.2 (r j.castSucc)) (p.2 (r j.succ)) p.1)))
      ∂sampledLaw η d v P ξ (CutsProof.activeTimes r) (r 0) (r (Fin.last (k + 1)))
        (Kernel.const Ω (Measure.dirac (0, 0)))) = 1 := by
  have hrs := CutsProof.strictMono_times r hr
  let q : Ω → (Fin k → Plane) → ℝ≥0∞ :=
    fun _ z => ENNReal.ofReal (bridgeCutDensity r 0 0 z)
  have hq : Measurable[(cutSigma ξ r).prod inferInstance] (Function.uncurry q) :=
    (ENNReal.measurable_ofReal.comp (CutsProof.measurable_bridgeCutDensity r 0 0)).comp
      measurable_snd
  have hq_int : ∀ᵐ ω ∂P, ∫⁻ z, q ω z = 1 := by
    apply ae_of_all
    intro ω
    have hh := CutsProof.bridge_cut_integral_density r hrs 0 0 (fun _ _ => 1)
      (fun _ => measurable_const) (fun _ => 1) measurable_const
    simpa only [q, Finset.prod_const_one, one_mul, lintegral_one, measure_univ, mul_one] using hh.symm
  have hine := (cutsJoins_partIdentity η d v ⊤ hd hv le_top Ω P ξ hξ k hk r hr 0 0).2.1
    q hq hq_int univ MeasurableSet.univ
  simp only [univ_prod_univ, Measure.restrict_univ, measure_univ] at hine
  have hpos (z : Fin k → Plane) : ENNReal.ofReal (bridgeCutDensity r 0 0 z) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (CutsProof.bridgeCutDensity_pos r hrs 0 0 z)).ne'
  simpa only [q, ENNReal.div_self (hpos _) ENNReal.ofReal_ne_top, one_mul, CutsProof.activeTimes]
    using hine

/-- At a split with both pieces of length at least two, the excess over the two
heights at the sampled cut has upper tail at most `exp(-w)`. -/
theorem oneCutUpperTail (hd : 0 < d) (hv : 0 < v) (hξ : IsRegularWhiteNoise ⊤ ξ P)
    {s u : ℝ} (hu : 2 ≤ u) (hus : u + 2 ≤ s) (w : ℝ) :
    heightSampledLaw η d v P ξ s
      {p | w < twoEndedHeight η d v ξ 0 s 0 0 p.1 -
        (twoEndedHeight η d v ξ 0 u 0 (p.2 u) p.1 + twoEndedHeight η d v ξ u s (p.2 u) 0 p.1)} ≤
      ENNReal.ofReal (Real.exp (-w)) := by
  let r : Fin 3 → ℝ := ![0, u, s]
  have hr (j : Fin 2) : r j.castSucc + 2 ≤ r j.succ := by
    fin_cases j
    · change 0 + 2 ≤ u
      simpa only [zero_add] using hu
    · exact hus
  let Q := heightSampledLaw η d v P ξ s
  let G (p : Ω × Path) := twoEndedHeight η d v ξ (r 0) (r (Fin.last 2)) 0 0 p.1 -
    (∑ j : Fin 2, twoEndedHeight η d v ξ (r j.castSucc) (r j.succ)
      (p.2 (r j.castSucc)) (p.2 (r j.succ)) p.1)
  have hI : CutsProof.activeTimes (k := 1) r = Set.Icc 1 (s - 1) := by
    change Set.Icc (0 + 1) (s - 1) = _
    rw [zero_add]
  have hint : (∫⁻ p, ENNReal.ofReal (Real.exp (G p)) ∂Q) = 1 := by
    have hi := cutExcessMoment (η := η) hd hv hξ (k := 1) le_rfl r hr
    rw [hI] at hi
    exact hi
  have hG : Measurable G := measurableCutExcess (η := η) hd hv.le hξ.toIsWhiteNoise (k := 1) r hr
  let H (p : Ω × Path) := twoEndedHeight η d v ξ 0 s 0 0 p.1 -
    (twoEndedHeight η d v ξ 0 u 0 (p.2 u) p.1 + twoEndedHeight η d v ξ u s (p.2 u) 0 p.1)
  have hcut := CutsProof.ae_cutPositions (k := 1) r (CutsProof.strictMono_times (k := 1) r hr) 0 0
  have hends : ∀ᵐ X ∂bridge 0 s 0 0, X 0 = 0 ∧ X s = 0 := by
    filter_upwards [hcut] with X hX
    exact ⟨(hX 0).symm, (hX (Fin.last 2)).symm⟩
  have hevents : ∀ᵐ p ∂P.prod (bridge 0 s 0 0), p.2 0 = 0 ∧ p.2 s = 0 := by
    have hme (a : ℝ) : MeasurableSet {p : Ω × Path | p.2 a = 0} :=
      measurableSet_eq_fun ((ContinuousMap.measurable_eval a).comp measurable_snd) measurable_const
    exact (Measure.ae_prod_iff_ae_ae ((hme 0).inter (hme s))).2 (ae_of_all _ (fun _ => hends))
  have hGH : G =ᵐ[Q] H := by
    filter_upwards [((sampledAbsolutelyContinuous (η := η) (P := P) (ξ := ξ) s).ae_le hevents)]
      with p hp
    dsimp only [G, H]
    rw [Fin.sum_univ_two]
    change twoEndedHeight η d v ξ 0 s 0 0 p.1 -
      (twoEndedHeight η d v ξ 0 u (p.2 0) (p.2 u) p.1 +
        twoEndedHeight η d v ξ u s (p.2 u) (p.2 s) p.1) = _
    rw [hp.1, hp.2]
  have hmeas : Q {p | w < H p} = Q {p | w < G p} :=
    measure_congr (hGH.mono fun p hp => by simp only [mem_ofPred_eq, hp])
  change Q {p | w < H p} ≤ _
  rw [hmeas]
  have hwpos : ENNReal.ofReal (Real.exp w) ≠ 0 := (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
  calc
    _ ≤ Q {p | ENNReal.ofReal (Real.exp w) ≤ ENNReal.ofReal (Real.exp (G p))} :=
      measure_mono fun p hp => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hp.le)
    _ ≤ (∫⁻ p, ENNReal.ofReal (Real.exp (G p)) ∂Q) / ENNReal.ofReal (Real.exp w) :=
      meas_ge_le_lintegral_div (ENNReal.measurable_ofReal.comp
        (Real.continuous_exp.measurable.comp hG)).aemeasurable hwpos ENNReal.ofReal_ne_top
    _ = _ := by
      rw [hint, one_div, Real.exp_neg, ENNReal.ofReal_inv_of_pos (Real.exp_pos _)]

end KPZ.LongFlat
