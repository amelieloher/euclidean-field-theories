module

public import KPZ.Proofs.Foundations.Flow.Existence.Drift
public import KPZ.Statements.Foundations.Equation
import KPZ.Proofs.Foundations.Flow.Existence.Primitive
import KPZ.Proofs.Foundations.Flow.Existence.WeakIdentity
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The continuous version at positive times

Anchor the drift primitive at `s + 1` and add the noise primitive. The
fixed-pair equation identifies the resulting process at each positive time.
Tonelli then identifies its drift with the original drift almost everywhere
in time, giving the continuous version's equation simultaneously on all
positive-time intervals when written with the continuous noise primitive.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Interval Laplacian Topology

namespace KPZ.Foundations.FlowExistence

/-- A positive-time version with the pathwise integrated equation in terms of the noise primitive. -/
public structure PositiveSolution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (l : ℝ≥0∞) (s c : ℝ) (W F : ℝ → Ω → Height) where
  height : ℝ × Ω → Height
  measurable_height : Measurable height
  ae_eq : ∀ t, s < t → ∀ᵐ ω ∂P, height (t, ω) = F t ω
  smooth : ∀ p, ContDiff ℝ (⊤ : ℕ∞) (height p)
  periodic : ∀ p, IsPeriodic l (height p)
  jets_continuous : ∀ ω j, ContinuousOn
    (fun p : ℝ × Plane => iteratedFDeriv ℝ j (height (p.1, ω)) p.2) (Ioi s ×ˢ univ)
  equation : ∀ᵐ ω ∂P, ∀ r t, s < r → s < t → ∀ x,
    height (t, ω) x = height (r, ω) x + (∫ q in r..t, kpzDrift c (height (q, ω)) x) +
      (W t ω x - W r ω x)

private theorem measurable_interval_primitive {Ω : Type*} [MeasurableSpace Ω]
    {f : ℝ × Ω → ℝ} (hf : Measurable f) (a : ℝ) :
    Measurable (fun p : ℝ × Ω => ∫ q in a..p.1, f (q, p.2)) := by
  let g (p : (ℝ × Ω) × ℝ) := f (p.2, p.1.2)
  have hg : Measurable g := hf.comp (measurable_snd.prodMk measurable_fst.snd)
  let A : Set ((ℝ × Ω) × ℝ) := {p | a < p.2 ∧ p.2 ≤ p.1.1}
  let B : Set ((ℝ × Ω) × ℝ) := {p | p.1.1 < p.2 ∧ p.2 ≤ a}
  have hA : MeasurableSet A := (measurableSet_lt measurable_const measurable_snd).inter
    (measurableSet_le measurable_snd measurable_fst.fst)
  have hB : MeasurableSet B := (measurableSet_lt measurable_fst.fst measurable_snd).inter
    (measurableSet_le measurable_snd measurable_const)
  have h₁ := ((hg.indicator hA).stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  have h₂ := ((hg.indicator hB).stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  convert h₁.sub h₂ using 1
  funext p
  have heA (q : ℝ) : A.indicator g (p, q) = (Ioc a p.1).indicator (fun q => f (q, p.2)) q := by
    by_cases h : q ∈ Ioc a p.1 <;> simp [A, g, show (p, q) ∈ A ↔ q ∈ Ioc a p.1 from Iff.rfl, h]
  have heB (q : ℝ) : B.indicator g (p, q) = (Ioc p.1 a).indicator (fun q => f (q, p.2)) q := by
    by_cases h : q ∈ Ioc p.1 a <;> simp [B, g, show (p, q) ∈ B ↔ q ∈ Ioc p.1 a from Iff.rfl, h]
  dsimp only [Pi.sub_apply]
  simp_rw [heA, heB, integral_indicator measurableSet_Ioc]
  rfl

variable {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {ξ : NoiseSpace l → Ω → ℝ} {s : ℝ} {h : Ω → Height}

public theorem exists_positiveSolution (h1 : FlowWeak.Stmt) (h2 : FlowSmoothing.Stmt) (h3 : FlowBasic.Stmt)
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    (hξ : IsRegularWhiteNoise l ξ P) (hh : Measurable h)
    (hper : ∀ᵐ ω ∂P, IsPeriodic l (h ω))
    (hind : Indep (MeasurableSpace.comap h inferInstance) (noiseSigma ξ (Ici s ×ˢ univ)) P)
    (W : ℝ → Ω → Height) (hWm : ∀ t, Measurable (W t))
    (hW : ∀ r t, r ≤ t → ∀ᵐ ω ∂P, ∀ x, W t ω x - W r ω x = noiseField η d v ξ r t x ω)
    (hWr : ∀ᵐ ω ∂P, (∀ t, IsPeriodic l (W t ω)) ∧ (∀ t, ContDiff ℝ (⊤ : ℕ∞) (W t ω)) ∧
      ∀ j, Continuous (fun p : ℝ × Plane => iteratedFDeriv ℝ j (W p.1 ω) p.2)) :
    Nonempty (PositiveSolution P l s (pairPotential η d v 0) W (fun q ω => flow η d v ξ s q (h ω) ω)) := by
  classical
  obtain ⟨U⟩ := exists_interiorFlow (η := η) (s := s) h2 h3 hd hv hdl hlt hξ hh hper
  let c := pairPotential η d v 0
  let N (p : ℝ × Ω) : Height :=
    ⟨kpzDrift c (U.height p), (kpzDrift_smooth c (U.smooth p)).continuous⟩
  have hNs (p : ℝ × Ω) : ContDiff ℝ (⊤ : ℕ∞) (N p) := kpzDrift_smooth c (U.smooth p)
  have hNm : Measurable N := measurable_kpzDrift U.measurable_height U.smooth c
  have hNmp (j : ℕ) (x : Plane) (ω : Ω) : Measurable (fun q => iteratedFDeriv ℝ j (N (q, ω)) x) := by
    simp_rw [← spatialJet_apply j (hNs _) x]
    exact (ContinuousMap.measurable_eval x).comp
      ((measurable_spatialJet j).comp (hNm.comp (measurable_id.prodMk measurable_const)))
  let V (t : ℝ) (ω : Ω) (x : Plane) := ∫ q in s + 1..t, N (q, ω) x
  obtain ⟨a, b, hab, hcover⟩ := exists_interior_windows s
  have henv := ae_all_iff.2 (fun n =>
    ae_drift_envelopes h2 h3 hd hv hdl hlt hξ hper U (t := b n) (hab n).1 c)
  have hV : ∀ᵐ ω ∂P, (∀ t, s < t → ContDiff ℝ (⊤ : ℕ∞) (V t ω)) ∧
      (∀ j, ContinuousOn (fun p : ℝ × Plane => iteratedFDeriv ℝ j (V p.1 ω) p.2) (Ioi s ×ˢ univ)) ∧
      ∀ r t, s < r → s < t → ∀ x, (∫ q in r..t, N (q, ω) x) = V t ω x - V r ω x :=
    henv.mono fun ω hω => anchored_spatial_primitive (fun n => (hab n).2) hcover
      (fun q => hNs (q, ω)) (fun j x => hNmp j x ω) hω
  obtain ⟨E, hEsub, hEm, hEn⟩ := exists_measurable_superset_of_null (ae_iff.1 (hV.and hWr))
  let S := Eᶜ
  have hSm : MeasurableSet S := hEm.compl
  have hSa : ∀ᵐ ω ∂P, ω ∈ S := by
    rw [ae_iff]
    simpa only [S, mem_compl_iff, not_not, ofPred_mem_eq] using hEn
  have hgood {ω : Ω} (hω : ω ∈ S) :
      ((∀ t, s < t → ContDiff ℝ (⊤ : ℕ∞) (V t ω)) ∧
      (∀ j, ContinuousOn (fun p : ℝ × Plane => iteratedFDeriv ℝ j (V p.1 ω) p.2) (Ioi s ×ˢ univ)) ∧
      (∀ r t, s < r → s < t → ∀ x, (∫ q in r..t, N (q, ω) x) = V t ω x - V r ω x)) ∧
      ((∀ t, IsPeriodic l (W t ω)) ∧ (∀ t, ContDiff ℝ (⊤ : ℕ∞) (W t ω)) ∧
      ∀ j, Continuous (fun p : ℝ × Plane => iteratedFDeriv ℝ j (W p.1 ω) p.2)) :=
    not_not.mp fun hbad => hω (hEsub hbad)
  let Z (t : ℝ) (ω : Ω) (x : Plane) :=
    U.height (s + 1, ω) x + V t ω x + (W t ω x - W (s + 1) ω x)
  have hZs {t : ℝ} {ω : Ω} (ht : s < t) (hω : ω ∈ S) : ContDiff ℝ (⊤ : ℕ∞) (Z t ω) :=
    ((U.smooth _).add ((hgood hω).1.1 t ht)).add
      (((hgood hω).2.2.1 t).sub ((hgood hω).2.2.1 (s + 1)))
  let Y (p : ℝ × Ω) : Height := if hp : s < p.1 ∧ p.2 ∈ S then
    ⟨Z p.1 p.2, (hZs hp.1 hp.2).continuous⟩ else 0
  have hYe {t : ℝ} {ω : Ω} (ht : s < t) (hω : ω ∈ S) : ⇑(Y (t, ω)) = Z t ω := by
    simp only [Y, dite_eq_left (show s < t ∧ ω ∈ S from ⟨ht, hω⟩), ContinuousMap.coe_mk]
  have hYsm (p : ℝ × Ω) : ContDiff ℝ (⊤ : ℕ∞) (Y p) := by
    by_cases hp : s < p.1 ∧ p.2 ∈ S
    · simpa only [Y, dite_eq_left hp, ContinuousMap.coe_mk] using hZs hp.1 hp.2
    · rw [show Y p = 0 by simp only [Y, dite_eq_right hp] ]
      exact contDiff_const
  have hYc (ω : Ω) (j : ℕ) : ContinuousOn
      (fun p : ℝ × Plane => iteratedFDeriv ℝ j (Y (p.1, ω)) p.2) (Ioi s ×ˢ univ) := by
    by_cases hω : ω ∈ S
    · have hJ (G : Plane → ℝ) (hG : ContDiff ℝ (⊤ : ℕ∞) G) :
          Continuous (fun p : ℝ × Plane => iteratedFDeriv ℝ j G p.2) :=
        (hG.continuous_iteratedFDeriv (by simp)).comp continuous_snd
      have h := ((hJ _ (U.smooth (s + 1, ω))).continuousOn.add ((hgood hω).1.2.1 j)).add
        (((hgood hω).2.2.2 j).continuousOn.sub (hJ _ ((hgood hω).2.2.1 (s + 1))).continuousOn)
      refine h.congr fun p hp => ?_
      rw [hYe hp.1 hω]
      have hZform : Z p.1 ω = (⇑(U.height (s + 1, ω)) + V p.1 ω) +
          (⇑(W p.1 ω) - ⇑(W (s + 1) ω)) := rfl
      have hWs (q : ℝ) : ContDiff ℝ j (W q ω) := ((hgood hω).2.2.1 q).of_le (by simp)
      have hVs : ContDiff ℝ j (V p.1 ω) := ((hgood hω).1.1 p.1 hp.1).of_le (by simp)
      have hUs : ContDiff ℝ j (U.height (s + 1, ω)) := (U.smooth _).of_le (by simp)
      have hA : ContDiff ℝ j (⇑(U.height (s + 1, ω)) + V p.1 ω) := hUs.add hVs
      have hB : ContDiff ℝ j (⇑(W p.1 ω) - ⇑(W (s + 1) ω)) := (hWs _).sub (hWs _)
      rw [hZform, iteratedFDeriv_add hA hB, iteratedFDeriv_add hUs hVs,
        iteratedFDeriv_sub (hWs p.1) (hWs (s + 1))]
      rfl
    · refine (continuous_const (y := (0 : Jet j))).continuousOn.congr ?_
      intro p hp
      change iteratedFDeriv ℝ j (Y (p.1, ω)) p.2 = 0
      rw [show Y (p.1, ω) = 0 by simp [Y, hω] ]
      cases j with
      | zero => ext m; simp
      | succ j =>
        change iteratedFDeriv ℝ (j + 1) (fun _ : Plane => (0 : ℝ)) p.2 = 0
        rw [iteratedFDeriv_succ_const, Pi.zero_apply]
  have hYt (t : ℝ) : Measurable (fun ω => Y (t, ω)) := by
    apply ContinuousMap.measurable_iff_eval.2
    intro x
    have hVx := measurable_interval_primitive (f := fun q => N q x)
      ((ContinuousMap.measurable_eval x).comp hNm) (s + 1)
    have hm : Measurable (fun ω => Z t ω x) :=
      (((ContinuousMap.measurable_eval x).comp
        (U.measurable_height.comp (measurable_const.prodMk measurable_id))).add
        (hVx.comp (measurable_const.prodMk measurable_id))).add
        (((ContinuousMap.measurable_eval x).comp (hWm t)).sub
          ((ContinuousMap.measurable_eval x).comp (hWm (s + 1))))
    by_cases ht : s < t
    · have hme : Measurable (fun ω => if ω ∈ S then Z t ω x else 0) :=
        hm.ite hSm measurable_const
      convert hme using 1
      funext ω
      by_cases hω : ω ∈ S
      · rw [ite_eq_left hω, congrFun (hYe ht hω) x]
      · simp [Y, ht, hω]
    · have he (ω : Ω) : Y (t, ω) = 0 := by
        unfold Y
        rw [dite_eq_right (fun he => ht he.1)]
      simpa only [he, ContinuousMap.coe_zero, Pi.zero_apply] using
        (measurable_const : Measurable (fun _ : Ω => (0 : ℝ)))
  have hYm : Measurable Y := by
    have hc (ω : Ω) : Continuous (fun t : Ioi s => Y (t, ω)) := by
      apply ContinuousMap.continuous_of_continuous_uncurry
      have H := (hYc ω 0).comp_continuous (continuous_subtype_val.prodMap continuous_id)
        (fun p : Ioi s × Plane => ⟨p.1.2, mem_univ _⟩)
      refine ((continuous_eval_const (0 : Fin 0 → Plane)).comp H).congr ?_
      intro p
      change iteratedFDeriv ℝ 0 (Y (p.1, ω)) p.2 0 = Y (p.1, ω) p.2
      exact iteratedFDeriv_zero_apply _
    have hsub := measurable_uncurry_of_continuous_of_measurable hc
      (fun t => hYt t)
    let A : Set (ℝ × Ω) := Ioi s ×ˢ univ
    have hAm : MeasurableSet A := measurableSet_Ioi.prod MeasurableSet.univ
    refine measurable_of_restrict_of_restrict_compl hAm ?_ ?_
    · let f (p : A) : Ioi s := ⟨(p : ℝ × Ω).1, p.2.1⟩
      have hf : Measurable f := (measurable_fst.comp measurable_subtype_coe).subtype_mk
      exact hsub.comp (hf.prodMk (measurable_snd.comp measurable_subtype_coe))
    · have he (p : (Aᶜ : Set (ℝ × Ω))) : Y p = 0 := by
        have hn : ¬s < (p : ℝ × Ω).1 := fun ht => p.2 ⟨ht, mem_univ _⟩
        unfold Y
        rw [dite_eq_right (fun he => hn he.1)]
      change Measurable (fun p : (Aᶜ : Set (ℝ × Ω)) => Y p)
      simp only [he, measurable_const]
  have hYp (p : ℝ × Ω) : IsPeriodic l (Y p) := by
    by_cases hp : s < p.1 ∧ p.2 ∈ S
    · rw [hYe hp.1 hp.2]
      have hVp : IsPeriodic l (V p.1 p.2) := by
        intro a ha x
        simp_rw [V, N, ContinuousMap.coe_mk, kpzDrift_periodic c (U.periodic _) a ha]
      intro a ha x
      simp only [Z, U.periodic _ a ha, hVp a ha, (hgood hp.2).2.1 _ a ha]
    · simp only [Y, dite_eq_right hp, ContinuousMap.coe_zero]
      exact fun _ _ _ => rfl
  have hstep (r t : ℝ) (hr : s < r) (ht : r ≤ t) :=
    ae_integrated_interior h1 h2 h3 hd hv hdl hlt hξ hh hper hind U W hW
      (hWr.mono fun _ hw => hw.1) hr ht
  have hYu (t : ℝ) (ht : s < t) : ∀ᵐ ω ∂P, Y (t, ω) = U.height (t, ω) := by
    have h₀ : s < s + 1 := by linarith
    rcases le_total (s + 1) t with hle | hle
    · filter_upwards [hSa, hstep (s + 1) t h₀ hle] with ω hω hstepω
      apply ContinuousMap.ext
      intro x
      rw [congrFun (hYe ht hω) x]
      exact (hstepω x).symm
    · filter_upwards [hSa, hstep t (s + 1) ht hle] with ω hω hstepω
      apply ContinuousMap.ext
      intro x
      rw [congrFun (hYe ht hω) x]
      have hstepx := hstepω x
      rw [intervalIntegral.integral_symm (s + 1) t] at hstepx
      dsimp [Z, V, N] at *
      linarith only [hstepx]
  refine ⟨⟨Y, hYm, fun t ht => (hYu t ht).mp ((U.ae_eq t ht).mono fun _ he hu => hu.trans he), hYsm, hYp, hYc, ?_⟩⟩
  have htime (n : ℕ) :
      ∀ᵐ ω ∂P, ∀ᵐ q ∂(volume.restrict (Icc (a n) (b n))), Y (q, ω) = U.height (q, ω) := by
    apply (Measure.ae_ae_comm (μ := volume.restrict (Icc (a n) (b n))) (ν := P)
      (p := fun q ω => Y (q, ω) = U.height (q, ω))
      (measurableSet_eq_fun hYm U.measurable_height)).1
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with q hq
    exact hYu q ((hab n).1.trans_le hq.1)
  filter_upwards [hSa, ae_all_iff.2 htime] with ω hω htime r t hr ht x
  rw [congrFun (hYe ht hω) x, congrFun (hYe hr hω) x]
  have he : (∫ q in r..t, kpzDrift c (Y (q, ω)) x) = ∫ q in r..t, N (q, ω) x := by
    obtain ⟨n, hn⟩ := hcover (min r t) (max r t) (lt_min hr ht)
    apply intervalIntegral.integral_congr_ae_restrict
    have hset : Ι r t ⊆ Icc (a n) (b n) := by
      intro q hq
      have hq' := hn ⟨hq.1.le, hq.2⟩
      exact ⟨hq'.1.le, hq'.2.le⟩
    have hEq : ∀ᵐ q ∂(volume.restrict (Ι r t)), Y (q, ω) = U.height (q, ω) :=
      ae_mono (Measure.restrict_mono hset le_rfl) (htime n)
    exact hEq.mono fun q hq => by
      change kpzDrift c (Y (q, ω)) x = N (q, ω) x
      rw [hq]
      rfl
  rw [he, (hgood hω).1.2.2 r t hr ht x]
  dsimp only [Z]
  ring

end KPZ.Foundations.FlowExistence
