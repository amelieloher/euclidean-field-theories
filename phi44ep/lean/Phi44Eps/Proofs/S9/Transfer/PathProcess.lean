module

public import Phi44Eps.Proofs.S9.Transfer.AdditiveNoise
public import Phi44Eps.Proofs.S9.Transfer.TangentDecay
import Phi44Eps.Proofs.S9.BackwardPath.Measurable
import Phi44Eps.Proofs.S9.Transfer.DriftMeasurable
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Measure.Count

/-!
# The path as a process

For the version `M'` of the noise the path exists for every sample. At the length `r` it is a function of the noise at the lengths in `[r,b]` (`exists_process`), because it is the solution of the equation on `[r,b]`; so is the derivative `𝒥_r q`, which is a limit of
difference quotients.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.Transfer

open PathPosed

variable {X I : Type} [Fintype I] {B : BackwardSystem X} {a b : ℝ} {D : LawData X I}

/-- A function that is equal to a measurable one for the counting measure is measurable. -/
private theorem measurable_of_count {S : Type} [MeasurableSpace S] {f : S → ℝ} (hf : AEMeasurable f (Measure.count : Measure S)) : Measurable f := by
  have h2 : f = hf.mk f := funext (Measure.ae_count_iff.1 hf.ae_eq_mk)
  rw [h2]
  exact hf.measurable_mk

private theorem isLipschitz_restrict {Y : Type} {w : X → ℝ} {ρ : Y → X} {L : X → Y → ℝ≥0∞} {E : ℝ → (X → ℝ) → X → ℝ} (hE : IsLipschitz w ρ L a b E) {r : ℝ} (hr : r ∈ Icc a b) : IsLipschitz w ρ L r b E := by
  have hsub : Icc r b ⊆ Icc a b := Icc_subset_Icc_left hr.1
  refine ⟨fun u hu => hE.zero u (hsub hu), fun u hu => hE.lip u (hsub hu), fun U hU x => ?_⟩
  have hm (u : ℝ) (hu : u ∈ Icc a b) : max u r ∈ Icc r b := ⟨le_max_right _ _, max_le hu.2 hr.2⟩
  have h1 : Regular w a b fun u => U (max u r) := by
    obtain ⟨A, hA⟩ := hU.growth
    exact ⟨⟨A, fun u hu x => hA _ (hm u hu) x⟩, fun x => (hU.continuousOn x).comp (by fun_prop) hm⟩
  refine ((hE.meas _ h1 x).mono_measure (Measure.restrict_mono hsub le_rfl)).congr ((ae_restrict_iff' measurableSet_Icc).2 (.of_forall fun u hu => ?_))
  dsimp only
  rw [max_eq_left hu.1]

section
variable (H : IsLawSystem B a b D)
include H

theorem IsLawSystem.isPath_eq {M U : ℝ → X → ℝ} {h : X → ℝ} (hU : B.IsPath a b M h U) {r : ℝ} (hr : r ∈ Icc a b) (x : X) : U r x = (h x + M r x) + ∫ u in r..b, sumDrift D.ρ D.κ (fun u x j => D.q u x j / u) D.mean u (U u) x := by
  simp only [← H.drift_div]
  rw [hU.eq r hr x]
  ring

/-- The solution is a function of the noise on `[r,b]`. -/
private theorem measurable_path {S : Type} [MeasurableSpace S] {M U : S → ℝ → X → ℝ} {h : X → ℝ} (hh : Grows (posWeight B) h) (hM : ∀ s, Regular (posWeight B) a b (M s)) (hU : ∀ s, B.IsPath a b (M s) h (U s)) {r : ℝ} (hr : r ∈ Icc a b)
    (hm : ∀ v ∈ Icc r b, ∀ x, Measurable fun s => M s v x) (x : X) : Measurable fun s => U s r x := by
  obtain ⟨K, hL⟩ := H.data.exists_isMajorant D.κ
  have hE := isLipschitz_restrict (H.data.isLipschitz_drift D.κ) hr
  have hsub : Icc r b ⊆ Icc a b := Icc_subset_Icc_left hr.1
  have hreg {V : ℝ → X → ℝ} (hV : Regular (posWeight B) a b V) : Regular (posWeight B) r b V := by
    obtain ⟨A, hA⟩ := hV.growth
    exact ⟨⟨A, fun u hu => hA u (hsub hu)⟩, fun x => (hV.continuousOn x).mono hsub⟩
  refine measurable_of_count (BackPath.aemeasurable_solution hL hE hr.2 (m := fun s v x => h x + M s v x) (fun v hv x => ((hm v hv x).const_add _).aemeasurable) (.of_forall fun s => hreg ((Regular.const hh a b).add (hM s)))
    (.of_forall fun s => ⟨hreg ⟨(hU s).growth, (hU s).continuousOn⟩, fun v hv y => H.isPath_eq (hU s) (hsub hv) y⟩) ⟨le_rfl, hr.2⟩ x)

/-- The bound of the path by the initial value and the noise. -/
theorem IsLawSystem.exists_path_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ (M U : ℝ → X → ℝ) (h : X → ℝ) (A : ℝ), 0 ≤ A → (∀ r ∈ Icc a b, ∀ x, |h x + M r x| ≤ A * posWeight B x) → B.IsPath a b M h U → ∀ r ∈ Icc a b, ∀ x, |U r x| ≤ C * A * posWeight B x := by
  obtain ⟨K, hL⟩ := H.data.exists_isMajorant D.κ
  have hE := H.data.isLipschitz_drift D.κ
  have hK := hL.const
  refine ⟨2 * Real.exp (2 * K * (b - a)), by positivity, fun M U h A hA hM hU r hr x => ?_⟩
  have h2 := abs_sub_le_of_solutions hL hE ⟨hU.growth, hU.continuousOn⟩ (Regular.const (grows_zero (w := posWeight B)) a b) (fun r hr x => H.isPath_eq hU hr x) (m' := fun _ _ => 0) (fun r hr x => by
      rw [intervalIntegral.integral_congr (g := fun _ => 0) fun u hu => ?_]
      · simp
      · rw [uIcc_of_le hr.2] at hu
        exact hE.zero u ⟨hr.1.trans hu.1, hu.2⟩ x) hA (fun r hr x => by simpa using hM r hr x) r hr x
  rw [Pi.zero_apply, sub_zero] at h2
  have h3 : Real.exp (2 * K * (b - r)) ≤ Real.exp (2 * K * (b - a)) := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith [hr.1]) (by positivity))
  have hw := (hL.pos x).le
  calc _ ≤ _ := h2
    _ ≤ 2 * A * Real.exp (2 * K * (b - a)) * posWeight B x := by gcongr
    _ = _ := by ring

/-- The bound of the drift. -/
theorem IsLawSystem.exists_drift_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ Icc a b, ∀ (f : X → ℝ) (A : ℝ), 0 ≤ A → (∀ x, |f x| ≤ A * posWeight B x) → ∀ x, |B.drift u f x| ≤ C * A * posWeight B x := by
  obtain ⟨K, hL⟩ := H.data.exists_isMajorant D.κ
  have hE := H.data.isLipschitz_drift D.κ
  have hK := hL.const
  have hb := H.pos_start.le.trans H.le
  refine ⟨b * K, by positivity, fun u hu f A hA hf x => ?_⟩
  have h1 := hE.abs_le hL hu hA hf x
  have hu0 := H.pos hu
  have hw := (hL.pos x).le
  rw [← H.drift_div, abs_div, abs_of_pos hu0, div_le_iff₀ hu0] at h1
  calc _ ≤ _ := h1
    _ ≤ A * K * posWeight B x * b := mul_le_mul_of_nonneg_left hu.2 (by positivity)
    _ = _ := by ring

end

/-- The path and its derivatives in finitely many directions, as processes. -/
structure IsProcess (B : BackwardSystem X) (a b : ℝ) {Ω : Type} [m : MeasurableSpace Ω] (𝓕 : Filtration ℝ m) (M : Ω → ℝ → X → ℝ) {l : ℕ} (h : X → ℝ) (q : Fin l → X → ℝ) (U : Ω → ℝ → X → ℝ) (V : Fin l → Ω → ℝ → X → ℝ) : Prop where
  path : ∀ ω, B.IsPath a b (M ω) h (U ω)
  tangent : ∀ j ω, B.IsTangent a b (U ω) (q j) (V j ω)
  measurable_path : ∀ t, ∀ r ∈ Icc a b, b - t ≤ r → ∀ x, Measurable[𝓕 t] fun ω => U ω r x
  measurable_tangent : ∀ j t, ∀ r ∈ Icc a b, b - t ≤ r → ∀ x, Measurable[𝓕 t] fun ω => V j ω r x
  unique : ∀ ω U', B.IsPath a b (M ω) h U' → ∀ r ∈ Icc a b, U' r = U ω r
  unique_tangent : ∀ j ω V', B.IsTangent a b (U ω) (q j) V' → ∀ r ∈ Icc a b, V' r = V j ω r

theorem regular_tame {M : ℝ → X → ℝ} (hM : B.IsTame a b M) : Regular (posWeight B) a b M := by
  obtain ⟨m, h1, h2, A, h3⟩ := hM
  have e (r : ℝ) (z : Space) : coordDeriv Fin.elim0 (m r) z = m r z := by simp [coordDeriv]
  refine ⟨⟨A, fun r hr x => ?_⟩, fun x => ?_⟩
  · have h := h3 r hr 0 (by norm_num) Fin.elim0 (B.pos x)
    rw [e] at h
    rw [(h1 r hr).2 x]
    exact h
  · have h := h2 0 (by norm_num) Fin.elim0
    simp only [e] at h
    exact (h.comp (f := fun r : ℝ => (r, B.pos x)) (by fun_prop) fun r hr => ⟨hr, mem_univ _⟩).congr fun r hr => (h1 r hr).2 x

theorem IsLawSystem.exists_process (H : IsLawSystem B a b D) {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω} {M M' : Ω → ℝ → X → ℝ} {A : Ω → ℝ} (hM : IsVersion B a b P M M' A) {l : ℕ} {h : X → ℝ} (hh : Grows (posWeight B) h) {q : Fin l → X → ℝ}
    (hq : ∀ j, Grows (posWeight B) (q j)) : ∃ (U : Ω → ℝ → X → ℝ) (V : Fin l → Ω → ℝ → X → ℝ), IsProcess B a b (noiseFiltration hM) M' h q U V := by
  choose Φ hΦ using fun ω => H.wellPosed (M' ω) (hM.tame ω)
  have hadd (j : Fin l) (t : ℝ) : Grows (posWeight B) (h + t • q j) := by
    obtain ⟨A, hA⟩ := hh
    obtain ⟨A', hA'⟩ := hq j
    refine ⟨A + |t| * A', fun x => ?_⟩
    rw [add_mul, mul_assoc]
    refine (abs_add_le _ _).trans (add_le_add (hA x) ?_)
    rw [Pi.smul_apply, smul_eq_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (hA' x) (abs_nonneg t)
  choose V hV1 hV2 hV3 using fun (j : Fin l) ω => (hΦ ω h hh).2.2 (q j) (hq j)
  have hmeas {f : X → ℝ} (hf : Grows (posWeight B) f) (t r : ℝ) (hr : r ∈ Icc a b) (htr : b - t ≤ r) (x : X) : Measurable[noiseFiltration hM t] fun ω => Φ ω f r x :=
    @measurable_path _ _ _ _ _ _ _ H Ω (noiseFiltration hM t) M' (fun ω => Φ ω f) f hf (fun ω => regular_tame (hM.tame ω)) (fun ω => (hΦ ω f hf).1) r hr (fun v hv x => measurable_noise hM ⟨hr.1.trans hv.1, hv.2⟩ (htr.trans hv.1) x) x
  refine ⟨fun ω => Φ ω h, V, fun ω => (hΦ ω h hh).1, hV1, fun t r hr htr x => hmeas hh t r hr htr x, fun j t r hr htr x => ?_, fun ω => (hΦ ω h hh).2.1, hV2⟩
  have h1 : Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 1))) atTop (𝓝[≠] 0) := tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat, .of_forall fun n => (by positivity : (1 / ((n : ℝ) + 1)) ≠ 0)⟩
  refine @measurable_of_tendsto_metrizable _ _ (noiseFiltration hM t) _ _ _ _ (fun (n : ℕ) ω => (1 / ((n : ℝ) + 1))⁻¹ • (Φ ω (h + (0 + 1 / ((n : ℝ) + 1)) • q j) r x - Φ ω (h + (0 : ℝ) • q j) r x)) _ (fun n => ?_) (tendsto_pi_nhds.2 fun ω => ?_)
  · simp only [smul_eq_mul]
    exact Measurable.const_mul (Measurable.sub (hmeas (hadd j _) t r hr htr x) (hmeas (hadd j _) t r hr htr x)) _
  · exact (hasDerivAt_iff_tendsto_slope_zero.1 (hV3 j ω r hr x)).comp h1

end Phi44Eps.Proofs.Transfer
