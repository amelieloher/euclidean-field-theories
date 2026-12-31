module

public import Phi44Eps.Proofs.S9.Transfer.Path
public import Phi44Eps.Proofs.S9.Transfer.PathProcess
import Phi44Eps.Proofs.S9.Transfer.DriftMeasurable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# The path for each of the laws

For each of the one or two laws of a system the values of the path at the points of the law, multiplied by the factor of the source, are a path on `ℤ³` with all the properties that the formula e.src.transfer needs (`exists_transferPath`).
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.Transfer

open PathPosed MeanIto

variable {X I : Type} [Fintype I] {B : BackwardSystem X} {a b : ℝ} {D : LawData X I}

/-- The nearest length in `[a,b]`. -/
@[expose] noncomputable def clampLength (a b r : ℝ) : ℝ := max a (min b r)

theorem clampLength_eq {r : ℝ} (hr : r ∈ Icc a b) : clampLength a b r = r := by rw [clampLength, min_eq_right hr.2, max_eq_right hr.1]

theorem clampLength_mem (hab : a ≤ b) (r : ℝ) : clampLength a b r ∈ Icc a b := ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩

theorem continuous_clampLength (a b : ℝ) : Continuous (clampLength a b) := by unfold clampLength; fun_prop

theorem IsLawSystem.exists_transferPath (H : IsLawSystem B a b D) {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {M M' : Ω → ℝ → X → ℝ} {A : Ω → ℝ} (hN : B.IsNoise a b M P) (hM : IsVersion B a b P M M' A) {l : ℕ} {h : X → ℝ}
    (hh : Grows (posWeight B) h) {q : Fin l → X → ℝ} (hq : ∀ n, ∃ S : ℝ, 0 ≤ S ∧ ∀ j x, |q j x| ≤ S * decayWeight B n x) {U : Ω → ℝ → X → ℝ} {V : Fin l → Ω → ℝ → X → ℝ} (hP : IsProcess B a b (noiseFiltration hM) M' h q U V) (i : I) :
    ∃ E : ℝ, TransferPath P a b (D.Q i) (PathPosed.lawSource D.ρ D.κ i h) (fun j => PathPosed.lawSource D.ρ D.κ i (q j)) (noiseFiltration hM) (fun r ω => PathPosed.lawSource D.ρ D.κ i (M' ω r)) (fun r ω => PathPosed.lawSource D.ρ D.κ i (U ω r))
      (fun r ω => PathPosed.lawSource D.ρ D.κ i (B.drift (clampLength a b r) (U ω (clampLength a b r)))) (fun j r ω => PathPosed.lawSource D.ρ D.κ i (V j ω r))
      (fun j r ω => PathPosed.lawSource D.ρ D.κ i (B.response (clampLength a b r) (U ω (clampLength a b r)) (V j ω (clampLength a b r)))) fun _ ω => E * A ω := by
  have hab := H.le
  have hπ := clampLength_mem hab
  have hUr (ω : Ω) : Regular (posWeight B) a b (U ω) := ⟨(hP.path ω).growth, (hP.path ω).continuousOn⟩
  have hVr (j : Fin l) (ω : Ω) : Regular (posWeight B) a b (V j ω) := ⟨(hP.tangent j ω).growth, (hP.tangent j ω).continuousOn⟩
  have hmem {t : ℝ} (ht : t ∈ Icc 0 (b - a)) : b - t ∈ Icc a b := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  -- joint measurability
  have joint {F : Ω → ℝ → X → ℝ} (h1 : ∀ ω, Regular (posWeight B) a b (F ω)) (h2 : ∀ r ∈ Icc a b, ∀ x, Measurable fun ω => F ω r x) (x : X) : Measurable fun p : ℝ × Ω => F p.2 (clampLength a b p.1) x :=
    measurable_uncurry_of_continuous_of_measurable (u := fun r ω => F ω (clampLength a b r) x) (fun ω => ((h1 ω).continuousOn x).comp_continuous (continuous_clampLength a b) hπ) fun r => h2 _ (hπ r) x
  have mU := joint hUr fun r hr x => (hP.measurable_path (b - a) r hr (by linarith [hr.1]) x).mono ((noiseFiltration hM).le _) le_rfl
  have mV (j : Fin l) := joint (hVr j) fun r hr x => (hP.measurable_tangent j (b - a) r hr (by linarith [hr.1]) x).mono ((noiseFiltration hM).le _) le_rfl
  have mu : Measurable fun p : ℝ × Ω => clampLength a b p.1 := (continuous_clampLength a b).measurable.comp measurable_fst
  have mβ := H.measurable_drift (S := ℝ × Ω) mu (fun p => hπ _) mU fun p => (hUr p.2).grows (hπ _)
  have mρ (j : Fin l) := H.measurable_response (S := ℝ × Ω) mu (fun p => hπ _) mU (fun p => (hUr p.2).grows (hπ _)) (mV j)
  -- the bounds
  obtain ⟨Sh, hSh⟩ := hh
  obtain ⟨Cp, hCp, hp⟩ := H.exists_path_le
  obtain ⟨Cd, hCd, hd⟩ := H.exists_drift_le
  have he := H.scale_pos i
  have hA (ω : Ω) : 0 < A ω := one_pos.trans_le (hM.one_le ω)
  have bU (ω : Ω) : ∀ r ∈ Icc a b, ∀ x, |U ω r x| ≤ Cp * ((|Sh| + 1) * A ω) * posWeight B x := by
    refine hp (M' ω) (U ω) h _ (by have := hA ω; positivity) (fun r hr x => ?_) (hP.path ω)
    have hw := posWeight_pos B x
    have h1 : |h x| ≤ |Sh| * A ω * posWeight B x := (hSh x).trans (mul_le_mul_of_nonneg_right ((le_abs_self Sh).trans (le_mul_of_one_le_right (abs_nonneg _) (hM.one_le ω))) hw.le)
    have h2 := hM.bound ω r hr x
    calc _ ≤ |Sh| * A ω * posWeight B x + A ω * posWeight B x := (abs_add_le _ _).trans (add_le_add h1 h2)
      _ = _ := by ring
  have bβ (ω : Ω) (r : ℝ) (hr : r ∈ Icc a b) := hd r hr (U ω r) (Cp * ((|Sh| + 1) * A ω)) (by have := hA ω; positivity) (bU ω r hr)
  have hw (y : Site) : posWeight B (D.ρ (i, y)) ≤ (1 + D.e i) * siteWeight y := by
    rw [posWeight, H.pos_norm, siteWeight]
    have h1 : 0 ≤ siteNorm y := norm_nonneg _
    nlinarith
  have hsw (y : Site) : 0 < siteWeight y := siteWeight_pos y
  let E : ℝ := 1 + |D.κ i| * (Cp * (|Sh| + 1)) * (1 + D.e i)
  have hE0 : 0 ≤ |D.κ i| * (Cp * (|Sh| + 1)) * (1 + D.e i) := by positivity
  have hE : 1 ≤ E := le_add_of_nonneg_right hE0
  have hEA (ω : Ω) : 1 ≤ E * A ω := one_le_mul_of_one_le_of_one_le hE (hM.one_le ω)
  have hint {F : ℝ → ℝ} (hF : Measurable F) {K : ℝ} (hK : ∀ r ∈ Icc a b, |F r| ≤ K) : IntervalIntegrable F volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    exact Measure.integrableOn_of_bounded (M := K) (by simp) hF.aestronglyMeasurable ((ae_restrict_iff' measurableSet_Icc).2 (.of_forall hK))
  -- the equations
  have heq {F : ℝ → X → ℝ} (r : ℝ) (hr : r ∈ Icc a b) (x : Site) : D.κ i * ∫ u in r..b, F u (D.ρ (i, x)) / u = ∫ u in r..b, PathPosed.lawSource D.ρ D.κ i (F (clampLength a b u)) x / u := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le hr.2] at hu
    dsimp only [PathPosed.lawSource]
    rw [clampLength_eq ⟨hr.1.trans hu.1, hu.2⟩, mul_div_assoc]
  refine ⟨E, ?_, fun t ht x => ?_, fun t ht x => ?_, fun j t ht x => ?_, fun j t ht x => ?_, fun x => (mβ _).const_mul _, fun j x => (mρ j _).const_mul _, .of_forall fun ω x => ?_, .of_forall fun ω j x => ?_, .of_forall fun ω r hr x => ?_,
    .of_forall fun ω j r hr x => ?_, fun _ ω => hEA ω, fun _ _ => hM.measurable_amplitude.const_mul _, fun p => ?_, fun r hr ω y => ?_, ?_, fun n => ?_⟩
  · intro ι _ s c
    have h1 := isAdditiveNoise hN hM H.kernel_cont (fun x => D.ρ (i, s x)) fun x => c x * D.κ i
    have e1 : (fun t x y => c x * c y * (D.Q i (b - t) (s x - s y) / (b - t))) = fun t x y => c x * D.κ i * (c y * D.κ i) * (B.kernel (b - t) (D.ρ (i, s x)) (D.ρ (i, s y)) / (b - t)) := by
      funext t x y
      rw [← H.kernel i]
      ring
    have e2 : (fun t ω x => c x * PathPosed.lawSource D.ρ D.κ i (M' ω (b - t)) (s x)) = fun t ω x => c x * D.κ i * M' ω (b - t) (D.ρ (i, s x)) := by
      funext t ω x
      exact (mul_assoc _ _ _).symm
    rw [e2]
    exact (congrArg (fun S => IsAdditiveNoise (noiseFiltration hM) S (b - a) (fun t ω x => c x * D.κ i * M' ω (b - t) (D.ρ (i, s x))) P) e1).mpr h1
  · exact (hP.measurable_path t _ (hmem ht) le_rfl _).const_mul _
  · simp only [clampLength_eq (hmem ht)]
    exact (@IsLawSystem.measurable_drift _ _ _ _ _ _ _ H Ω (noiseFiltration hM t) (fun _ => b - t) measurable_const (fun _ => hmem ht) (fun ω => U ω (b - t)) (hP.measurable_path t _ (hmem ht) le_rfl) (fun ω => (hUr ω).grows (hmem ht)) _).const_mul _
  · exact (hP.measurable_tangent j t _ (hmem ht) le_rfl _).const_mul _
  · simp only [clampLength_eq (hmem ht)]
    exact (@IsLawSystem.measurable_response _ _ _ _ _ _ _ H Ω (noiseFiltration hM t) (fun _ => b - t) measurable_const (fun _ => hmem ht) (fun ω => U ω (b - t)) (hP.measurable_path t _ (hmem ht) le_rfl) (fun ω => (hUr ω).grows (hmem ht))
      (fun ω => V j ω (b - t)) (hP.measurable_tangent j t _ (hmem ht) le_rfl) _).const_mul _
  · refine hint (((mβ _).comp measurable_prodMk_right).const_mul _) (K := |D.κ i| * (Cd * (Cp * ((|Sh| + 1) * A ω)) * posWeight B (D.ρ (i, x)))) fun r hr => ?_
    rw [PathPosed.lawSource, abs_mul]
    exact mul_le_mul_of_nonneg_left (bβ ω _ (hπ r) _) (abs_nonneg _)
  · obtain ⟨S, hS, hqS⟩ := hq 0
    obtain ⟨C, hC, hdec⟩ := H.exists_decay 0 hS
    refine hint (((mρ j _).comp measurable_prodMk_right).const_mul _) (K := |D.κ i| * (C * decayWeight B 0 (D.ρ (i, x)))) fun r hr => ?_
    rw [PathPosed.lawSource, abs_mul]
    exact mul_le_mul_of_nonneg_left (hdec _ (hUr ω) _ (hqS j) _ (hP.tangent j ω) _ (hπ r) _).2 (abs_nonneg _)
  · rw [← heq (F := fun u => B.drift u (U ω u)) r hr x]
    dsimp only [PathPosed.lawSource]
    rw [(hP.path ω).eq r hr]
    ring
  · rw [← heq (F := fun u => B.response u (U ω u) (V j ω u)) r hr x]
    dsimp only [PathPosed.lawSource]
    rw [(hP.tangent j ω).eq r hr]
    ring
  · have h1 : Integrable (fun ω => ‖E * A ω‖ ^ p) P := by
      refine ((hM.moments p).const_mul (E ^ p)).congr (.of_forall fun ω => ?_)
      dsimp only
      rw [Real.norm_of_nonneg (one_pos.trans_le (hEA ω)).le, mul_pow]
    exact ⟨_, fun _ _ => ⟨h1, le_rfl⟩⟩
  · dsimp only [PathPosed.lawSource]
    rw [abs_mul]
    have h1 := bU ω r hr (D.ρ (i, y))
    have hA' := hA ω
    have hs := hsw y
    calc _ ≤ |D.κ i| * (Cp * ((|Sh| + 1) * A ω) * ((1 + D.e i) * siteWeight y)) := mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left (hw y) (by positivity))) (abs_nonneg _)
      _ = |D.κ i| * (Cp * (|Sh| + 1)) * (1 + D.e i) * (A ω * siteWeight y) := by ring
      _ ≤ E * (A ω * siteWeight y) := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity)
      _ = _ := by ring
  · refine ⟨|D.κ i| * (Cd * (Cp * (|Sh| + 1))) * (1 + D.e i), by positivity, fun r hr ω y => ?_⟩
    rw [clampLength_eq hr]
    dsimp only [PathPosed.lawSource]
    rw [abs_mul]
    have h1 := bβ ω r hr (D.ρ (i, y))
    have hA' := hA ω
    have hs := hsw y
    have hEA' : A ω ≤ E * A ω := le_mul_of_one_le_left hA'.le hE
    calc _ ≤ |D.κ i| * (Cd * (Cp * ((|Sh| + 1) * A ω)) * ((1 + D.e i) * siteWeight y)) := mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left (hw y) (by positivity))) (abs_nonneg _)
      _ = |D.κ i| * (Cd * (Cp * (|Sh| + 1))) * (1 + D.e i) * A ω * siteWeight y := by ring
      _ ≤ _ := by gcongr
  · obtain ⟨S, hS, hqS⟩ := hq n
    obtain ⟨C, hC, hdec⟩ := H.exists_decay n hS
    have hm0 : 0 < min 1 (D.e i) := lt_min one_pos he
    have hdw (y : Site) : decayWeight B n (D.ρ (i, y)) ≤ (min 1 (D.e i) ^ n)⁻¹ * (siteWeight y ^ n)⁻¹ := by
      rw [decayWeight, ← mul_inv, ← mul_pow]
      refine inv_anti₀ (pow_pos (mul_pos hm0 (hsw y)) n) (pow_le_pow_left₀ (mul_pos hm0 (hsw y)).le ?_ n)
      rw [posWeight, H.pos_norm, siteWeight]
      have h1 : 0 ≤ siteNorm y := norm_nonneg _
      nlinarith [mul_le_mul_of_nonneg_right (min_le_right 1 (D.e i)) h1, min_le_left 1 (D.e i)]
    refine ⟨|D.κ i| * (C * (min 1 (D.e i) ^ n)⁻¹), by positivity, fun r hr ω j y => ?_⟩
    have h1 := hdec _ (hUr ω) _ (hqS j) _ (hP.tangent j ω) r hr (D.ρ (i, y))
    have h2 {f : ℝ} (hf : |f| ≤ C * decayWeight B n (D.ρ (i, y))) : |D.κ i * f| ≤ |D.κ i| * (C * (min 1 (D.e i) ^ n)⁻¹) * (siteWeight y ^ n)⁻¹ := by
      rw [abs_mul, mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hf.trans (mul_le_mul_of_nonneg_left (hdw y) hC)) (abs_nonneg _)
    rw [clampLength_eq hr]
    exact ⟨h2 h1.1, h2 h1.2⟩

end Phi44Eps.Proofs.Transfer
