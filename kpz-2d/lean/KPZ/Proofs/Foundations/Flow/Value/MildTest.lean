module

public import KPZ.Defs.PathFunctionals
import KPZ.Proofs.Foundations.FeynmanKac.Measurability
import KPZ.Proofs.Foundations.FeynmanKac.PiSplit
import KPZ.Proofs.Foundations.FeynmanKac.Shift
import KPZ.Proofs.Foundations.Measurability.Bridge
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Mild tests on paths

The terminal test and the time integral of the source give the corresponding
interpolation test for the free transfer in Section 5.1.
-/

public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal unitInterval

namespace KPZ.Foundations.Value

variable {n : ℕ}

@[expose] def evalPositions (t : ℝ) (X : Fin n → Path) : Fin n → Plane :=
  fun i => X i t

@[expose] def mildPathTest (T : ℝ) (gT : (Fin n → Plane) → ℝ)
    (b : ℝ → (Fin n → Plane) → ℝ) (t : ℝ) (X : Fin n → Path) : ℝ :=
  gT (evalPositions T X) + ∫ r in t..T, b r (evalPositions r X)

theorem measurable_evalPositions (t : ℝ) :
    Measurable (evalPositions t : (Fin n → Path) → (Fin n → Plane)) :=
  Measurable.of_eval fun i => (ContinuousMap.measurable_eval t).comp (measurable_pi_apply i)

theorem measurable_evalPositions_joint :
    Measurable (fun p : ℝ × (Fin n → Path) => evalPositions p.1 p.2) := by
  apply Measurable.of_eval
  intro i
  have he : Measurable (fun p : Path × ℝ => p.1 p.2) := continuous_eval.measurable
  exact he.comp (f := fun p : ℝ × (Fin n → Path) => (p.2 i, p.1))
    (((measurable_pi_apply i).comp measurable_snd).prodMk measurable_fst)

theorem mildPathTest_admissible {T : ℝ} (hT : 0 ≤ T) {gT : (Fin n → Plane) → ℝ}
    (hgT : Measurable gT) {b : ℝ → (Fin n → Plane) → ℝ}
    (hb : Measurable (Function.uncurry b)) {C : ℝ}
    (hBound : ∀ t ∈ Icc 0 T, ∀ X, |gT X| ≤ C ∧ |b t X| ≤ C) :
    Measurable (Function.uncurry (mildPathTest T gT b)) ∧
    Measurable (fun p : ℝ × (Fin n → Path) => b p.1 (evalPositions p.1 p.2)) ∧
    (∃ L : ℝ, ∀ t ∈ Icc 0 T, ∀ X,
      |mildPathTest T gT b t X| ≤ L ∧ |b t (evalPositions t X)| ≤ L) ∧
    ∀ t ∈ Icc 0 T, ∀ X, mildPathTest T gT b t X =
      mildPathTest T gT b T X + ∫ r in t..T, b r (evalPositions r X) := by
  have hB : Measurable (fun p : ℝ × (Fin n → Path) => b p.1 (evalPositions p.1 p.2)) :=
    hb.comp (measurable_fst.prodMk measurable_evalPositions_joint)
  let L (p : (ℝ × (Fin n → Path)) × ℝ) : ℝ × (Fin n → Path) := (p.2, p.1.2)
  have hL : Measurable L := measurable_snd.prodMk measurable_fst.snd
  have hI : Measurable (fun p : ℝ × (Fin n → Path) =>
      ∫ r in p.1..T, b r (evalPositions r p.2)) :=
    FeynmanKac.measurable_intervalIntegral (hB.comp hL) measurable_fst measurable_const
  have hG := hgT.comp ((measurable_evalPositions T).comp
    (measurable_snd : Measurable (Prod.snd : ℝ × (Fin n → Path) → (Fin n → Path))))
  have hC : 0 ≤ C := (abs_nonneg _).trans ((hBound T ⟨hT, le_rfl⟩ 0).1)
  refine ⟨hG.add hI, hB, ⟨C + C * T, ?_⟩, ?_⟩
  · intro t ht X
    have hInt : |∫ r in t..T, b r (evalPositions r X)| ≤ C * T := by
      have h := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := t) (b := T) (C := C) (f := fun r => b r (evalPositions r X)) (by
        intro r hr
        rw [uIoc_of_le ht.2] at hr
        simpa only [Real.norm_eq_abs] using (hBound r ⟨ht.1.trans hr.1.le, hr.2⟩ _).2)
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht.2)] at h
      exact h.trans (mul_le_mul_of_nonneg_left (sub_le_self T ht.1) hC)
    exact ⟨(abs_add_le ..).trans (add_le_add (hBound t ht _).1 hInt),
      (hBound t ht _).2.trans (le_add_of_nonneg_right (mul_nonneg hC hT))⟩
  · intro t _ X
    simp only [mildPathTest, intervalIntegral.integral_same, add_zero]

open FeynmanKac

private theorem lintegral_bridge_start (t S : ℝ) (z y : Fin n → Plane)
    {f : (Fin n → Plane) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ X, f (evalPositions t X) ∂(Measure.pi fun i => bridge t S (z i) (y i)) = f z := by
  rw [lintegral_pi_bridge t S z y (F := fun X => f (evalPositions t X))
    (hf.comp (measurable_evalPositions t))]
  calc
    _ = ∫⁻ _b : Fin n → C(unitInterval, Plane), f z ∂Measure.pi (fun _ => stdBridge) := by
      apply lintegral_congr_ae
      filter_upwards [ae_pi_zero n] with b hb
      exact congrArg f (funext fun i => bridgePath_start t S (z i) (y i) (b i) (hb i))
    _ = _ := by simp

theorem suffix_average_bridge {t r S : ℝ} (ht : 0 < t) (htr : t ≤ r) (hrS : r < S)
    (x y : Fin n → Plane) {K : (Fin n → Path) → ℝ≥0∞} (hK : Measurable K)
    (hClamp : ∀ X, K (fun i => Path.clamp 0 t (X i)) = K X)
    {f : (Fin n → Plane) → ℝ≥0∞} (hf : Measurable f) :
    let Q := fun z : Fin n → Plane =>
      ∫⁻ X, f (evalPositions r X) ∂(Measure.pi fun i => bridge t S (z i) (y i))
    ∫⁻ X, K X * f (evalPositions r X) ∂(Measure.pi fun i => bridge 0 S (x i) (y i)) =
      ∫⁻ X, K X * Q (evalPositions t X) ∂(Measure.pi fun i => bridge 0 S (x i) (y i)) := by
  let Q := fun z : Fin n → Plane =>
    ∫⁻ X, f (evalPositions r X) ∂(Measure.pi fun i => bridge t S (z i) (y i))
  have hQ : Measurable Q := by
    let B (p : (Fin n → Plane) × (Fin n → C(unitInterval, Plane))) : Fin n → Path :=
      fun i => bridgePath t S (p.1 i) (y i) (p.2 i)
    have hB : Measurable B := Measurable.of_eval fun i =>
      (Measurability.measurable_bridgePath t S).comp
        (f := fun p : (Fin n → Plane) × (Fin n → C(unitInterval, Plane)) =>
          ((p.1 i, y i), p.2 i))
        ((((measurable_pi_apply i).comp measurable_fst).prodMk measurable_const).prodMk
          ((measurable_pi_apply i).comp measurable_snd))
    have hF := (hf.comp (measurable_evalPositions r)).comp hB
    have hEq : Q = fun z => ∫⁻ b, f (evalPositions r (B (z, b)))
        ∂(Measure.pi fun _ : Fin n => stdBridge) := by
      funext z
      exact lintegral_pi_bridge t S z y (F := fun X => f (evalPositions r X))
        (hf.comp (measurable_evalPositions r))
    rw [hEq]
    exact hF.lintegral_prod_right'
  have hsplit₁ := piSplit ht (htr.trans_lt hrS) x y hK (hf.comp (measurable_evalPositions r))
  have hsplit₂ := piSplit ht (htr.trans_lt hrS) x y hK (hQ.comp (measurable_evalPositions t))
  have hEval (s : ℝ) (hs : s ∈ Icc t S) (X : Fin n → Path) :
      evalPositions s (fun i => Path.clamp t S (X i)) = evalPositions s X :=
    funext fun i => clamp_apply_of_mem (X i) hs.1 hs.2
  simp only [Function.comp_apply, hClamp, hEval r ⟨htr, hrS.le⟩] at hsplit₁
  simp only [Function.comp_apply, hClamp, hEval t ⟨le_rfl, (htr.trans_lt hrS).le⟩] at hsplit₂
  dsimp only
  rw [hsplit₁, hsplit₂]
  simp_rw [lintegral_bridge_start t S _ y hQ]
  rfl

end KPZ.Foundations.Value
