module

public import SigmaModel.Proofs.Field.Paths.LocalSteps
public import SigmaModel.Proofs.Field.Paths.ProfilePaths
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! Square and planar paths obtained from the finite cell paths (L8287–L8295). -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace SigmaModel.FieldPaths

open Bg Bg.DyadicNegativeSobolev

noncomputable def complexify (n : ℕ) : Amb n →L[ℝ] ComplexValues n :=
  LinearMap.toContinuousLinearMap
    { toFun := toC
      map_add' := by intro u v; ext i; simp [toC]
      map_smul' := by intro c v; ext i; simp [toC, Algebra.smul_def] }

theorem complexify_apply {n : ℕ} (u : Amb n) : complexify n u = toC u := by
  unfold complexify
  rfl

theorem norm_toC {n : ℕ} (u : Amb n) : ‖toC u‖ = ‖u‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  simp [toC]

noncomputable def complexPath {n : ℕ} {T : ℝ} (Y : C(Icc 0 T, Amb n)) :
    C(Icc 0 T, ComplexValues n) :=
  (⟨complexify n, (complexify n).continuous⟩ : C(Amb n, ComplexValues n)).comp Y

theorem complexPath_apply {n : ℕ} {T : ℝ} (Y : C(Icc 0 T, Amb n)) (t : Icc 0 T) :
    complexPath Y t = toC (Y t) := by
  unfold complexPath
  exact complexify_apply (Y t)

theorem complexPath_continuous {n : ℕ} {T : ℝ} :
    Continuous (complexPath : C(Icc 0 T, Amb n) → C(Icc 0 T, ComplexValues n)) :=
  (⟨complexify n, (complexify n).continuous⟩ : C(Amb n, ComplexValues n)).continuous_postcomp

theorem complexPath_norm {n : ℕ} {T : ℝ} (Y : C(Icc 0 T, Amb n)) : ‖complexPath Y‖ = ‖Y‖ := by
  apply le_antisymm
  · exact (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun t => by
      rw [complexPath_apply, norm_toC]
      exact Y.norm_coe_le_norm t
  · exact (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun t => by
      rw [← norm_toC (Y t), ← complexPath_apply]
      exact (complexPath Y).norm_coe_le_norm t

noncomputable def squarePath {n l : ℕ} {T : ℝ} (a : E2) {L : ℝ} (hL : 0 < L)
    (Y : CellIndex l → C(Icc 0 T, ComplexValues n)) :
    C(Icc 0 T, Lp (ComplexValues n) 2 (fourierSquareMeasure a L)) :=
  (⟨squareStepCLM a hL l, (squareStepCLM a hL l).continuous⟩ :
    C((CellIndex l → ComplexValues n), Lp (ComplexValues n) 2 (fourierSquareMeasure a L))).comp
    ⟨fun t i => Y i t,
    continuous_pi fun i => (Y i).continuous⟩

theorem squarePath_apply {n l : ℕ} {T : ℝ} (a : E2) {L : ℝ} (hL : 0 < L)
    (Y : CellIndex l → C(Icc 0 T, ComplexValues n)) (t : Icc 0 T) :
    squarePath a hL Y t = squareStepCLM a hL l (fun i => Y i t) := by
  unfold squarePath
  rfl

theorem aestronglyMeasurable_squarePath {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n l : ℕ} {T : ℝ} (a : E2) {L : ℝ} (hL : 0 < L)
    (Y : CellIndex l → Ω → C(Icc 0 T, ComplexValues n))
    (hY : ∀ i, AEStronglyMeasurable (Y i) P) :
    AEStronglyMeasurable (fun o => squarePath a hL (Y · o)) P := by
  classical
  let g (i : CellIndex l) : C(ComplexValues n, Lp (ComplexValues n) 2 (fourierSquareMeasure a L)) :=
    ⟨fun v => squareStepCLM a hL l (Pi.single i v), (squareStepCLM a hL l).continuous.comp
      (continuous_pi fun j => by
        by_cases hi : j = i
        · subst j
          simp only [Pi.single_eq_same]
          fun_prop
        · simpa only [Pi.single_eq_of_ne hi] using continuous_const)⟩
  have he (o : Ω) : squarePath a hL (Y · o) = ∑ i, (g i).comp (Y i o) := by
    apply ContinuousMap.ext
    intro t
    rw [squarePath_apply, ContinuousMap.sum_apply]
    change _ = ∑ i, squareStepCLM a hL l (Pi.single i (Y i o t))
    rw [← map_sum, Finset.univ_sum_single]
  have hfun : (fun o => squarePath a hL (Y · o)) =
      ∑ i, fun o => (g i).comp (Y i o) := funext fun o => (he o).trans
        (Finset.sum_apply o Finset.univ (fun i o => (g i).comp (Y i o))).symm
  rw [hfun]
  exact Finset.aestronglyMeasurable_sum _ fun i _ =>
    (g i).continuous_postcomp.comp_aestronglyMeasurable (hY i)

theorem squarePath_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n l : ℕ} {T : ℝ} (a : E2) {L : ℝ} (hL : 0 < L)
    (Y : CellIndex l → Ω → C(Icc 0 T, Amb n))
    (hY : ∀ i, AEMeasurable (Y i) P) {B : ℝ} (_hB : 0 ≤ B)
    (hb : ∀ i, eLpNorm (Y i) 2 P ≤ ENNReal.ofReal B) :
    eLpNorm (fun o => squarePath a hL (fun i => complexPath (Y i o))) 2 P ≤ ENNReal.ofReal B := by
  let X := fun i o => complexPath (Y i o)
  let Z := fun o => squarePath a hL (X · o)
  have hX (i : CellIndex l) : AEMeasurable (X i) P :=
    complexPath_continuous.measurable.comp_aemeasurable (hY i)
  have hZ : AEStronglyMeasurable Z P :=
    aestronglyMeasurable_squarePath a hL X fun i => (hX i).aestronglyMeasurable
  have h (i : CellIndex l) : (∫⁻ o, ‖X i o‖ₑ ^ 2 ∂P) ≤ ENNReal.ofReal B ^ 2 := by
    have he := moment_eq_eLpNorm_pow P (Y i) (by norm_num : (0 : ℝ) < 2)
      (hY i).aestronglyMeasurable
    simp only [ENNReal.ofReal_ofNat, ENNReal.rpow_ofNat] at he
    have hh (o : Ω) : ‖X i o‖ₑ = ‖Y i o‖ₑ := by
      change ‖complexPath (Y i o)‖ₑ = ‖Y i o‖ₑ
      rw [← ofReal_norm, ← ofReal_norm, complexPath_norm]
    simp only [hh, he]
    exact pow_le_pow_left' (hb i) 2
  have hB' := norm_step_path P hL X Z (fun i => (hX i).aestronglyMeasurable)
    (fun o t => (squarePath_apply a hL (X · o) t).trans (squareStepCLM_apply a hL l _))
    _ h
  have he := moment_eq_eLpNorm_pow P Z (by norm_num : (0 : ℝ) < 2) hZ
  simp only [ENNReal.rpow_ofNat, ENNReal.ofReal_ofNat] at he
  rw [he] at hB'
  exact (ENNReal.pow_le_pow_left_iff (by decide : 2 ≠ 0)).1 hB'

theorem path_norm_le_mul {T : ℝ} {H K : Type*} [NormedAddCommGroup H] [NormedAddCommGroup K]
    (X : C(Icc 0 T, H)) (Y : C(Icc 0 T, K)) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ t, ‖X t‖ ≤ c * ‖Y t‖) : ‖X‖ ≤ c * ‖Y‖ :=
  (ContinuousMap.norm_le X (by positivity)).2 fun t =>
    (h t).trans (mul_le_mul_of_nonneg_left (Y.norm_coe_le_norm t) hc)

end SigmaModel.FieldPaths
