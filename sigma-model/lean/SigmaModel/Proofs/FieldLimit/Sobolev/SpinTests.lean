module

public import SigmaModel.Statements.FieldLimit.PathRates
public import SigmaModel.Proofs.Field.Laws.SpinPaths
public import SigmaModel.Proofs.Field.Paths.CellTests
public import Mathlib.MeasureTheory.Function.Floor

/-! Actual spin cell paths and cancellation (L8280–L8287, L8297).
Uses the measurable spin readout from this repository's
`SigmaModel/Proofs/Field/Laws/SpinPaths.lean` and the single-profile projection
from `SigmaModel/Proofs/Field/Paths/CellVersions.lean`.
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace SigmaModel.FieldSobolev

open Bg Bg.DyadicNegativeSobolev FieldPaths

private theorem measurable_spinAt {n R : ℕ} (r : ℝ) (q : Config (Site R R) n) :
    Measurable fun x : E2 => (q (rescaledSite R r x) : Amb n) := by
  have hf (i : Fin 2) : Measurable fun x : E2 => ((⌊r * x i⌋ : ℤ) : ZMod R) :=
    (measurable_of_countable fun k : ℤ => (k : ZMod R)).comp
      (Int.measurable_floor.comp (by fun_prop))
  exact measurable_subtype_coe.comp ((measurable_of_countable q).comp ((hf 0).prodMk (hf 1)))

theorem integrable_rescaled_test {n R : ℕ} (β r B : ℝ)
    (q : ℝ≥0 → Config (Site R R) n) (t : ℝ) {f : E2 → ℝ} (hf : Integrable f) :
    Integrable fun x => f x • rescaledField β r B q t x := by
  let c := √(β / mobilityScale n β B)
  refine (hf.abs.mul_const |c|).mono
    (hf.1.smul ((measurable_spinAt r (q _)).const_smul c).aestronglyMeasurable) ?_
  exact ae_of_all _ fun x => by simp [rescaledField, c, norm_smul]

theorem integrable_anchored_test {n R : ℕ} (β r B : ℝ) (h : E2 → ℝ)
    (q : ℝ≥0 → Config (Site R R) n) (t : ℝ) {f : E2 → ℝ} (hf : Integrable f) :
    Integrable fun x => f x • anchoredField β r B h q t x := by
  have he (x : E2) : f x • anchoredField β r B h q t x =
      f x • rescaledField β r B q t x - f x • anchor β r B h q := by
    rw [anchoredField, smul_sub]
  exact ((integrable_rescaled_test β r B q t hf).sub
    (hf.smul_const (anchor β r B h q))).congr (ae_of_all _ fun x => (he x).symm)

theorem anchored_sub {n R : ℕ} {β r B : ℝ} {h f : E2 → ℝ}
    (hf : Integrable f) (q : ℝ≥0 → Config (Site R R) n) (s t : ℝ) :
    fieldAnchoredValue β r B h f q t - fieldAnchoredValue β r B h f q s =
      fieldSpinValue β r B f (q (t * pointTime β r).toNNReal) -
      fieldSpinValue β r B f (q (s * pointTime β r).toNNReal) := by
  have he (u : ℝ) : fieldAnchoredValue β r B h f q u =
      fieldSpinValue β r B f (q (u * pointTime β r).toNNReal) -
      ∫ y, f y • anchor β r B h q := by
    unfold fieldAnchoredValue anchoredField fieldSpinValue
    simp_rw [smul_sub]
    rw [integral_sub (integrable_rescaled_test β r B q u hf) (hf.smul_const _)]
    congr 1
    simp only [rescaledField, pointTime, mul_div_assoc]
  rw [he t, he s]
  abel

/-- Every integrable test of the anchored spin field is a measurable continuous path. -/
theorem spin_test_path {n R : ℕ} [NeZero R] {β r B T : ℝ} {h : E2 → ℝ}
    (hh : IsAnchorWeight h) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {q : ℝ≥0 → Ω → Config (Site R R) n} (hq : IsLangevin β R P q)
    {f : E2 → ℝ} (hf : Integrable f) :
    ∃ Y : Ω → C(Icc 0 T, Amb n), AEMeasurable Y P ∧
      ∀ o t, Y o t = fieldAnchoredValue β r B h f (fun u => q u o) t := by
  obtain ⟨X, hX, he⟩ := (FieldSpinPaths.proof n R β r B h hh T Ω P q hq).2
    1 (fun _ => f) (fun _ => hf)
  let Q : C(EuclideanSpace ℝ (Fin 1 × Fin n), Amb n) :=
    ⟨fun v => WithLp.toLp 2 (fun i => v (0, i)), (PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun i => (EuclideanSpace.proj (0, i)).continuous)⟩
  refine ⟨fun o => Q.comp (X o), Q.continuous_postcomp.measurable.comp_aemeasurable hX.aemeasurable,
    fun o t => ?_⟩
  apply PiLp.ext
  exact he o t 0

theorem anchored_cell_split {n R : ℕ} {β r B T : ℝ} {h : E2 → ℝ}
    {a : E2} {L : ℝ} (hL : 0 < L) {χ : E2 → ℝ}
    (hf : ∀ l i, Integrable (cellTest a L χ l i))
    (q : ℝ≥0 → Config (Site R R) n) (t : Icc 0 T) (l : ℕ) (i : CellIndex l) :
    fieldAnchoredValue β r B h (cellTest a L χ l i) q t =
      ∑ j ∈ Finset.univ.filter (fun j => cellParent j = i),
        (cellSide L (l + 1) ^ 2 / cellSide L l ^ 2) •
          fieldAnchoredValue β r B h (cellTest a L χ (l + 1) j) q t := by
  classical
  unfold fieldAnchoredValue
  rw [cellTest_split a hL χ i]
  simp only [Finset.sum_apply, Pi.smul_apply, Finset.sum_smul, smul_eq_mul, mul_smul]
  rw [integral_finsetSum _]
  · simp only [integral_smul]
  · intro j _
    exact (integrable_anchored_test β r B h q t (hf _ j)).smul
      (cellSide L (l + 1) ^ 2 / cellSide L l ^ 2)

end SigmaModel.FieldSobolev
