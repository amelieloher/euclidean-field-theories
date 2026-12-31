module

public import SigmaModel.Statements.Field.Reverse
import SigmaModel.Proofs.Field.Reverse.Limit
import SigmaModel.Proofs.Field.Reverse.MomentNorm
import SigmaModel.Proofs.Model.Closable.Core
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# `FieldReverse.proof`

The short-time estimate L8087–L8091 follows from the real mesh moment estimates,
applied to each complex coordinate and bounded by the trace energy.
-/

public section

open MeasureTheory
open scoped NNReal ENNReal

namespace SigmaModel.FieldReverse

open Bg

noncomputable section

private theorem euclidean_le_sum {k : ℕ} (z : Fin k → ℂ) :
    ‖(WithLp.toLp 2 z : EuclideanSpace ℂ (Fin k))‖ ≤ ∑ i, ‖z i‖ := by
  have hz : (WithLp.toLp 2 z : EuclideanSpace ℂ (Fin k)) =
      ∑ i, PiLp.single 2 i (z i) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hz]
  simpa only [PiLp.norm_single] using
    norm_sum_le (Finset.univ : Finset (Fin k)) (fun i => PiLp.single 2 i (z i))

variable {R n k : ℕ} [NeZero R] {β : ℝ}
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

local notation "State" => Config (Site R R) n
local notation "π" => torusLaw β R R n

private theorem component_trace_bound (G : Fin k → LocalFun (Site R R) n)
    (τ : ℝ≥0) (m : ℕ) (i : Fin k) (A : ℂ →L[ℝ] ℝ) (hA : ∀ z, |A z| ≤ ‖z‖) :
    (τ : ℝ) ^ m * (∫ x : State, rotationEnergy (realAmbient A (G i)) (ambientConfig x) ^ m ∂π) ≤
      ∫ x : State, ((τ : ℝ) * ∑ j, ∑ y : Site R R, ‖(G j).grad x y‖ ^ 2) ^ m ∂π := by
  let a := fun x : State => rotationEnergy (realAmbient A (G i)) (ambientConfig x)
  let E := fun x : State => ∑ j, ∑ y : Site R R, ‖(G j).grad x y‖ ^ 2
  change (τ : ℝ) ^ m * (∫ x, a x ^ m ∂π) ≤ ∫ x, ((τ : ℝ) * E x) ^ m ∂π
  rw [← integral_const_mul]
  let test : C(State, ℝ) :=
    Bg.onSpins (rotationEnergy _) (rotationEnergy_smooth (realAmbient_smooth A (G i))).continuous
  have ha : Continuous a := test.continuous
  have hE : Continuous E := continuous_finsetSum _ fun j _ =>
    continuous_finsetSum _ fun y _ => (ModelClosable.continuous_grad (G j) y).norm.pow _
  have hi {f : State → ℝ} (hf : Continuous f) : Integrable f π :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  refine integral_mono (hi (continuous_const.mul (ha.pow _)))
    (hi ((continuous_const.mul hE).pow _)) ?_
  intro x
  dsimp only
  rw [mul_pow]
  have hax : 0 ≤ a x := by dsimp [a]; unfold rotationEnergy; positivity
  have hix : a x ≤ E x :=
    (realAmbient_energy_le A hA (G i) x).trans
      (Finset.single_le_sum (f := fun j => ∑ y : Site R R, ‖(G j).grad x y‖ ^ 2)
        (fun j _ => by positivity) (Finset.mem_univ i))
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hax hix _) (by positivity)

omit [IsProbabilityMeasure P] in
private theorem vector_norm_bound (m : ℕ) (hm : 1 ≤ m) (B d : ℝ) (hB : 0 < B)
    (z : Fin k → Ω → ℂ) (hz : ∀ i, Measurable (z i))
    (E : ℝ≥0∞)
    (hRe : ∀ i, eLpNorm (fun o => (z i o).re) ((2 * m : ℕ) : ℝ≥0∞) P ≤
      ENNReal.ofReal (B ^ (↑(2 * m : ℕ) : ℝ)⁻¹ * Real.sqrt d) * E)
    (hIm : ∀ i, eLpNorm (fun o => (z i o).im) ((2 * m : ℕ) : ℝ≥0∞) P ≤
      ENNReal.ofReal (B ^ (↑(2 * m : ℕ) : ℝ)⁻¹ * Real.sqrt d) * E) :
    eLpNorm (fun o => (WithLp.toLp 2 (fun i => z i o) : EuclideanSpace ℂ (Fin k)))
        ((2 * m : ℕ) : ℝ≥0∞) P ≤
      ENNReal.ofReal (((k : ℝ) * 2 + 1) * B ^ (↑(2 * m : ℕ) : ℝ)⁻¹ * Real.sqrt d) * E := by
  let p : ℝ≥0∞ := (2 * m : ℕ)
  let c : ℝ := B ^ (↑(2 * m : ℕ) : ℝ)⁻¹ * Real.sqrt d
  let w : Fin k × Bool → Ω → ℝ := fun (i, b) o =>
    if b then |(z i o).im| else |(z i o).re|
  have hp : 1 ≤ p := by dsimp [p]; exact_mod_cast (show 1 ≤ 2 * m by omega)
  have hw (j : Fin k × Bool) : eLpNorm (w j) p P ≤ ENNReal.ofReal c * E := by
    obtain ⟨i, b⟩ := j
    cases b
    · exact (eLpNorm_norm _ (Complex.measurable_re.comp (hz i)).aestronglyMeasurable).trans_le
        (hRe i)
    · exact (eLpNorm_norm _ (Complex.measurable_im.comp (hz i)).aestronglyMeasurable).trans_le
        (hIm i)
  have hzm : Measurable (fun o => (WithLp.toLp 2 (fun i => z i o) : EuclideanSpace ℂ (Fin k))) :=
    (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr hz)
  calc
    _ ≤ eLpNorm (∑ j, w j) p P := eLpNorm_mono_real hzm.aestronglyMeasurable fun o => by
      refine (euclidean_le_sum (fun i => z i o)).trans ?_
      simp only [Finset.sum_apply, Fintype.sum_prod_type, Fintype.sum_bool, w]
      exact Finset.sum_le_sum fun i _ =>
        (Complex.norm_le_abs_re_add_abs_im _).trans_eq (add_comm _ _)
    _ ≤ ∑ j, eLpNorm (w j) p P := eLpNorm_sum_le hp
    _ ≤ ∑ _ : Fin k × Bool, ENNReal.ofReal c * E := Finset.sum_le_sum fun j _ => hw j
    _ ≤ _ := by
      have hcard : (Fintype.card (Fin k × Bool) : ℝ) ≤ (k : ℝ) * 2 + 1 := by simp
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [← mul_assoc, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
      dsimp [c]
      rw [mul_assoc ((k : ℝ) * 2 + 1)]
      exact mul_le_mul_of_nonneg_right hcard (by positivity)

end

end SigmaModel.FieldReverse

namespace SigmaModel

open FieldReverse Bg in
theorem FieldReverse.proof : FieldReverse.Stmt := by
  intro n k m hn hm
  obtain ⟨B, hB, hscalar⟩ := scalar_moment m hm
  refine ⟨((k : ℝ) * 2 + 1) * B ^ (↑(2 * m : ℕ) : ℝ)⁻¹, by positivity, ?_⟩
  intro R _ hR β r hβ hr Ω _ P _ q hq G t d
  let τ := (r ^ 2 / β).toNNReal
  let s := t * τ
  let T := d * τ
  have ht : s + T = (t + d) * τ := by dsimp [s, T]; rw [add_mul]
  let z := fun (i : Fin k) o => (G i).val (q (s + T) o) - (G i).val (q s o)
  let a := fun x : Config (Site R R) n => (τ : ℝ) * ∑ i, ∑ y : Site R R, ‖(G i).grad x y‖ ^ 2
  have := isProbabilityMeasure_torusLaw (show 0 < n by omega) β R R
  have hc (i : Fin k) := ModelClosable.continuous_val (G i)
  have hz (i : Fin k) : Measurable (z i) :=
    ((hc i).measurable.comp (hq.measurable _)).sub ((hc i).measurable.comp (hq.measurable _))
  have ha : Continuous a := continuous_const.mul (continuous_finsetSum _ fun i _ =>
    continuous_finsetSum _ fun y _ => (ModelClosable.continuous_grad (G i) y).norm.pow _)
  have ha0 (x : Config (Site R R) n) : 0 ≤ a x := by dsimp [a]; positivity
  have hcomp (A : ℂ →L[ℝ] ℝ) (hA : ∀ z, |A z| ≤ ‖z‖) (i : Fin k) :
      eLpNorm (fun o => A (z i o)) ((2 * m : ℕ) : ℝ≥0∞) P ≤
        ENNReal.ofReal (B ^ (↑(2 * m : ℕ) : ℝ)⁻¹ * Real.sqrt d) *
          (eLpNorm a (m : ℝ≥0∞) (torusLaw β R R n)) ^ (1 / 2 : ℝ) := by
    have hAs := realAmbient_smooth A (G i)
    have hh := hscalar n R β hn hR hβ Ω P q hq (realAmbient A (G i)) hAs s T
    have he (x : Config (Site R R) n) : realAmbient A (G i) (ambientConfig x) = A ((G i).val x) :=
      rfl
    simp only [he, ← map_sub] at hh
    have hh' : (∫ o, (A (z i o)) ^ (2 * m) ∂P) ≤
        B * (d : ℝ) ^ m * (∫ x, a x ^ m ∂torusLaw β R R n) := by
      refine hh.trans ?_
      rw [show (T : ℝ) ^ m = (d : ℝ) ^ m * (τ : ℝ) ^ m from mul_pow _ _ _, ← mul_assoc,
        mul_assoc (B * (d : ℝ) ^ m)]
      exact mul_le_mul_of_nonneg_left (component_trace_bound G τ m i A hA) (by positivity)
    let f : C(Config (Site R R) n, ℂ) := ⟨(G i).val, hc i⟩
    have hf : MemLp (fun o => A (z i o)) ((2 * m : ℕ) : ℝ≥0∞) P :=
      MemLp.of_bound (A.continuous.measurable.comp (hz i)).aestronglyMeasurable (‖f‖ + ‖f‖)
        (.of_forall fun o => (hA _).trans ((norm_sub_le _ _).trans
          (add_le_add (f.norm_coe_le_norm _) (f.norm_coe_le_norm _))))
    exact norm_of_even_moment m hm hB.le d.2 hf
      (ha.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace a)) ha0 hh'
  have h := vector_norm_bound m hm B d hB z hz _
    (hcomp Complex.reCLM Complex.abs_re_le_norm) (hcomp Complex.imCLM Complex.abs_im_le_norm)
  simpa only [z, ht, s, a, τ, Nat.cast_mul, Nat.cast_ofNat] using h

end SigmaModel
