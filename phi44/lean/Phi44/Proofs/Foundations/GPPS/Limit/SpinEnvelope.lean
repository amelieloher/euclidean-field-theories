module

public import Phi44.Proofs.Foundations.GPPS.Limit.FreeEnvelope
public import Phi44.Proofs.Foundations.GPPS.Limit.FreeShift

/-! # Local exponential envelopes and products of spin tests -/

open Filter MeasureTheory
open scoped ENNReal Topology

namespace Phi44.Proofs.GPPSLimit

@[expose] public noncomputable def spinSquares (V : Finset Site) (φ : Field) : ℝ :=
  ∑ y ∈ V, φ y ^ 2

public theorem spinSquares_nonneg (V : Finset Site) (φ : Field) : 0 ≤ spinSquares V φ :=
  Finset.sum_nonneg fun x _ => sq_nonneg (φ x)

public theorem spinSquares_mono {V W : Finset Site} (h : V ⊆ W) (φ : Field) :
    spinSquares V φ ≤ spinSquares W φ :=
  Finset.sum_le_sum_of_subset_of_nonneg h (fun x _ _ => sq_nonneg (φ x))

public theorem spinSquares_shift (V : Finset Site) (a : Site) (φ : Field) :
    spinSquares V (shiftField a φ) = spinSquares (translateSites V a) φ := by
  simp only [spinSquares, translateSites, Finset.sum_map]
  rfl

public theorem abs_spin_le_envelope {V : Finset Site} {x : Site} (hx : x ∈ V) (φ : Field) :
    |φ x| ≤ Real.exp (spinSquares V φ) := by
  have H := Finset.single_le_sum (f := fun y => φ y ^ 2) (fun y _ => sq_nonneg (φ y)) hx
  have h := Real.add_one_le_exp (spinSquares V φ)
  change φ x ^ 2 ≤ spinSquares V φ at H
  nlinarith only [H, h, sq_abs (φ x), sq_nonneg (|φ x| - 1 / 2)]

public theorem abs_spin_pair_le_squares {V : Finset Site} {x y : Site}
    (hx : x ∈ V) (hy : y ∈ V) (φ : Field) : |φ x * φ y| ≤ spinSquares V φ := by
  have h₁ : φ x ^ 2 ≤ spinSquares V φ :=
    Finset.single_le_sum (fun z _ => sq_nonneg (φ z)) hx
  have h₂ : φ y ^ 2 ≤ spinSquares V φ :=
    Finset.single_le_sum (fun z _ => sq_nonneg (φ z)) hy
  rw [abs_mul]
  nlinarith only [h₁, h₂, sq_abs (φ x), sq_abs (φ y), sq_nonneg (|φ x| - |φ y|)]

/-- A fixed exponential envelope for a measurable spin test. -/
@[expose] public def SpinEnvelope (V : Finset Site) (B C : ℝ) (f : Field → ℝ) : Prop :=
  0 ≤ B ∧ 0 ≤ C ∧ Measurable f ∧ ∀ φ, |f φ| ≤ B * Real.exp (C * spinSquares V φ)

namespace SpinEnvelope

public theorem shift {V : Finset Site} {B C : ℝ} {f : Field → ℝ}
    (hf : SpinEnvelope V B C f) (a : Site) :
    SpinEnvelope (translateSites V a) B C (f ∘ shiftField a) := by
  refine ⟨hf.1, hf.2.1, hf.2.2.1.comp (by unfold shiftField; fun_prop), fun φ => ?_⟩
  simpa only [Function.comp_apply, spinSquares_shift] using hf.2.2.2 (shiftField a φ)

public theorem mul {V W : Finset Site} {B C b c : ℝ} {f h : Field → ℝ}
    (hf : SpinEnvelope V B C f) (hh : SpinEnvelope W b c h) :
    SpinEnvelope (V ∪ W) (B * b) (C + c) (fun φ => f φ * h φ) := by
  classical
  refine ⟨mul_nonneg hf.1 hh.1, add_nonneg hf.2.1 hh.2.1, hf.2.2.1.mul hh.2.2.1, fun φ => ?_⟩
  rw [abs_mul, add_mul, Real.exp_add, mul_mul_mul_comm B b]
  apply mul_le_mul _ _ (abs_nonneg _) (mul_nonneg hf.1 (Real.exp_nonneg _))
  · exact (hf.2.2.2 φ).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (spinSquares_mono Finset.subset_union_left φ) hf.2.1)) hf.1)
  · exact (hh.2.2.2 φ).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (spinSquares_mono Finset.subset_union_right φ) hh.2.1)) hh.1)

public theorem integral_bound (hm : GibbsMoments.Stmt) (hf : FreeStateExists.Stmt)
    {g : ℝ} (hg : 0 < g) (lam C : ℝ) (d : ℕ) :
    ∃ Z : ℝ, 0 ≤ Z ∧ ∀ (V : Finset Site), V.card ≤ d → ∀ {B f},
      SpinEnvelope V B C f →
      Integrable f (freeState g lam) ∧ |∫ φ, f φ ∂freeState g lam| ≤ B * Z := by
  obtain ⟨Z, hZ, H⟩ := free_integrable_exp_squares hm hf hg lam C d
  refine ⟨Z, hZ, fun V hV {B f} h => ?_⟩
  obtain ⟨hi, hI⟩ := H V hV
  have i := (hi.const_mul B).mono' h.2.2.1.aestronglyMeasurable
    (ae_of_all _ fun φ => by simpa only [Real.norm_eq_abs, spinSquares] using h.2.2.2 φ)
  refine ⟨i, ?_⟩
  have H' := integral_mono i.abs (hi.const_mul B) (fun φ => h.2.2.2 φ)
  rw [integral_const_mul] at H'
  exact (by simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm f :
    |∫ φ, f φ ∂freeState g lam| ≤ ∫ φ, |f φ| ∂freeState g lam).trans
      (H'.trans (mul_le_mul_of_nonneg_left hI h.1))

public theorem integrable (hm : GibbsMoments.Stmt) (hh : FreeStateExists.Stmt)
    {g : ℝ} (hg : 0 < g) (lam : ℝ)
    {V : Finset Site} {B C : ℝ} {f : Field → ℝ} (hf : SpinEnvelope V B C f) :
    Integrable f (freeState g lam) :=
  free_integrable_of_exp_squares hm hh hg lam V hf.2.2.1 hf.2.2.2

end SpinEnvelope
end Phi44.Proofs.GPPSLimit
