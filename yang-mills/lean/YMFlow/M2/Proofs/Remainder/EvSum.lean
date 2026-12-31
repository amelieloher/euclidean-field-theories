module

public import YMFlow.M2.Statements.Contraction
public import YMFlow.M1.Defs.Derivs
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import YMFlow.Lib.Series.Series01

/-!
# (e.everyfield) for sums of families

The sum of (e.everyfield) for a family indexed by `α ⊕ β` (or by `Fin n × T`) is the sum of those of the
blocks; so (e.everyfield) holds for the union with the sum of the constants. A family of terms which do
not depend on the field satisfies it trivially.
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace YMFlow.M2.Proofs.Remainder

open YMFlow

variable {N : ℕ}

open Classical in
theorem everyFieldSumFam_eq {ι : Type} (r : ι → Field ℤ (Lie N) → ℝ) (A : Field ℤ (Lie N))
    (e : Link ℤ) (R : ℝ) (j : ℕ) :
    M2.everyFieldSumFam r A e R j = ∑' i, (if (M2.DependsOnLink (r i) e ∧
      ∃ f, M2.DependsOnLink (r i) f ∧ R ≤ (ldist e f : ℝ)) then
        ∑' es : Fin j → Link ℤ, dirDerivSup (r i) A (Fin.cons e es : Fin (j + 1) → Link ℤ)
      else 0) := by
  unfold M2.everyFieldSumFam
  exact Lib.Series.tsum_subtype_ite _
    (fun i => ∑' es : Fin j → Link ℤ, dirDerivSup (r i) A (Fin.cons e es : Fin (j + 1) → Link ℤ))

theorem everyFieldSumFam_sum {α β : Type} (r : α ⊕ β → Field ℤ (Lie N) → ℝ) (A : Field ℤ (Lie N))
    (e : Link ℤ) (R : ℝ) (j : ℕ) :
    M2.everyFieldSumFam r A e R j = M2.everyFieldSumFam (fun a => r (Sum.inl a)) A e R j +
      M2.everyFieldSumFam (fun b => r (Sum.inr b)) A e R j := by
  rw [everyFieldSumFam_eq, everyFieldSumFam_eq, everyFieldSumFam_eq]
  exact ENNReal.summable.tsum_sum ENNReal.summable

theorem everyFieldSumFam_prod {n : ℕ} {T : Type} (r : Fin n × T → Field ℤ (Lie N) → ℝ)
    (A : Field ℤ (Lie N)) (e : Link ℤ) (R : ℝ) (j : ℕ) :
    M2.everyFieldSumFam r A e R j = ∑ k, M2.everyFieldSumFam (fun t => r (k, t)) A e R j := by
  simp only [everyFieldSumFam_eq]
  rw [ENNReal.tsum_prod', tsum_fintype]

theorem everyFieldSumFam_const {ι : Type} (r : ι → Field ℤ (Lie N) → ℝ)
    (hr : ∀ i A A', r i A = r i A') (A : Field ℤ (Lie N)) (e : Link ℤ) (R : ℝ) (j : ℕ) :
    M2.everyFieldSumFam r A e R j = 0 := by
  rw [everyFieldSumFam_eq]
  refine (tsum_congr fun i => ?_).trans tsum_zero
  rw [if_neg]
  rintro ⟨⟨A1, A2, _, h⟩, _⟩
  exact h (hr i A1 A2)

theorem smoothSlices_const (f : Field ℤ (Lie N) → ℝ) (hf : ∀ A A', f A = f A') :
    SmoothSlices 6 f := by
  intro k A es Xs
  have : (fun t : Fin k → ℝ => f (A + ∑ i, t i • atLink (es i) (Xs i))) = fun _ => f A :=
    funext fun _ => hf _ _
  rw [this]
  exact contDiff_const

theorem everyFieldFam_const {ι : Type} (c C β : ℝ)
    (r : ι → Field ℤ (Lie N) → ℝ) (hr : ∀ i A A', r i A = r i A') : M2.EveryFieldFam c C β r :=
  ⟨fun i => smoothSlices_const (r i) (hr i), fun A e R _ j _ => by
    rw [everyFieldSumFam_const r hr]
    exact bot_le⟩

theorem rpow_mono_le {β C C' : ℝ} (hβ : 1 ≤ β) (hC : 0 ≤ C) (hCC : C ≤ C') :
    C * β ^ C ≤ C' * β ^ C' := by
  have hβ0 : 0 < β := by linarith
  exact mul_le_mul hCC (Real.rpow_le_rpow_of_exponent_le hβ hCC) (by positivity) (hC.trans hCC)

theorem exp_rate_le {c c' R ℓ : ℝ} (hcc : c' ≤ c) (hR : 0 ≤ R) (hℓ : 0 ≤ ℓ) :
    Real.exp (-(c * R) / (1 + ℓ)) ≤ Real.exp (-(c' * R) / (1 + ℓ)) := by
  apply Real.exp_le_exp.2
  apply div_le_div_of_nonneg_right _ (by linarith)
  nlinarith

theorem everyFieldFam_mono {ι : Type} {c C c' C' β : ℝ} {r : ι → Field ℤ (Lie N) → ℝ}
    (h : M2.EveryFieldFam c C β r) (hβ : 1 ≤ β) (hC : 0 ≤ C) (hCC : C ≤ C') (hcc : c' ≤ c) :
    M2.EveryFieldFam c' C' β r := by
  refine ⟨h.1, fun A e R hR j hj => (h.2 A e R hR j hj).trans (ENNReal.ofReal_le_ofReal ?_)⟩
  have hβ0 : 0 < β := by linarith
  have hC' : 0 ≤ C' := hC.trans hCC
  exact mul_le_mul (rpow_mono_le hβ hC hCC) (exp_rate_le hcc hR (sq_nonneg _))
    (Real.exp_pos _).le (by positivity)

theorem everyFieldFam_sum {α α' : Type} {c C1 C2 β : ℝ} {r : α ⊕ α' → Field ℤ (Lie N) → ℝ}
    (h1 : M2.EveryFieldFam c C1 β (fun a => r (Sum.inl a)))
    (h2 : M2.EveryFieldFam c C2 β (fun b => r (Sum.inr b))) (hβ : 1 ≤ β) (hC1 : 0 ≤ C1)
    (hC2 : 0 ≤ C2) : M2.EveryFieldFam c (C1 + C2) β r := by
  refine ⟨fun i => ?_, fun A e R hR j hj => ?_⟩
  · cases i with
    | inl a => exact h1.1 a
    | inr b => exact h2.1 b
  rw [everyFieldSumFam_sum]
  have hβ0 : 0 < β := by linarith
  set E := Real.exp (-(c * R) / (1 + Real.log β ^ 2))
  have hE : 0 ≤ E := (Real.exp_pos _).le
  refine (add_le_add (h1.2 A e R hR j hj) (h2.2 A e R hR j hj)).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have b1 : β ^ C1 ≤ β ^ (C1 + C2) := Real.rpow_le_rpow_of_exponent_le hβ (by linarith)
  have b2 : β ^ C2 ≤ β ^ (C1 + C2) := Real.rpow_le_rpow_of_exponent_le hβ (by linarith)
  calc C1 * β ^ C1 * E + C2 * β ^ C2 * E = (C1 * β ^ C1 + C2 * β ^ C2) * E := by ring
    _ ≤ (C1 * β ^ (C1 + C2) + C2 * β ^ (C1 + C2)) * E := by gcongr
    _ = (C1 + C2) * β ^ (C1 + C2) * E := by ring

theorem everyFieldFam_finSum {n : ℕ} {T : Type} {c β : ℝ} (C : Fin n → ℝ)
    {r : Fin n × T → Field ℤ (Lie N) → ℝ} (h : ∀ k, M2.EveryFieldFam c (C k) β (fun t => r (k, t)))
    (hβ : 1 ≤ β) (hC : ∀ k, 0 ≤ C k) : M2.EveryFieldFam c (∑ k, C k) β r := by
  refine ⟨fun i => (h i.1).1 i.2, fun A e R hR j hj => ?_⟩
  rw [everyFieldSumFam_prod]
  have hβ0 : 0 < β := by linarith
  set E := Real.exp (-(c * R) / (1 + Real.log β ^ 2))
  have hE : 0 ≤ E := (Real.exp_pos _).le
  set S := ∑ k, C k
  have hk : ∀ k, C k * β ^ C k * E ≤ C k * β ^ S * E := fun k => by
    have := hC k
    have : β ^ C k ≤ β ^ S := Real.rpow_le_rpow_of_exponent_le hβ
      (Finset.single_le_sum (fun k _ => hC k) (Finset.mem_univ k))
    gcongr
  calc ∑ k, M2.everyFieldSumFam (fun t => r (k, t)) A e R j
      ≤ ∑ k, ENNReal.ofReal (C k * β ^ S * E) :=
        Finset.sum_le_sum fun k _ => ((h k).2 A e R hR j hj).trans (ENNReal.ofReal_le_ofReal (hk k))
    _ = ENNReal.ofReal (∑ k, C k * β ^ S * E) :=
        (ENNReal.ofReal_sum_of_nonneg fun k _ => by have := hC k; positivity).symm
    _ = ENNReal.ofReal (S * β ^ S * E) := by
        rw [← Finset.sum_mul, ← Finset.sum_mul]

end YMFlow.M2.Proofs.Remainder
