module

public import SigmaModel.Proofs.Bg.Paths.Completion.Conditional

/-!
# Martingale orthogonality for GaussCompletion

The discrete squared-norm isometry corresponding to L8230–L8233.
-/

public section

open Filter MeasureTheory
open scoped ENNReal

namespace SigmaModel.Bg.GaussCompletion

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
variable {m : MeasurableSpace Ω} {d : ℕ}

private lemma integral_inner_zero (hm : m ≤ mΩ) {Y Z : Ω → Amb d}
    (hY : @Measurable Ω (Amb d) m _ Y) (hY₂ : MemLp Y 2 P) (hZ₂ : MemLp Z 2 P)
    (hZ : ∀ i, condExp m P (fun o => Z o i) =ᵐ[P] 0) :
    Integrable (fun o => inner ℝ (Y o) (Z o)) P ∧
      (∫ o, inner ℝ (Y o) (Z o) ∂P) = 0 := by
  have hint i : Integrable (fun o => Y o i * Z o i) P :=
    (coordinate_memLp hY₂ i).integrable_mul (coordinate_memLp hZ₂ i)
  have hi i : (∫ o, Y o i * Z o i ∂P) = 0 := by
    have h := condExp_mul_of_stronglyMeasurable_left (m := m)
      (measurable_amb_coord hY i).stronglyMeasurable (hint i)
      ((coordinate_memLp hZ₂ i).integrable (by norm_num))
    rw [← integral_condExp hm]
    have heq : condExp m P (fun o => Y o i * Z o i) =ᵐ[P] 0 := by
      filter_upwards [h, hZ i] with o ho hc
      change condExp m P ((fun w => Y w i) * (fun w => Z w i)) o = 0
      rw [ho, Pi.mul_apply, hc, Pi.zero_apply, mul_zero]
    exact (integral_congr_ae heq).trans (integral_zero Ω ℝ)
  have heq (o : Ω) : inner ℝ (Y o) (Z o) = ∑ i, Y o i * Z o i := by
    simp [PiLp.inner_apply, mul_comm]
  simp_rw [heq]
  refine ⟨integrable_finsetSum _ fun i _ => hint i, ?_⟩
  rw [integral_finsetSum _ fun i _ => hint i]
  simp [hi]

lemma integral_norm_sum_sq (F : Filtration ℕ mΩ) {N : ℕ} (Y : Fin N → Ω → Amb d)
    (hY : ∀ k, @Measurable Ω (Amb d) (F (k.val + 1)) _ (Y k) ∧ MemLp (Y k) 2 P)
    (hZ : ∀ k i, condExp (F k.val) P (fun o => Y k o i) =ᵐ[P] 0) :
    (∫ o, ‖∑ k, Y k o‖ ^ 2 ∂P) = ∑ k, ∫ o, ‖Y k o‖ ^ 2 ∂P := by
  induction N with
  | zero => simp
  | succ N ih =>
    let S (o : Ω) := ∑ k : Fin N, Y k.castSucc o
    let Z := Y (Fin.last N)
    have hS : @Measurable Ω (Amb d) (F N) _ S :=
      Finset.measurable_fun_sum _ fun k _ =>
        (hY k.castSucc).1.mono (F.mono (Nat.succ_le_of_lt k.isLt)) le_rfl
    have hS₂ : MemLp S 2 P := by
      have h := memLp_finsetSum (s := (Finset.univ : Finset (Fin N)))
        (f := fun k => Y k.castSucc) (fun k _ => (hY k.castSucc).2)
      exact h
    have hZ₂ : MemLp Z 2 P := (hY (Fin.last N)).2
    obtain ⟨hint, hzero⟩ := integral_inner_zero (F.le N) hS hS₂ hZ₂ (hZ (Fin.last N))
    have hSInt : Integrable (fun o => ‖S o‖ ^ 2) P := hS₂.integrable_norm_pow' (p := 2)
    have hZInt : Integrable (fun o => ‖Z o‖ ^ 2) P := hZ₂.integrable_norm_pow' (p := 2)
    have hI : Integrable (fun o => ‖S o‖ ^ 2 + 2 * inner ℝ (S o) (Z o)) P :=
      hSInt.add (hint.const_mul 2)
    simp only [Fin.sum_univ_castSucc]
    change (∫ o, ‖S o + Z o‖ ^ 2 ∂P) = _
    simp_rw [norm_add_sq_real]
    rw [integral_add hI hZInt, integral_add hSInt (hint.const_mul 2),
      integral_const_mul, hzero, mul_zero, add_zero]
    have hEq := ih (fun k => Y k.castSucc) (fun k => hY k.castSucc) (fun k => hZ k.castSucc)
    rw [show (∫ o, ‖S o‖ ^ 2 ∂P) = _ from hEq]

end SigmaModel.Bg.GaussCompletion
