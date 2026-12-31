module

public import YMFlow.M3.Proofs.Kernels.Asym
public import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# l.kernels, helper: signed permutations of the coordinates

The change of variables in `ext`, and the invariance of the classes and of the polynomials. Linear relations between
the functions `(2π)⁻⁴ext(ĝ_n)`, composed with signed permutations, pass to the corrected functions `Kf` (the
polynomials removed): uniqueness of the polynomials.
-/

@[expose] public section

noncomputable section

open Set Complex MeasureTheory Polynomial

open scoped ContDiff

namespace YMFlow.M3.Proofs.Kernels

/-- A signed permutation of the coordinates. -/
structure SgPerm where
  sg : Dir → ℝ
  pm : Equiv.Perm Dir
  hs : ∀ a, sg a = 1 ∨ sg a = -1

namespace SgPerm

variable (T : SgPerm)

lemma sq (a : Dir) : T.sg a * T.sg a = 1 := by rcases T.hs a with h | h <;> rw [h] <;> norm_num

lemma abs_sg (a : Dir) : |T.sg a| = 1 := by rcases T.hs a with h | h <;> rw [h] <;> norm_num

/-- The map `(Td)_a = s_a d_{π(a)}`. -/
def lin : (Dir → ℝ) ≃ₗᵢ[ℝ] (Dir → ℝ) where
  toFun d a := T.sg a * d (T.pm a)
  invFun d a := T.sg (T.pm.symm a) * d (T.pm.symm a)
  map_add' x y := by funext a; simp [mul_add]
  map_smul' c x := by funext a; simp; ring
  left_inv d := by funext a; simp [← mul_assoc, T.sq]
  right_inv d := by funext a; simp [← mul_assoc, T.sq]
  norm_map' d := by
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun a => ?_)
      ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun a => ?_)
    · show ‖T.sg a * d (T.pm a)‖ ≤ _
      rw [norm_mul, Real.norm_eq_abs, T.abs_sg, one_mul]
      exact norm_le_pi_norm d _
    · have h := norm_le_pi_norm (fun a => T.sg a * d (T.pm a)) (T.pm.symm a)
      rw [norm_mul, Real.norm_eq_abs, T.abs_sg, one_mul, Equiv.apply_symm_apply] at h
      exact h

lemma lin_apply (d : Dir → ℝ) (a : Dir) : T.lin d a = T.sg a * d (T.pm a) := rfl

lemma esq_lin (d : Dir → ℝ) : esq (T.lin d) = esq d := by
  unfold esq
  simp only [lin_apply, mul_pow]
  rw [← Equiv.sum_comp T.pm fun a => d a ^ 2]
  exact Finset.sum_congr rfl fun a _ => by rw [pow_two (T.sg a), T.sq, one_mul]

lemma kdot_lin (k d : Dir → ℝ) : M3.Extension.kdot (T.lin k) (T.lin d) = M3.Extension.kdot k d := by
  unfold M3.Extension.kdot
  simp only [lin_apply]
  rw [← Equiv.sum_comp T.pm fun a => k a * d a]
  exact Finset.sum_congr rfl fun a _ => by rw [mul_mul_mul_comm, T.sq, one_mul]

lemma measurePreserving : MeasurePreserving T.lin volume volume := by
  refine ⟨T.lin.continuous.measurable, ?_⟩
  have hH : (volume.map T.lin : Measure (Dir → ℝ)).IsAddHaarMeasure :=
    T.lin.toContinuousLinearEquiv.isAddHaarMeasure_map volume
  have hc := Measure.isAddLeftInvariant_eq_smul (volume.map T.lin : Measure (Dir → ℝ)) volume
  set c := Measure.addHaarScalarFactor (volume.map T.lin : Measure (Dir → ℝ)) volume
  have h2 : (volume.map T.lin : Measure (Dir → ℝ)) (Metric.closedBall 0 1) = volume (Metric.closedBall (0 : Dir → ℝ) 1) := by
    rw [Measure.map_apply T.lin.continuous.measurable measurableSet_closedBall]
    congr 1
    ext x
    simp
  rw [hc, Measure.smul_apply] at h2
  have hb0 : volume (Metric.closedBall (0 : Dir → ℝ) 1) ≠ 0 := (Metric.measure_closedBall_pos volume _ one_pos).ne'
  have hbt : volume (Metric.closedBall (0 : Dir → ℝ) 1) ≠ ⊤ := measure_closedBall_lt_top.ne
  have h3 : (c : ENNReal) = 1 := by
    have : (c : ENNReal) * volume (Metric.closedBall (0 : Dir → ℝ) 1) = 1 * volume (Metric.closedBall (0 : Dir → ℝ) 1) := by
      rw [one_mul]; exact h2
    exact (ENNReal.mul_left_inj hb0 hbt).mp this
  rw [hc, ENNReal.coe_eq_one.mp h3, one_smul]

/-- **Change of variables** in `ext`. -/
lemma ext_lin (χ : ℝ → ℝ) (n : ℕ) (σ : (Dir → ℝ) → ℂ) (d : Dir → ℝ) :
    ext χ n σ (T.lin d) = ext χ n (fun k => σ (T.lin k)) d := by
  unfold ext
  have h := T.measurePreserving.setIntegral_preimage_emb T.lin.toHomeomorph.measurableEmbedding
    (fun k => σ k * bk χ n k (T.lin d)) Box
  have hB : T.lin ⁻¹' Box = Box := by ext x; simp [mem_Box]
  rw [hB] at h
  rw [← h]
  refine setIntegral_congr_fun measurableSet_Box fun k _ => ?_
  simp only [bk_eq, T.kdot_lin, T.esq_lin]

end SgPerm

/-! ## Invariance of the classes -/

lemma IsPoly.comp_lin {h : (Dir → ℝ) → ℂ} (hh : IsPoly h) (T : SgPerm) : IsPoly fun d => h (T.lin d) := by
  obtain ⟨m, hm⟩ := hh
  refine ⟨m, fun a d => ?_⟩
  obtain ⟨P, hP, e⟩ := hm (T.pm.symm a) (T.lin d)
  refine ⟨P.comp (C ((T.sg (T.pm.symm a) : ℝ) : ℂ) * X), ?_, fun t => ?_⟩
  · refine (natDegree_comp_le).trans ?_
    calc P.natDegree * (C ((T.sg (T.pm.symm a) : ℝ) : ℂ) * X).natDegree ≤ m * 1 := by
          exact Nat.mul_le_mul hP ((natDegree_C_mul_le _ _).trans natDegree_X_le)
      _ = m := mul_one m
  · have e2 : T.lin (Function.update d a t) =
        Function.update (T.lin d) (T.pm.symm a) (T.sg (T.pm.symm a) * t) := by
      funext b
      rw [SgPerm.lin_apply]
      by_cases hb : b = T.pm.symm a
      · subst hb; simp
      · rw [Function.update_of_ne hb, SgPerm.lin_apply, Function.update_of_ne]
        intro h; exact hb (by rw [← h]; simp)
    beta_reduce
    rw [e2, e]
    simp [eval_comp]

lemma IsCl.comp_lin {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {s : ℝ} {m : ℕ} {f : (Dir → ℝ) → F}
    (hf : IsCl s m f) (T : SgPerm) : IsCl s m fun d => f (T.lin d) := by
  have hU : T.lin ⁻¹' Uo = Uo := by ext x; simp [Uo]
  refine ⟨hf.1.comp T.lin.contDiff.contDiffOn fun x hx => by rw [← hU] at hx; exact hx, fun q => ?_⟩
  obtain ⟨C, hC⟩ := hf.2 q
  refine ⟨C, fun x hx => ?_⟩
  have h := T.lin.norm_iteratedFDerivWithin_comp_right (𝕜 := ℝ) f uniqueDiffOn_Uo (x := x)
    (mem_Uo (by simpa using hx)) q
  rw [hU] at h
  show ‖iteratedFDerivWithin ℝ q (f ∘ T.lin) Uo x‖ ≤ _
  rw [h]
  have := hC (T.lin x) (by simpa using hx)
  simpa [wt, Lg] using this

end YMFlow.M3.Proofs.Kernels
