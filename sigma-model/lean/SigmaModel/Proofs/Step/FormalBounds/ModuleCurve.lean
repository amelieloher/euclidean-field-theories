module

public import SigmaModel.Proofs.Step.FormalBounds.ParameterCurve

/-!
# Finite vector-valued polynomial curves for the Wick map (L2050–L2056)
-/

public section

namespace SigmaModel.FormalBoundsEstimates

variable {V W : Type} [AddCommMonoid V] [Module ℝ V] [AddCommMonoid W] [Module ℝ W]

/-- Polynomial curves with coefficients in a real module. -/
@[expose] def ModuleCurve (D : ℕ) (f : ℝ → V) : Prop :=
  ∃ a : ℕ → V, ∀ t, f t = ∑ i ∈ Finset.range (D + 1), t ^ i • a i

theorem moduleCurve_const (v : V) : ModuleCurve 0 (fun _ => v) := by
  refine ⟨fun _ => v, ?_⟩
  intro t
  simp

theorem moduleCurve_mono {D E : ℕ} {f : ℝ → V} (hf : ModuleCurve D f) (h : D ≤ E) :
    ModuleCurve E f := by
  obtain ⟨a, ha⟩ := hf
  refine ⟨fun i => if i ≤ D then a i else 0, fun t => ?_⟩
  rw [ha]
  calc
    _ = ∑ i ∈ Finset.range (D + 1), t ^ i • (if i ≤ D then a i else 0) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [ite_eq_left (by simpa using hi)]
    _ = _ := Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ h)) (fun i _ hi => by
      rw [ite_eq_right (by simpa using hi), smul_zero])

theorem moduleCurve_add {D : ℕ} {f g : ℝ → V}
    (hf : ModuleCurve D f) (hg : ModuleCurve D g) : ModuleCurve D (fun t => f t + g t) := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  refine ⟨fun i => a i + b i, fun t => ?_⟩
  dsimp only
  rw [ha, hb, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => (smul_add _ _ _).symm

theorem moduleCurve_map {D : ℕ} {f : ℝ → V} (hf : ModuleCurve D f) (A : V →ₗ[ℝ] W) :
    ModuleCurve D (fun t => A (f t)) := by
  obtain ⟨a, ha⟩ := hf
  exact ⟨fun i => A (a i), fun t => by
    dsimp only
    rw [ha, map_sum]
    simp only [map_smul]⟩

theorem moduleCurve_scale {D : ℕ} {f : ℝ → V} (hf : ModuleCurve D f) (r : ℝ) :
    ModuleCurve D (fun t => r • f t) := by
  obtain ⟨a, ha⟩ := hf
  refine ⟨fun i => r • a i, fun t => ?_⟩
  dsimp only
  rw [ha, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _

theorem moduleCurve_parameter {D : ℕ} {f : ℝ → V} (hf : ModuleCurve D f) :
    ModuleCurve (D + 1) (fun t => t • f t) := by
  obtain ⟨a, ha⟩ := hf
  refine ⟨fun i => if i = 0 then 0 else a (i - 1), fun t => ?_⟩
  dsimp only
  rw [ha, Finset.smul_sum]
  conv_rhs => rw [Finset.sum_range_succ']
  simp only [ite_true, smul_zero, add_zero]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel, pow_succ', mul_smul]

theorem moduleCurve_sum {ι : Type} {D : ℕ} {f : ι → ℝ → V} (S : Finset ι)
    (hf : ∀ i ∈ S, ModuleCurve D (f i)) : ModuleCurve D (fun t => ∑ i ∈ S, f i t) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using
      moduleCurve_mono (moduleCurve_const (0 : V)) (Nat.zero_le D)
  | insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact moduleCurve_add (hf i (Finset.mem_insert_self _ _))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

theorem moduleCurve_scalar {D : ℕ} {f : ℝ → ℝ} (hf : ModuleCurve D f) :
    ParameterCurve D f := by
  obtain ⟨a, ha⟩ := hf
  let P := ∑ i ∈ Finset.range (D + 1), Polynomial.C (a i) * Polynomial.X ^ i
  refine ⟨P, ?_, fun t => ?_⟩
  · apply Polynomial.natDegree_sum_le_of_forall_le
    intro i hi
    apply Polynomial.natDegree_mul_le.trans
    simpa using (show i ≤ D by simpa using hi)
  · dsimp only [P]
    rw [Polynomial.eval_finsetSum, ha]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      smul_eq_mul, mul_comm]

end SigmaModel.FormalBoundsEstimates
