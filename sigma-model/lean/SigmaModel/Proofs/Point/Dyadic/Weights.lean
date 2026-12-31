module

public import SigmaModel.Proofs.Spin.Grouped.Weights

/-! Spatial Young bounds for grouped defects in L7638–L7653. -/

public section

namespace SigmaModel.PointDyadic

/-- Row and column budgets for the summable spin decay kernel. -/
theorem decay_mass : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {G : Type} [AddCommGroup G] [Fintype G] (T : Periods G),
      (∀ y, ∑ z, spinDecay (T.dist y z) ≤ C) ∧
      (∀ z, ∑ y, spinDecay (T.dist y z) ≤ C) := by
  obtain ⟨C,hC,hw⟩ := SpinGrouped.weight_sum
  refine ⟨C,hC,fun {G} [_] [_] T => ⟨?_,?_⟩⟩
  · intro y
    calc
      _ ≤ ∑ z, SpinGrouped.weight (T.dist y z) :=
        Finset.sum_le_sum fun z _ => SpinGrouped.decay_le_weight (Tools.dist_nonneg T y z)
      _ ≤ C := by simpa only [tsum_fintype] using (hw T y).2
  · intro z
    simp_rw [Tools.dist_symm T _ z]
    calc
      _ ≤ ∑ y, SpinGrouped.weight (T.dist z y) :=
        Finset.sum_le_sum fun y _ => SpinGrouped.decay_le_weight (Tools.dist_nonneg T z y)
      _ ≤ C := by simpa only [tsum_fintype] using (hw T z).2

/-- Both spatial norms of a masked sum of decay kernels, with an arbitrary
nonnegative amplitude. The mask may depend on the entire microscopic support. -/
theorem masked_weights {G I : Type} [AddCommGroup G] [Fintype G] [Fintype I]
    (T : Periods G) (o : I → G) (c : I → ℝ)
    (S : Set G) (A C : ℝ) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hr : ∀ y, ∑ z, spinDecay (T.dist y z) ≤ C)
    (hc : ∀ z, ∑ y, spinDecay (T.dist y z) ≤ C) :
    open Classical in
    let Γ := fun z => ∑ x, if o x = z then |c x| else 0
    let W := fun y => ∑ x, |c x| * spinDecay (T.dist y (o x))
    let u := fun y => if y ∈ S then A * W y else 0
    (∀ y, 0 ≤ u y) ∧
      Real.sqrt (∑ y, (u y)^2) ≤ A*C*Real.sqrt (∑ z, (Γ z)^2) ∧
      (∑ y, |u y|) ≤ A*C*∑ x, |c x| := by
  classical
  intro Γ W u
  have hd (y z : G) : 0 ≤ spinDecay (T.dist y z) := by unfold spinDecay; positivity
  have hw (y : G) : 0 ≤ W y := Finset.sum_nonneg fun x _ => mul_nonneg (abs_nonneg _) (hd _ _)
  have hu (y : G) : 0 ≤ u y := by
    unfold u
    split
    · exact mul_nonneg hA (hw y)
    · exact le_rfl
  have hle (y : G) : u y ≤ A * W y := by
    unfold u
    split
    · exact le_rfl
    · exact mul_nonneg hA (hw y)
  refine ⟨hu, ?_, ?_⟩
  · have hb := SpinGrouped.ancestor_convolution Finset.univ o c
      (fun y z => spinDecay (T.dist y z)) hd C hC hr hc
    change ∑ y, (W y)^2 ≤ C^2 * ∑ z, (Γ z)^2 at hb
    apply (Real.sqrt_le_iff).2
    refine ⟨by positivity, ?_⟩
    calc
      _ ≤ ∑ y, (A*W y)^2 :=
        Finset.sum_le_sum fun y _ => pow_le_pow_left₀ (hu y) (hle y) _
      _ = A^2 * ∑ y, (W y)^2 := by simp only [mul_pow, Finset.mul_sum]
      _ ≤ A^2 * (C^2 * ∑ z, (Γ z)^2) :=
        mul_le_mul_of_nonneg_left hb (sq_nonneg _)
      _ = _ := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        ring
  · simp_rw [abs_of_nonneg (hu _)]
    calc
      _ ≤ ∑ y, A * W y := Finset.sum_le_sum fun y _ => hle y
      _ = A * ∑ x, |c x| * ∑ y, spinDecay (T.dist y (o x)) := by
        simp only [W, ← Finset.mul_sum]
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum]
      _ ≤ A * ∑ x, |c x| * C := by
        gcongr with x
        exact hc (o x)
      _ = _ := by rw [← Finset.sum_mul]; ring

end SigmaModel.PointDyadic
