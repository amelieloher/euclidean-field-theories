module

public import SigmaModel.Proofs.Pin.Small.SignedSquare
public import SigmaModel.Proofs.Lift.Edge.Paths
public import SigmaModel.Proofs.Tools.TorusDist.Sums

/-! Signed square bounds for PinVerticalBounds, L4637–L4641. -/

public section

namespace SigmaModel.PinVerticalProof

/-- A signed average with unit total mass has a square error controlled by
its absolute second moment about any common reference. -/
theorem signed_square_bound {Y E : Type} [Fintype Y] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (p : Y → ℝ) (u : Y → E) (a : E)
    (hp : ∑ y, p y = 1) {B : ℝ} (hB : ∑ y, |p y| ≤ B) :
    |‖∑ y, p y • u y‖ ^ 2 - ∑ y, p y * ‖u y‖ ^ 2| ≤
      2 * B * ∑ y, |p y| * ‖u y - a‖ ^ 2 := by
  rw [PinSignedSquare.proof Y E p u hp, abs_div, abs_neg, abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ))]
  apply (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).2
  have hh (y z : Y) : ‖u y - u z‖ ^ 2 ≤ 2 * (‖u y - a‖ ^ 2 + ‖u z - a‖ ^ 2) := by
    have h := norm_sub_le_norm_sub_add_norm_sub (u y) a (u z)
    rw [norm_sub_rev a (u z)] at h
    nlinarith [sq_nonneg (‖u y - a‖ - ‖u z - a‖),
      mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ ‖u y - a‖ + ‖u z - a‖ + ‖u y - u z‖ by positivity)]
  calc
    _ ≤ ∑ y, ∑ z, |p y| * |p z| * ‖u y - u z‖ ^ 2 := by
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply Finset.sum_le_sum
      intro y _
      refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
      simp only [abs_mul, abs_pow, abs_norm]
    _ ≤ ∑ y, ∑ z, |p y| * |p z| * (2 * (‖u y - a‖ ^ 2 + ‖u z - a‖ ^ 2)) := by
      gcongr with y _ z _
      exact hh y z
    _ = 4 * (∑ y, |p y|) * (∑ y, |p y| * ‖u y - a‖ ^ 2) := by
      have h₁ : (∑ y, ∑ z, |p y| * |p z| * ‖u y - a‖ ^ 2) =
          (∑ y, |p y| * ‖u y - a‖ ^ 2) * ∑ z, |p z| := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun z _ => by ring
      have h₂ : (∑ y, ∑ z, |p y| * |p z| * ‖u z - a‖ ^ 2) =
          (∑ y, |p y|) * ∑ z, |p z| * ‖u z - a‖ ^ 2 := by
        simp only [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
      calc
        _ = ∑ y, ∑ z, (2 * (|p y| * |p z| * ‖u y - a‖ ^ 2) +
            2 * (|p y| * |p z| * ‖u z - a‖ ^ 2)) := by
              refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
              ring
        _ = _ := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, h₁, h₂]
          ring
    _ ≤ _ := by
      have hs : 0 ≤ ∑ y, |p y| * ‖u y - a‖ ^ 2 := by positivity
      nlinarith [mul_le_mul_of_nonneg_right hB hs]

/-- A squared chord along a shortest quotient walk is controlled by a
weighted sum of squared edge differences. -/
theorem edge_difference_sq {G E : Type} [AddCommGroup G] [Fintype G]
    [SeminormedAddCommGroup E] (T : Periods G) (F : G → E) (o y : G)
    {a : ℝ} (ha : 0 ≤ a) :
    ‖F y - F o‖ ^ 2 ≤ 4 * (1 + T.dist o y) ^ 2 * Real.exp (a * T.dist o y) *
      ∑ e : EdgeOf G, Real.exp (-a * T.dist o e.1) * ‖F (T.tip e) - F e.1‖ ^ 2 := by
  classical
  let r := T.dist o y
  let S := ∑ e : EdgeOf G, Real.exp (-a * T.dist o e.1) * ‖F (T.tip e) - F e.1‖ ^ 2
  let u := Real.sqrt (Real.exp (a * r) * S)
  have hr : 0 ≤ r := Tools.dist_nonneg _ _ _
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => by positivity
  obtain ⟨v, hv, hd⟩ := ObsTorus.exists_shortest T o y
  let f := fun x : Lattice => F (o + T.proj x)
  have hd' (x : Lattice) (hx : ∀ j, min 0 (v j) ≤ x j ∧ x j ≤ max 0 (v j)) :
      T.dist o (o + T.proj x) ≤ r := by
    refine (ObsTorus.dist_le T (by abel)).trans ?_
    change euclNorm x ≤ T.dist o y
    rw [← hd]
    apply ObsTorus.euclNorm_mono
    intro j
    have := hx j
    rw [abs_le]
    by_cases hj : 0 ≤ v j
    · rw [abs_of_nonneg hj]; omega
    · rw [abs_of_nonpos (by omega)]; omega
  have he (x : Lattice) (j : Fin 2)
      (hx : ∀ k, min 0 (v k) ≤ x k ∧ x k ≤ max 0 (v k)) :
      ‖f (x + unitStep j) - f x‖ ≤ u := by
    let e : EdgeOf G := (o + T.proj x, j)
    have ht : T.tip e = o + T.proj (x + unitStep j) := by
      simp [e, Periods.tip, Periods.step, map_add, add_assoc]
    have hh : Real.exp (-a * T.dist o e.1) * ‖F (T.tip e) - F e.1‖ ^ 2 ≤ S :=
      Finset.single_le_sum (f := fun e : EdgeOf G =>
        Real.exp (-a * T.dist o e.1) * ‖F (T.tip e) - F e.1‖ ^ 2)
        (fun _ _ => by positivity) (Finset.mem_univ e)
    have hh' := mul_le_mul_of_nonneg_left hh (Real.exp_nonneg (a * T.dist o e.1))
    rw [← mul_assoc, ← Real.exp_add, show a * T.dist o e.1 + -a * T.dist o e.1 = 0 by ring,
      Real.exp_zero, one_mul] at hh'
    change ‖F (o + T.proj (x + unitStep j)) - F e.1‖ ≤ _
    rw [← ht]
    apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt (by positivity)]
    exact hh'.trans (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hd' x hx) ha)) hS)
  have h := LiftEdge.box_chord f v (Real.sqrt_nonneg _) (fun x j hx _ => he x j hx)
  have hcast : (stepNorm v : ℝ) ≤ 2 * r := by
    change (stepNorm v : ℝ) ≤ 2 * T.dist o y
    rw [← hd]
    exact DriftHighPrediction.stepNorm_le_two_eucl v
  have hh : f v = F y := by dsimp [f]; rw [hv]; congr 1; abel
  rw [hh, show f 0 = F o by simp [f]] at h
  have h' : ‖F y - F o‖ ≤ u * (2 * (1 + r)) :=
    h.trans (mul_le_mul_of_nonneg_left (hcast.trans (by linarith))
      (Real.sqrt_nonneg (Real.exp (a*r)*S)))
  have hsq := pow_le_pow_left₀ (norm_nonneg _) h' 2
  rw [mul_pow, mul_pow, show u ^ 2 = Real.exp (a * r) * S from
    Real.sq_sqrt (by positivity)] at hsq
  exact hsq.trans_eq (by ring)

end SigmaModel.PinVerticalProof
