module

public import SigmaModel.Proofs.Step.FormalBounds.KernelBounds

/-!
# Weighted displacements of Wick monomials (L1943, L1962, L2050–L2056)
-/

public section

namespace SigmaModel.FormalBoundsEstimates

open ObsEnergy

variable {G G' : Type} [AddCommGroup G] [AddCommGroup G']

/-- Distance of a free leg from a coarse origin, in the units of its coefficient weight. -/
@[expose] noncomputable def legDistance (I : FormalInput G G') (Y : G') :
    Leg G G' → ℝ
  | .pole => 0
  | .out Z => I.coarse.dist Y Z
  | .noise x => I.fine.dist (I.fine.blockBase I.grid I.coarse Y) x

@[expose] noncomputable def letterDistance (I : FormalInput G G') (Y : G')
    (s : Sym2 (Leg G G')) : ℝ :=
  s.lift ⟨fun a b => legDistance I Y a + legDistance I Y b, fun _ _ => add_comm _ _⟩

/-- Sum of the displacements of all legs, counting multiplicity. -/
@[expose] noncomputable def monomialRadius (I : FormalInput G G') (Y : G')
    (m : Monomial G G') : ℝ :=
  m.sum fun s k => (k : ℝ) * letterDistance I Y s

/-- Noise coordinates that can occur in the scalar products of a monomial. -/
@[expose] def monomialNoise (m : Monomial G G') : Set G :=
  {x | ∃ s ∈ m.support, Leg.noise x ∈ s}

theorem legDistance_nonneg (I : FormalInput G G') (Y : G') (l : Leg G G') :
    0 ≤ legDistance I Y l := by
  cases l with
  | pole => exact le_rfl
  | out Z => exact dist_nonneg I.coarse _ _
  | noise x => exact dist_nonneg I.fine _ _

theorem letterDistance_nonneg (I : FormalInput G G') (Y : G') (s : Sym2 (Leg G G')) :
    0 ≤ letterDistance I Y s := by
  induction s using Sym2.ind with
  | _ a b => exact add_nonneg (legDistance_nonneg I Y a) (legDistance_nonneg I Y b)

theorem monomialRadius_nonneg (I : FormalInput G G') (Y : G') (m : Monomial G G') :
    0 ≤ monomialRadius I Y m :=
  Finset.sum_nonneg fun s _ => mul_nonneg (Nat.cast_nonneg _) (letterDistance_nonneg I Y s)

private theorem legWeight_eq_exp (I : FormalInput G G') (a : ℝ) (Y : G') (l : Leg G G') :
    anchorWeight I.grid I.fine I.coarse a Y l = Real.exp (a * legDistance I Y l) := by
  cases l <;> simp [anchorWeight, legDistance]

private theorem letterWeight_eq_exp (I : FormalInput G G') (a : ℝ) (Y : G')
    (s : Sym2 (Leg G G')) :
    letterWeight (anchorWeight I.grid I.fine I.coarse a Y) s =
      Real.exp (a * letterDistance I Y s) := by
  induction s using Sym2.ind with
  | _ u v =>
    change anchorWeight I.grid I.fine I.coarse a Y u *
      anchorWeight I.grid I.fine I.coarse a Y v =
      Real.exp (a * (legDistance I Y u + legDistance I Y v))
    rw [legWeight_eq_exp, legWeight_eq_exp, mul_add, Real.exp_add]

theorem monomialWeight_eq_exp (I : FormalInput G G') (a : ℝ) (Y : G') (m : Monomial G G') :
    monomialWeight (anchorWeight I.grid I.fine I.coarse a Y) m =
      Real.exp (a * monomialRadius I Y m) := by
  unfold monomialWeight Finsupp.prod monomialRadius Finsupp.sum
  simp only [letterWeight_eq_exp, ← Real.exp_nat_mul, ← Real.exp_sum, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun s _ => by ring

theorem noise_dist_le_radius (I : FormalInput G G') (Y : G') (m : Monomial G G') (x : G)
    (h : x ∈ monomialNoise m) :
    I.fine.dist (I.fine.blockBase I.grid I.coarse Y) x ≤ monomialRadius I Y m := by
  obtain ⟨s, hs, hx⟩ := h
  have h1 : legDistance I Y (.noise x) ≤ letterDistance I Y s := by
    induction s using Sym2.ind with
    | _ a b =>
      rcases Sym2.mem_iff.mp hx with he | he
      · subst a
        exact le_add_of_nonneg_right (legDistance_nonneg I Y b)
      · subst b
        exact le_add_of_nonneg_left (legDistance_nonneg I Y a)
  have h2 : 1 ≤ (m s : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hs)
  refine h1.trans ((le_mul_of_one_le_left (letterDistance_nonneg I Y s) h2).trans ?_)
  exact Finset.single_le_sum (fun t _ => mul_nonneg (Nat.cast_nonneg _)
    (letterDistance_nonneg I Y t)) hs

/-- Distance between the fine bases dominates the coarse displacement. -/
theorem coarse_dist_le_fine (I : FormalInput G G') (hg : I.grid.IsLawful)
    (hT : I.fine.IsCoarse I.grid I.coarse) (Y Z : G') :
    I.coarse.dist Y Z ≤ I.fine.dist (I.fine.blockBase I.grid I.coarse Y)
      (I.fine.blockBase I.grid I.coarse Z) := by
  have h := SquareNormal.coarse_dist_le hg hT Y Z
  have hside : 1 ≤ (I.grid.side : ℝ) := by exact_mod_cast hg.side_pos
  exact (le_mul_of_one_le_left (dist_nonneg I.coarse _ _) hside).trans h

private theorem legDistance_shift (I : FormalInput G G') (hg : I.grid.IsLawful)
    (hT : I.fine.IsCoarse I.grid I.coarse) (Y Z : G') (l : Leg G G') :
    legDistance I Y l ≤ legDistance I Z l +
      I.fine.dist (I.fine.blockBase I.grid I.coarse Y) (I.fine.blockBase I.grid I.coarse Z) := by
  cases l with
  | pole => exact le_add_of_nonneg_right (dist_nonneg I.fine _ _)
  | out W =>
    change I.coarse.dist Y W ≤ I.coarse.dist Z W + _
    linarith [dist_triangle I.coarse Y Z W, coarse_dist_le_fine I hg hT Y Z]
  | noise x =>
    exact (dist_triangle I.fine _ _ _).trans_eq (add_comm _ _)

theorem monomialRadius_shift (I : FormalInput G G') (hg : I.grid.IsLawful)
    (hT : I.fine.IsCoarse I.grid I.coarse) (Y Z : G') (m : Monomial G G')
    {D : ℕ} (hD : m.sum (fun _ k => k) ≤ D) :
    monomialRadius I Y m ≤ monomialRadius I Z m + 2 * D *
      I.fine.dist (I.fine.blockBase I.grid I.coarse Y) (I.fine.blockBase I.grid I.coarse Z) := by
  let R := I.fine.dist (I.fine.blockBase I.grid I.coarse Y) (I.fine.blockBase I.grid I.coarse Z)
  have hR : 0 ≤ R := dist_nonneg I.fine _ _
  have hl (s : Sym2 (Leg G G')) : letterDistance I Y s ≤ letterDistance I Z s + 2 * R := by
    induction s using Sym2.ind with
    | _ a b =>
      change legDistance I Y a + legDistance I Y b ≤ legDistance I Z a + legDistance I Z b + _
      linarith [legDistance_shift I hg hT Y Z a, legDistance_shift I hg hT Y Z b]
  unfold monomialRadius Finsupp.sum
  change _ ≤ _ + 2 * D * R
  calc
    _ ≤ ∑ s ∈ m.support, (m s : ℝ) * (letterDistance I Z s + 2 * R) :=
      Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hl s) (Nat.cast_nonneg _)
    _ = (∑ s ∈ m.support, (m s : ℝ) * letterDistance I Z s) +
        (∑ s ∈ m.support, (m s : ℝ)) * (2 * R) := by
      simp only [mul_add, Finset.sum_add_distrib, Finset.sum_mul]
    _ ≤ _ := by
      have hsum : (∑ s ∈ m.support, (m s : ℝ)) ≤ D := by exact_mod_cast hD
      apply add_le_add le_rfl
      calc
        _ ≤ (D : ℝ) * (2 * R) := mul_le_mul_of_nonneg_right hsum (by positivity)
        _ = _ := by ring

end SigmaModel.FormalBoundsEstimates
