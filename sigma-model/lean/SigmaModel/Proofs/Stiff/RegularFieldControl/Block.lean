module

public import SigmaModel.Proofs.Stiff.HistoryInput.Jets
public import SigmaModel.Defs.Stiff.Input

/-!
# Fine-to-block jet bounds for RegularFieldControl

P2:L2440–2444. A jet read through the fine field has zero contribution if any
label is coarse. For fine labels, a block ball contains the fine ball of radius
`L * (l - 2)`, and the two shortest radii can use the size bound.
-/

public section

namespace SigmaModel.RegularFieldControl

open Compact Hist Stiff CompactHistoryInput

/-- Transfer fine-field size and agreement bounds to the reference part of a joint jet.
The size constant is independent of the fine agreement bound. -/
theorem refPart_block_bounds {g : Grid} {n : ℕ} (hg : g.Legal)
    {a X Y : ℝ} (h8 : 8 ≤ g.L * a) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    {U : Config g.X n → ℝ} {r r' : State g.X g.Y n} {m : ℕ}
    (I : Fin m → g.X ⊕ g.Y) (v : Fin m → Amb n)
    (hsize : ∀ J : Fin m → g.X, |jet U r.1 J v| ≤ X * Real.exp (-a * diameter J))
    (hsize' : ∀ J : Fin m → g.X, |jet U r'.1 J v| ≤ X * Real.exp (-a * diameter J))
    (hdiff : ∀ (J : Fin m → g.X) i s, (∀ x, siteDist x (J i) ≤ s → r.1 x = r'.1 x) →
      |jet U r.1 J v - jet U r'.1 J v| ≤ Y * Real.exp (-a * s)) :
    |refPart U r I v| ≤ X * Real.exp 2 * Real.exp (-(diameter (blockLabel g ∘ I) : ℝ)) ∧
    ∀ i l, (∀ k, siteDist (blockLabel g k) (blockLabel g (I i)) ≤ l →
      joinState r k = joinState r' k) →
      |refPart U r I v - refPart U r' I v| ≤
        (2 * X + Y) * Real.exp 2 * Real.exp (-(l : ℝ)) := by
  classical
  by_cases hfine : ∀ j, ∃ x, I j = Sum.inl x
  swap
  · obtain ⟨j, hj⟩ := not_forall.mp hfine
    have hz (s : State g.X g.Y n) : refPart U s I v = 0 := by
      refine (iteratedFDeriv ℝ m _ _).map_coord_zero j (funext fun x => ?_)
      exact Pi.single_eq_of_ne (fun h => hj ⟨x, h.symm⟩) _
    refine ⟨?_, fun i l _ => ?_⟩
    · rw [hz, abs_zero]
      positivity
    · rw [hz, hz, sub_self, abs_zero]
      positivity
  choose x hx using hfine
  have hlabels : blockLabel g ∘ I = g.index ∘ x :=
    funext fun j => by simp [Function.comp_apply, hx j, blockLabel]
  have href (s : State g.X g.Y n) : refPart U s I v = jet U s.1 x v := by
    refine congrArg _ (funext fun j => funext fun y => ?_)
    simp only [dirs, hx j, Pi.single_apply, Sum.inl.injEq]
  refine ⟨?_, fun i l hag => ?_⟩
  · rw [href, hlabels, mul_assoc]
    exact (hsize x).trans (mul_le_mul_of_nonneg_left (exp_diameter_le hg h8 x) hX)
  rw [href, href]
  by_cases hl : 3 ≤ l
  · have hnear (y : g.X) (hy : siteDist y (x i) ≤ g.L * (l - 2)) : r.1 y = r'.1 y := by
      apply hag (Sum.inl y)
      have hd := index_dist_of_fine hg hy
      change siteDist (g.index y) (blockLabel g (I i)) ≤ l
      rw [hx i]
      change siteDist (g.index y) (g.index (x i)) ≤ l
      omega
    have he : Real.exp (-a * (g.L * (l - 2) : ℕ)) ≤ Real.exp (-(l : ℝ)) := by
      apply Real.exp_le_exp.mpr
      have hl' : (3 : ℝ) ≤ l := by exact_mod_cast hl
      rw [Nat.cast_mul, Nat.cast_sub (by omega : 2 ≤ l), Nat.cast_ofNat]
      nlinarith [mul_le_mul_of_nonneg_right h8 (show (0 : ℝ) ≤ l - 2 by linarith)]
    refine ((hdiff x i _ hnear).trans (mul_le_mul_of_nonneg_left he hY)).trans ?_
    apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
    exact (le_add_of_nonneg_left (show 0 ≤ 2 * X by positivity)).trans
      (le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by norm_num)))
  · have ha : 0 ≤ a := by
      by_contra! h
      linarith [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) g.L) h.le]
    have he : Real.exp (-a * diameter x) ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) (Nat.cast_nonneg _))
    have hsmall := abs_sub (jet U r.1 x v) (jet U r'.1 x v)
    have hbase : |jet U r.1 x v - jet U r'.1 x v| ≤ 2 * X := by
      have h1 := (hsize x).trans (mul_le_of_le_one_right hX he)
      have h2 := (hsize' x).trans (mul_le_of_le_one_right hX he)
      linarith
    have htail : 1 ≤ Real.exp 2 * Real.exp (-(l : ℝ)) := by
      rw [← Real.exp_add]
      apply Real.one_le_exp
      have : (l : ℝ) ≤ 2 := by exact_mod_cast (show l ≤ 2 by omega)
      linarith
    refine hbase.trans ?_
    rw [mul_assoc]
    exact (le_add_of_nonneg_right hY).trans
      (le_mul_of_one_le_right (by positivity) htail)

end SigmaModel.RegularFieldControl
