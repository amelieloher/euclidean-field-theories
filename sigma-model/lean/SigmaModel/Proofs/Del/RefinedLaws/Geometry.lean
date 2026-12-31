module

public import SigmaModel.Proofs.Del.DiskChange.Children
public import SigmaModel.Proofs.Del.Insertion.Cost

/-!
# DelRefinedLaws: the change squares of one refinement
The children of a neighbourhood of a square, and the radius recursion which contains them
(P2:L4402-4412). The constant of the recursion depends on the width constant, the accuracy
constants and `L` only.
-/

public section

open SigmaModel.Compact SigmaModel.Hist SigmaModel.Stiff SigmaModel.Grad SigmaModel.Del

namespace SigmaModel.DelRefinedLaws

/-- The coordinates of a point of a square differ from the centre by at most the radius. -/
theorem coord_of_mem_ball {R : ℕ} [NeZero R] {x o : Site R R} {r : ℕ}
    (h : x ∈ Compact.ball o r) :
    (x.1-o.1).valMinAbs.natAbs ≤ r ∧ (x.2-o.2).valMinAbs.natAbs ≤ r := by
  obtain ⟨⟨i,hi,h1⟩,j,hj,h2⟩ := DelPairedReverse.mem_ball_iff.1 h
  have key : ∀ (a b : ZMod R) (i : ℕ), i < 2*r+1 → a = b-r+i →
      (a-b).valMinAbs.natAbs ≤ r := by
    intro a b i hi hab
    have h3 : (((i:ℤ)-r : ℤ) : ZMod R) = a-b := by rw [hab]; push_cast; ring
    have h4 := ZMod.natAbs_min_of_le_div_two R (a-b).valMinAbs ((i:ℤ)-r)
      ((ZMod.coe_valMinAbs _).trans h3.symm) (ZMod.natAbs_valMinAbs_le _)
    omega
  exact ⟨key _ _ i hi h1,key _ _ j hj h2⟩

/-- The children of a neighbourhood of a square lie in the square about the corner, with the
radius multiplied by `L`. P2:L4408. -/
theorem child_ball (hF : DelChildFaces.Stmt) {g : Grid} (hg : g.Legal) (o : g.Y) (a w : ℕ)
    (x : g.X) (hx : g.index x ∈ Compact.neighbourhood (Compact.ball o a) w) :
    x ∈ Compact.ball (refineCorner g o) (g.L*(a+w)+3*g.L) := by
  obtain ⟨h1,h2⟩ := coord_of_mem_ball (DelPairedReverse.nbhd_ball subset_rfl hx)
  have k1 := DelDiskChange.corner_coord hF hg x.1 o.1 (m := a+w) h1
  have k2 := DelDiskChange.corner_coord hF hg x.2 o.2 (m := a+w) h2
  exact DelInsertion.mem_ball_of_coord k1 k2

/-- The radius of the change square after `n` refinements, in sites of that grid. -/
@[expose] noncomputable def siteRadius (L : ℕ) (η C : ℝ) (b₁ n : ℕ) : ℕ :=
  Nat.ceil (refineRadius L η C b₁ n*(L : ℝ)^n)

theorem siteRadius_zero (L : ℕ) (η C : ℝ) (b₁ : ℕ) : siteRadius L η C b₁ 0 = b₁ := by
  simp [siteRadius, refineRadius]

theorem refineRadius_nonneg (L b₁ : ℕ) (η : ℝ) {C : ℝ} (hC : 0 ≤ C) (j : ℕ) :
    0 ≤ refineRadius L η C b₁ j := by
  induction j with
  | zero => exact Nat.cast_nonneg b₁
  | succ j ih =>
    have := Real.log_nonneg (show 1 ≤ 2+refineRadius L η C b₁ j by linarith)
    rw [refineRadius]
    positivity

/-- The logarithm of the width, at the step from depth `n` to depth `n+1`. P2:L4408-4410. -/
theorem width_log {L n : ℕ} (hL : 1 ≤ L) {η τ t₀ l : ℝ} (hη : 0 < η) (hτ : 0 < τ)
    (ht₀ : 0 < t₀) (hl : 0 ≤ l) {N : ℕ} (hN : (N : ℝ) ≤ (2*(l*(L : ℝ)^n+1)+1)^2) :
    Real.log ((2+(N : ℝ))/(reverseTolerance η (n+1)*reverseAccuracy L τ t₀ (n+1))) ≤
      (Real.log 5+Real.log 32+|Real.log (min t₀ (τ^2))|+5*Real.log L+Real.log 2+2)*
        ((n+1 : ℕ)+|Real.log η|+Real.log (2+l)) := by
  have hL1 : (1:ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : (0:ℝ) < L := by linarith
  have hP : (1:ℝ) ≤ (L:ℝ)^n := one_le_pow₀ hL1
  have hm : 0 < min t₀ (τ^2) := lt_min ht₀ (by positivity)
  -- the tolerance and the accuracy
  have he : reverseTolerance η (n+1) = η/((2:ℝ)^(n+1)*32) := by
    unfold reverseTolerance
    rw [zpow_neg, zpow_natCast]
    field_simp
  have he0 : 0 < reverseTolerance η (n+1) := by rw [he]; positivity
  have ha : min t₀ (τ^2)/(L:ℝ)^(3*(n+1)) ≤ reverseAccuracy L τ t₀ (n+1) := by
    unfold reverseAccuracy
    have h3 : (L:ℝ)^(-(3*((n+1 : ℕ) : ℤ))) = ((L:ℝ)^(3*(n+1)))⁻¹ := by
      rw [zpow_neg]
      congr 1
    rw [h3, div_eq_mul_inv]
    have h4 : (1:ℝ) ≤ (L:ℝ)^(3*(n+1)) := one_le_pow₀ hL1
    have h5 : ((L:ℝ)^(3*(n+1)))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h4
    refine le_min ?_ ?_
    · calc min t₀ (τ^2)*((L:ℝ)^(3*(n+1)))⁻¹ ≤ t₀*1 :=
            mul_le_mul (min_le_left _ _) h5 (by positivity) ht₀.le
        _ = t₀ := mul_one _
    · exact mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
  have ha0 : 0 < reverseAccuracy L τ t₀ (n+1) := lt_of_lt_of_le (by positivity) ha
  -- the number of sites
  have hN2 : 2+(N : ℝ) ≤ 5*((2+l)*(L:ℝ)^n)^2 := by
    have h1 : 2*(l*(L : ℝ)^n+1)+1 ≤ 2*((2+l)*(L:ℝ)^n) := by nlinarith
    have h2 : (0:ℝ) ≤ 2*(l*(L : ℝ)^n+1)+1 := by positivity
    have h3 := pow_le_pow_left₀ h2 h1 2
    have h4 : (1:ℝ) ≤ (2+l)*(L:ℝ)^n := one_le_mul_of_one_le_of_one_le (by linarith) hP
    have h5 : (1:ℝ) ≤ ((2+l)*(L:ℝ)^n)^2 := one_le_pow₀ h4
    nlinarith
  have hq : (2+(N : ℝ))/(reverseTolerance η (n+1)*reverseAccuracy L τ t₀ (n+1)) ≤
      5*((2+l)*(L:ℝ)^n)^2/
        ((η/((2:ℝ)^(n+1)*32))*(min t₀ (τ^2)/(L:ℝ)^(3*(n+1)))) := by
    rw [he]
    refine div_le_div₀ (by positivity) hN2 (by positivity) ?_
    exact mul_le_mul_of_nonneg_left ha (by positivity)
  have h2l : (0:ℝ) < 2+l := by linarith
  have hlog := Real.log_le_log (div_pos (by positivity) (mul_pos he0 ha0)) hq
  have hsplit : Real.log (5*((2+l)*(L:ℝ)^n)^2/
      ((η/((2:ℝ)^(n+1)*32))*(min t₀ (τ^2)/(L:ℝ)^(3*(n+1))))) =
      Real.log 5+2*(Real.log (2+l)+n*Real.log L)-
        ((Real.log η-((n+1 : ℕ)*Real.log 2+Real.log 32))+
          (Real.log (min t₀ (τ^2))-(3*(n+1) : ℕ)*Real.log L)) := by
    rw [Real.log_div (by positivity) (by positivity),
      Real.log_mul (by norm_num) (by positivity), Real.log_pow,
      Real.log_mul h2l.ne' (by positivity), Real.log_pow,
      Real.log_mul (by positivity) (by positivity),
      Real.log_div hη.ne' (by positivity), Real.log_div hm.ne' (by positivity),
      Real.log_mul (by positivity) (by norm_num), Real.log_pow, Real.log_pow]
    norm_num
  refine hlog.trans (hsplit.le.trans ?_)
  have hη' := neg_le_abs (Real.log η)
  have hm' := neg_le_abs (Real.log (min t₀ (τ^2)))
  have hlL : 0 ≤ Real.log L := Real.log_nonneg hL1
  have hl2 : 0 ≤ Real.log (2+l) := Real.log_nonneg (by linarith)
  have h5 : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num)
  have h32 : 0 ≤ Real.log 32 := Real.log_nonneg (by norm_num)
  have h2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  set X : ℝ := ((n+1 : ℕ) : ℝ)+|Real.log η|+Real.log (2+l) with hX
  have hn : (0:ℝ) ≤ n := Nat.cast_nonneg _
  have hX1 : 1 ≤ X := by
    rw [hX]; push_cast; linarith [abs_nonneg (Real.log η)]
  have hXn : (n:ℝ)+1 ≤ X := by
    rw [hX]; push_cast; linarith [abs_nonneg (Real.log η)]
  have hXl : Real.log (2+l) ≤ X := by
    rw [hX]; push_cast; linarith [abs_nonneg (Real.log η)]
  have hXe : |Real.log η| ≤ X := by
    rw [hX]; push_cast; linarith
  have t1 : Real.log 5 ≤ Real.log 5*X := le_mul_of_one_le_right h5 hX1
  have t2 : Real.log 32 ≤ Real.log 32*X := le_mul_of_one_le_right h32 hX1
  have t3 : |Real.log (min t₀ (τ^2))| ≤ |Real.log (min t₀ (τ^2))| * X :=
    le_mul_of_one_le_right (abs_nonneg _) hX1
  have t4 : (n:ℝ)*Real.log L ≤ X*Real.log L :=
    mul_le_mul_of_nonneg_right (by linarith) hlL
  have t5 : ((n:ℝ)+1)*Real.log L ≤ X*Real.log L := mul_le_mul_of_nonneg_right hXn hlL
  have t6 : ((n:ℝ)+1)*Real.log 2 ≤ X*Real.log 2 := mul_le_mul_of_nonneg_right hXn h2
  push_cast
  nlinarith

/-- **The radius recursion contains the change squares**, P2:L4408-4411: for a large radius
constant the children of the neighbourhood of the square at depth `n` lie in the square at
depth `n+1`. -/
theorem exists_radius {L : ℕ} (hL : 1 ≤ L) {C₀ η τ t₀ : ℝ} (hC₀ : 0 < C₀) (hη : 0 < η)
    (hτ : 0 < τ) (ht₀ : 0 < t₀) (b₁ : ℕ) :
    ∃ Cmin : ℝ, 0 < Cmin ∧ ∀ C ≥ Cmin, ∀ n N : ℕ,
      N ≤ (2*siteRadius L η C b₁ n+1)^2 →
      L*(siteRadius L η C b₁ n+Nat.ceil (C₀*(1+Real.log ((2+(N : ℝ))/
        (reverseTolerance η (n+1)*reverseAccuracy L τ t₀ (n+1))))))+3*L ≤
          siteRadius L η C b₁ (n+1) := by
  set K := Real.log 5+Real.log 32+|Real.log (min t₀ (τ^2))|+5*Real.log L+Real.log 2+2 with hK
  have hL1 : (1:ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : (0:ℝ) < L := by linarith
  have hK0 : 0 < K := by
    have h1 : 0 ≤ Real.log L := Real.log_nonneg hL1
    have h2 : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num)
    have h3 : 0 ≤ Real.log 32 := Real.log_nonneg (by norm_num)
    have h4 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    rw [hK]; positivity
  refine ⟨C₀*(1+K)+5, by positivity, fun C hC n N hN => ?_⟩
  have hC0 : 0 ≤ C := le_trans (by positivity) hC
  set l := refineRadius L η C b₁ n with hl
  have hl0 : 0 ≤ l := refineRadius_nonneg L b₁ η hC0 n
  have hP : (0:ℝ) < (L:ℝ)^n := by positivity
  have haR : (siteRadius L η C b₁ n : ℝ) ≤ l*(L:ℝ)^n+1 :=
    (Nat.ceil_lt_add_one (mul_nonneg hl0 hP.le)).le
  have hNR : (N : ℝ) ≤ (2*(l*(L : ℝ)^n+1)+1)^2 := by
    have h1 : (N : ℝ) ≤ (2*(siteRadius L η C b₁ n : ℝ)+1)^2 := by exact_mod_cast hN
    refine h1.trans (pow_le_pow_left₀ (by positivity) ?_ 2)
    linarith
  have hlog := width_log (n := n) hL hη hτ ht₀ hl0 hNR
  rw [← hK] at hlog
  set X : ℝ := ((n+1 : ℕ) : ℝ)+|Real.log η|+Real.log (2+l) with hX
  have hX1 : 1 ≤ X := by
    have hl2 : 0 ≤ Real.log (2+l) := Real.log_nonneg (by linarith)
    have hn : (0:ℝ) ≤ n := Nat.cast_nonneg _
    rw [hX]; push_cast; linarith [abs_nonneg (Real.log η)]
  set Q := Real.log ((2+(N : ℝ))/
    (reverseTolerance η (n+1)*reverseAccuracy L τ t₀ (n+1))) with hQ
  set w := Nat.ceil (C₀*(1+Q)) with hw
  have hwR : (w : ℝ) ≤ C₀*(1+K*X)+1 := by
    have h1 : C₀*(1+Q) ≤ C₀*(1+K*X) := mul_le_mul_of_nonneg_left (by linarith) hC₀.le
    have h0 : 0 ≤ C₀*(1+K*X) := by positivity
    have h2 : w ≤ Nat.ceil (C₀*(1+K*X)) := Nat.ceil_mono h1
    exact le_trans (by exact_mod_cast h2) (Nat.ceil_lt_add_one h0).le
  have hw4 : (w : ℝ)+4 ≤ C*(1+X) := by
    have h1 : C₀*(1+K*X)+5 ≤ (C₀*(1+K)+5)*X := by
      have h2 : C₀ ≤ C₀*X := le_mul_of_one_le_right hC₀.le hX1
      nlinarith
    have h3 : (C₀*(1+K)+5)*X ≤ C*X := mul_le_mul_of_nonneg_right hC (by linarith)
    have h4 : C*X ≤ C*(1+X) := mul_le_mul_of_nonneg_left (by linarith) hC0
    linarith
  have hnext : refineRadius L η C b₁ (n+1)*(L:ℝ)^(n+1) = l*(L:ℝ)^(n+1)+(L:ℝ)*(C*(1+X)) := by
    have h1 : refineRadius L η C b₁ (n+1) = l+C*((L:ℝ)^n)⁻¹*(1+X) := by
      rw [refineRadius, ← hl, zpow_neg, zpow_natCast, hX]
      ring
    rw [h1, pow_succ]
    field_simp
  have key : (L:ℝ)*((siteRadius L η C b₁ n : ℝ)+w)+3*L ≤
      refineRadius L η C b₁ (n+1)*(L:ℝ)^(n+1) := by
    rw [hnext, pow_succ]
    have h1 : (siteRadius L η C b₁ n : ℝ)+w+3 ≤ l*(L:ℝ)^n+C*(1+X) := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 hL0.le
    nlinarith
  have h := key.trans (Nat.le_ceil _)
  unfold siteRadius at h ⊢
  exact_mod_cast h

end SigmaModel.DelRefinedLaws
