module

public import SigmaModel.Statements.Stiff.RegularJets
public import SigmaModel.Proofs.Stiff.Taylor.Quartic
public import SigmaModel.Proofs.Pred.Distance.PlaneGeometry
public import SigmaModel.Proofs.Compact.Force.Prediction

/-!
# Summation of the quadratic term (RegularPotentialJets, P2:L2643–2646)

The sum over pairs of fine sites with a weighted kernel, and the row bound of the precision
matrix in the block distance.
-/

public section

namespace SigmaModel.RegularPotentialJets

open SigmaModel.Compact SigmaModel.Stiff
open scoped Matrix

/-- The double sum with a symmetric kernel. The weight `1 + n x` is that of one fine coordinate;
`R x` is at least the distance from the block of `x` to the block `Y₀` and at least `D / 2`. -/
theorem double_sum_bound {X Y : Type*} [Fintype X] (idx : X → Y) (δ : Y → Y → ℝ)
    (hsymm : ∀ a b, δ a b = δ b a) (htri : ∀ a b c, δ a c ≤ δ a b + δ b c)
    (M : X → X → ℝ) (hM : ∀ x y, M x y = M y x) (hM0 : ∀ x y, 0 ≤ M x y)
    (n R : X → ℝ) (Y₀ : Y) {r D Kr Kc : ℝ} (hr : 0 ≤ r)
    (hR1 : ∀ x, δ (idx x) Y₀ ≤ R x) (hR2 : ∀ x, D / 2 ≤ R x) (hKr : 0 ≤ Kr) (hKc : 0 ≤ Kc)
    (hrow : ∀ x, ∑ y, M x y * Real.exp (3 / 2 * r * δ (idx x) (idx y)) ≤ Kr)
    (hδ : ∀ a b, 0 ≤ δ a b)
    (hcol : ∑ x, Real.exp (-(r / 2) * δ (idx x) Y₀) ≤ Kc) :
    ∑ x, ∑ y, M x y * (1 + n x) * (1 + n y) * Real.exp (r * δ (idx x) (idx y)) *
        Real.exp (-r * R x) ≤
      2 * Kr * (Kc + 1) * Real.exp (-(r / 4) * D) *
        (1 + ∑ x, Real.exp (-(r / 2) * δ (idx x) Y₀) * n x ^ 2) := by
  set w : X → ℝ := fun x => Real.exp (-(r / 2) * δ (idx x) Y₀) with hw
  set e : X → X → ℝ := fun x y => M x y * Real.exp (3 / 2 * r * δ (idx x) (idx y)) with he
  set W := ∑ x, w x * n x ^ 2 with hW
  have hw0 (x : X) : 0 ≤ w x := Real.exp_nonneg _
  have he0 (x y : X) : 0 ≤ e x y := mul_nonneg (hM0 x y) (Real.exp_nonneg _)
  have hW0 : 0 ≤ W := Finset.sum_nonneg fun x _ => mul_nonneg (hw0 x) (sq_nonneg _)
  have hterm (x y : X) : M x y * (1 + n x) * (1 + n y) * Real.exp (r * δ (idx x) (idx y)) *
        Real.exp (-r * R x) ≤
      Real.exp (-(r / 4) * D) *
        (2 * (w x * e x y) + (w x * n x ^ 2) * e x y + (w y * n y ^ 2) * e y x) := by
    set δxy := δ (idx x) (idx y) with hδxy
    have hd : 0 ≤ δxy := hδ _ _
    have hR : Real.exp (-r * R x) ≤ Real.exp (-(r / 4) * D) * w x := by
      rw [hw, ← Real.exp_add, Real.exp_le_exp]
      nlinarith [mul_le_mul_of_nonneg_left (hR1 x) hr, mul_le_mul_of_nonneg_left (hR2 x) hr]
    have hn : (1 + n x) * (1 + n y) ≤ 2 + n x ^ 2 + n y ^ 2 := by
      nlinarith [sq_nonneg (n x - 1), sq_nonneg (n y - 1), sq_nonneg (n x - n y)]
    have h1 : M x y * Real.exp (r * δxy) ≤ e x y := by
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (hM0 x y)
      change r * δxy ≤ 3 / 2 * r * δxy
      nlinarith [mul_nonneg hr hd]
    have h2 : w x * (M x y * Real.exp (r * δxy)) ≤ w y * e y x := by
      have hyx : e y x = M x y * Real.exp (3 / 2 * r * δxy) := by
        change M y x * Real.exp (3 / 2 * r * δ (idx y) (idx x)) = _
        rw [hM y x, hsymm (idx y)]
      have h : w x * Real.exp (r * δxy) ≤ w y * Real.exp (3 / 2 * r * δxy) := by
        rw [hw, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
        have ht := htri (idx y) (idx x) Y₀
        rw [hsymm (idx y) (idx x)] at ht
        nlinarith [mul_le_mul_of_nonneg_left ht hr]
      rw [hyx]
      calc w x * (M x y * Real.exp (r * δxy))
          = M x y * (w x * Real.exp (r * δxy)) := by ring
        _ ≤ M x y * (w y * Real.exp (3 / 2 * r * δxy)) :=
          mul_le_mul_of_nonneg_left h (hM0 x y)
        _ = w y * (M x y * Real.exp (3 / 2 * r * δxy)) := by ring
    have h3 : w x * (M x y * Real.exp (r * δxy)) ≤ w x * e x y :=
      mul_le_mul_of_nonneg_left h1 (hw0 x)
    have hMe : 0 ≤ M x y * Real.exp (r * δxy) := mul_nonneg (hM0 x y) (Real.exp_nonneg _)
    have hA := mul_le_mul_of_nonneg_left h3 (show (0 : ℝ) ≤ 2 by norm_num)
    have hB := mul_le_mul_of_nonneg_right h3 (sq_nonneg (n x))
    have hC := mul_le_mul_of_nonneg_right h2 (sq_nonneg (n y))
    calc M x y * (1 + n x) * (1 + n y) * Real.exp (r * δxy) * Real.exp (-r * R x)
        = (M x y * Real.exp (r * δxy)) * ((1 + n x) * (1 + n y)) * Real.exp (-r * R x) := by
          ring
      _ ≤ (M x y * Real.exp (r * δxy)) * (2 + n x ^ 2 + n y ^ 2) *
            (Real.exp (-(r / 4) * D) * w x) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hn hMe) hR (Real.exp_nonneg _) ?_
          exact mul_nonneg hMe (by positivity)
      _ = Real.exp (-(r / 4) * D) * (2 * (w x * (M x y * Real.exp (r * δxy))) +
            w x * (M x y * Real.exp (r * δxy)) * n x ^ 2 +
            w x * (M x y * Real.exp (r * δxy)) * n y ^ 2) := by ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left (add_le_add (add_le_add hA ?_) ?_)
            (Real.exp_nonneg _)
          · exact hB.trans_eq (by ring)
          · exact hC.trans_eq (by ring)
  refine (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hterm x y).trans ?_
  have hS1 : ∑ x, ∑ y, w x * e x y ≤ Kc * Kr := by
    refine (Finset.sum_le_sum fun x _ => ?_).trans
      (le_of_eq_of_le (Finset.sum_mul _ _ _).symm (mul_le_mul_of_nonneg_right hcol hKr))
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hrow x) (hw0 x)
  have hS2 : ∑ x, ∑ y, (w x * n x ^ 2) * e x y ≤ W * Kr := by
    rw [hW, Finset.sum_mul]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hrow x) (mul_nonneg (hw0 x) (sq_nonneg _))
  have hS3 : ∑ x, ∑ y, (w y * n y ^ 2) * e y x ≤ W * Kr := by
    rw [Finset.sum_comm]
    exact hS2
  simp only [← Finset.mul_sum, Finset.sum_add_distrib]
  simp only [← Finset.mul_sum] at hS1 hS2 hS3
  have h := add_le_add (add_le_add (mul_le_mul_of_nonneg_left hS1 (show (0 : ℝ) ≤ 2 by norm_num))
    hS2) hS3
  have hfin : 2 * (Kc * Kr) + W * Kr + W * Kr ≤ 2 * Kr * (Kc + 1) * (1 + W) := by
    nlinarith [mul_nonneg hKr hW0, mul_nonneg (mul_nonneg hKr hKc) hW0]
  refine (mul_le_mul_of_nonneg_left (h.trans hfin) (Real.exp_nonneg _)).trans_eq ?_
  ring

/-- A sum over fine sites of an exponential weight in the block distance. -/
theorem col_sum (g : Grid) (hg : g.Legal) {s S : ℝ}
    (hS : ∀ (R : ℕ) [NeZero R] (x : Site R R),
      ∑ y, (1 + (siteDist x y : ℝ)) ^ 0 * Real.exp (-s * siteDist x y) ≤ S) (Y : g.Y) :
    ∑ x : g.X, Real.exp (-s * siteDist Y (g.index x)) ≤ (g.L + 1 : ℝ) ^ 2 * S := by
  refine (ConditionalTaylor.sum_block_le g hg (fun Y' => Real.exp (-s * siteDist Y Y'))
    fun _ => Real.exp_nonneg _).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  simpa using hS g.coarse Y

/-- An entry of the precision matrix, in the block distance. -/
theorem prec_entry {g : Grid} {d : ℕ} (hg : g.Legal) (hL : 10 ≤ g.L) (D : ConditionalData g d)
    (hbump : IsBump D.φ) {c B a csp : ℝ} (hB : 0 < B) (ha : 0 < a)
    (hprec : D.Precision c B a) (hquad : IsQuadratic c B csp D.incoming.K) (x y : g.X) :
    |g.A D.φ D.incoming.K x y| ≤
      (B + 1) * Real.exp (2 * a) * Real.exp (-a * siteDist (g.index x) (g.index y)) := by
  have hLpos : (0 : ℝ) < g.L := by exact_mod_cast (show 0 < g.L by omega)
  have h1 : |g.A D.φ D.incoming.K x y| ≤
      (B + 1) * Real.exp (-(a * siteDist x y / g.L)) := by
    by_cases hxy : x = y
    · subst hxy
      have h0 : siteDist x x = 0 := (Bg.PathGeometry.dist_zero_iff x x).mpr rfl
      rw [h0, Nat.cast_zero, mul_zero, zero_div, neg_zero, Real.exp_zero, mul_one]
      change |D.incoming.K x x + ((g.Q D.φ).transpose * g.Q D.φ) x x| ≤ B + 1
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · refine (hquad.2.2.2 x x).trans ?_
        rw [h0, Nat.cast_zero, mul_zero, Real.exp_zero, mul_one]
      · refine le_trans (Finset.single_le_sum
          (f := fun w => |((g.Q D.φ).transpose * g.Q D.φ) x w|)
          (fun _ _ => abs_nonneg _) (Finset.mem_univ x)) ?_
        exact CompactForce.gram_row hbump g (CompactGridFacts.Q_sum hbump hg hL) x
    · have hd : (1 : ℝ) ≤ siteDist x y := by
        have : siteDist x y ≠ 0 := fun h => hxy ((Bg.PathGeometry.dist_zero_iff x y).mp h)
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr this
      have h := (Finset.single_le_sum (f := fun w => |g.A D.φ D.incoming.K x w| *
          (siteDist x w : ℝ) ^ 2 * Real.exp (a * siteDist x w / g.L))
        (fun _ _ => by positivity) (Finset.mem_univ y)).trans (hprec.2.2.1 x)
      have h2 : |g.A D.φ D.incoming.K x y| * Real.exp (a * siteDist x y / g.L) ≤ B := by
        refine le_trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)) h
        exact le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ hd)
      rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
      linarith
  have hδ : (siteDist (g.index x) (g.index y) : ℝ) - 2 ≤ siteDist x y / g.L := by
    rw [le_div_iff₀ hLpos, mul_comm]
    exact Pred.Distance.finite_index_dist g hg x y
  refine h1.trans ?_
  rw [mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by linarith)
  have h := mul_le_mul_of_nonneg_left hδ ha.le
  rw [mul_div_assoc]
  linarith

/-- The weighted row sum of the precision matrix. -/
theorem prec_row {g : Grid} {d : ℕ} (hg : g.Legal) (hL : 10 ≤ g.L) (D : ConditionalData g d)
    (hbump : IsBump D.φ) {c B a csp s S : ℝ} (hB : 0 < B) (ha : 0 < a)
    (hprec : D.Precision c B a) (hquad : IsQuadratic c B csp D.incoming.K) (hs : s ≤ a / 2)
    (hS : ∀ (R : ℕ) [NeZero R] (x : Site R R),
      ∑ y, (1 + (siteDist x y : ℝ)) ^ 0 * Real.exp (-(a / 2) * siteDist x y) ≤ S) (x : g.X) :
    ∑ y, |g.A D.φ D.incoming.K x y| * Real.exp (s * siteDist (g.index x) (g.index y)) ≤
      (B + 1) * Real.exp (2 * a) * ((g.L + 1 : ℝ) ^ 2 * S) := by
  have h (y : g.X) : |g.A D.φ D.incoming.K x y| *
        Real.exp (s * siteDist (g.index x) (g.index y)) ≤
      (B + 1) * Real.exp (2 * a) *
        Real.exp (-(a / 2) * siteDist (g.index x) (g.index y)) := by
    refine (mul_le_mul_of_nonneg_right
      (prec_entry hg hL D hbump hB ha hprec hquad x y) (Real.exp_nonneg _)).trans ?_
    rw [mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
      (mul_nonneg (by linarith) (Real.exp_nonneg _))
    have hd : (0 : ℝ) ≤ siteDist (g.index x) (g.index y) := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_right hs hd]
  refine (Finset.sum_le_sum fun y _ => h y).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (col_sum g hg hS (g.index x))
    (mul_nonneg (by linarith) (Real.exp_nonneg _))

end SigmaModel.RegularPotentialJets
