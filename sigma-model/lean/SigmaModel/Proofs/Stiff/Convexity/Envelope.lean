module

public import SigmaModel.Proofs.Stiff.Convexity.RegularJets
public import SigmaModel.Statements.Stiff.Inverse
public import SigmaModel.Proofs.Compact.Margins.Grid
public import SigmaModel.Proofs.Compact.Minimum.Geometry
public import SigmaModel.Proofs.Gap.Geometry

/-!
# The Hessian envelope of the conditional potentials

p.cpt.inverse, P2:L2536, L2542. The precision matrix, a block-exponential remainder and a
diagonal wall term: row sums, weighted second moment and the resulting convexity.
-/

public section

namespace SigmaModel.ConditionalConvexity

open Finset SigmaModel.Compact SigmaModel.Stiff

variable {g : Grid} {d : ℕ}

/-- Row sums of the block exponential on the fine torus. -/
theorem row_exp (hg : g.Legal) {r : ℝ} (hr : 0 < r) (x : g.X) :
    ∑ y, Real.exp (-r * siteDist (g.index x) (g.index y)) ≤
      ((g.L : ℝ)+1)^2 * DriftHighPrediction.latticeExpSum r := by
  have h := CompactMinimumTools.fine_exp_mass g ((g.L+1)^2) (CompactMargins.block_card g hg)
    hr (g.index x)
  push_cast at h
  refine le_of_eq_of_le (sum_congr rfl fun y _ => ?_) h
  rw [Bg.PathGeometry.dist_comm]

theorem latticeExpSum_nonneg (r : ℝ) : 0 ≤ DriftHighPrediction.latticeExpSum r :=
  tsum_nonneg fun _ => (Real.exp_pos _).le

/-- The constant of the weighted second moment of the block exponential. -/
@[expose] noncomputable def momentConst (L : ℕ) (r : ℝ) : ℝ :=
  ((L : ℝ)+1)^4 * (32/r^2) * Real.exp r * DriftHighPrediction.latticeExpSum (r/2)

theorem momentConst_nonneg (L : ℕ) (r : ℝ) : 0 ≤ momentConst L r := by
  have := latticeExpSum_nonneg (r/2)
  unfold momentConst
  positivity

/-- The weighted second moment of the block exponential in fine distance. -/
theorem moment_exp (hg : g.Legal) {r c : ℝ} (hr : 0 < r) (hc : c ≤ r/8) (x : g.X) :
    ∑ y, Real.exp (-r * siteDist (g.index x) (g.index y)) * (siteDist x y : ℝ)^2 *
      Real.exp (c * siteDist x y / g.L) ≤ momentConst g.L r := by
  have hL : (1 : ℝ) ≤ g.L := by
    have := hg.2.1
    exact_mod_cast (by omega : 1 ≤ g.L)
  have hL0 : (0 : ℝ) < g.L := by linarith
  have key : ∀ y : g.X, Real.exp (-r * siteDist (g.index x) (g.index y)) *
      (siteDist x y : ℝ)^2 * Real.exp (c * siteDist x y / g.L) ≤
      (((g.L : ℝ)+1)^2 * (32/r^2) * Real.exp r) *
        Real.exp (-(r/2) * siteDist (g.index x) (g.index y)) := by
    intro y
    set n : ℝ := (siteDist (g.index x) (g.index y) : ℝ) with hn
    have hn0 : 0 ≤ n := Nat.cast_nonneg _
    have hd : (siteDist x y : ℝ) ≤ ((g.L : ℝ)+1) * (n+2) := by
      have h := Gap.fineDistance g hg x y
      rw [hn]
      exact_mod_cast h
    have hd0 : (0 : ℝ) ≤ siteDist x y := Nat.cast_nonneg _
    set t := r * (n+2) / 4 with ht
    have ht0 : 0 ≤ t := by positivity
    have h1 : (siteDist x y : ℝ)^2 ≤ ((g.L : ℝ)+1)^2 * (n+2)^2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ hd0 hd 2
    have h2 : (n+2)^2 ≤ 32/r^2 * Real.exp t := by
      have h := Real.quadratic_le_exp_of_nonneg ht0
      have h' : t^2/2 ≤ Real.exp t := by linarith
      have e : (n+2)^2 = 32/r^2 * (t^2/2) := by
        rw [ht]
        field_simp
        ring
      rw [e]
      exact mul_le_mul_of_nonneg_left h' (by positivity)
    have h3 : c * siteDist x y / g.L ≤ t := by
      rw [div_le_iff₀ hL0]
      have h4 : c * siteDist x y ≤ r/8 * (((g.L : ℝ)+1) * (n+2)) :=
        mul_le_mul hc hd hd0 (by positivity)
      have h5 : r/8 * (((g.L : ℝ)+1) * (n+2)) ≤ r/8 * ((2 * (g.L : ℝ)) * (n+2)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith)
          (by linarith)) (by positivity)
      refine h4.trans (h5.trans_eq ?_)
      rw [ht]
      ring
    calc _ ≤ Real.exp (-r * n) * (((g.L : ℝ)+1)^2 * (32/r^2 * Real.exp t)) * Real.exp t := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left (h1.trans
            (mul_le_mul_of_nonneg_left h2 (by positivity))) (Real.exp_pos _).le)
            (Real.exp_le_exp.mpr h3) (Real.exp_pos _).le (by positivity)
      _ = (((g.L : ℝ)+1)^2 * (32/r^2)) * (Real.exp (-r * n) * Real.exp t * Real.exp t) := by
          ring
      _ = _ := by
          rw [mul_assoc (((g.L : ℝ)+1)^2 * (32/r^2)), ← Real.exp_add, ← Real.exp_add,
            ← Real.exp_add]
          congr 2
          rw [ht]
          ring
  refine (sum_le_sum fun y _ => key y).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (row_exp hg (half_pos hr) x) (by positivity)).trans_eq ?_
  unfold momentConst
  ring

/-- The envelope: the precision matrix, a block exponential and a diagonal term. -/
@[expose] noncomputable def envelope (A : Matrix g.X g.X ℝ) (r ε κ : ℝ) (x y : g.X) : ℝ :=
  |A x y| + ε * Real.exp (-r * siteDist (g.index x) (g.index y)) + if x = y then κ else 0

theorem envelope_nonneg (A : Matrix g.X g.X ℝ) (r : ℝ) {ε κ : ℝ} (hε : 0 ≤ ε) (hκ : 0 ≤ κ)
    (x y : g.X) : 0 ≤ envelope A r ε κ x y := by
  unfold envelope
  have : (0 : ℝ) ≤ if x = y then κ else 0 := by split_ifs <;> simp [hκ]
  have := mul_nonneg hε (Real.exp_pos (-r * siteDist (g.index x) (g.index y))).le
  have := abs_nonneg (A x y)
  linarith

theorem envelope_symm (A : Matrix g.X g.X ℝ) (hA : A.transpose = A) (r ε κ : ℝ) (x y : g.X) :
    envelope A r ε κ x y = envelope A r ε κ y x := by
  unfold envelope
  rw [show A y x = A x y from congrFun (congrFun hA x) y,
    Bg.PathGeometry.dist_comm (g.index x)]
  simp only [eq_comm]

theorem envelope_moment (hg : g.Legal) (A : Matrix g.X g.X ℝ) {r ε κ c a B : ℝ} (hr : 0 < r)
    (hε : 0 ≤ ε) (hc : c ≤ r/8) (hca : c ≤ a)
    (hA : ∀ x, ∑ y, |A x y| * (siteDist x y : ℝ)^2 *
      Real.exp (a * siteDist x y / g.L) ≤ B) (x : g.X) :
    ∑ y, envelope A r ε κ x y * (siteDist x y : ℝ)^2 *
      Real.exp (c * siteDist x y / g.L) ≤ B + ε * momentConst g.L r := by
  have hsplit : ∀ y, envelope A r ε κ x y * (siteDist x y : ℝ)^2 *
      Real.exp (c * siteDist x y / g.L) =
      |A x y| * (siteDist x y : ℝ)^2 * Real.exp (c * siteDist x y / g.L) +
      ε * (Real.exp (-r * siteDist (g.index x) (g.index y)) * (siteDist x y : ℝ)^2 *
        Real.exp (c * siteDist x y / g.L)) := by
    intro y
    have h0 : (if x = y then κ else 0) * (siteDist x y : ℝ)^2 = 0 := by
      split_ifs with h
      · subst h
        simp [siteDist]
      · rw [zero_mul]
    unfold envelope
    rw [add_mul, h0, add_zero]
    ring
  simp only [hsplit]
  rw [sum_add_distrib, ← mul_sum]
  refine add_le_add ((sum_le_sum fun y _ => ?_).trans (hA x))
    (mul_le_mul_of_nonneg_left (moment_exp hg hr hc x) hε)
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hca (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

/-- The facts about one potential which the statement asks for, from its envelope. -/
theorem envelope_facts (hg : g.Legal) (A : Matrix g.X g.X ℝ) (hAs : A.transpose = A)
    {r ε κ c a B cl : ℝ} (hr : 0 < r) (hε : 0 ≤ ε) (hκ : 0 ≤ κ) (hc0 : 0 < c)
    (hc : c ≤ r/8) (hca : c ≤ a) (hcl : c ≤ cl/4) (hB : 0 ≤ B)
    (hA : ∀ x, ∑ y, |A x y| * (siteDist x y : ℝ)^2 *
      Real.exp (a * siteDist x y / g.L) ≤ B)
    (hmom : ε * momentConst g.L r ≤ 1)
    (hrow : ε * (((g.L : ℝ)+1)^2 * DriftHighPrediction.latticeExpSum r) ≤
      cl / (g.L : ℝ)^2 / 2)
    (W : EuclidCoords g.X d → ℝ) (hW : Bg.HasPolynomialJets W)
    (hb : ∀ z, BlockBound (fderiv ℝ (fderiv ℝ W) z) (envelope A r ε κ))
    (hlow : ∀ z h, cl / (g.L : ℝ)^2 * ∑ x, ‖siteL x h‖ ^ 2 -
      ε * (((g.L : ℝ)+1)^2 * DriftHighPrediction.latticeExpSum r) * ∑ x, ‖siteL x h‖ ^ 2 ≤
        fderiv ℝ (fderiv ℝ W) z h h) :
    EuclidPotential W (c / (g.L : ℝ)^2) ∧ ConditionalRange c (B+1) W ∧
      (letI := CompactMinimumTools.siteMetric g.fine
       EuclidRange W (envelope A r ε κ) (c / g.L) (B+1)) := by
  have hL : (0 : ℝ) < g.L := by
    have := hg.2.1
    exact_mod_cast (by omega : 0 < g.L)
  have hmoment : ∀ x, ∑ y, envelope A r ε κ x y * (siteDist x y : ℝ)^2 *
      Real.exp (c * siteDist x y / g.L) ≤ B+1 := fun x =>
    (envelope_moment hg A hr hε hc hca hA x).trans (by linarith)
  have hcont : ContDiff ℝ 2 W := hW.1.of_le (by exact WithTop.coe_le_coe.mpr le_top)
  have hblock : ∀ z x y (v w : Amb d),
      |∑ i, ∑ j, v i * euclidHess W z (x,i) (y,j) * w j| ≤
        envelope A r ε κ x y * ‖v‖ * ‖w‖ := by
    intro z x y v w
    rw [block_sum_eq hcont]
    exact hb z x y _ _
  refine ⟨?_, ⟨envelope A r ε κ, fun x y => ⟨envelope_nonneg A r hε hκ x y,
    envelope_symm A hAs r ε κ x y⟩, hblock, hmoment⟩, ?_⟩
  · refine potential_of_envelope W hW (by positivity) _ hb fun z h => ?_
    refine le_trans ?_ (hlow z h)
    rw [← sub_mul]
    refine mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun _ _ => sq_nonneg _)
    have h1 : c / (g.L : ℝ)^2 ≤ cl / (g.L : ℝ)^2 / 4 := by
      rw [show cl / (g.L : ℝ)^2 / 4 = cl/4 / (g.L : ℝ)^2 by ring]
      exact div_le_div_of_nonneg_right hcl (sq_nonneg _)
    have h2 : (0 : ℝ) ≤ c / (g.L : ℝ)^2 := by positivity
    linarith
  · let := CompactMinimumTools.siteMetric g.fine
    refine ⟨div_pos hc0 hL, by linarith, fun x y => ⟨envelope_nonneg A r hε hκ x y,
      envelope_symm A hAs r ε κ x y⟩, fun z x y v w => hblock z x y _ _, fun x => ?_⟩
    refine le_trans (le_of_eq (sum_congr rfl fun y _ => ?_)) (hmoment x)
    change (siteDist x y : ℝ)^2 * Real.exp (c / g.L * siteDist x y) * envelope A r ε κ x y = _
    rw [div_mul_eq_mul_div]
    ring

end SigmaModel.ConditionalConvexity
