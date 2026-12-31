module

public import YMFlow.M456.Statements.Local
public import YMFlow.M456.Proofs.RootComparisons.Transport
public import YMFlow.M456.Proofs.RootComparisons.DerivAlg
public import YMFlow.Lib.Misc.Misc01
public import YMFlow.Lib.Misc.Misc11
public import YMFlow.Lib.SUChart.SUChart03
public import YMFlow.Lib.SUChart.SUChart07
public import YMFlow.Lib.Torus.Torus02
import YMFlow.Lib.Resolvent.Resolvent06
public import YMFlow.Lib.SUChart.SUChart02

/-!
# x.rootcomparisons: the function `F_{p,ξ}` in the tree gauge

`F_{p,ξ}(W) = ⟪pr(P_W W(p) P_W⁻¹), ξ⟫` with `P_W = W[z, z+y]`, `y` the corner of `p`; `P_{U^♮} = 1`; the
perturbation `W_X = exp(X at e')U^♮` changes `P` by at most `Σ_i|y_i| ‖e^X - 1‖` and the holonomy by
`(f_{p}(e')`-signed) `e^{±X} - 1` up to `‖e^X - 1‖ (‖U^♮(p) - 1‖ + 2 Σ_{e''∈p} ‖U^♮_{e''} - 1‖)`.
-/

public section

noncomputable section

namespace YMFlow.M456.Proofs.RootComparisons

open YMFlow YMFlow.M456
open scoped Matrix.Norms.Frobenius

variable {N : ℕ} {L : ℕ+}

theorem proj_zero : proj L (0 : Pt ℤ) = 0 := by
  funext i; simp [proj]

/-- The tree gauge at a point of the cube is the product along the path from the root. -/
theorem treeGauge_at {r : ℕ} (hL : 4 * r < (L : ℕ)) (z : Pt (Torus L)) {b : Pt ℤ} (hb : InCube 0 r b)
    (W : Field (Torus L) (SU N)) : torusTreeGauge z r W (z + proj L b) = pathProd W z b := by
  have h0 : InCube 0 r (0 : Pt ℤ) := fun i => by simp
  have e : (fun i => ((z + proj L b) i - z i).valMinAbs) = b := by
    funext i
    have := valMinAbs_rel hL z h0 hb i
    rwa [proj_zero, add_zero, Pi.zero_apply, sub_zero] at this
  simp only [torusTreeGauge, e, if_pos hb]

/-- `F_{p,ξ}(W) = ⟪pr(P_W W(p) P_W⁻¹), ξ⟫`. -/
theorem Fpxi_eq {r : ℕ} (hL : 4 * r < (L : ℕ)) (z : Pt (Torus L)) {q : Plaq ℤ} (hq : InCube 0 r q.1)
    (ξ : Lie N) (W : Field (Torus L) (SU N)) :
    Fpxi z r (plaqAt z q) ξ W =
      inner ℝ (skewPart (Lib.SUChart.mat (pathProd W z q.1) * Lib.SUChart.mat (hol W (plaqAt z q)) * star (Lib.SUChart.mat (pathProd W z q.1)))) ξ := by
  unfold Fpxi rootedField
  rw [YMFlow.Lib.Misc.hol_gaugeAct]
  have : (plaqAt z q).1 = z + proj L q.1 := rfl
  rw [this, treeGauge_at hL z hq W]
  rfl

/-- `rootSteps` is empty at a link `(y, i)` with `y_j = 0` for every `j > i`: such a link is in the tree. -/
theorem rootSteps_nil (n : ℕ) (y : Pt ℤ) (i : Dir) (hy : ∀ j : Dir, i < j → y j = 0) : rootSteps n y i = [] := by
  cases n with
  | zero => rfl
  | succ n =>
    have h : ([3, 2, 1, 0] : List Dir).find? (fun i' => decide (i < i' ∧ y i' ≠ 0)) = none := by
      rw [List.find?_eq_none]
      intro j _
      simp only [decide_eq_true_eq, not_and, not_not]
      exact hy j
    simp only [rootSteps, h]

/-- The links of the path from the root to `b` are in the tree. -/
theorem rootSteps_segLink (n : ℕ) (b : Pt ℤ) (k : Dir) (s : ℕ) :
    rootSteps n (segLink (pathPt (0 : Pt ℤ) b k) k (b k) s).1 (segLink (pathPt (0 : Pt ℤ) b k) k (b k) s).2 = [] := by
  refine rootSteps_nil n _ _ fun j hj => ?_
  have hjk : ¬ j < k := fun h => lt_asymm h (by unfold segLink at hj; split_ifs at hj <;> exact hj)
  have hne : j ≠ k := fun h => by subst h; unfold segLink at hj; split_ifs at hj <;> exact lt_irrefl _ hj
  unfold segLink
  split_ifs <;> simp only [sub_eq_add_neg, ← neg_smul, add_smul_unit_apply, pathPt_apply, if_neg hjk,
    if_neg hne] <;> simp

/-- In the tree gauge the path from the root is trivial: its links are one (x.sixth, 13:232). -/
theorem pathProd_rooted (hT : Sixth.TreeClaims N) {r : ℕ} (hr : 1 ≤ r) (hL : 4 * r < (L : ℕ))
    (z : Pt (Torus L)) {b : Pt ℤ} (hb : InCube 0 r b) (U : Field (Torus L) (SU N)) :
    pathProd (rootedField z r U) z b = 1 := by
  have h0 : InCube 0 r (0 : Pt ℤ) := fun i => by simp
  have h := norm_pathProd_sub_one (rootedField z r U) z 0 b
  rw [proj_zero, add_zero] at h
  have hs : (∑ k : Dir, ∑ s ∈ Finset.range (b k).natAbs,
      ‖Lib.SUChart.mat (rootedField z r U (linkAt z (segLink (pathPt (0 : Pt ℤ) b k) k (b k) s))) - 1‖) = 0 := by
    refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun s hs => ?_
    have hin := segLink_inBox h0 (by simpa using hb) k (Finset.mem_range.1 hs)
    rw [((hT.1 L z r hr hL).2.2.2.2 _ hin).2.2 U, rootDecomp, rootSteps_segLink]
    simp
  rw [hs] at h
  exact Subtype.ext (sub_eq_zero.1 (norm_le_zero_iff.1 h))

/-! ## The perturbed field -/

/-- The links of `exp(X at e)V`. -/
theorem expMul_atLink_apply (V : Field (Torus L) (SU N)) (e l : Link (Torus L)) (X : Lie N) :
    expMul (atLink e X) V l = if l = e then expSU X * V l else V l := by
  unfold expMul atLink
  split_ifs with h
  · subst h; rw [Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne h, YMFlow.Lib.SUChart.expSU_zero', one_mul]

theorem norm_expMul_link_sub (V : Field (Torus L) (SU N)) (e l : Link (Torus L)) (X : Lie N) :
    ‖Lib.SUChart.mat (expMul (atLink e X) V l) - Lib.SUChart.mat (V l)‖ ≤ ‖Lib.SUChart.mat (expSU X) - 1‖ := by
  rw [expMul_atLink_apply]
  split_ifs
  · have : Lib.SUChart.mat (expSU X * V l) - Lib.SUChart.mat (V l) = (Lib.SUChart.mat (expSU X) - 1) * Lib.SUChart.mat (V l) := by
      rw [Lib.Resolvent.mat_mul, Matrix.sub_mul, Matrix.one_mul]
    rw [this, norm_mul_right]
  · simp

theorem norm_pathProd_perturb (V : Field (Torus L) (SU N)) (e : Link (Torus L)) (X : Lie N)
    (z : Pt (Torus L)) (b : Pt ℤ) :
    ‖Lib.SUChart.mat (pathProd (expMul (atLink e X) V) z b) - Lib.SUChart.mat (pathProd V z b)‖ ≤
      (∑ k, ((b k).natAbs : ℝ)) * ‖Lib.SUChart.mat (expSU X) - 1‖ := by
  refine (norm_pathProd_sub V (expMul (atLink e X) V) z b).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ => ?_
  refine (Finset.sum_le_sum fun s _ => norm_expMul_link_sub V e _ X).trans (le_of_eq ?_)
  simp

theorem hol_links {R : Type} [CommRing R] (W : Field R (SU N)) (p : Plaq R) :
    hol W p = W (p.links 0) * W (p.links 1) * (W (p.links 2))⁻¹ * (W (p.links 3))⁻¹ := rfl

theorem norm_hol_perturb (V : Field (Torus L) (SU N)) (e : Link (Torus L)) (X : Lie N) (p : Plaq (Torus L)) :
    ‖Lib.SUChart.mat (hol (expMul (atLink e X) V) p) - Lib.SUChart.mat (hol V p)‖ ≤ 4 * ‖Lib.SUChart.mat (expSU X) - 1‖ := by
  rw [hol_links, hol_links]
  set W := expMul (atLink e X) V
  have h := fun l => norm_expMul_link_sub V e l X
  refine (norm_mul_sub_mul _ _ _ _).trans ?_
  rw [norm_inv_sub_inv]
  refine (add_le_add (norm_mul_sub_mul _ _ _ _) le_rfl).trans ?_
  rw [norm_inv_sub_inv]
  refine (add_le_add (add_le_add (norm_mul_sub_mul _ _ _ _) le_rfl) le_rfl).trans ?_
  linarith [h (p.links 0), h (p.links 1), h (p.links 2), h (p.links 3)]

/-! ## Links of plaquettes -/

theorem plaqAt_links (z : Pt (Torus L)) (q : Plaq ℤ) (k : Fin 4) :
    (plaqAt z q).links k = linkAt z (q.links k) := by
  fin_cases k <;> simp [Plaq.links, plaqAt, linkAt, YMFlow.Lib.Misc.proj_add, YMFlow.Lib.Misc.proj_unit, add_assoc]

theorem plaq_links_inj (q : Plaq ℤ) {k k' : Fin 4} (h : q.links k = q.links k') : k = k' := by
  obtain ⟨x, ⟨⟨i, j⟩, hij⟩⟩ := q
  have hne : i ≠ j := ne_of_lt hij
  have hu : ∀ a b : Dir, a ≠ b → (unit a : Pt ℤ) ≠ unit b := fun a b hab h' => by
    have := congrFun h' a; simp [unit, hab] at this
  have hu0 : ∀ a : Dir, x + (unit a : Pt ℤ) ≠ x := fun a h' => by
    have := congrFun h' a; simp [unit] at this
  have hu1 : ∀ a b : Dir, a ≠ b → x + (unit a : Pt ℤ) ≠ x + unit b := fun a b hab h' =>
    hu a b hab (add_left_cancel h')
  fin_cases k <;> fin_cases k' <;> simp_all [Plaq.links, Prod.ext_iff, hne.symm]

theorem linkAt_inj {r : ℕ} (hL : 4 * r < (L : ℕ)) (z : Pt (Torus L)) {f f' : Link ℤ}
    (hf : InCube 0 r f.1) (hf' : InCube 0 r f'.1) (h : linkAt z f = linkAt z f') : f = f' := by
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  refine Prod.ext (funext fun i => ?_) h2
  have := valMinAbs_rel hL z hf hf' i
  simp only [linkAt] at h1
  rw [← h1, sub_self, ZMod.valMinAbs_zero] at this
  omega

end YMFlow.M456.Proofs.RootComparisons
