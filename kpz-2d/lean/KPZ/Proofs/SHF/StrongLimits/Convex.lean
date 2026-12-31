module

public import KPZ.Proofs.SHF.KernelLimit.FunctionsConvex
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Continuous

/-!
# Two convex functions that are close at finitely many points (SHF paper, Lemma 7.3(i))

Source: the proof of Lemma 7.3(i), `paper-shf/sections/07-polymer.tex:144`: "finite convex
functions that converge on a dense set converge uniformly on compact sets [Rockafellar, Theorem
10.8]". The quantitative form used here: a convex function `h` on `ℝ² × ℝ²` is Lipschitz on the
closed ball of radius `M + 1` with the constant `convexLip M h = 2 (2|h(0)| + ∑_v |h(v)|)`, the sum
over the vertices of the cube `[-(M+3), M+3]⁴` (copied from the private lemmas of
`KernelLimit/FunctionsTight.lean`). So for two convex functions `F`, `G` and a point `n` of the
ball, `|F w - G w| ≤ |F n - G n| + (convexLip M F + convexLip M G) |w - n|` (`abs_sub_le_net`),
and `convexLip M F ≤ convexLip M G + 2 (2|F 0 - G 0| + ∑_v |F v - G v|)` (`convexLip_le`).
-/

open Set Metric

namespace KPZ.SHF.StrongLimitsProof

/-- The vertices of the cube `[-r, r]⁴`. -/
public def cubeVertices (r : ℕ) : Finset (Fin 4 → ℤ) :=
  Fintype.piFinset fun _ => {-(r : ℤ), (r : ℤ)}

private theorem exists_pairCoords_le (w : Plane × Plane) :
    ∃ w₄ : Fin 4 → ℝ, pairCoords w₄ = w ∧ ∀ i, |w₄ i| ≤ ‖w‖ := by
  refine ⟨Fin.append (fun i => w.1 i) (fun i => w.2 i), ?_, fun i => ?_⟩
  · apply Prod.ext
    · apply WithLp.ofLp_injective
      funext i
      exact Fin.append_left _ _ i
    · apply WithLp.ofLp_injective
      funext i
      exact Fin.append_right _ _ i
  · refine Fin.addCases (m := 2) (n := 2) (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left, ← Real.norm_eq_abs]
      exact (PiLp.norm_apply_le w.1 j).trans (norm_fst_le w)
    · rw [Fin.append_right, ← Real.norm_eq_abs]
      exact (PiLp.norm_apply_le w.2 j).trans (norm_snd_le w)

variable {h : Plane × Plane → ℝ}

/-- A convex function on the ball of radius `r` is at most its values at the vertices. -/
private theorem le_sum_vertices (hh : ConvexOn ℝ univ h) (r : ℕ) {w : Plane × Plane}
    (hw : ‖w‖ ≤ r) : h w ≤ ∑ m ∈ cubeVertices r, |h (gridPoint m)| := by
  obtain ⟨w₄, rfl, hb⟩ := exists_pairCoords_le w
  have hH : ConvexOn ℝ univ (h ∘ pairCoords) := by
    simpa only [preimage_univ] using hh.comp_linearMap pairCoords
  have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hmem : w₄ ∈ convexHull ℝ (Set.pi univ fun _ => ({-(r : ℝ), (r : ℝ)} : Set ℝ)) := by
    refine mem_convexHull_pi fun i _ => ?_
    rw [convexHull_pair, segment_eq_Icc (by linarith)]
    have := abs_le.1 ((hb i).trans hw)
    exact ⟨this.1, this.2⟩
  obtain ⟨v, hv, hwv⟩ := hH.exists_ge_of_mem_convexHull (subset_univ _) hmem
  let m : Fin 4 → ℤ := fun i => if v i = r then (r : ℤ) else -(r : ℤ)
  have hvm : v = fun i => ((m i : ℤ) : ℝ) := funext fun i => by
    by_cases h2 : v i = r
    · simp [m, h2]
    · rcases hv i (mem_univ i) with h1 | h1
      · simp [m, h1]
      · exact absurd h1 h2
  have hmV : m ∈ cubeVertices r := Fintype.mem_piFinset.2 fun i => by
    simp only [m]
    split_ifs <;> simp
  calc h (pairCoords w₄) = (h ∘ pairCoords) w₄ := rfl
    _ ≤ (h ∘ pairCoords) v := hwv
    _ = h (gridPoint m) := by rw [hvm]; rfl
    _ ≤ |h (gridPoint m)| := le_abs_self _
    _ ≤ ∑ m ∈ cubeVertices r, |h (gridPoint m)| :=
        Finset.single_le_sum (f := fun m => |h (gridPoint m)|) (fun _ _ => abs_nonneg _) hmV

/-- The two-sided bound on the ball of radius `r`. -/
private theorem abs_le_vertices (hh : ConvexOn ℝ univ h) (r : ℕ) {w : Plane × Plane}
    (hw : ‖w‖ ≤ r) : |h w| ≤ 2 * |h 0| + ∑ m ∈ cubeVertices r, |h (gridPoint m)| := by
  have hup := le_sum_vertices hh r hw
  have hdown := le_sum_vertices hh r (w := -w) (by rwa [norm_neg])
  have hmid := hh.2 (mem_univ w) (mem_univ (-w)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rw [smul_neg, add_neg_cancel, smul_eq_mul, smul_eq_mul] at hmid
  have h0 := neg_abs_le (h 0)
  rw [abs_le]
  constructor <;> nlinarith [abs_nonneg (h 0)]

/-- The Lipschitz constant of a convex function on the closed ball of radius `M + 1`. -/
@[expose] public noncomputable def convexLip (M : ℕ) (h : Plane × Plane → ℝ) : ℝ :=
  2 * (2 * |h 0| + ∑ m ∈ cubeVertices (M + 3), |h (gridPoint m)|)

public theorem convexLip_nonneg (M : ℕ) (h : Plane × Plane → ℝ) : 0 ≤ convexLip M h := by
  unfold convexLip
  positivity

/-- **The modulus of a convex function** on the closed ball of radius `M + 1`. -/
public theorem abs_sub_le_of_convexOn (hh : ConvexOn ℝ univ h) (M : ℕ) {x y : Plane × Plane}
    (hx : ‖x‖ ≤ (M : ℝ) + 1) (hy : ‖y‖ ≤ (M : ℝ) + 1) :
    |h x - h y| ≤ convexLip M h * dist x y := by
  set A := 2 * |h 0| + ∑ m ∈ cubeVertices (M + 3), |h (gridPoint m)|
  have hA : 0 ≤ A := by positivity
  have hL := (hh.subset (subset_univ _)
    (convex_ball (0 : Plane × Plane) ((M + 3 : ℕ) : ℝ))).lipschitzOnWith_of_abs_le
    one_pos (M := A) fun a ha => abs_le_vertices hh (M + 3) (by
      rw [dist_zero_right] at ha
      exact ha.le)
  have hsub : closedBall (0 : Plane × Plane) ((M : ℝ) + 1) ⊆
      ball (0 : Plane × Plane) (((M + 3 : ℕ) : ℝ) - 1) :=
    closedBall_subset_ball (by push_cast; linarith)
  have hd := hL.dist_le_mul x (hsub (mem_closedBall_zero_iff.2 hx)) y
    (hsub (mem_closedBall_zero_iff.2 hy))
  rw [Real.dist_eq, div_one, Real.coe_toNNReal _ (by positivity)] at hd
  exact hd

variable {F G : Plane × Plane → ℝ}

/-- Comparison of two convex functions through a nearby point `n`. -/
public theorem abs_sub_le_net (hF : ConvexOn ℝ univ F) (hG : ConvexOn ℝ univ G) (M : ℕ)
    {w n : Plane × Plane} (hw : ‖w‖ ≤ (M : ℝ) + 1) (hn : ‖n‖ ≤ (M : ℝ) + 1) :
    |F w - G w| ≤ |F n - G n| + (convexLip M F + convexLip M G) * dist w n := by
  have h1 := abs_sub_le_of_convexOn hF M hw hn
  have h2 := abs_sub_le_of_convexOn hG M hw hn
  have h3 : |F w - G w| ≤ |F w - F n| + |F n - G n| + |G n - G w| := by
    have := abs_add_three (F w - F n) (F n - G n) (G n - G w)
    rwa [show F w - F n + (F n - G n) + (G n - G w) = F w - G w by ring] at this
  rw [abs_sub_comm (G n)] at h3
  nlinarith

/-- The Lipschitz constant of `F` is at most that of `G` plus the differences at the vertices. -/
public theorem convexLip_le (M : ℕ) :
    convexLip M F ≤ convexLip M G +
      2 * (2 * |F 0 - G 0| + ∑ m ∈ cubeVertices (M + 3), |F (gridPoint m) - G (gridPoint m)|) := by
  unfold convexLip
  have h0 : |F 0| ≤ |G 0| + |F 0 - G 0| := by
    have := abs_add_le (G 0) (F 0 - G 0)
    rwa [add_sub_cancel] at this
  have hs : ∑ m ∈ cubeVertices (M + 3), |F (gridPoint m)| ≤
      ∑ m ∈ cubeVertices (M + 3), |G (gridPoint m)| +
        ∑ m ∈ cubeVertices (M + 3), |F (gridPoint m) - G (gridPoint m)| := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun m _ => ?_
    have := abs_add_le (G (gridPoint m)) (F (gridPoint m) - G (gridPoint m))
    rwa [add_sub_cancel] at this
  linarith

/-- A finite `r`-net of the closed ball of radius `M + 1`. -/
public theorem exists_net (M : ℕ) {r : ℝ} (hr : 0 < r) :
    ∃ N : Finset (Plane × Plane), (∀ n ∈ N, ‖n‖ ≤ (M : ℝ) + 1) ∧
      ∀ w : Plane × Plane, ‖w‖ ≤ (M : ℝ) + 1 → ∃ n ∈ N, dist w n < r := by
  obtain ⟨t, hts, htf, hcov⟩ := (isCompact_closedBall (0 : Plane × Plane) ((M : ℝ) + 1)).finite_cover_balls hr
  refine ⟨htf.toFinset, fun n hn => ?_, fun w hw => ?_⟩
  · exact mem_closedBall_zero_iff.1 (hts (htf.mem_toFinset.1 hn))
  · obtain ⟨n, hn, hwn⟩ := mem_iUnion₂.1 (hcov (mem_closedBall_zero_iff.2 hw))
    exact ⟨n, htf.mem_toFinset.2 hn, hwn⟩

end KPZ.SHF.StrongLimitsProof
