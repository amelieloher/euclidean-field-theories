module

public import SigmaModel.Defs.Obs.Class
import SigmaModel.Proofs.Loc.SiteSums.PlaneGeometry

/-! Absolute row bounds and the sum of changes of the bond-root field (L2890). -/

public section

namespace SigmaModel.LocSiteSums

variable {G : Type} [AddCommGroup G] [Fintype G] (T : Periods G)
variable {n L : ℕ} [NeZero L] {φ : ℝ → ℝ} {S : StepGeometry} {C : ℝ}

private theorem unweighted_rows (hv : S.IsValid φ L C) (i : ℕ) (μ : Fin 2) :
    Summable (fun y : Site 0 0 => ∑ ν, |S.edge i y μ ν|) ∧
      (∑' y : Site 0 0, ∑ ν, |S.edge i y μ ν|) ≤ C := by
  have hrow (Y : Finset (Site 0 0)) : (∑ y ∈ Y, ∑ ν, |S.edge i y μ ν|) ≤ C := by
    refine (Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun ν _ => ?_).trans (hv.bound i μ Y)
    exact le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_exp (by
      have := hv.pos.2.2
      positivity))
  have hs := summable_of_sum_le (fun y => Finset.sum_nonneg fun ν _ =>
    abs_nonneg (S.edge i y μ ν)) hrow
  exact ⟨hs, hs.tsum_le_of_sum_le hrow⟩

private theorem row_summable (hv : S.IsValid φ L C) (i : ℕ)
    (q : Config (Site 0 0) n) (e : Bond 0) :
    Summable (fun y : Site 0 0 => ‖∑ ν, S.edge i y e.2 ν • bondDiff q (e.1 + y, ν)‖) := by
  refine ((unweighted_rows hv i e.2).1.mul_right 2).of_nonneg_of_le
    (fun _ => norm_nonneg _) ?_
  intro y
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun ν _ => ?_
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (plane_chord_le_two _ _) (abs_nonneg _)

theorem root_norm_le (hv : S.IsValid φ L C) (i : ℕ)
    (q : Config (Site 0 0) n) (e : Bond 0) : ‖S.apply i (bondDiff q) e‖ ≤ 2 * C := by
  calc
    _ ≤ ∑' y : Site 0 0, ‖∑ ν, S.edge i y e.2 ν • bondDiff q (e.1 + y, ν)‖ :=
      norm_tsum_le_tsum_norm (row_summable hv i q e)
    _ ≤ ∑' y : Site 0 0, (∑ ν, |S.edge i y e.2 ν|) * 2 := by
      refine (row_summable hv i q e).tsum_le_tsum (fun y => ?_)
        ((unweighted_rows hv i e.2).1.mul_right 2)
      refine (norm_sum_le _ _).trans ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun ν _ => ?_
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (plane_chord_le_two _ _) (abs_nonneg _)
    _ ≤ 2 * C := by
      rw [tsum_mul_right, mul_comm _ (2 : ℝ)]
      exact mul_le_mul_of_nonneg_left (unweighted_rows hv i e.2).2 (by norm_num)

omit [Fintype G] in
open Classical in
private theorem chord_change_bound
    {q q' : Config G n} {x : G} (hq : Set.EqOn q q' ({x} : Set G)ᶜ)
    (o : G) (y : Site 0 0) (ν : Fin 2) :
    let e : Bond 0 := (toPlane (T.lift o) + y, ν)
    let d := T.proj (toLattice y)
    ‖bondDiff (T.extend q) e - bondDiff (T.extend q') e‖ ≤
      (if o + d = x then 4 else 0) + (if o + (d + T.step ν) = x then 4 else 0) := by
  dsimp only
  have hp : T.proj (toLattice (toPlane (T.lift o) + y)) = o + T.proj (toLattice y) := by
    rw [toLattice_add, toLattice_toPlane, map_add, T.proj_lift]
  have ht : T.proj (toLattice (Bond.tip (toPlane (T.lift o) + y, ν))) =
      o + (T.proj (toLattice y) + T.step ν) := by
    rw [planeTip_proj]
    exact (congrArg (· + T.step ν) hp).trans (add_assoc _ _ _)
  have h4 : ∀ e : Bond 0, ‖bondDiff (T.extend q) e - bondDiff (T.extend q') e‖ ≤ 4 :=
    fun e => (norm_sub_le _ _).trans (by
      have hq₂ := plane_chord_le_two (T.extend q) e
      have hq'₂ := plane_chord_le_two (T.extend q') e
      linarith)
  split_ifs with h₁ h₂ h₂
  · exact (h4 _).trans (by norm_num)
  · simpa using h4 _
  · simpa using h4 _
  · rw [bondDiff_eq_of_ne T hq _ (fun h => h₁ (hp ▸ h)) (fun h => h₂ (ht ▸ h)),
      sub_self, norm_zero, add_zero]

theorem root_differences_sum_le (hv : S.IsValid φ L C) (i : ℕ)
    {q q' : Config G n} {x : G} (hq : Set.EqOn q q' ({x} : Set G)ᶜ) :
    (∑ e : EdgeOf G, ‖S.apply i (bondDiff (T.extend q)) (T.liftBond e) -
      S.apply i (bondDiff (T.extend q')) (T.liftBond e)‖) ≤ 16 * C := by
  classical
  have hμ (μ : Fin 2) :
      (∑ o : G, ‖S.apply i (bondDiff (T.extend q)) (T.liftBond (o, μ)) -
        S.apply i (bondDiff (T.extend q')) (T.liftBond (o, μ))‖) ≤ 8 * C := by
    let f (p : Config G n) (o : G) (y : Site 0 0) :=
      ∑ ν, S.edge i y μ ν • bondDiff (T.extend p) (toPlane (T.lift o) + y, ν)
    have hs (p : Config G n) (o : G) : Summable (fun y => ‖f p o y‖) :=
      row_summable hv i (T.extend p) (T.liftBond (o, μ))
    let g (o : G) (y : Site 0 0) := ‖f q o y - f q' o y‖
    have hg (o : G) : Summable (g o) :=
      ((hs q o).add (hs q' o)).of_nonneg_of_le (fun _ => norm_nonneg _) (fun _ => norm_sub_le _ _)
    have hdiff (o : G) : ‖S.apply i (bondDiff (T.extend q)) (T.liftBond (o, μ)) -
        S.apply i (bondDiff (T.extend q')) (T.liftBond (o, μ))‖ ≤ ∑' y, g o y := by
      change ‖(∑' y, f q o y) - (∑' y, f q' o y)‖ ≤ _
      rw [← (hs q o).of_norm.tsum_sub (hs q' o).of_norm]
      exact norm_tsum_le_tsum_norm (hg o)
    have hy (y : Site 0 0) : (∑ o : G, g o y) ≤ (∑ ν, |S.edge i y μ ν|) * 8 := by
      let d := T.proj (toLattice y)
      let W (ν : Fin 2) (o : G) := |S.edge i y μ ν| *
        ((if o + d = x then 4 else 0) + (if o + (d + T.step ν) = x then 4 else 0))
      have ho (o : G) : g o y ≤ ∑ ν, W ν o := by
        dsimp only [g, f]
        rw [← Finset.sum_sub_distrib]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ν _ => ?_)
        rw [← smul_sub, norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (chord_change_bound T hq o y ν) (abs_nonneg _)
      refine (Finset.sum_le_sum fun o _ => ho o).trans ?_
      rw [Finset.sum_comm, Finset.sum_mul]
      refine Finset.sum_le_sum fun ν _ => ?_
      simp only [W, ← Finset.mul_sum, Finset.sum_add_distrib, sum_shift_indicator]
      norm_num
    calc
      _ ≤ ∑ o : G, ∑' y, g o y := Finset.sum_le_sum fun o _ => hdiff o
      _ = ∑' y, ∑ o : G, g o y := (Summable.tsum_finsetSum fun o _ => hg o).symm
      _ ≤ ∑' y : Site 0 0, (∑ ν, |S.edge i y μ ν|) * 8 :=
        (summable_sum fun o _ => hg o).tsum_le_tsum hy ((unweighted_rows hv i μ).1.mul_right 8)
      _ ≤ 8 * C := by
        rw [tsum_mul_right, mul_comm _ (8 : ℝ)]
        exact mul_le_mul_of_nonneg_left (unweighted_rows hv i μ).2 (by norm_num)
  rw [Fintype.sum_prod_type_right]
  calc
    _ ≤ ∑ _ : Fin 2, 8 * C := Finset.sum_le_sum fun μ _ => hμ μ
    _ = _ := by simp; ring

end SigmaModel.LocSiteSums
