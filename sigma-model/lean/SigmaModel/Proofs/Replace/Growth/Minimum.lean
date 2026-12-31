module

public import SigmaModel.Proofs.Replace.Growth.Radial
public import SigmaModel.Proofs.Bg.Lattice.Paths.TorusPaths
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! CompactReplaceMinimum, P2:L1302–1305. The objective attains its minimum
on every finite affine Dirichlet space, with the stated first variation. -/

public section

open SigmaModel.Compact SigmaModel.Replace SigmaModel.CompactProfiles
open scoped Matrix

namespace SigmaModel.ReplaceGrowth

noncomputable section

variable {R : ℕ} [NeZero R]

private theorem gradKer_action (f : Site R R → ℝ) (e : Bond R) :
    (∑ x, gradKer (step R R) e x * f x) = f e.tip - f e.1 := by
  classical
  simp [gradKer, Finset.sum_sub_distrib, sub_mul, Bond.tip]

private theorem lap_quadratic (f : Site R R → ℝ) :
    quadratic (lapMatrix R) f = dirichlet f := by
  classical
  unfold quadratic lapMatrix dirichlet
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  conv_lhs => enter [2, y]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  rw [← gradKer_action f e, pow_two, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  ring

private theorem matrixEnergy_coords (K : Matrix (Site R R) (Site R R) ℝ)
    (v : Site R R → Amb 3) :
    matrixEnergy K v = (∑ j : Fin 3, quadratic K (fun x => (v x).ofLp j))/2 := by
  unfold matrixEnergy quadratic
  congr 1
  simp_rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    Finset.mul_sum]
  conv_lhs => enter [2, x]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  ring

private theorem dirichlet_coords (v : Site R R → Amb 3) :
    (∑ j : Fin 3, dirichlet (fun x => (v x).ofLp j)) =
      ∑ e : Bond R, ‖diff v e‖^2 := by
  unfold dirichlet
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  rw [EuclideanSpace.norm_sq_eq]
  simp [diff, Real.norm_eq_abs, sq_abs]

private theorem objective_lower {c C rate : ℝ} (d : Tests) (hd : d.Valid)
    {K : Matrix (Site R R) (Site R R) ℝ} (hK : IsQuadratic c C rate K)
    (v : Site R R → Amb 3) :
    c * (∑ e : Bond R, ‖diff v e‖^2) ≤ objective d c K v := by
  have hcoeff (f : Site R R → ℝ) :
      c * dirichlet f ≤ quadratic (K - c • lapMatrix R) f := by
    have he : quadratic (K - c • lapMatrix R) f =
        quadratic K f - c * quadratic (lapMatrix R) f := by
      unfold quadratic
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, mul_sub, sub_mul,
        Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      ring
    rw [he, lap_quadratic]
    linarith [hK.2.2.1 f]
  have hmatrix : c/2 * (∑ e : Bond R, ‖diff v e‖^2) ≤
      matrixEnergy (K - c • lapMatrix R) v := by
    rw [matrixEnergy_coords, ← dirichlet_coords]
    have hh := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 3)))
      (fun j _ => hcoeff (fun x => (v x).ofLp j))
    rw [← Finset.mul_sum] at hh
    linarith
  have hpen (e : Bond R) : c/2 * ‖diff v e‖^2 ≤ Xi d c (diff v e) := by
    unfold Xi Tests.B
    have hp := penalty_nonneg d.penProfile (s := d.δ) (t := ‖diff v e‖)
      hd.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    nlinarith [mul_nonneg hd.2.2.1.le hp]
  have hh := Finset.sum_le_sum (s := (Finset.univ : Finset (Bond R))) (fun e _ => hpen e)
  rw [← Finset.mul_sum] at hh
  unfold objective
  linarith

private theorem objective_smooth (d : Tests) (c : ℝ)
    (K : Matrix (Site R R) (Site R R) ℝ) :
    ContDiff ℝ 1 (objective d c K) := by
  unfold objective matrixEnergy
  have hs : ContDiff ℝ 1 (Xi d c) := (Xi_smooth d c).of_le (by simp)
  have hdiff (e : Bond R) : ContDiff ℝ 1 (fun v : Site R R → Amb 3 => diff v e) := by
    unfold diff
    fun_prop
  apply ContDiff.add
  · have hh (x y : Site R R) :
        ContDiff ℝ 1 (fun v : Site R R → Amb 3 => inner ℝ (v x) (v y)) :=
      (contDiff_apply ℝ _ x).inner ℝ (contDiff_apply ℝ _ y)
    have hsum : ContDiff ℝ 1 (fun v : Site R R → Amb 3 =>
        ∑ x, ∑ y, (K - c • lapMatrix R) x y * inner ℝ (v x) (v y)) :=
      ContDiff.sum (fun x _ => ContDiff.sum (fun y _ => contDiff_const.mul (hh x y)))
    exact hsum.div contDiff_const (fun _ => by norm_num)
  · exact ContDiff.sum (fun e _ => hs.comp (hdiff e))

open Bg Bg.PathGeometry

omit [NeZero R] in
/-- Any uniform bound for bond differences controls displacement along a shortest path. -/
theorem vector_chord_path (v : Site R R → Amb 3) {u : ℝ}
    (hu : ∀ e : Bond R, ‖diff v e‖ ≤ u) (x y : Site R R) :
    ‖v y - v x‖ ≤ siteDist x y * u := by
  have hs := norm_sum_le Finset.univ (pathIncrement v x y)
  rw [sum_pathIncrement] at hs
  refine hs.trans ?_
  calc
    _ ≤ ∑ j : Fin (coordinatePath (centeredSite (y-x))).length, u := by
      apply Finset.sum_le_sum
      intro j _
      unfold pathIncrement
      dsimp only
      split
      · exact hu (pathBond x y j)
      · rw [norm_neg]
        exact hu (pathBond x y j)
    _ = _ := by simp [path_length]

private theorem objective_ordinary_minimum {c C rate : ℝ} (hc : 0 < c)
    (d : Tests) (hd : d.Valid) {K : Matrix (Site R R) (Site R R) ℝ}
    (hK : IsQuadratic c C rate K) (q : Site R R → Amb 3) (A : Finset (Site R R)) :
    ∃ v : Site R R → Amb 3, (∀ x ∉ A, v x = q x) ∧
      ∀ w, (∀ x ∉ A, w x = q x) → objective d c K v ≤ objective d c K w := by
  classical
  have hnonneg (v : Site R R → Amb 3) : 0 ≤ objective d c K v :=
    (mul_nonneg hc.le (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans
      (objective_lower d hd hK v)
  by_cases he : ∃ o, o ∉ A
  · obtain ⟨o, ho⟩ := he
    let S : Set (Site R R → Amb 3) :=
      {v | (∀ x ∉ A, v x = q x) ∧ objective d c K v ≤ objective d c K q}
    let D := Real.sqrt (objective d c K q / c)
    have hD : 0 ≤ D := Real.sqrt_nonneg _
    have hS : IsClosed S := by
      have heq : IsClosed {v : Site R R → Amb 3 | ∀ x ∉ A, v x = q x} := by
        rw [show {v : Site R R → Amb 3 | ∀ x ∉ A, v x = q x} =
          ⋂ x : {x : Site R R // x ∉ A}, {v | v x.1 = q x.1} by
            ext v
            simp only [Set.mem_ofPred_eq, Set.mem_iInter]
            exact ⟨fun h x => h x.1 x.2, fun h x hx => h ⟨x,hx⟩⟩]
        exact isClosed_iInter fun x => isClosed_eq (continuous_apply _) continuous_const
      exact heq.inter (isClosed_le (objective_smooth d c K).continuous continuous_const)
    have hbd (v : Site R R → Amb 3) (hv : v ∈ S) (e : Bond R) :
        ‖diff v e‖ ≤ D := by
      have hh := objective_lower d hd hK v
      have hq : objective d c K v ≤ objective d c K q := hv.2
      have hh' : ‖diff v e‖^2 ≤ ∑ e : Bond R, ‖diff v e‖^2 :=
        Finset.single_le_sum (f := fun e : Bond R => ‖diff v e‖^2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ e)
      have hle : ‖diff v e‖^2 ≤ objective d c K q / c := by
        apply (le_div_iff₀ hc).2
        nlinarith [mul_le_mul_of_nonneg_left hh' hc.le]
      exact (Real.le_sqrt (norm_nonneg _) (div_nonneg (hnonneg q) hc.le)).2 hle
    let B := ‖q o‖ + (∑ x : Site R R, (siteDist o x : ℝ)) * D
    have hB : 0 ≤ B := by dsimp [B]; positivity
    have hsub : S ⊆ Metric.closedBall (0 : Site R R → Amb 3) B := by
      intro v hv
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hB]
      intro x
      have hp := vector_chord_path v (hbd v hv) o x
      have hq : v o = q o := hv.1 o ho
      calc
        ‖v x‖ ≤ ‖v x - v o‖ + ‖v o‖ := by
          simpa using norm_add_le (v x-v o) (v o)
        _ ≤ (siteDist o x : ℝ)*D + ‖q o‖ := by
          rw [hq] at hp ⊢
          exact add_le_add hp le_rfl
        _ ≤ B := by
          unfold B
          have hs : (siteDist o x : ℝ) ≤ ∑ y : Site R R, (siteDist o y : ℝ) :=
            Finset.single_le_sum (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ x)
          linarith [mul_le_mul_of_nonneg_right hs hD]
    obtain ⟨v, hv, hmin⟩ := (isCompact_closedBall _ _).of_isClosed_subset hS hsub
      |>.exists_isMinOn ⟨q, fun _ _ => rfl, le_rfl⟩
        (objective_smooth d c K).continuous.continuousOn
    refine ⟨v, hv.1, fun w hw => ?_⟩
    by_cases h : objective d c K w ≤ objective d c K q
    · exact hmin (show w ∈ S from ⟨hw,h⟩)
    · exact hv.2.trans (le_of_not_ge h)
  · push Not at he
    refine ⟨0, fun x hx => (hx (he x)).elim, fun w _ => ?_⟩
    have hzero : objective d c K (0 : Site R R → Amb 3) = 0 := by
      simp [objective, matrixEnergy, Xi, diff, Tests.B, penalty]
    rw [hzero]
    exact hnonneg w

end
end SigmaModel.ReplaceGrowth

namespace SigmaModel

open ReplaceGrowth

theorem CompactReplaceMinimum.proof : CompactReplaceMinimum.Stmt := by
  intro c C rate hc _ _ R _ inst d hd K hK q A
  obtain ⟨v, hv, hm⟩ := objective_ordinary_minimum hc d hd hK q A
  refine ⟨v, hv, hm, ?_⟩
  intro z hz
  let γ := fun t : ℝ => v + t • z
  have hγ : HasDerivAt γ z 0 := by
    simpa [γ] using ((hasDerivAt_id (0 : ℝ)).smul_const z).const_add v
  have hγ0 : γ 0 = v := by simp [γ]
  have hh : HasDerivAt (objective d c K ∘ γ)
      (fderiv ℝ (objective d c K) v z) 0 := by
    have hf := ((objective_smooth d c K).differentiable (by norm_num) v).hasFDerivAt
    have hf' : HasFDerivAt (objective d c K) (fderiv ℝ (objective d c K) v) (γ 0) := by
      rw [hγ0]
      exact hf
    exact hf'.comp_hasDerivAt 0 hγ
  have hmin : IsMinOn (objective d c K ∘ γ) Set.univ 0 := by
    intro t _
    change objective d c K (γ 0) ≤ objective d c K (γ t)
    rw [hγ0]
    apply hm
    intro x hx
    simp [γ, hv x hx, hz x hx]
  rw [← hh.deriv]
  exact (hmin.isLocalMin Filter.univ_mem).deriv_eq_zero

end SigmaModel
