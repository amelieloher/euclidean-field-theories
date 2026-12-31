module

public import SigmaModel.Proofs.Spin.Divergence.PairHessian
public import SigmaModel.Proofs.Spin.Divergence.FoldedScore
public import SigmaModel.Proofs.Spin.Divergence.ObservationScore
public import SigmaModel.Proofs.Tools.TorusDist.Distance
public import SigmaModel.Proofs.Spin.Auxiliary.PotentialCost

/-!
# Mixed derivatives beyond the range of a local patch

L3349–L3350. The cutoff action, observation remainders and chart area
have finite site support in their respective local summands.
-/

public section

namespace SigmaModel.SpinDivergence

open Bg LiftFlatScore SpinAuxPotential SpinSmoothing

noncomputable section

variable {X : Type} [Fintype X] [DecidableEq X] {n : ℕ}

omit [Fintype X] in
theorem read_translate_miss (e : Sph n) (g σ : ℝ)
    (x : X) (i : X × Fin n) (hi : i.1 ≠ x) (z : X × Fin n → ℝ) (t : ℝ) :
    spinChartReadAmbient e g σ (z + t • Pi.single i 1) x =
      spinChartReadAmbient e g σ z x := by
  unfold spinChartReadAmbient
  congr 1
  apply Subtype.ext
  unfold spinChartProject
  congr 4
  funext j
  have he : (x,j) ≠ i := fun h => hi (congrArg Prod.fst h).symm
  simp [Pi.single_eq_of_ne he]

/-- Two distinct sites with distance above the patch diameter cannot both
belong to one patch. -/
theorem patch_sites_separated {G : Type} [AddCommGroup G] (T : Periods G)
    (r : ℕ) (a x y : G) (h : 4*(r : ℝ) < T.dist x y) :
    (∀ k : spinWindow 0 r, x ≠ a + T.proj k.1) ∨
      (∀ k : spinWindow 0 r, y ≠ a + T.proj k.1) := by
  classical
  by_cases hx : ∃ k : spinWindow 0 r, x = a + T.proj k.1
  · obtain ⟨k,rfl⟩ := hx
    right
    intro l he
    rw [he] at h
    have hdist := ObsTorus.dist_le T (z := l.1-k.1) (by rw [map_sub]; abel :
      T.proj (l.1-k.1) = (a+T.proj l.1)-(a+T.proj k.1))
    have hcoord (j : Fin 2) : |((l.1-k.1) j : ℝ)| ≤ 2*r := by
      have hk := k.2
      have hl := l.2
      simp only [spinWindow,Fintype.mem_piFinset,Finset.mem_Icc,Pi.zero_apply,
        zero_sub,zero_add] at hk hl
      rw [Pi.sub_apply,Int.cast_sub]
      apply abs_le.mpr
      exact ⟨by exact_mod_cast (show -(2*(r : ℤ)) ≤ l.1 j - k.1 j by
        have := (hk j).2; have := (hl j).1; omega),
        by exact_mod_cast (show l.1 j - k.1 j ≤ 2*(r : ℤ) by
          have := (hl j).2; have := (hk j).1; omega)⟩
    have hnorm : euclNorm (l.1-k.1) ≤ 4*r := by
      unfold euclNorm
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity,?_⟩
      have h₀ := sq_le_sq.mpr ((hcoord 0).trans_eq (abs_of_nonneg (by positivity)).symm)
      have h₁ := sq_le_sq.mpr ((hcoord 1).trans_eq (abs_of_nonneg (by positivity)).symm)
      nlinarith
    exact (not_lt_of_ge (hdist.trans hnorm)) h
  · left
    simpa only [not_exists] using hx

theorem local_patch_smooth_mixed_zero {G : Type} [Fintype G] [DecidableEq G] [AddCommGroup G]
    (T : Periods G) (r : ℕ) (F : (spinWindow 0 r → Amb n) → ℝ) (hF : ContDiff ℝ 2 F)
    (e : Sph n) (g σ : ℝ) (hg : 0 ≤ g) (hσ : 0 < σ) (hsmall : g*(2*σ^20) < 1)
    (i j : G × Fin n) (hij : 4*(r : ℝ) < T.dist i.1 j.1) (z : G × Fin n → ℝ) :
    ContDiff ℝ 2 (fun w => ∑ a : G, F (fun k : spinWindow 0 r =>
      (spinChartReadAmbient e g σ w (a+T.proj k.1) : Amb n))) ∧
    coordDeriv j (coordDeriv i (fun w => ∑ a : G, F (fun k : spinWindow 0 r =>
      (spinChartReadAmbient e g σ w (a+T.proj k.1) : Amb n)))) z = 0 := by
  let f := fun a (w : G × Fin n → ℝ) => F (fun k : spinWindow 0 r =>
    (spinChartReadAmbient e g σ w (a+T.proj k.1) : Amb n))
  have hread := SpinOutput.chart_readout_smooth (X := G) e hg hσ hsmall
  have hf (a : G) : ContDiff ℝ 2 (f a) := hF.comp (contDiff_pi.mpr fun k =>
    ((contDiff_pi.mp hread) (a+T.proj k.1)).of_le (by simp))
  refine ⟨ContDiff.sum fun a _ => hf a, ?_⟩
  change coordDeriv j (coordDeriv i (fun w => ∑ a, f a w)) z = 0
  rw [mixed_coordDeriv_sum Finset.univ f (fun a _ => hf a)]
  apply Finset.sum_eq_zero
  intro a _
  apply mixed_coordDeriv_zero _ (hf a) i j z
  rcases patch_sites_separated T r a i.1 j.1 hij with h | h
  · left
    intro w t
    apply congrArg F
    funext k
    rw [read_translate_miss _ _ _ _ _ (h k)]
  · right
    intro w t
    apply congrArg F
    funext k
    rw [read_translate_miss _ _ _ _ _ (h k)]

/-- Two sites separated by more than the block diameter cannot both occur
in the same observation summand. -/
theorem block_sites_separated (X : TorusChain) (g : StepGrid) (Y : X.Grp 1)
    (x y : X.Grp 0) (d : ℝ)
    (hdiam : ∀ k l : g.block, euclNorm (l.1-k.1) ≤ d)
    (h : d < (X.per 0).dist x y) :
    (∀ k : g.block, x ≠ (X.per 0).siteOf g (X.per 1) Y k) ∨
      (∀ k : g.block, y ≠ (X.per 0).siteOf g (X.per 1) Y k) := by
  classical
  by_cases hx : ∃ k : g.block, x = (X.per 0).siteOf g (X.per 1) Y k
  · obtain ⟨k,rfl⟩ := hx
    right
    intro l he
    rw [he] at h
    have hdist := ObsTorus.dist_le (X.per 0) (z := l.1-k.1)
      (by simp only [Periods.siteOf,map_sub,map_add]; abel :
        (X.per 0).proj (l.1-k.1) = (X.per 0).siteOf g (X.per 1) Y l -
          (X.per 0).siteOf g (X.per 1) Y k)
    exact (not_lt_of_ge (hdist.trans (hdiam k l))) h
  · left
    simpa only [not_exists] using hx

theorem block_error_smooth_mixed_zero (X : TorusChain) [DecidableEq (X.Grp 0)]
    (g : StepGrid) (A : ℕ → ℝ)
    (hg : g.IsRegular A) (e : Sph n) (σ t : ℝ)
    (hσ : 1 ≤ σ) (ht : |t| ≤ 1/4096)
    (v : X.Grp 1 → Amb n) (hv : ∀ y, ‖v y‖ ≤ 1)
    (d : ℝ) (hdiam : ∀ k l : g.block, euclNorm (l.1-k.1) ≤ d)
    (i j : X.Grp 0 × Fin n) (hij : d < (X.per 0).dist i.1 j.1)
    (z : X.Grp 0 × Fin n → ℝ) :
    ContDiff ℝ 2 (fun w => ∑ Y : X.Grp 1,
      transitionBlockError X g e t (fun x => clipCoord e (σ^20) x w) v Y) ∧
    coordDeriv j (coordDeriv i (fun w => ∑ Y : X.Grp 1,
      transitionBlockError X g e t (fun x => clipCoord e (σ^20) x w) v Y)) z = 0 := by
  let u := fun x (w : X.Grp 0 × Fin n → ℝ) => clipCoord e (σ^20) x w
  let f := fun Y (w : X.Grp 0 × Fin n → ℝ) =>
    transitionBlockError X g e t (fun x => u x w) v Y
  obtain ⟨B,hB,hjet⟩ := clipCoord_jet n 4
  obtain ⟨C,hC,hcost⟩ := blockError_comp_jet (n := n) hg
  have hu (x : X.Grp 0) (w : X.Grp 0 × Fin n → ℝ) : JetAt 4 (u x) w B := by
    simpa only [ContinuousLinearMap.id_apply] using
      hjet (ContinuousLinearMap.id ℝ (X.Grp 0 × Fin n → ℝ))
        ContinuousLinearMap.norm_id_le e (σ^20) x w (one_le_pow₀ hσ)
  have hf (Y : X.Grp 1) : ContDiff ℝ 2 (f Y) := by
    apply contDiff_iff_contDiffAt.mpr
    intro w
    have h := hcost w e (fun w k => u ((X.per 0).siteOf g (X.per 1) Y k) w)
      (fun _ => v Y) ht hB (fun _ => clipCoord_norm _ _ _ _) (hv Y)
      (fun k => hu _ _) ((JetAt.const 4 (v Y) w).mono ((hv Y).trans hB))
    exact h.smooth.of_le (by decide)
  refine ⟨ContDiff.sum fun Y _ => hf Y, ?_⟩
  change coordDeriv j (coordDeriv i (fun w => ∑ Y, f Y w)) z = 0
  rw [mixed_coordDeriv_sum Finset.univ f (fun Y _ => hf Y)]
  apply Finset.sum_eq_zero
  intro Y _
  apply mixed_coordDeriv_zero _ (hf Y) i j z
  rcases block_sites_separated X g Y i.1 j.1 d hdiam hij with h | h
  · left
    intro w s
    have he : (fun k : g.block => u ((X.per 0).siteOf g (X.per 1) Y k)
        (w+s • Pi.single i 1)) = fun k : g.block => u ((X.per 0).siteOf g (X.per 1) Y k) w :=
      funext fun k => clipCoord_translate_miss e σ (zero_lt_one.trans_le hσ) _ _ (h k) _ _
    unfold f transitionBlockError
    rw [he]
  · right
    intro w s
    have he : (fun k : g.block => u ((X.per 0).siteOf g (X.per 1) Y k)
        (w+s • Pi.single j 1)) = fun k : g.block => u ((X.per 0).siteOf g (X.per 1) Y k) w :=
      funext fun k => clipCoord_translate_miss e σ (zero_lt_one.trans_le hσ) _ _ (h k) _ _
    unfold f transitionBlockError
    rw [he]

theorem chart_area_smooth_mixed_zero (e : Sph n) (σ τ : ℝ) (hσ : 1 ≤ σ)
    (hτ : τ^2 < 1) (i j : X × Fin n) (hij : i.1 ≠ j.1) (z : X × Fin n → ℝ) :
    ContDiff ℝ 2 (fun w => ∑ x : X, Real.log (1-τ^2*‖clipCoord e (σ^20) x w‖^2)) ∧
    coordDeriv j (coordDeriv i (fun w =>
      ∑ x : X, Real.log (1-τ^2*‖clipCoord e (σ^20) x w‖^2))) z = 0 := by
  let f := fun x (w : X × Fin n → ℝ) =>
    Real.log (1-τ^2*‖clipCoord e (σ^20) x w‖^2)
  obtain ⟨B,hB,hjet⟩ := clipCoord_jet n 2
  have hu (x : X) : ContDiff ℝ 2 (fun w : X × Fin n → ℝ => clipCoord e (σ^20) x w) := by
    apply contDiff_iff_contDiffAt.mpr
    intro w
    have h := hjet (ContinuousLinearMap.id ℝ (X × Fin n → ℝ))
      ContinuousLinearMap.norm_id_le e (σ^20) x w (one_le_pow₀ hσ)
    simpa only [ContinuousLinearMap.id_apply] using
      h.smooth.of_le (show (2 : WithTop ENat) ≤ (2 : ℕ) by norm_num)
  have hf (x : X) : ContDiff ℝ 2 (f x) := by
    unfold f
    apply (contDiff_const.sub (contDiff_const.mul ((hu x).norm_sq (𝕜 := ℝ)))).log
    intro w
    have h := clipCoord_norm e (σ^20) x w
    have hn := norm_nonneg (clipCoord e (σ^20) x w)
    nlinarith [mul_nonneg (sq_nonneg τ) (show 0 ≤ 1 - ‖clipCoord e (σ^20) x w‖^2 by
      nlinarith)]
  refine ⟨ContDiff.sum fun x _ => hf x, ?_⟩
  change coordDeriv j (coordDeriv i (fun w => ∑ x, f x w)) z = 0
  rw [mixed_coordDeriv_sum Finset.univ f (fun x _ => hf x)]
  apply Finset.sum_eq_zero
  intro x _
  apply mixed_coordDeriv_zero _ (hf x) i j z
  by_cases hx : i.1 = x
  · right
    intro w t
    unfold f
    rw [clipCoord_translate_miss e σ (zero_lt_one.trans_le hσ) _ _
      (fun h => hij (hx.trans h.symm))]
  · left
    intro w t
    unfold f
    rw [clipCoord_translate_miss e σ (zero_lt_one.trans_le hσ) _ _ hx]

end

end SigmaModel.SpinDivergence
