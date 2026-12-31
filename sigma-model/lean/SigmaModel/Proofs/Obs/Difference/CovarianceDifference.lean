module

public import SigmaModel.Statements.Obs.Assembly
public import SigmaModel.Proofs.Obs.Covariance.Covariance
public import SigmaModel.Proofs.Obs.Difference.KernelDifference
public import SigmaModel.Proofs.Obs.Grid.IndexSpread
public import SigmaModel.Proofs.Lift.FlatCost.PolySupport

/-! CovarianceDifference, the resolvent and prediction estimates at L6788–L6791. -/

public section

open scoped Matrix

namespace SigmaModel

open ObsDifference ObsFold ObsTorus ObsEnergy

private theorem lattice_triangle (x y z : Lattice) :
    euclNorm (x - z) ≤ euclNorm (x - y) + euclNorm (y - z) := by
  rw [show x - z = (x - y) + (y - z) by abel]
  exact ObsTorus.euclNorm_add_le _ _

private theorem lattice_product {K J : Lattice → Lattice → ℝ} {a r s : ℝ}
    (ha : 0 ≤ a) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hK : KernelLe (fun x y => euclNorm (x - y)) a K r r)
    (hJ : KernelLe (fun x y => euclNorm (x - y)) a J s s) :
    KernelLe (fun x y => euclNorm (x - y)) a (kerMul K J) (r * s) (r * s) :=
  (Bg.KernelProduct.proof Lattice Lattice Lattice ℝ _ _ _ a K J r r s s ha hr hr hs hs
    (fun _ _ => Real.sqrt_nonneg _) (fun _ _ => Real.sqrt_nonneg _)
    lattice_triangle hK hJ).2

private theorem difference_cov_bound {A : ℕ → ℝ} {F : FormClass} {g : StepGrid}
    {κ κ' : Lattice → ℝ} {C C' : Lattice → Lattice → ℝ} {a B t : ℝ}
    (hg : g.IsRegular A) (hκ : IsForm F κ) (hκ' : IsForm F κ')
    (hC : g.IsCovariance κ C) (hC' : g.IsCovariance κ' C')
    (ha : 0 ≤ a) (haF : a ≤ F.rate) (hB : 0 ≤ B)
    (hCb : KernelLe (fun x y => euclNorm (x - y)) a C B B)
    (hC'b : KernelLe (fun x y => euclNorm (x - y)) a C' B B)
    (hd : FormDistLe κ κ' F.rate t) :
    KernelLe (fun x y => euclNorm (x - y)) a (fun x y => C x y - C' x y)
      (B * t * B) (B * t * B) := by
  let D := convKer (fun z => κ z - κ' z)
  have ht : 0 ≤ t := by simpa using hd ∅
  have hD : KernelLe (fun x y => euclNorm (x - y)) a D t t :=
    convolution_bound fun S => (Finset.sum_le_sum fun z (_ : z ∈ S) =>
      mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right haF (Real.sqrt_nonneg _)))
        (abs_nonneg (κ z - κ' z))).trans (hd S)
  have hsplit : g.precision κ = fun x y => g.precision κ' x y + D x y := by
    funext x y
    simp only [StepGrid.precision, D, convKer]
    ring
  rw [resolvent_difference (precision_abs hg hκ) (precision_abs hg hκ')
    (cov_abs hC) (cov_abs hC') (AbsBound.of_weighted ha
      (fun _ _ => Real.sqrt_nonneg _) hD) hC.left hC'.right hsplit]
  have h := lattice_product ha (mul_nonneg hB ht) hB
    (lattice_product ha hB ht hCb hD) hC'b
  simpa only [Bg.KernelBound, norm_neg] using h

private theorem weighted_adjoint {A : ℕ → ℝ} {g : StepGrid} (hg : g.IsRegular A)
    {a : ℝ} (ha : 0 ≤ a) :
    KernelLe (fun x Y => g.centreDist x Y / g.side) a (kerT g.avg)
      (Real.exp a * max 1 (A 0)) (Real.exp a * max 1 (A 0)) := by
  have hside : (0 : ℝ) < g.side := by exact_mod_cast hg.lawful.side_pos
  let U := max 1 (A 0)
  have hz (k : Lattice) (hk : k ∉ g.block) : g.weight k = 0 := by
    have hi : g.index k ≠ 0 := fun h => hk ((ObsFold.mem_block hg.lawful k).mpr h)
    simp [StepGrid.weight, StepGrid.rawWeight, hi]
  have hs : Summable (fun k => ‖g.weight k‖) :=
    summable_of_ne_finset_zero (s := g.block) fun k hk => by rw [hz k hk, norm_zero]
  have hb : ∑' k, ‖g.weight k‖ ≤ U := by
    rw [tsum_eq_sum (s := g.block) (fun k hk => by rw [hz k hk, norm_zero])]
    exact (by simpa [latticeDiff, Real.norm_eq_abs] using hg.diff_le [] g.block :
      ∑ k ∈ g.block, ‖g.weight k‖ ≤ A 0).trans (le_max_right _ _)
  have hp (x Y : Lattice) : Real.exp (a * (g.centreDist x Y / g.side)) * ‖g.avg Y x‖ ≤
      Real.exp a * ‖g.avg Y x‖ := by
    by_cases h : g.avg Y x = 0
    · simp [h]
    · have hi : g.index x = Y := by
        by_contra hn
        exact h (avg_eq_zero_of_index_ne hg.lawful hn)
      have hdist := (IndexSpread.proof g hg.lawful x x).2.1
      rw [hi] at hdist
      have hdiv : g.centreDist x Y / (g.side : ℝ) ≤ 1 :=
        (div_le_iff₀ hside).mpr (by simpa using hdist)
      have hexp : Real.exp (a * (g.centreDist x Y / g.side)) ≤ Real.exp a :=
        Real.exp_le_exp.mpr (by simpa only [mul_one] using
          (mul_le_mul_of_nonneg_left hdiv ha))
      exact mul_le_mul_of_nonneg_right hexp (norm_nonneg _)
  have hrow (x : Lattice) : Summable (fun Y => ‖g.avg Y x‖) ∧
      ∑' Y, ‖g.avg Y x‖ ≤ U := by
    have ho (Y : Lattice) (hY : Y ≠ g.index x) : ‖g.avg Y x‖ = 0 := by
      rw [avg_eq_zero_of_index_ne hg.lawful hY.symm, norm_zero]
    refine ⟨summable_of_ne_finset_zero (s := {g.index x}) (by simpa using ho), ?_⟩
    rw [tsum_eq_single (g.index x) ho]
    exact (hs.le_tsum _ (fun _ _ => norm_nonneg _)).trans hb
  have hcol (Y : Lattice) : Summable (fun x => ‖g.avg Y x‖) ∧
      ∑' x, ‖g.avg Y x‖ ≤ U := by
    let e := Equiv.subRight (g.mat *ᵥ Y)
    simpa only [StepGrid.avg, Function.comp_def, e, Equiv.subRight_apply] using
      And.intro (e.summable_iff.mpr hs) ((e.tsum_eq _).le.trans hb)
  constructor
  · intro x
    have H := (hrow x).1.mul_left (Real.exp a)
    have h := H.of_nonneg_of_le (fun _ => by positivity) (hp x)
    exact ⟨h, (h.tsum_le_tsum (hp x) H).trans
      (by rw [tsum_mul_left]; exact mul_le_mul_of_nonneg_left (hrow x).2 (Real.exp_pos _).le)⟩
  · intro Y
    have H := (hcol Y).1.mul_left (Real.exp a)
    have h := H.of_nonneg_of_le (fun _ => by positivity) (fun x => hp x Y)
    exact ⟨h, (h.tsum_le_tsum (fun x => hp x Y) H).trans
      (by rw [tsum_mul_left]; exact mul_le_mul_of_nonneg_left (hcol Y).2 (Real.exp_pos _).le)⟩

private theorem mixed_triangle {g : StepGrid} (hg : g.IsLawful) (x y Y : Lattice) :
    g.centreDist x Y / g.side ≤ euclNorm (x - y) + g.centreDist y Y / g.side := by
  have hs : (1 : ℝ) ≤ g.side := by exact_mod_cast hg.side_pos
  have hs' : (0 : ℝ) < g.side := zero_lt_one.trans_le hs
  have h := LiftFlat.centreDist_add_le g y (x - y) Y
  rw [show y + (x - y) = x by abel] at h
  apply (div_le_iff₀ hs').mpr
  rw [add_mul, div_mul_cancel₀ _ hs'.ne']
  exact h.trans (by
    have hn := mul_le_mul_of_nonneg_left hs (ObsTorus.euclNorm_nonneg (x - y))
    linarith only [hn])

private theorem prediction_difference_bound {A : ℕ → ℝ} {g : StepGrid}
    {C C' : Lattice → Lattice → ℝ} {a R : ℝ} (hg : g.IsRegular A) (ha : 0 ≤ a)
    (hR : 0 ≤ R)
    (h : KernelLe (fun x y => euclNorm (x - y)) a (fun x y => C x y - C' x y) R R) :
    KernelLe (fun x Y => g.centreDist x Y / g.side) a
      (fun x Y => g.pred C x Y - g.pred C' x Y)
      (R * (Real.exp a * max 1 (A 0))) (R * (Real.exp a * max 1 (A 0))) := by
  have e : (fun x Y => g.pred C x Y - g.pred C' x Y) =
      kerMul (fun x y => C x y - C' x y) (kerT g.avg) := by
    rw [← pred_eq hg.lawful]
    funext x Y
    simp only [StepGrid.pred, sub_mul, Finset.sum_sub_distrib]
  rw [e]
  exact (Bg.KernelProduct.proof Lattice Lattice Lattice ℝ _ _ _ a _ _ R R
    (Real.exp a * max 1 (A 0)) (Real.exp a * max 1 (A 0)) ha hR hR
    (by positivity) (by positivity) (fun _ _ => Real.sqrt_nonneg _)
    (fun _ _ => div_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _))
    (mixed_triangle hg.lawful) h (weighted_adjoint hg ha)).2

theorem CovarianceDifference.proof : CovarianceDifference.Stmt := by
  intro A F ℓ
  obtain ⟨c, B, hc, hB, hcov⟩ := Covariance.proof A F ℓ
  let a := min c F.rate
  let H := B ^ 2 * (1 + Real.exp a * max 1 (A 0))
  let M := max a⁻¹ H
  have ha : 0 < a := lt_min hc F.rate_pos
  have hM : 0 < M := (inv_pos.mpr ha).trans_le (le_max_left _ _)
  refine ⟨M, hM, fun g hg hgℓ κ κ' C C' t hκ hκ' hC hC' hd => ?_⟩
  obtain ⟨_, V, _, hu, hb, _⟩ := hcov g hg hgℓ κ hκ
  obtain ⟨_, V', _, hu', hb', _⟩ := hcov g hg hgℓ κ' hκ'
  rw [← hu C hC] at hb
  rw [← hu' C' hC'] at hb'
  have hCb := kernelLe_mono (fun _ _ => Real.sqrt_nonneg _) (min_le_left c F.rate)
    le_rfl le_rfl hb
  have hC'b := kernelLe_mono (fun _ _ => Real.sqrt_nonneg _) (min_le_left c F.rate)
    le_rfl le_rfl hb'
  have ht : 0 ≤ t := by simpa using hd ∅
  have h := difference_cov_bound hg hκ hκ' hC hC' ha.le (min_le_right _ _)
    hB.le hCb hC'b hd
  have hp := prediction_difference_bound hg ha.le (by positivity) h
  have hm : M⁻¹ ≤ a := by
    rw [← inv_inv a]
    exact inv_anti₀ (inv_pos.mpr ha) (le_max_left _ _)
  have h₁ : B * t * B ≤ M * t := by
    have hH : B ^ 2 ≤ H := by
      dsimp [H]
      apply le_mul_of_one_le_right (sq_nonneg B)
      have he : 0 ≤ Real.exp a * max 1 (A 0) := by positivity
      linarith
    calc
      _ = B ^ 2 * t := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hH.trans (le_max_right _ _)) ht
  have h₂ : B * t * B * (Real.exp a * max 1 (A 0)) ≤ M * t := by
    have hH : B ^ 2 * (Real.exp a * max 1 (A 0)) ≤ H := by
      dsimp [H]
      rw [mul_add, mul_one]
      exact le_add_of_nonneg_left (sq_nonneg B)
    calc
      _ = (B ^ 2 * (Real.exp a * max 1 (A 0))) * t := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hH.trans (le_max_right _ _)) ht
  exact ⟨kernelLe_mono (fun _ _ => Real.sqrt_nonneg _) hm h₁ h₁ h,
    kernelLe_mono (fun _ _ => div_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _))
      hm h₂ h₂ hp⟩

end SigmaModel
