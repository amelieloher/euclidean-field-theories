module

public import SigmaModel.Proofs.Lift.Gradient.PathMajorant
public import SigmaModel.Statements.Lift.Copy
public import SigmaModel.Proofs.Obs.Covariance.Prediction
public import SigmaModel.Proofs.Spin.Contraction.FoldedRows
public import SigmaModel.Proofs.Tools.Kernels.Folding

/-!
# Free one-step prediction majorants (L4151–L4157)

Apply the scalar exponential row and first-difference estimates to the
Euclidean array of rotation coefficients at each site.
-/

public section

namespace SigmaModel.LiftGradientProof

open Classical DriftHighPrediction
open scoped Matrix

noncomputable section

/-- The plane-diagonal lift of a scalar row acts on the Euclidean plane array
by scalar multiplication and summation. -/
theorem plane_act {X Y : Type} [Fintype Y] {n : ℕ}
    (P : X → Y → ℝ) (B : LiftLabel Y n → ℝ) (x : X) :
    liftAtSite (liftPlaneKernel P *ᵥ B) x = ∑ y, P x y • liftAtSite B y := by
  ext τ
  simp [liftAtSite, liftPlaneKernel, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]

/-- The site extraction is additive. -/
theorem site_sub {X : Type} {n : ℕ} (B C : LiftLabel X n → ℝ) (x : X) :
    liftAtSite (B - C) x = liftAtSite B x - liftAtSite C x := by
  rfl

private theorem pred_covariant {g : StepGrid} {A : ℕ → ℝ} {F : FormClass}
    {κ : Lattice → ℝ} {C : Lattice → Lattice → ℝ}
    (hg : g.IsRegular A) (hκ : IsForm F κ) (hC : g.IsCovariance κ C)
    (x Y z : Lattice) :
    g.pred C (x + g.mat *ᵥ z) (Y + z) = g.pred C x Y := by
  unfold StepGrid.pred
  apply Finset.sum_congr rfl
  intro k _
  rw [Matrix.mulVec_add, show g.mat *ᵥ Y + g.mat *ᵥ z + k =
    (g.mat *ᵥ Y + k) + g.mat *ᵥ z by abel, ObsFold.cov_translate hg hκ hC]

/-- The block index is covariant under block translations. -/
theorem block_shift {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    {g : StepGrid} (hg : g.IsLawful) (T : Periods X) (U : Periods Y)
    (hc : T.IsCoarse g U) (x : X) (z : Lattice) :
    T.blockOf g U (x + T.proj (g.mat *ᵥ z)) = T.blockOf g U x + U.proj z := by
  rw [← T.proj_lift x, ← map_add, blockOf_project hg hc, hg.index_add, map_add,
    blockOf_project hg hc]

private theorem folded_exp_rows {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    {g : StepGrid} (hg : g.IsLawful) (T : Periods X) (U : Periods Y)
    (hc : T.IsCoarse g U) {r M : ℝ} (hr : 0 < r) (hM : 0 < M)
    {p : Lattice → Lattice → ℝ}
    (ht : ∀ x Y z, p (x + g.mat *ᵥ z) (Y + z) = p x Y)
    (hv : ∀ x Y, |p x Y| ≤ M * Real.exp (-r * euclNorm (g.index x - Y)))
    (hd : ∀ x Y j, |p (x + unitStep j) Y - p x Y| ≤
      M / g.side * Real.exp (-r * euclNorm (g.index x - Y))) :
    let b := 2 * M * latticeExpSum (r / 2) * Real.exp (12 * r)
    let P := foldKernel T.lift U.proj p
    (∀ x Y, |P x Y| ≤ b * Real.exp (-(r / 2) * U.dist (T.blockOf g U x) Y)) ∧
    ∀ x j Y, |P (x + T.step j) Y - P x Y| ≤
      b / g.side * Real.exp (-(r / 2) * U.dist (T.blockOf g U x) Y) := by
  obtain ⟨hval, hdiff⟩ := folded_rows hg T U hc ht hr hM hv hd
  let b₁ := 2 * M * latticeExpSum (r / 2) * Real.exp (4 * r)
  have hb₁ : 0 < b₁ := by dsimp [b₁]; positivity [latticeExpSum_pos (half_pos hr)]
  let b := 2 * M * latticeExpSum (r / 2) * Real.exp (12 * r)
  have hb : b = b₁ * Real.exp (8 * r) := by
    dsimp [b, b₁]
    rw [show 12 * r = 4 * r + 8 * r by ring, Real.exp_add]
    ring
  have hL : (1 : ℝ) ≤ g.side := by exact_mod_cast hg.side_pos
  have hLpos : (0 : ℝ) < g.side := by linarith
  change (∀ x Y, _) ∧ (∀ x j Y, _)
  constructor
  · intro x Y
    refine (hval x Y).trans ?_
    change b₁ * _ ≤ b * _
    rw [hb]
    exact mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right hb₁.le (Real.one_le_exp (by positivity))) (by positivity)
  · intro x j Y
    have hs : T.dist x (x + T.step j) ≤ 1 :=
      (Tools.dist_le_graphDist _ _ _).trans (by exact_mod_cast Tools.graphDist_step_le T x j)
    have hs₀ := Tools.dist_nonneg T x (x + T.step j)
    refine (hdiff x (x + T.step j) Y).trans ?_
    change b₁ / g.side * _ * _ ≤ b / g.side * _
    rw [hb, show b₁ * Real.exp (8 * r) / (g.side : ℝ) *
      Real.exp (-(r / 2) * U.dist (T.blockOf g U x) Y) =
      b₁ / g.side * 1 * Real.exp (-(r / 2) * U.dist (T.blockOf g U x) Y + 8 * r) by
        rw [Real.exp_add]; ring]
    gcongr
    have hp : T.dist x (x + T.step j) / g.side ≤ 1 :=
      (div_le_iff₀ hLpos).2 (by simpa only [one_mul] using hs.trans hL)
    rw [mul_div_assoc]
    exact mul_le_of_le_one_right (by positivity) hp

private theorem centred_sum_bound {Y : Type} [Fintype Y]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : Y → ℝ) (F : Y → E) (o : Y) :
    ‖(∑ y, k y • F y) - (∑ y, k y) • F o‖ ≤
      ∑ y, |k y| * ‖F y - F o‖ := by
  rw [Finset.sum_smul, ← Finset.sum_sub_distrib]
  simp_rw [← smul_sub]
  exact (norm_sum_le _ _).trans_eq (by simp only [norm_smul, Real.norm_eq_abs])

private theorem folded_mass {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Fintype Y]
    (T : Periods X) (U : Periods Y) (p : Lattice → Lattice → ℝ)
    (hm : ∀ x, HasSum (p x) 1) (hs : ∀ x, Summable fun y => ‖p x y‖) :
    ∀ x, ∑ y, foldKernel T.lift U.proj p x y = 1 := by
  intro x
  have h := Tools.fold_row_hasSum T.lift U.proj p x (hs (T.lift x))
  rw [(hm _).tsum_eq] at h
  simpa only [tsum_fintype] using h.tsum_eq

private theorem centred_exp_bound {Y : Type} [AddCommGroup Y] [Fintype Y]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : Periods Y) (k : Y → ℝ) (F : Y → E) (o : Y) {b a : ℝ}
    (hk : ∀ y, |k y| ≤ b * Real.exp (-a * U.dist o y)) :
    ‖(∑ y, k y • F y) - (∑ y, k y) • F o‖ ≤
      b * ∑ y, Real.exp (-a * U.dist o y) * ‖F y - F o‖ := by
  refine (centred_sum_bound k F o).trans ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun y _ => by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hk y) (norm_nonneg _)

/-- The free prediction's copying and gradient bounds use one common covariant
edge majorant; the gradient incurs an additional inverse side. -/
theorem free_prediction_majorant (A : ℕ → ℝ) (F : FormClass)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ∃ C₀ : ℝ, ∃ L₀ : ℕ, 0 < C₀ ∧
    ∀ (g : StepGrid), g.IsRegular A → L₀ ≤ g.side →
    ∀ (κ : Lattice → ℝ) (C : Lattice → Lattice → ℝ),
      IsForm F κ → g.IsCovariance κ C →
    ∀ {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Fintype Y]
      (T : Periods X) (U : Periods Y), T.IsCoarse g U →
    ∃ W : Y → EdgeOf Y → ℝ,
      (∀ o f, 0 ≤ W o f) ∧ (∀ o, ∑ f, W o f ≤ C₀) ∧
      (∀ o f z, W (o + z) (f.1 + z, f.2) = W o f) ∧
      ∀ (B : Y → E),
        let P := foldKernel T.lift U.proj (g.pred C)
        let V := fun x => ∑ y, P x y • B y
        let dB := fun f : EdgeOf Y => ‖B (f.1 + U.step f.2) - B f.1‖
        (∀ x j, ‖V (x + T.step j) - V x‖ ≤
          ∑ f, (W (T.blockOf g U x) f / g.side) * dB f) ∧
        ∀ x, ‖V x - B (T.blockOf g U x)‖ ≤ ∑ f, W (T.blockOf g U x) f * dB f := by
  obtain ⟨r, M, N, hr, hM, hpred⟩ :=
    SpinContraction.prediction_index_rows Prediction.proof A F
  obtain ⟨a, B₀, N', ha, _, hmass⟩ := Prediction.proof A F
  obtain ⟨K, hK, hpath⟩ := LiftGradientPaths.exists_exp_path_majorant (E := E) (half_pos hr)
  let b := 2 * M * latticeExpSum (r / 2) * Real.exp (12 * r)
  have hb : 0 < b := by dsimp [b]; positivity [latticeExpSum_pos (half_pos hr)]
  refine ⟨b * K, max N N', mul_pos hb hK, ?_⟩
  intro g hg hL κ C hκ hC X Y _ _ _ T U hc
  obtain ⟨hv, hd⟩ := hpred g hg ((le_max_left ..).trans hL) κ C hκ hC
  obtain ⟨hval, hdiff⟩ := folded_exp_rows hg.lawful T U hc hr hM
    (pred_covariant hg hκ hC) hv hd
  obtain ⟨hraw, hm, _⟩ := hmass g hg ((le_max_right ..).trans hL) κ C hκ hC
  have hs (x : Lattice) : Summable fun y => ‖g.pred C x y‖ := by
    have hh := ((hraw [] (by simp)).1 x).1
    refine hh.of_nonneg_of_le (fun _ => norm_nonneg _) fun y => ?_
    apply le_mul_of_one_le_left (norm_nonneg _)
    exact Real.one_le_exp (mul_nonneg ha.le (by unfold StepGrid.centreDist; positivity))
  have hrow := folded_mass T U (g.pred C) hm hs
  obtain ⟨Q, hQ, hQmass, hQshift, hQbound⟩ := hpath U
  let W (o : Y) (f : EdgeOf Y) := b * Q o f
  refine ⟨W, fun o f => mul_nonneg hb.le (hQ o f), ?_,
    fun o f z => congrArg (b * ·) (hQshift o f z), ?_⟩
  · intro o
    dsimp only [W]
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hQmass o) hb.le
  intro B P V dB
  constructor
  · intro x j
    let k : Y → ℝ := fun y => P (x + T.step j) y - P x y
    have hk : ∑ y, k y = 0 := by
      simp only [k, Finset.sum_sub_distrib, hrow, P, sub_self]
    have h := centred_exp_bound U k B (T.blockOf g U x) (hdiff x j)
    rw [hk, zero_smul, sub_zero] at h
    have he : V (x + T.step j) - V x = ∑ y, k y • B y := by
      simp only [V, k, sub_smul, Finset.sum_sub_distrib]
    rw [he]
    refine h.trans ((mul_le_mul_of_nonneg_left (hQbound B (T.blockOf g U x))
      (div_nonneg hb.le (Nat.cast_nonneg _))).trans_eq ?_)
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro f _
    dsimp only [W, dB]
    ring
  · intro x
    have h := centred_exp_bound U (P x) B (T.blockOf g U x) (hval x)
    rw [hrow x, one_smul] at h
    refine h.trans ((mul_le_mul_of_nonneg_left (hQbound B (T.blockOf g U x))
      hb.le).trans_eq ?_)
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro f _
    dsimp only [W, dB]
    ring

end

end SigmaModel.LiftGradientProof
