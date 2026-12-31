module

public import SigmaModel.Proofs.Obs.Fold.NormalEquations
import SigmaModel.Proofs.Obs.FreeStep.Symbol

/-!
# Planar kernel actions for the variance decomposition

The normal equations in the square completion at L899–L904 and L3789–L3792
act on absolutely summable rows and bounded fields.
-/

public section

namespace SigmaModel.SpinPlanar

open Filter ObsFold

noncomputable section

/-- Action of a real kernel on a complex field. -/
@[expose] def fieldAction {X Y : Type} (K : X → Y → ℝ) (v : Y → ℂ) (x : X) : ℂ :=
  ∑' y, (K x y : ℂ) * v y

/-- The left action of a complex row on a real kernel. -/
@[expose] def rowAction {X Y : Type} (u : X → ℂ) (K : X → Y → ℝ) : Y → ℂ :=
  fieldAction (kerT K) u

/-- The bound needed for absolute summation against kernel rows. -/
@[expose] def FieldBounded {X : Type} (v : X → ℂ) : Prop := ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖v x‖ ≤ M

/-- The real pairing of a summable row and a bounded field. -/
@[expose] def fieldPair {X : Type} (u v : X → ℂ) : ℝ :=
  (∑' x, u x * star (v x)).re

theorem AbsBound.row_data {X Y : Type} {K : X → Y → ℝ} (hk : AbsBound K) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x, Summable (fun y => ‖K x y‖) ∧ (∑' y, ‖K x y‖) ≤ M := by
  obtain ⟨M, _, hM, _, h⟩ := hk
  exact ⟨M, hM, by simpa only [zero_mul, Real.exp_zero, one_mul] using h.1⟩

private theorem summable_row_mul {X Y : Type} {K : X → Y → ℝ} {v : Y → ℂ}
    (hk : AbsBound K) {M : ℝ} (hM : ∀ y, ‖v y‖ ≤ M) (x : X) :
    Summable (fun y => ‖(K x y : ℂ) * v y‖) := by
  refine ((hk.row x).mul_right M).of_nonneg_of_le (fun _ => norm_nonneg _) fun y => ?_
  simpa only [norm_mul, Complex.norm_real] using
    mul_le_mul_of_nonneg_left (hM y) (norm_nonneg (K x y))

theorem fieldAction_bounded {X Y : Type} {K : X → Y → ℝ} {v : Y → ℂ}
    (hk : AbsBound K) (hv : FieldBounded v) : FieldBounded (fieldAction K v) := by
  obtain ⟨M, hM, hv⟩ := hv
  obtain ⟨N, hN, hk'⟩ := AbsBound.row_data hk
  refine ⟨N * M, mul_nonneg hN hM, fun x => ?_⟩
  have hs := summable_row_mul hk hv x
  refine (norm_tsum_le_tsum_norm hs).trans
    ((hs.tsum_le_tsum (fun y => ?_) ((hk.row x).mul_right M)).trans ?_)
  · simpa only [norm_mul, Complex.norm_real] using
      mul_le_mul_of_nonneg_left (hv y) (norm_nonneg (K x y))
  · rw [tsum_mul_right]
    exact mul_le_mul_of_nonneg_right (hk' x).2 hM

theorem fieldAction_add {X Y : Type} {K : X → Y → ℝ} {v w : Y → ℂ}
    (hk : AbsBound K) (hv : FieldBounded v) (hw : FieldBounded w) :
    fieldAction K (v + w) = fieldAction K v + fieldAction K w := by
  obtain ⟨_, _, hv⟩ := hv
  obtain ⟨_, _, hw⟩ := hw
  funext x
  simp only [fieldAction, Pi.add_apply, mul_add]
  exact (summable_row_mul hk hv x).of_norm.tsum_add (summable_row_mul hk hw x).of_norm

theorem fieldAction_kernel_add {X Y : Type} {K J : X → Y → ℝ} {v : Y → ℂ}
    (hk : AbsBound K) (hj : AbsBound J) (hv : FieldBounded v) :
    fieldAction (fun x y => K x y + J x y) v = fieldAction K v + fieldAction J v := by
  obtain ⟨_, _, hv⟩ := hv
  funext x
  simp only [fieldAction, Complex.ofReal_add, add_mul, Pi.add_apply]
  exact (summable_row_mul hk hv x).of_norm.tsum_add (summable_row_mul hj hv x).of_norm

theorem fieldAction_one {X : Type} (v : X → ℂ) : fieldAction kerOne v = v := by
  classical
  funext x
  rw [fieldAction, tsum_eq_single x]
  · simp [kerOne]
  · simp +contextual [kerOne, eq_comm]

theorem fieldAction_comp {X Y Z : Type} {K : X → Y → ℝ} {J : Y → Z → ℝ} {v : Z → ℂ}
    (hk : AbsBound K) (hj : AbsBound J) (hv : FieldBounded v) :
    fieldAction (kerMul K J) v = fieldAction K (fieldAction J v) := by
  obtain ⟨M, _, hv⟩ := hv
  funext x
  have h (p : Y × Z) :
      ‖(K x p.1 : ℂ) * (J p.1 p.2 : ℂ) * v p.2‖ ≤ ‖K x p.1 * J p.1 p.2‖ * M := by
    simpa only [← Complex.ofReal_mul, norm_mul, Complex.norm_real] using
      mul_le_mul_of_nonneg_left (hv p.2) (norm_nonneg (K x p.1 * J p.1 p.2))
  have hs := (((hk.rowProduct hj x).mul_right M).of_nonneg_of_le
    (fun _ => norm_nonneg _) h).of_norm
  simp only [fieldAction, kerMul, Complex.ofReal_tsum, Complex.ofReal_mul, ← tsum_mul_right,
    ← tsum_mul_left, mul_assoc]
  have hs' : Summable (Function.uncurry fun y z => (K x y : ℂ) * ((J y z : ℂ) * v z)) := by
    convert hs using 1
    funext p
    exact (mul_assoc _ _ _).symm
  exact hs'.tsum_comm

theorem kerT_mul {X Y Z : Type} (K : X → Y → ℝ) (J : Y → Z → ℝ) :
    kerT (kerMul K J) = kerMul (kerT J) (kerT K) := by
  funext z x
  simp only [kerT, kerMul]
  congr 1
  funext y
  exact mul_comm _ _

private theorem row_action_product {X Y : Type} {u : X → ℂ} {K : X → Y → ℝ}
    (hu : Summable fun x => ‖u x‖) (hk : AbsBound K) :
    Summable (fun p : X × Y => ‖u p.1‖ * ‖K p.1 p.2‖) := by
  obtain ⟨M, hM, hk⟩ := AbsBound.row_data hk
  apply (summable_prod_of_nonneg (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
  refine ⟨fun x => ((hk x).1.mul_left ‖u x‖), ?_⟩
  simp only [tsum_mul_left]
  exact (hu.mul_right M).of_nonneg_of_le (fun x =>
    mul_nonneg (norm_nonneg _) (tsum_nonneg (fun _ => norm_nonneg _))) fun x =>
      mul_le_mul_of_nonneg_left (hk x).2 (norm_nonneg _)

theorem rowAction_summable {X Y : Type} {u : X → ℂ} {K : X → Y → ℝ}
    (hu : Summable fun x => ‖u x‖) (hk : AbsBound K) :
    Summable (fun y => ‖rowAction u K y‖) := by
  have hs := ((row_action_product hu hk).comp_injective (Equiv.prodComm Y X).injective).prod
  have ht (y : Y) : Summable (fun x => ‖(K x y : ℂ) * u x‖) := by
    exact summable_row_mul hk.transpose (fun x => hu.le_tsum x fun _ _ => norm_nonneg _) y
  apply hs.of_nonneg_of_le (fun _ => norm_nonneg _)
  intro y
  change ‖rowAction u K y‖ ≤ ∑' x, ‖u x‖ * ‖K x y‖
  simpa only [rowAction, fieldAction, kerT, norm_mul, Complex.norm_real, mul_comm] using
    norm_tsum_le_tsum_norm (ht y)

theorem rowAction_mass {X Y : Type} {u : X → ℂ} {K : X → Y → ℝ}
    (hu : Summable fun x => ‖u x‖) (hk : AbsBound K) (hm : ∀ x, (∑' y, K x y) = 1) :
    (∑' y, rowAction u K y) = ∑' x, u x := by
  have hs : Summable (Function.uncurry fun x y => (K x y : ℂ) * u x) := by
    apply Summable.of_norm
    simpa only [Function.uncurry, norm_mul, Complex.norm_real, mul_comm] using
      row_action_product hu hk
  simp only [rowAction, fieldAction, kerT, hs.tsum_comm, tsum_mul_right,
    ← Complex.ofReal_tsum, hm, Complex.ofReal_one, one_mul]

theorem fieldPair_add {X : Type} {u v w : X → ℂ} (hu : Summable fun x => ‖u x‖)
    (hv : FieldBounded v) (hw : FieldBounded w) :
    fieldPair u (v + w) = fieldPair u v + fieldPair u w := by
  have h {f : X → ℂ} (hf : FieldBounded f) : Summable (fun x => u x * star (f x)) := by
    obtain ⟨M, _, hf⟩ := hf
    apply Summable.of_norm
    refine (hu.mul_right M).of_nonneg_of_le (fun _ => norm_nonneg _) fun x => ?_
    simpa only [norm_mul, norm_star] using mul_le_mul_of_nonneg_left (hf x) (norm_nonneg _)
  simp only [fieldPair, Pi.add_apply, star_add, mul_add, (h hv).tsum_add (h hw), Complex.add_re]

theorem fieldPair_action {X Y : Type} {u : X → ℂ} {v : Y → ℂ} {K : X → Y → ℝ}
    (hu : Summable fun x => ‖u x‖) (hk : AbsBound K) (hv : FieldBounded v) :
    fieldPair u (fieldAction K v) = fieldPair (rowAction u K) v := by
  obtain ⟨M, _, hv⟩ := hv
  have hs : Summable (Function.uncurry fun x y => u x * ((K x y : ℂ) * star (v y))) := by
    apply Summable.of_norm
    refine ((row_action_product hu hk).mul_right M).of_nonneg_of_le (fun _ => norm_nonneg _)
      fun ⟨x, y⟩ => ?_
    simp only [Function.uncurry, norm_mul, Complex.norm_real, norm_star, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (hv y) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hstar (x : X) : star (fieldAction K v x) = ∑' y, (K x y : ℂ) * star (v y) := by
    change (starRingEnd ℂ) (∑' y, (K x y : ℂ) * v y) = _
    rw [Complex.conj_tsum]
    simp only [map_mul, Complex.conj_ofReal]
    rfl
  unfold fieldPair
  congr 1
  simp only [hstar, ← tsum_mul_left]
  rw [← hs.tsum_comm]
  simp only [rowAction, fieldAction, kerT, ← tsum_mul_right]
  congr 1
  funext y
  congr 1
  funext x
  ring

theorem bounded_of_summable {X : Type} {v : X → ℂ} (hv : Summable fun x => ‖v x‖) :
    FieldBounded v :=
  ⟨_, tsum_nonneg fun _ => norm_nonneg _, fun x => hv.le_tsum x fun _ _ => norm_nonneg _⟩

theorem covariance_transpose {g : StepGrid} {A : ℕ → ℝ} {F : FormClass}
    {κ : Lattice → ℝ} {C : Lattice → Lattice → ℝ}
    (hg : g.IsRegular A) (hκ : IsForm F κ) (hc : g.IsCovariance κ C) : kerT C = C := by
  have hh : kerT (g.precision κ) = g.precision κ := by
    funext x y
    simp only [kerT, StepGrid.precision, convKer]
    rw [← neg_sub, FreeStep.even_of_turn hκ.turn]
    by_cases h : g.index x = g.index y
    · simp [h, mul_comm]
    · simp [h, Ne.symm h]
  have hl : kerMul (kerT C) (g.precision κ) = kerOne := by
    rw [← hh, ← kerT_mul, hc.right]
    funext x y
    simp [kerT, kerOne, eq_comm]
  calc
    kerT C = kerMul (kerT C) kerOne := (kerMul_one_right _).symm
    _ = kerMul (kerT C) (kerMul (g.precision κ) C) := by rw [hc.right]
    _ = kerMul (kerMul (kerT C) (g.precision κ)) C :=
      (kerMul_assoc (cov_abs hc).transpose (precision_abs hg hκ) (cov_abs hc)).symm
    _ = C := by rw [hl, kerMul_one_left]

end

end SigmaModel.SpinPlanar
