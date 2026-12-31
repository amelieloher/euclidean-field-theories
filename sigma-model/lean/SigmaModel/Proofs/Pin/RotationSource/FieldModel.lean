module

public import SigmaModel.Proofs.Pin.RotationSource.Field
public import SigmaModel.Proofs.Pin.RotationSource.Join

/-! Affine model of the scaled joint rotation velocity and its weighted bounds,
L4413–L4423 and L4502. -/

@[expose] public section

namespace SigmaModel.PinRotationSource

open LiftSource Bg

noncomputable section

variable {n L : ℕ} [NeZero L] {D : LiftStepData n L} {e : Sph n} {a B E M : ℝ}
    (H : SourceData D e a B E M)

def inputModel (_H : SourceData D e a B E M) (x : LiftSource.Fine D)
    (τ : RotPlane n) (j : Fin n) (parent : Bool) : AffineModel (Arg D) :=
  localAffine D (inputMultiplier τ j parent) e (selectFine D x)

def outputModel (_H : SourceData D e a B E M) (Y : LiftSource.Coarse D)
    (τ : RotPlane n) (j : Fin n) : AffineModel (Arg D) :=
  localAffine D (outputMultiplier τ j) e (selectCoarse D Y)

open Classical in
def directionModel (α : CoarseLabel D) : Arg D → AffineModel (Arg D)
  | .inl i => (AffineModel.sum Finset.univ (fun τ : RotPlane n =>
      (H.kernel.affine (i.1,τ) α).mul (inputModel H i.1 τ i.2 false))).add
      ((inputModel H i.1 α.2 i.2 true).scale (if D.chart.parent i.1 = α.1 then 1 else 0))
  | .inr i => (outputModel H i.1 α.2 i.2).scale (if i.1 = α.1 then 1 else 0)

theorem input_model_error (x : LiftSource.Fine D) (τ : RotPlane n) (j : Fin n)
    (parent : Bool) (p : D.CommonCoords) (hp : p ∈ D.commonBox 55) :
    |fineMultiplierValue e x τ j parent p -
      (inputModel H x τ j parent).eval H.g (args D p)| ≤ H.T^3*H.g^2 :=
  H.local_error _ (fun u v hu hv => H.multiplier.input e u v hu hv τ j parent) _ p hp

theorem output_model_error (Y : LiftSource.Coarse D) (τ : RotPlane n) (j : Fin n)
    (p : D.CommonCoords) (hp : p ∈ D.commonBox 55) :
    |coarseMultiplierValue e Y τ j p -
      (outputModel H Y τ j).eval H.g (args D p)| ≤ H.T^3*H.g^2 :=
  H.local_error _ (fun u v hu hv => H.multiplier.output e u v hu hv τ j) _ p hp

theorem input_model_budget {φ : ℝ → ℝ} {A : ℕ → ℝ}
    (hg : D.grid = ordinaryGrid φ L) (hr : D.grid.IsRegular A) (r : ℝ) (hr₀ : 0 ≤ r)
    (x : LiftSource.Fine D) (τ : RotPlane n) (j : Fin n) (parent : Bool)
    (s : LiftSource.Fine D ⊕ LiftSource.Coarse D) :
    (inputModel H x τ j parent).budget (weight D r s) ≤
      H.localB * (Real.exp (r*L)*Real.exp (r*stepDist D (Sum.inl x) s)) := by
  have h := localAffine_budget D (inputMultiplier τ j parent) e M H.multiplier.one
    (fun u v hu hv => H.multiplier.input e u v hu hv τ j parent)
    (selectFine D x) (weight D r s) (fun _ => Real.exp_nonneg _)
    _ (one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by positivity))
      (Real.one_le_exp (mul_nonneg hr₀ (sourceDist_nonneg _ _ _ _ _))))
    (selectFine_weight D hg hr r hr₀ s x)
  exact h

theorem output_model_budget (r : ℝ) (hr : 0 ≤ r) (Y : LiftSource.Coarse D)
    (τ : RotPlane n) (j : Fin n) (s : LiftSource.Fine D ⊕ LiftSource.Coarse D) :
    (outputModel H Y τ j).budget (weight D r s) ≤
      H.localB * Real.exp (r*stepDist D (Sum.inr Y) s) := by
  exact localAffine_budget D (outputMultiplier τ j) e M H.multiplier.one
    (fun u v hu hv => H.multiplier.output e u v hu hv τ j)
    (selectCoarse D Y) (weight D r s) (fun _ => Real.exp_nonneg _) _
    (Real.one_le_exp (mul_nonneg hr (sourceDist_nonneg _ _ _ _ _))) (fun _ => le_rfl)

/-- Uniform constant in the direction bound at rate a/2. -/
def fieldBound (n L : ℕ) (a B M : ℝ) : ℝ :=
  ((Fintype.card (RotPlane n) : ℝ)*2*B+1) * SourceData.localBound n M *
    Real.exp (3*(a/2)*L)

include H in
theorem fieldBound_nonneg : 0 ≤ fieldBound n L a B M := by
  have hB := H.bound
  have hM := H.multiplier.one
  unfold fieldBound SourceData.localBound
  positivity

theorem direction_model_budget {φ : ℝ → ℝ} {A : ℕ → ℝ}
    (hg : D.grid = ordinaryGrid φ L) (hr : D.grid.IsRegular A)
    (α : CoarseLabel D) (i : Arg D) :
    (directionModel H α i).budget (weight D (a/2) (Sum.inr α.1)) ≤
      fieldBound n L a B M * Real.exp (-(a/2)*stepDist D (argSite D i) (Sum.inr α.1)) := by
  classical
  let r := a/2
  let s := (Sum.inr α.1 : LiftSource.Fine D ⊕ LiftSource.Coarse D)
  let w := weight D r s
  have hr₀ : 0 ≤ r := by dsimp [r]; positivity [H.rate]
  have hw i : 0 ≤ w i := Real.exp_nonneg _
  have ha : r ≤ a := by dsimp [r]; linarith [H.rate]
  have hL : 0 ≤ (L : ℝ) := Nat.cast_nonneg _
  have hExp : Real.exp (r*L) ≤ Real.exp (3*r*L) :=
    Real.exp_le_exp.mpr (by nlinarith only [mul_nonneg hr₀ hL])
  cases i with
  | inl i =>
    let d := stepDist D (Sum.inl i.1) s
    let K := 2*B*H.localB*Real.exp (3*r*L)*Real.exp (-r*d)
    have hterm (τ : RotPlane n) :
        ((H.kernel.affine (i.1,τ) α).mul (inputModel H i.1 τ i.2 false)).budget w ≤ K := by
      have hker := ((H.kernel.affine (i.1,τ) α).budget_mono hw
        (weight_mono D ha _)).trans (H.kernel.affine_budget (i.1,τ) α)
      have hlocal := input_model_budget H hg hr r hr₀ i.1 τ i.2 false s
      refine (((H.kernel.affine (i.1,τ) α).mul_budget _ hw).trans
        (mul_le_mul hker hlocal ((inputModel H i.1 τ i.2 false).nonneg hw)
          (by positivity [H.bound]))).trans ?_
      change (2*B*Real.exp (-a*d)) *
        (H.localB*(Real.exp (r*L)*Real.exp (r*d))) ≤ K
      calc
        _ = 2*B*H.localB*Real.exp (r*L)*Real.exp (-r*d) := by
          rw [show -a*d = -r*d + -r*d by dsimp [r]; ring, Real.exp_add]
          have he : Real.exp (-r*d)*Real.exp (r*d) = 1 := by
            rw [← Real.exp_add, show -r*d+r*d=0 by ring, Real.exp_zero]
          calc
            _ = 2*B*H.localB*Real.exp (r*L)*Real.exp (-r*d)*
                (Real.exp (-r*d)*Real.exp (r*d)) := by ring
            _ = _ := by rw [he,mul_one]
        _ ≤ K := by
          dsimp [K]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hExp (by positivity [H.bound,H.localB_one]))
            (Real.exp_nonneg _)
    have hp : ((inputModel H i.1 α.2 i.2 true).scale
        (if D.chart.parent i.1 = α.1 then 1 else 0)).budget w ≤
        H.localB*Real.exp (3*r*L)*Real.exp (-r*d) := by
      refine ((inputModel H i.1 α.2 i.2 true).scale_budget _ hw).trans ?_
      split
      · rename_i h
        rw [abs_one, one_mul]
        have hd := sourceDist_parent (liftAux L D.strength) D.grid 0 hr.lawful
          (compatible D hg) i.1
        have hs : D.grid.side = L := by rw [hg]; rfl
        rw [hs] at hd
        change sourceDist (liftAux L D.strength) D.grid 0 (Sum.inl i.1)
          (Sum.inr (D.chart.parent i.1)) ≤ L at hd
        rw [h] at hd
        refine (input_model_budget H hg hr r hr₀ i.1 α.2 i.2 true s).trans ?_
        change H.localB * (Real.exp (r*L)*Real.exp (r*d)) ≤ _
        rw [← Real.exp_add, mul_assoc, ← Real.exp_add]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
          nlinarith only [mul_le_mul_of_nonneg_left hd hr₀])) (by linarith [H.localB_one])
      · simp only [abs_zero, zero_mul]
        positivity [H.localB_one]
    change ((AffineModel.sum Finset.univ _).add _).budget w ≤ _
    refine (AffineModel.add_budget _ _ hw).trans (add_le_add
      ((AffineModel.sum_budget _ _ hw).trans (Finset.sum_le_sum fun τ _ => hterm τ)) hp) |>.trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    unfold fieldBound
    change _ ≤ _ * _ * Real.exp (3*r*L)*Real.exp (-r*d)
    dsimp [K]
    ring_nf
    exact le_rfl
  | inr i =>
    change ((outputModel H i.1 α.2 i.2).scale
      (if i.1 = α.1 then 1 else 0)).budget w ≤ _
    refine ((outputModel H i.1 α.2 i.2).scale_budget _ hw).trans ?_
    split
    · rename_i h
      simp only [abs_one, one_mul]
      have hd : stepDist D (Sum.inr i.1) s = 0 := by rw [h]; exact sourceDist_self _ _ _ _
      refine (output_model_budget H r hr₀ i.1 α.2 i.2 s).trans ?_
      change H.localB * Real.exp (r*stepDist D (Sum.inr i.1) s) ≤ _
      rw [hd]
      simp only [mul_zero, Real.exp_zero, mul_one]
      change H.localB ≤ fieldBound n L a B M * Real.exp (-r*stepDist D (Sum.inr i.1) s)
      rw [hd,mul_zero,Real.exp_zero,mul_one]
      have hh : 1 ≤ (Fintype.card (RotPlane n) : ℝ)*2*B+1 := by
        linarith [mul_nonneg (show 0 ≤ (Fintype.card (RotPlane n):ℝ)*2 by positivity)
          (show 0 ≤ B by linarith [H.bound])]
      have he : 1 ≤ Real.exp (3*r*L) := Real.one_le_exp (by positivity)
      unfold fieldBound
      exact (le_mul_of_one_le_left (by linarith [H.localB_one]) hh).trans
        (le_mul_of_one_le_right (mul_nonneg (by linarith only [hh])
          (by linarith only [H.localB_one])) he)
    · simp only [abs_zero, zero_mul]
      positivity [fieldBound_nonneg H]

theorem direction_model_error (α : CoarseLabel D) (i : Arg D) (p : D.CommonCoords)
    (hp : p ∈ D.commonBox 55) :
    |args D (scaledDirection e α p) i - (directionModel H α i).eval H.g (args D p)| ≤
      25*H.T^7*H.g^2 := by
  classical
  have hT := H.T_bounds.1
  have hnon : 0 ≤ H.T^3*H.g^2 := by positivity
  have hsmall : H.T^3*H.g^2 ≤ H.T^7*H.g^2 :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hT (by decide : 3 ≤ 7)) (sq_nonneg _)
  cases i with
  | inl i =>
    rw [scaled_direction_input H.box e p hp]
    unfold directionModel
    refine (AffineModel.add_error _ _ H.g (args D p) _ _ (24*H.T^7*H.g^2)
      (H.T^3*H.g^2) ?_ ?_).trans (by linarith only [hsmall])
    · refine (AffineModel.sum_error _ _ _ _ _ (fun _ => 24*H.T^6*H.g^2)
        (fun τ _ => ?_)).trans ?_
      · exact H.product_error _ _ _ _ p hp (H.kernel_unweighted _ _)
          (H.local_unweighted _ (fun u v hu hv => H.multiplier.input e u v hu hv _ _ _) _)
          (H.kernel_error _ _ p hp) ((input_model_error H _ _ _ _ p hp).trans (by linarith))
      · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        calc
          _ ≤ H.T*(24*H.T^6*H.g^2) :=
            mul_le_mul_of_nonneg_right H.T_bounds.2.2.2.2.2.1 (by positivity)
          _ = _ := by ring
    · rw [AffineModel.scale_eval]
      split
      · simpa using input_model_error H i.1 α.2 i.2 true p hp
      · simpa using hnon
  | inr i =>
    rw [scaled_direction_output H.box e p hp]
    unfold directionModel
    rw [AffineModel.scale_eval]
    split
    · simp only [one_mul]
      have hn : 0 ≤ H.T^7*H.g^2 := by positivity
      exact (output_model_error H i.1 α.2 i.2 p hp).trans (by linarith only [hsmall,hn])
    · simp only [zero_mul, sub_zero, abs_zero]
      positivity

end

end SigmaModel.PinRotationSource
