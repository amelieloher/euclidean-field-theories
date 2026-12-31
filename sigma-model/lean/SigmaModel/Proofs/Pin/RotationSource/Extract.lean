module

public import SigmaModel.Proofs.Pin.RotationSource.Pair

/-! Extract the affine coefficient array and convert its weights to the diameter
in L4495–L4502. -/

@[expose] public section

namespace SigmaModel.PinRotationSource

open LiftSource MvPolynomial
open scoped Matrix

noncomputable section

variable {n L : ℕ} [NeZero L] {D : LiftStepData n L}

/-- A weighted affine coefficient budget rooted at an output site gives both
of the required diameter estimates. -/
theorem extract_bounds (F : FineLabel D → AffineModel (Arg D))
    (S : PinSource (Coarse D) n) (Y : Coarse D) (r K d : ℝ)
    (hr : 0 ≤ r) (hK : 0 ≤ K) (hd : 0 ≤ d)
    (hdiam : ∀ x y, D.pinDiameter S x y ≤
      stepDist D (Sum.inl x) (Sum.inr Y) + stepDist D (Sum.inl y) (Sum.inr Y) + d)
    (h : ∀ x, (F x).budget (weight D r (Sum.inr Y)) ≤
      K*Real.exp (-r*(stepDist D (Sum.inl x.1) (Sum.inr Y)+d))) :
    (∀ x, |(F x).constTerm| ≤ K*Real.exp (-(r/2)*D.pinDiameter S x.1 x.1)) ∧
      ∀ x j : _,
        |(F x).linear.coeff (Finsupp.single (Sum.inl j) 1)| ≤
          K*Real.exp (-(r/2)*D.pinDiameter S x.1 j.1) := by
  let w := weight D r (Sum.inr Y)
  have hw i : 0 ≤ w i := Real.exp_nonneg _
  refine ⟨fun x => ?_, fun x j => ?_⟩
  · refine (((F x).const_le hw).trans (h x)).trans ?_
    apply mul_le_mul_of_nonneg_left _ hK
    apply Real.exp_le_exp.mpr
    have hh := hdiam x.1 x.1
    nlinarith only [mul_le_mul_of_nonneg_left hh hr, mul_nonneg hr hd]
  · have hh := ((affine_coeff_bounds w hw (F x).linear).2 (Sum.inl j)).trans
      (((F x).linear_le w).trans (h x))
    have he := mul_le_mul_of_nonneg_right hh
      (Real.exp_nonneg (-r*stepDist D (Sum.inl j.1) (Sum.inr Y)))
    change |(F x).linear.coeff (Finsupp.single (Sum.inl j) 1)| *
      Real.exp (r*stepDist D (Sum.inl j.1) (Sum.inr Y)) *
        Real.exp (-r*stepDist D (Sum.inl j.1) (Sum.inr Y)) ≤ _ at he
    rw [mul_assoc,← Real.exp_add,show r*stepDist D (Sum.inl j.1) (Sum.inr Y) +
      -r*stepDist D (Sum.inl j.1) (Sum.inr Y) = 0 by ring,Real.exp_zero,mul_one] at he
    refine he.trans ?_
    rw [mul_assoc,← Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ hK
    apply Real.exp_le_exp.mpr
    have hh := hdiam x.1 j.1
    have h₁ := sourceDist_nonneg (liftAux L D.strength) D.grid 0 (Sum.inl x.1) (Sum.inr Y)
    have h₂ := sourceDist_nonneg (liftAux L D.strength) D.grid 0 (Sum.inl j.1) (Sum.inr Y)
    nlinarith only [mul_le_mul_of_nonneg_left hh hr, mul_nonneg hr hd,
      mul_nonneg hr h₁, mul_nonneg hr h₂]

variable {e : Sph n} {a B E M : ℝ} (H : SourceData D e a B E M)

def sourceModel (S : PinSource (Coarse D) n) : FineLabel D → AffineModel (Arg D) :=
  match S with
  | .inl α => singleModel H α
  | .inr (α,β) => pairModel H α β

def sourceBound (n L : ℕ) (a B M : ℝ) : ℝ :=
  1 + (Fintype.card (Bg.RotPlane n) : ℝ)*2*B*SourceData.localBound n M + pairBound n L a B M

include H in
theorem sourceBound_pos : 0 < sourceBound n L a B M := by
  have hB := H.bound
  have hL := H.localB_one
  have hP := planeBound_one n
  have hF := fieldBound_nonneg H
  unfold sourceBound pairBound
  positivity

theorem source_coefficients {φ : ℝ → ℝ} {A : ℕ → ℝ}
    (hg : D.grid = ordinaryGrid φ L) (hr : D.grid.IsRegular A)
    (S : PinSource (Coarse D) n) :
    (∀ x, |(sourceModel H S x).constTerm| ≤ sourceBound n L a B M *
      Real.exp (-(a/32)*D.pinDiameter S x.1 x.1)) ∧
      ∀ x j : _, |(sourceModel H S x).linear.coeff (Finsupp.single (Sum.inl j) 1)| ≤
        sourceBound n L a B M * Real.exp (-(a/32)*D.pinDiameter S x.1 j.1) := by
  have hK := sourceBound_pos H
  have hB := H.bound
  have hL := H.localB_one
  have hP := planeBound_one n
  have hF := fieldBound_nonneg H
  have hpair : 0 ≤ pairBound n L a B M := by unfold pairBound; positivity
  have ha : 0 ≤ a/16 := by linarith [H.rate]
  have hr' : (a/16)/2 = a/32 := by ring
  rw [← hr']
  cases S with
  | inl α =>
    refine extract_bounds (singleModel H α) (.inl α) α.1 (a/16) _ 0 ha hK.le le_rfl
      (fun x y => by simpa only [add_zero] using single_diameter_le D hg α x y) ?_
    intro x
    rw [add_zero]
    refine ((singleModel H α x).budget_mono (fun _ => Real.exp_nonneg _)
      (weight_mono D (by linarith [H.rate] : a/16 ≤ a) _)).trans
      ((single_budget H α x).trans ?_)
    exact mul_le_mul (by unfold sourceBound; linarith)
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith [H.rate])
        (sourceDist_nonneg _ _ _ _ _))) (Real.exp_nonneg _) hK.le
  | inr αβ =>
    obtain ⟨α,β⟩ := αβ
    refine extract_bounds (pairModel H α β) (.inr (α,β)) β.1 (a/16) _
      (stepDist D (Sum.inr α.1) (Sum.inr β.1)) ha hK.le (sourceDist_nonneg _ _ _ _ _)
      (pair_diameter_le D hg hr α β) ?_
    intro x
    exact (pair_budget H hg hr α β x).trans
      (mul_le_mul_of_nonneg_right (by
        unfold sourceBound
        have h : 0 ≤ (Fintype.card (Bg.RotPlane n) : ℝ)*2*B*H.localB := by positivity
        linarith only [h]) (Real.exp_nonneg _))

/-- Split the affine polynomial into its input and output matrices. -/
theorem affine_components (F : FineLabel D → AffineModel (Arg D)) (g : ℝ)
    (p : D.CommonCoords) :
    (fun x => (F x).eval g (args D p)) =
    (fun x => (F x).constTerm) + g •
      ((fun x => (F x).linear.coeff 0) +
        (fun x j => (F x).linear.coeff (Finsupp.single (Sum.inl j) 1)) *ᵥ p.2 +
        (fun x j => (F x).linear.coeff (Finsupp.single (Sum.inr j) 1)) *ᵥ p.1) := by
  classical
  funext x
  change (F x).constTerm + g * (F x).linear.eval (args D p) = _
  rw [affine_eval _ (F x).degree, Fintype.sum_sum_type]
  simp only [args,Sum.elim_inl,Sum.elim_inr,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    Matrix.mulVec,dotProduct]
  ring

end

end SigmaModel.PinRotationSource
