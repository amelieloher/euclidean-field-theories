module

public import SigmaModel.Proofs.Lift.Edge.Correction
public import SigmaModel.Proofs.Lift.Edge.Tail
public import SigmaModel.Proofs.Lift.Edge.Euclidean

/-! Passing the weighted row estimates to the edge gradient, L4048 (LiftOneEdge). -/

public section

open scoped Matrix RealInnerProductSpace

namespace SigmaModel.LiftEdge

open LiftOneProof Tools

noncomputable section

variable {n L : ℕ} [NeZero L] {D : LiftStepData n L} {X : TorusChain} {i : ℕ}
    (H : Patch D X i)

abbrev parent (x : X.Grp i) := H.T.blockOf D.grid H.U x

def centered (B : LiftLabel (X.Grp (i + 1)) n → ℝ) (x : X.Grp i) :
    LiftLabel (X.Grp (i + 1)) n → ℝ := fun α => B α - B (parent H x, α.2)

@[expose] def edgeSum (B : LiftLabel (X.Grp (i + 1)) n → ℝ) (x : X.Grp i) : ℝ :=
  ∑ e : EdgeOf (X.Grp (i + 1)), (1 + H.U.dist (parent H x) e.1)⁻¹ ^ 10 *
    ‖liftSpatialGrad H.U.step (fun Y (_ : Unit) => liftAtSite B Y) e ()‖

omit [NeZero L] in
theorem edgeSum_nonneg (B : LiftLabel (X.Grp (i + 1)) n → ℝ) (x : X.Grp i) :
    0 ≤ edgeSum H B x := Finset.sum_nonneg fun _ _ => by positivity

omit [NeZero L] in
theorem centered_bound (B : LiftLabel (X.Grp (i + 1)) n → ℝ) (x : X.Grp i)
    (α : LiftLabel (X.Grp (i + 1)) n) :
    |centered H B x α| ≤ 2 * (1 + H.U.dist (parent H x) α.1) ^ 11 * edgeSum H B x := by
  calc
    _ ≤ ‖liftAtSite B α.1 - liftAtSite B (parent H x)‖ :=
      PiLp.norm_apply_le _ α.2
    _ ≤ _ := edge_difference H.U (liftAtSite B) (parent H x) α.1

/-- Folded correction action. The finite-sum identity follows the proof of
fold_correction in SigmaModel/Proofs/Lift/Equivariance/Proof.lean of this repository. -/
private theorem fold_correction (q : Config (X.Grp i) n) (V : Config (X.Grp (i + 1)) n)
    (B : LiftLabel (X.Grp (i + 1)) n → ℝ) (x : X.Grp i) (τ : Bg.RotPlane n) :
    ((D.kernel X i q V - prediction D X i) *ᵥ B) (x, τ) =
      X.liftCutoff D.grid D.strength D.nextStrength i x q V *
        (D.uncutCorrection (completeQ D X i x q V) (completeV D X i x V) *ᵥ
          fun j => B (pull D X i x j.1, j.2)) (auxAnchor D X i x, τ) := by
  classical
  rw [Matrix.mulVec, dotProduct]
  simp_rw [kernel_entry, mul_assoc, ← Finset.mul_sum]
  congr 1
  rw [Matrix.mulVec, dotProduct]
  conv_lhs => rw [Fintype.sum_prod_type]
  conv_rhs => rw [Fintype.sum_prod_type]
  simp only [Finset.sum_mul]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ρ _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  simp only [ite_mul, zero_mul]
  rw [Finset.sum_eq_single (pull D X i x j)]
  · simp
  · intro y _ hy
    simp [Ne.symm hy]
  · simp

/-- A uniform weighted auxiliary row bound gives the physical correction estimate. -/
theorem correction_action (a C : ℝ) (hC : 0 ≤ C)
    (q : Config (X.Grp i) n) (V : Config (X.Grp (i + 1)) n)
    (B : LiftLabel (X.Grp (i + 1)) n → ℝ) (x : X.Grp i) (τ : Bg.RotPlane n)
    (hrow : ∀ R : Receiver H, R.x = x → R.q = q → R.V = V →
      ∑ α : LiftLabel (AuxCoarse D) n,
        |D.uncutCorrection R.Q R.W (auxAnchor D X i R.x, τ) α| *
          (1 + H.B.dist 0 α.1) ^ 11 ≤ spinNoise D.strength * R.weight a * C) :
    |((D.kernel X i q V - prediction D X i) *ᵥ centered H B x) (x, τ)| ≤
      2 * C * spinNoise D.strength *
        min H.s (X.liftChordWeight D.grid D.strength D.nextStrength a i x q V) *
        edgeSum H B x := by
  classical
  rw [fold_correction]
  let z := min H.s (X.liftChordWeight D.grid D.strength D.nextStrength a i x q V)
  have hz : 0 ≤ z := zero_le_one.trans (clipped_weight_one H a q V x)
  have hg : 0 ≤ spinNoise D.strength := by unfold spinNoise; positivity
  have hS := edgeSum_nonneg H B x
  by_cases hχ : X.liftCutoff D.grid D.strength D.nextStrength i x q V = 0
  · rw [hχ, zero_mul, abs_zero]
    positivity
  let R : Receiver H := ⟨x, q, V, hχ⟩
  have hcut := R.cutoff_le_one
  change |X.liftCutoff D.grid D.strength D.nextStrength i x q V *
    (D.uncutCorrection R.Q R.W *ᵥ fun j => centered H B x (pull D X i x j.1, j.2))
      (auxAnchor D X i x, τ)| ≤ _
  rw [abs_mul, abs_of_nonneg hcut.1]
  apply (mul_le_of_le_one_left (abs_nonneg _) hcut.2).trans
  rw [Matrix.mulVec, dotProduct]
  have hfield (α : LiftLabel (AuxCoarse D) n) :
      |centered H B x (pull D X i x α.1, α.2)| ≤
        2 * (1 + H.B.dist 0 α.1) ^ 11 * edgeSum H B x := by
    refine (centered_bound H B x _).trans ?_
    have h := H.pull_dist x α.1
    have hh := dist_nonneg H.U (parent H x) (pull D X i x α.1)
    gcongr
  have hr := hrow R rfl rfl rfl
  change _ ≤ spinNoise D.strength * z * C at hr
  calc
    _ ≤ ∑ α : LiftLabel (AuxCoarse D) n,
        |D.uncutCorrection R.Q R.W (auxAnchor D X i x, τ) α *
          centered H B x (pull D X i x α.1, α.2)| := Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ α : LiftLabel (AuxCoarse D) n,
        (|D.uncutCorrection R.Q R.W (auxAnchor D X i x, τ) α| *
          (1 + H.B.dist 0 α.1) ^ 11) * (2 * edgeSum H B x) := by
      apply Finset.sum_le_sum
      intro α _
      rw [abs_mul]
      refine (mul_le_mul_of_nonneg_left (hfield α) (abs_nonneg _)).trans_eq ?_
      ring
    _ = (∑ α : LiftLabel (AuxCoarse D) n,
        |D.uncutCorrection R.Q R.W (auxAnchor D X i x, τ) α| *
          (1 + H.B.dist 0 α.1) ^ 11) * (2 * edgeSum H B x) := (Finset.sum_mul ..).symm
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_right hr (by positivity : 0 ≤ 2 * edgeSum H B x)
      change _ ≤ 2 * C * spinNoise D.strength * z * edgeSum H B x
      exact hh.trans_eq (by ring)

omit [NeZero L] in
/-- A folded scalar tail acts on the centered array with the same edge budget. -/
theorem tail_action (r C : ℝ)
    (B : LiftLabel (X.Grp (i + 1)) n → ℝ) (x : X.Grp i) (τ : Bg.RotPlane n)
    (hmass : ∑ Y, Real.exp (-r * H.U.dist (parent H x) Y) *
      (1 + H.U.dist (parent H x) Y) ^ 11 ≤ C)
    (K : ℝ) (hK : 0 ≤ K)
    (htail : ∀ Y, |foldKernel H.T.lift H.U.proj
      (liftTruncatedPred D.grid D.covariance H.s) x Y -
        foldKernel H.T.lift H.U.proj (D.grid.pred D.covariance) x Y| ≤
      spinNoise D.strength * K * Real.exp (-r * H.U.dist (parent H x) Y)) :
    |((prediction D X i - liftPlaneKernel
      (foldKernel H.T.lift H.U.proj (D.grid.pred D.covariance))) *ᵥ centered H B x) (x, τ)| ≤
        2 * K * C * spinNoise D.strength * edgeSum H B x := by
  have hg : 0 ≤ spinNoise D.strength := by unfold spinNoise; positivity
  have hS := edgeSum_nonneg H B x
  rw [Matrix.sub_mulVec, Pi.sub_apply, prediction, plane_apply, plane_apply,
    ← Finset.sum_sub_distrib]
  simp_rw [← sub_mul]
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ Y, (spinNoise D.strength * K * Real.exp (-r * H.U.dist (parent H x) Y)) *
        (2 * (1 + H.U.dist (parent H x) Y) ^ 11 * edgeSum H B x) := by
      apply Finset.sum_le_sum
      intro Y _
      rw [abs_mul]
      exact mul_le_mul (htail Y) (centered_bound H B x (Y, τ)) (abs_nonneg _) (by positivity)
    _ = (2 * K * spinNoise D.strength * edgeSum H B x) *
        ∑ Y, Real.exp (-r * H.U.dist (parent H x) Y) *
          (1 + H.U.dist (parent H x) Y) ^ 11 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro Y _
      ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hmass (by positivity)).trans_eq (by ring)

/-- Cancellation on constants permits centering the array before summing both errors. -/
theorem combined_action (a Cc Ct : ℝ) (hCt : 0 ≤ Ct)
    (q : Config (X.Grp i) n) (V : Config (X.Grp (i + 1)) n)
    (B : LiftLabel (X.Grp (i + 1)) n → ℝ) (x : X.Grp i)
    (hconst : ∀ a : Bg.RotPlane n → ℝ, ∀ τ : Bg.RotPlane n,
      (D.kernel X i q V *ᵥ fun Y => a Y.2) (x, τ) = a τ)
    (hfull : ∀ a : Bg.RotPlane n → ℝ,
      liftPlaneKernel (foldKernel H.T.lift H.U.proj (D.grid.pred D.covariance)) *ᵥ
        (fun Y => a Y.2) = fun x => a x.2)
    (hc : ∀ τ : Bg.RotPlane n,
      |((D.kernel X i q V - prediction D X i) *ᵥ centered H B x) (x, τ)| ≤
        2 * Cc * spinNoise D.strength *
          min H.s (X.liftChordWeight D.grid D.strength D.nextStrength a i x q V) *
          edgeSum H B x)
    (ht : ∀ τ : Bg.RotPlane n,
      |((prediction D X i - liftPlaneKernel
        (foldKernel H.T.lift H.U.proj (D.grid.pred D.covariance))) *ᵥ
          centered H B x) (x, τ)| ≤ 2 * Ct * spinNoise D.strength * edgeSum H B x) :
    ‖liftAtSite ((D.kernel X i q V -
      liftPlaneKernel (foldKernel H.T.lift H.U.proj (D.grid.pred D.covariance))) *ᵥ B) x‖ ≤
        (Fintype.card (Bg.RotPlane n) : ℝ) * (2 * Cc + 2 * Ct) * spinNoise D.strength *
          min H.s (X.liftChordWeight D.grid D.strength D.nextStrength a i x q V) *
          edgeSum H B x := by
  let P := liftPlaneKernel (n := n) (foldKernel H.T.lift H.U.proj (D.grid.pred D.covariance))
  let U := D.kernel X i q V
  let P' := prediction D X i
  let z := min H.s (X.liftChordWeight D.grid D.strength D.nextStrength a i x q V)
  let a₀ := fun τ => B (parent H x, τ)
  have hB : centered H B x = B - fun Y => a₀ Y.2 := rfl
  have hcent (τ : Bg.RotPlane n) :
      ((U - P) *ᵥ B) (x, τ) = ((U - P) *ᵥ centered H B x) (x, τ) := by
    rw [hB, Matrix.mulVec_sub, Pi.sub_apply]
    simp only [Matrix.sub_mulVec, Pi.sub_apply]
    rw [hconst a₀ τ, hfull a₀, sub_self, sub_zero]
  have hsplit : U - P = (U - P') + (P' - P) := by abel
  have hz := clipped_weight_one H a q V x
  have hg : 0 ≤ spinNoise D.strength := by unfold spinNoise; positivity
  have hS := edgeSum_nonneg H B x
  have hbound (τ : Bg.RotPlane n) :
      |((U - P) *ᵥ B) (x, τ)| ≤ (2 * Cc + 2 * Ct) * spinNoise D.strength * z *
        edgeSum H B x := by
    rw [hcent, hsplit, Matrix.add_mulVec, Pi.add_apply]
    refine (abs_add_le _ _).trans ?_
    have h₁ := hc τ
    have h₂ := ht τ
    have h₃ : 2 * Ct * spinNoise D.strength * edgeSum H B x ≤
        2 * Ct * spinNoise D.strength * z * edgeSum H B x := by
      change 1 ≤ z at hz
      have hb : 0 ≤ 2 * Ct * spinNoise D.strength := by positivity
      nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz hb) hS]
    change |((U - P') *ᵥ centered H B x) (x, τ)| ≤
      2 * Cc * spinNoise D.strength * z * edgeSum H B x at h₁
    change |((P' - P) *ᵥ centered H B x) (x, τ)| ≤ _ at h₂
    nlinarith only [h₁, h₂, h₃]
  refine (norm_le_sum_abs _).trans ?_
  change (∑ τ : Bg.RotPlane n, |((U - P) *ᵥ B) (x, τ)|) ≤ _
  exact (Finset.sum_le_sum fun τ _ => hbound τ).trans_eq (by simp; ring)

end
end SigmaModel.LiftEdge

