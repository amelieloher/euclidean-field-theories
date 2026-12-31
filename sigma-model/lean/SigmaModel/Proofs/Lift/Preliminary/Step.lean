module

public import SigmaModel.Proofs.Lift.Preliminary.Duhamel
public import SigmaModel.Proofs.Lift.Preliminary.EdgeSums

/-! The mixed-norm error of one step (L4256–L4259),
using the preliminary pointwise chord bound. -/

public section

namespace SigmaModel.LiftPreliminary

open MeasureTheory
open scoped Matrix ENNReal
open Bg.MixedNorm (squareNorm)

noncomputable section

/-- Schur applied to an edge-to-site estimate with its block-distance majorant. -/
theorem edge_schur {Ω G H E F : Type} [MeasurableSpace Ω]
    [AddCommGroup G] [AddCommGroup H] [Fintype G] [Fintype H]
    [NormedAddCommGroup E] [NormedAddCommGroup F]
    {g : StepGrid} {T : Periods G} {U : Periods H}
    (hg : g.IsLawful) (hT : T.IsCoarse g U)
    (μ : Measure Ω) {p R γ : ℝ} (hp : 1 ≤ p) (hR : 0 < R) (hγ : 0 ≤ γ)
    (hMass : ∀ y : H, ∑ z : H, (1 + U.dist y z)⁻¹ ^ 10 ≤ R)
    (f : EdgeOf H → Ω → E) (h : G → Ω → F)
    (hf : ∀ e, MemLp (f e) (ENNReal.ofReal p) μ)
    (hh : ∀ x, AEStronglyMeasurable (h x) μ)
    (hpoint : ∀ x ω, ‖h x ω‖ ≤ γ *
      ∑ e : EdgeOf H, (1 + U.dist (T.blockOf g U x) e.1)⁻¹ ^ 10 * ‖f e ω‖) :
    (∀ x, MemLp (h x) (ENNReal.ofReal p) μ) ∧
      squareNorm μ p h ≤ γ * ((2 + (g.block.card : ℝ)) * R) * squareNorm μ p f := by
  obtain ⟨hrow, hcol⟩ := edge_mass hg hT R hMass
  let r := γ * ((2 + (g.block.card : ℝ)) * R)
  have hr : 0 ≤ r := by dsimp [r]; positivity
  let K (x : G) (e : EdgeOf H) := γ * (1 + U.dist (T.blockOf g U x) e.1)⁻¹ ^ 10
  have hK : ∀ x e, 0 ≤ K x e := by
    intro x e
    exact mul_nonneg hγ (pow_nonneg (inv_nonneg.mpr
      (by linarith [Tools.dist_nonneg U (T.blockOf g U x) e.1])) _)
  have hr' (x : G) : ∑ e, K x e ≤ r := by
    simp only [K, ← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ hγ
    exact (hrow x).trans (by nlinarith [Nat.cast_nonneg (α := ℝ) g.block.card])
  have hc' (e : EdgeOf H) : ∑ x, K x e ≤ r := by
    simp only [K, ← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ hγ
    exact (hcol e).trans (by linarith)
  have hpt (x : G) : ∀ᵐ ω ∂μ, ‖h x ω‖ ≤ ∑ e, K x e * ‖f e ω‖ := by
    filter_upwards [] with ω
    simpa only [K, mul_assoc, ← Finset.mul_sum] using hpoint x ω
  obtain ⟨hm, hb⟩ := Tools.schur_of_real_sums μ hp hr hr K hK hr' hc' f h hf hh hpt
  rw [← pow_two, Real.sqrt_sq hr] at hb
  exact ⟨hm, hb⟩

variable {X : TorusChain} {n J L : ℕ} [NeZero L]

/-- The sitewise error array is the one-step matrix correction on the next field. -/
theorem history_error_eq (D : ℕ → LiftStepData n L) {k i : ℕ}
    (a : LiftLabel (X.Grp k) n → ℝ) (hi : i < k) (g : ℕ → StepGrid)
    (C : ℕ → Lattice → Lattice → ℝ) (x : X.Grp i) (q : X.LocHistory J n) :
    errorArray g C (array D k a) i x q =
      liftAtSite ((X.liftHistoryStep D q i -
        liftPlaneKernel (onePred (X := X) g C i)) *ᵥ field D k a (i+1) q) x := by
  unfold errorArray
  change array D k a i x q - liftKernelAct (onePred g C i) (array D k a (i+1)) x q = _
  rw [show array D k a i x q = liftAtSite (field D k a i q) x by rfl]
  rw [field_step D a q hi, Matrix.sub_mulVec]
  change _ = liftAtSite (X.liftHistoryStep D q i *ᵥ field D k a (i+1) q) x -
    liftAtSite (liftPlaneKernel (onePred g C i) *ᵥ field D k a (i+1) q) x
  rw [plane_act (onePred (X := X) g C i) (field D k a (i+1)) x q]
  rfl

/-- Finite prediction preserves moments. -/
theorem kernelAct_memLp {Ω G H E : Type} [MeasurableSpace Ω] [Fintype H]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure Ω) (p : ℝ≥0∞) (P : G → H → ℝ)
    (f : H → Ω → E) (hf : ∀ y, MemLp (f y) p μ) (x : G) :
    MemLp (liftKernelAct P f x) p μ := by
  exact memLp_finsetSum _ fun y _ => (hf y).const_smul (P x y)

/-- The edge estimate on a pair of configurations applies to a history array and gives
a mixed-norm estimate with the period-independent Schur factor. -/
theorem history_step_norm (D : ℕ → LiftStepData n L) {k i : ℕ}
    (a : LiftLabel (X.Grp k) n → ℝ) (hi : i < k) (hiJ : i < J)
    (g : ℕ → StepGrid) (C : ℕ → Lattice → Lattice → ℝ)
    (hg : (g i).IsLawful) (hT : (X.per i).IsCoarse (g i) (X.per (i+1)))
    (μ : Measure (X.LocHistory J n)) {p R Ke rate b b' : ℝ}
    (hp : 1 ≤ p) (hR : 0 < R) (hKe : 0 < Ke) (hb : 1 ≤ b)
    (hMass : ∀ y : X.Grp (i+1), ∑ z : X.Grp (i+1),
      (1 + (X.per (i+1)).dist y z)⁻¹ ^ 10 ≤ R)
    (hf : ∀ j ≤ k, ∀ x : X.Grp j, MemLp (array D k a j x) (ENNReal.ofReal p) μ)
    (hEdge : ∀ q V (B : LiftLabel (X.Grp (i+1)) n → ℝ) (x : X.Grp i),
      let P := liftPlaneKernel (onePred (X := X) g C i)
      let z := min (Real.log b) (X.liftChordWeight (g i) b b' rate i x q V)
      let G := liftSpatialGrad (X.per (i+1)).step (fun y (_ : Unit) => liftAtSite B y)
      ‖liftAtSite (((D i).kernel X i q V - P) *ᵥ B) x‖ ≤ Ke*spinNoise b*z *
        ∑ e : EdgeOf (X.Grp (i+1)),
          (1+(X.per (i+1)).dist ((X.per i).blockOf (g i) (X.per (i+1)) x) e.1)⁻¹^10 *
            ‖G e ()‖) :
    squareNorm μ p (errorArray g C (array D k a) i) ≤
      Ke*spinNoise b*Real.log b*((2+((g i).block.card : ℝ))*R) *
        squareNorm μ p (liftSpatialGrad (X.per (i+1)).step (array D k a (i+1))) := by
  let f := array (J := J) D k a
  let γ := Ke*spinNoise b*Real.log b
  have hnoise : 0 ≤ spinNoise b := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hγ : 0 ≤ γ := mul_nonneg (mul_nonneg hKe.le hnoise) (Real.log_nonneg hb)
  have hmem (x : X.Grp i) : MemLp (errorArray g C f i x) (ENNReal.ofReal p) μ := by
    unfold errorArray
    exact (hf i hi.le x).sub (kernelAct_memLp μ _ _ _ (hf (i+1) hi) x)
  have hpt (x : X.Grp i) (q : X.LocHistory J n) :
      ‖errorArray g C f i x q‖ ≤ γ *
        ∑ e : EdgeOf (X.Grp (i+1)),
          (1+(X.per (i+1)).dist ((X.per i).blockOf (g i) (X.per (i+1)) x) e.1)⁻¹^10 *
            ‖liftSpatialGrad (X.per (i+1)).step (f (i+1)) e q‖ := by
    let l : Fin J := ⟨i, hiJ⟩
    have he := hEdge (q l.castSucc) (q l.succ) (field D k a (i+1) q) x
    dsimp only at he
    have hle := min_le_left (Real.log b)
      (X.liftChordWeight (g i) b b' rate i x (q l.castSucc) (q l.succ))
    rw [history_error_eq D a hi, TorusChain.liftHistoryStep, dite_eq_left hiJ]
    have hsum0 : 0 ≤ ∑ e : EdgeOf (X.Grp (i+1)),
        (1+(X.per (i+1)).dist ((X.per i).blockOf (g i) (X.per (i+1)) x) e.1)⁻¹^10 *
          ‖liftSpatialGrad (X.per (i+1)).step (f (i+1)) e q‖ := by
      apply Finset.sum_nonneg
      intro e _
      have hd := Tools.dist_nonneg (X.per (i+1))
        ((X.per i).blockOf (g i) (X.per (i+1)) x) e.1
      positivity
    exact he.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hle (mul_nonneg hKe.le hnoise)) hsum0)
  exact (edge_schur hg hT μ hp hR hγ hMass
    (liftSpatialGrad (X.per (i+1)).step (f (i+1))) (errorArray g C f i)
    (grad_memLp μ _ _ _ (hf (i+1) hi)) (fun x => (hmem x).aestronglyMeasurable) hpt).2

/-- The bound on `log b` and `spinNoise b ^ 2 = b⁻¹` turn the one-step norm estimate
into the squared error budget used in the recurrence. -/
theorem squared_step_bound {δ G Ke M b B : ℝ}
    (hδ : 0 ≤ δ) (hG : 0 ≤ G) (hKe : 0 ≤ Ke) (hM : 0 ≤ M)
    (hb : 0 < b) (hlog : Real.log b ≤ 2*(1+Real.log B))
    (h : δ ≤ Ke*spinNoise b*Real.log b*M*G) :
    δ^2 ≤ (2*Ke*M)^2 * (|b⁻¹| * (1+Real.log B)^2) * G^2 := by
  have hn : 0 ≤ spinNoise b := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hh : δ ≤ (2*Ke*M)*spinNoise b*(1+Real.log B)*G := by
    refine h.trans ?_
    calc
      _ = (Ke*spinNoise b*M*G)*Real.log b := by ring
      _ ≤ (Ke*spinNoise b*M*G)*(2*(1+Real.log B)) :=
        mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = _ := by ring
  have hs := pow_le_pow_left₀ hδ hh 2
  rw [mul_pow, mul_pow, mul_pow, spinNoise, inv_pow, Real.sq_sqrt hb.le] at hs
  simpa only [abs_of_nonneg (inv_nonneg.mpr hb.le), mul_assoc] using hs

end
end SigmaModel.LiftPreliminary
