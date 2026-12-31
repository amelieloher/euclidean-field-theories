module

public import SigmaModel.Proofs.Lift.Uncut.PhysicalCoordinates
public import SigmaModel.Proofs.Lift.Uncut.Frame
public import SigmaModel.Defs.Lift.Coherent

/-! Exact reconstruction of a coherent pair in the common chart, L3881 and L4016. -/

public section

namespace SigmaModel.LiftUncutSmoothProof

open Bg LiftFlatScore LiftFlat LiftPushforward
open scoped Matrix RealInnerProductSpace

noncomputable section

variable {n L : ℕ} [NeZero L]

omit [NeZero L] in
theorem noise_pos {D : LiftStepData n L} (h : ChartReady D) :
    0 < spinNoise D.strength := inv_pos.mpr (Real.sqrt_pos.mpr h.positive)

theorem output_physical (D : LiftStepData n L) (e : Sph n) (u : AmbientPair D)
    (j : Coarse D) (hg : spinNoise D.strength ≠ 0) :
    spinNoise D.strength • coordinatesAt (ambientOutput D e u) j =
      spinProj e (u (Sum.inr j)) := by
  have h : coordinatesAt (ambientOutput D e u) j =
      (spinNoise D.strength)⁻¹ • spinProj e (u (Sum.inr j)) := by
    ext i
    rfl
  rw [h, smul_smul, mul_inv_cancel₀ hg, one_smul]

theorem input_physical (D : LiftStepData n L) (e : Sph n) (u : AmbientPair D)
    (x : Fine D) (hg : spinNoise D.strength ≠ 0) :
    spinNoise D.strength • coordinatesAt (ambientInput D e u) x =
      physicalInput (spinTriple D e x u) := by
  have h : coordinatesAt (ambientInput D e u) x =
      (spinNoise D.strength)⁻¹ • physicalInput (spinTriple D e x u) := by
    ext i
    rfl
  rw [h, smul_smul, mul_inv_cancel₀ hg, one_smul]

theorem raw_physical (D : LiftStepData n L) (q : Config (Fine D) n)
    (V : Config (Coarse D) n) (x : Fine D) (hg : spinNoise D.strength ≠ 0) :
    spinNoise D.strength • coordinatesAt (D.chart.coordinates q V) x =
      spinProj (V (D.chart.parent x)) (q x) := by
  have h : coordinatesAt (D.chart.coordinates q V) x =
      (spinNoise D.strength)⁻¹ • spinProj (V (D.chart.parent x)) (q x) := by
    ext i
    rfl
  rw [h, smul_smul, mul_inv_cancel₀ hg, one_smul]

theorem output_readback (D : LiftStepData n L) (e : Sph n) (p : Config (JointSite D) n)
    (hg : spinNoise D.strength ≠ 0)
    (hp : ∀ j : Coarse D, 0 < inner ℝ (e : Amb n) (p (Sum.inr j) : Amb n)) :
    D.chart.outputAt e (ambientOutput D e (ambientConfig p)) = p ∘ Sum.inr := by
  funext j
  let w := ambientOutput D e (ambientConfig p)
  let V := p (Sum.inr j)
  have ht : spinNoise D.strength • spinChartProject e w j = SpinOutput.project e V := by
    apply Subtype.ext
    change spinNoise D.strength • spinProj (e : Amb n) (coordinatesAt w j) = _
    rw [← ZonalWeighted.proj_smul, output_physical D e _ j hg]
    change spinProj (e : Amb n) (spinProj e V) = _
    rw [← ambientProj_apply, ← ambientProj_apply, ambientProj_idem]
    exact SpinOutput.project_coe e V |>.symm
  have hgraph : spinGraphChart e (spinNoise D.strength • spinChartProject e w j) = V := by
    rw [ht]
    exact SpinOutput.graph_inverse e V (hp j)
  unfold LiftChart.outputAt
  rw [dite_eq_left (hgraph ▸ V.property)]
  exact Subtype.ext hgraph

theorem input_readback (D : LiftStepData n L) (e : Sph n) (p : Config (JointSite D) n)
    (hg : spinNoise D.strength ≠ 0) :
    ambientInput D e (ambientConfig p) =
      (D.chart.commonFrame e (p ∘ Sum.inr))ᵀ *ᵥ
        D.chart.coordinates (p ∘ Sum.inl) (p ∘ Sum.inr) := by
  let q := p ∘ Sum.inl
  let V := p ∘ Sum.inr
  let z := D.chart.coordinates q V
  let R := D.chart.commonFrame e V
  have h (x : Fine D) : spinNoise D.strength • coordinatesAt (Rᵀ *ᵥ z) x =
      physicalInput (spinTriple D e x (ambientConfig p)) := by
    rw [LiftVelocity.coordinatesAt_frame_transpose, ← map_smul, raw_physical D q V x hg]
    rfl
  funext i
  have he := congrArg (fun v : Amb n => v i.2)
    ((input_physical D e (ambientConfig p) i.1 hg).trans (h i.1).symm)
  change spinNoise D.strength * ambientInput D e (ambientConfig p) i =
    spinNoise D.strength * (Rᵀ *ᵥ z) i at he
  exact mul_left_cancel₀ hg he

theorem output_norm (D : LiftStepData n L) (e : Sph n) (p : Config (JointSite D) n)
    (hr : ChartReady D) (hp : D.chart.IsCoherent e (p ∘ Sum.inr)) :
    ‖ambientOutput D e (ambientConfig p)‖ ≤ Real.log D.strength^45 := by
  refine (pi_norm_le_iff_of_nonneg (pow_nonneg (zero_le_one.trans hr.hs) 45)).mpr fun i => ?_
  exact (PiLp.norm_apply_le _ i.2).trans (hp i.1).2

private theorem physical_norm {e q : Sph n} (h : 0 < inner ℝ (e : Amb n) (q : Amb n)) :
    ‖spinProj (e : Amb n) (q : Amb n)‖ < 1 := by
  have hs := ZonalWeighted.norm_sq_proj e (q : Amb n)
  rw [show ‖(q : Amb n)‖ = 1 by simp] at hs
  change ‖spinProj (e : Amb n) (q : Amb n)‖^2 = 1^2 - inner ℝ (e : Amb n) (q : Amb n)^2 at hs
  nlinarith [sq_pos_of_pos h, norm_nonneg (spinProj (e : Amb n) (q : Amb n))]

theorem positive_physical (D : LiftStepData n L) (e : Sph n)
    (p : Config (JointSite D) n)
    (hV : ∀ j : Coarse D, 0 < inner ℝ (e : Amb n) (p (Sum.inr j) : Amb n))
    (hq : ∀ x : Fine D, 0 < inner ℝ (p (Sum.inr (D.chart.parent x)) : Amb n)
      (p (Sum.inl x) : Amb n)) :
    (∀ j : Coarse D, ‖spinProj (e : Amb n) (p (Sum.inr j) : Amb n)‖ < 1) ∧
      ∀ x : Fine D, ‖physicalInput (spinTriple D e x (ambientConfig p))‖ < 1 := by
  refine ⟨fun j => physical_norm (hV j), fun x => ?_⟩
  let v := p (Sum.inr (D.chart.parent x))
  have hanti : -1 < inner ℝ (v : Amb n) (e : Amb n) := by
    rw [real_inner_comm]
    exact lt_trans (by norm_num) (hV _)
  change ‖shortestRotation v e (spinProj (v : Amb n) (p (Sum.inl x) : Amb n))‖ < 1
  rw [(ShortestRotation.proof n v e hanti).1]
  exact physical_norm (hq x)

/-- The larger physical box is contained in a fixed compact subset of the graph domain. -/
theorem coherent_physical_small (D : LiftStepData n L) (e : Sph n)
    (p : Config (JointSite D) n) (hr : ChartReady D)
    (hp : LiftCoherentPair D e (p ∘ Sum.inl) (p ∘ Sum.inr)) :
    (∀ j : Coarse D, ‖spinProj (e : Amb n) (p (Sum.inr j) : Amb n)‖ ≤ 1/2) ∧
      ∀ x : Fine D, ‖physicalInput (spinTriple D e x (ambientConfig p))‖ ≤ 1/2 := by
  have hg := noise_pos hr
  have ht := hr.scale_small
  have hs := hr.hs
  have ht' : spinNoise D.strength * Real.log D.strength^60 <
      (8*(n+2:ℝ))⁻¹ := ht
  have hδ : (8*(n+2:ℝ))⁻¹ ≤ (16:ℝ)⁻¹ :=
    inv_anti₀ (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hpow : Real.log D.strength^45 ≤ Real.log D.strength^60 :=
    pow_le_pow_right₀ hs (by decide)
  constructor
  · intro j
    have h := (hp.1 j).2
    change ‖(spinNoise D.strength)⁻¹ • spinProj (e : Amb n) (p (Sum.inr j) : Amb n)‖ ≤
      Real.log D.strength^45 at h
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hg.le)] at h
    have h' := (inv_mul_le_iff₀ hg).mp h
    have hh := (mul_le_mul_of_nonneg_left hpow hg.le).trans
      (ht'.le.trans hδ)
    linarith
  · intro x
    let q := p ∘ Sum.inl
    let V := p ∘ Sum.inr
    let v := V (D.chart.parent x)
    have hanti : -1 < inner ℝ (v : Amb n) (e : Amb n) := by
      rw [real_inner_comm]
      exact lt_trans (by norm_num) (hp.1 _).1
    change ‖shortestRotation v e (spinProj (v : Amb n) (q x : Amb n))‖ ≤ 1/2
    rw [(ShortestRotation.proof n v e hanti).1, ← raw_physical D q V x hg.ne',
      norm_smul, Real.norm_of_nonneg hg.le]
    have hcoord := (norm_coordinatesAt_le (D.chart.coordinates q V) x).trans
      (mul_le_mul_of_nonneg_left hp.2.2 (by positivity))
    have hh := mul_le_mul_of_nonneg_left hcoord hg.le
    have hbound : spinNoise D.strength * ((n+1:ℝ) * (2*Real.log D.strength^60)) ≤ 1/2 := by
      calc
        _ = 2*(n+1:ℝ)*(spinNoise D.strength*Real.log D.strength^60) := by ring
        _ ≤ 2*(n+1:ℝ)*(8*(n+2:ℝ))⁻¹ :=
          mul_le_mul_of_nonneg_left ht'.le (by positivity)
        _ ≤ _ := by
          rw [← div_eq_mul_inv]
          apply (div_le_iff₀ (by positivity)).2
          linarith [Nat.cast_nonneg (α := ℝ) n]
    exact hh.trans hbound

end

end SigmaModel.LiftUncutSmoothProof

