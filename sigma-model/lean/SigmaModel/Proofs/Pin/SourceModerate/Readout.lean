module

public import SigmaModel.Proofs.Lift.Uncut.Readback
public import SigmaModel.Proofs.Spin.Auxiliary.PotentialGraph
public import SigmaModel.Proofs.Spin.Output.Graph
public import SigmaModel.Defs.Lift.Coherent

/-! Uniform jets of the globally clipped readout used in L4409–L4411. -/

public section

namespace SigmaModel.PinSourceModerateProof

open Bg LiftFlatScore LiftUncutSmoothProof
open scoped RealInnerProductSpace

noncomputable section

variable {n L : ℕ} [NeZero L]

omit [NeZero L] in
private theorem scale_bound (D : LiftStepData n L) (h : ChartReady D) :
    2 * spinNoise D.strength * (Real.log D.strength ^ 3) ^ 20 < 1/2 := by
  rw [← pow_mul]
  have ht := h.scale_small
  change spinNoise D.strength * Real.log D.strength ^ 60 < _ at ht
  have hδ : (8 * (n + 2 : ℝ))⁻¹ ≤ (16 : ℝ)⁻¹ := by
    apply inv_anti₀ (by norm_num)
    linarith [Nat.cast_nonneg (α := ℝ) n]
  nlinarith [ht.trans_le hδ]

/-- The extended readout remains in the coherent domain even where clipping is active. -/
theorem read_coherent (D : LiftStepData n L) (h : ChartReady D) (e : Sph n)
    (V : Config (Coarse D) n) (hV : D.chart.IsCoherent e V) (z : D.InputCoord → ℝ) :
    LiftCoherentPair D e (D.chart.read V z) V := by
  let σ := Real.log D.strength ^ 3
  let g := spinNoise D.strength
  let τ := 2 * g * σ ^ 20
  have hσ : 0 < σ := pow_pos (zero_lt_one.trans_le h.hs) _
  have hg : 0 < g := noise_pos h
  have hτ : 0 < τ := by dsimp [τ]; positivity
  have ht : τ < 1/2 := scale_bound D h
  let u (x : Fine D) := SpinAuxPotential.clipCoord (V (D.chart.parent x)) (σ ^ 20) x z
  have hu x : ‖u x‖ ≤ 1 := SpinAuxPotential.clipCoord_norm _ _ _ _
  have hperp x : inner ℝ (V (D.chart.parent x) : Amb n) (u x) = 0 :=
    SpinAuxPotential.clipCoord_tangent _ _ _ _
  have hread (x : Fine D) : (D.chart.read V z x : Amb n) =
      Real.sqrt (1 - τ ^ 2 * ‖u x‖ ^ 2) • (V (D.chart.parent x) : Amb n) + τ • u x :=
    SpinAuxPotential.chart_read_eq _ hg.le hσ (ht.le.trans (by norm_num)) x z
  refine ⟨hV, fun x => ?_, ?_⟩
  · rw [hread x, inner_add_right, real_inner_smul_right, real_inner_smul_right, hperp x,
      mul_zero, add_zero, real_inner_self_eq_norm_sq]
    have hv : ‖(V (D.chart.parent x) : Amb n)‖ = 1 := by simp
    rw [hv, one_pow, mul_one]
    apply Real.sqrt_pos.2
    have hh := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (hu x) 2) (sq_nonneg τ)
    nlinarith
  · apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro a
    change ‖((g⁻¹ • spinProj (V (D.chart.parent a.1) : Amb n)
      (D.chart.read V z a.1 : Amb n) : Amb n) a.2)‖ ≤ _
    rw [hread a.1, SpinAuxPotential.chart_proj_of_graph _ (hperp a.1), smul_smul]
    have hmul : g⁻¹ * τ = 2 * σ ^ 20 := by dsimp [τ]; field_simp
    rw [hmul]
    calc
      _ ≤ ‖(2 * σ ^ 20 : ℝ) • u a.1‖ := PiLp.norm_apply_le _ _
      _ ≤ 2 * Real.log D.strength ^ 60 := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        simpa only [σ, ← pow_mul] using mul_le_of_le_one_right
          (show 0 ≤ 2 * σ ^ 20 by positivity) (hu a.1)

/-- Uniform ambient jets of the joint spin readout (both input and output sites). -/
theorem read_jets (n r : ℕ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (L : ℕ) [NeZero L] (D : LiftStepData n L), ChartReady D →
      ∀ (V : Config (Coarse D) n) (z : D.InputCoord → ℝ),
        LiftFlatScore.JetAt r
          (fun y => ambientConfig (Sum.elim (D.chart.read V y) V)) z A := by
  obtain ⟨B, hB, hclip⟩ := SpinAuxPotential.clipCoord_jet n r
  obtain ⟨C, hC, hgraph⟩ := SpinAuxPotential.graphSpin_jet n r
  let A := r.factorial * C * B^r
  have hA : 1 ≤ A := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.factorial_pos r) hC)
    (one_le_pow₀ hB)
  refine ⟨A, hA, ?_⟩
  intro L _ D h V z
  let σ := Real.log D.strength ^ 3
  let g := spinNoise D.strength
  let τ := 2 * g * σ ^ 20
  have hσ : 0 < σ := pow_pos (zero_lt_one.trans_le h.hs) _
  have hg : 0 < g := noise_pos h
  have hτ : 0 ≤ τ := by dsimp [τ]; positivity
  have ht : τ < 1/2 := scale_bound D h
  refine SpinAuxPotential.jet_pi (by linarith) fun i => ?_
  cases i with
  | inr j =>
    exact (LiftFlatScore.JetAt.const r (V j : Amb n) z).mono (by simpa)
  | inl x =>
    let e := V (D.chart.parent x)
    let u := SpinAuxPotential.clipCoord e (σ ^ 20) x
    have hu := hclip (ContinuousLinearMap.id ℝ (D.InputCoord → ℝ))
      ContinuousLinearMap.norm_id_le e (σ ^ 20) x z (one_le_pow₀ (one_le_pow₀ h.hs))
    have hn (y : D.InputCoord → ℝ) : ‖τ • u y‖ < 1/2 := by
      rw [norm_smul, Real.norm_of_nonneg hτ]
      exact (mul_le_of_le_one_right hτ (SpinAuxPotential.clipCoord_norm _ _ _ _)).trans_lt ht
    obtain ⟨hs, hj⟩ := hgraph (ContinuousLinearMap.id ℝ (Amb n)) e (u z) τ
      ContinuousLinearMap.norm_id_le hτ (hn z)
    have hj' : LiftFlatScore.JetAt r (fun v => (SpinAuxPotential.graphSpin e (τ • v) : Amb n))
        (u z) C := ⟨hs, fun j hj' => (hj j hj').trans
          (mul_le_of_le_one_right (by linarith) (pow_le_one₀ hτ (by linarith)))⟩
    have hh := hu.comp hj'
    rw [max_eq_right hB] at hh
    have he (y : D.InputCoord → ℝ) : (D.chart.read V y x : Amb n) =
        SpinAuxPotential.graphSpin e (τ • u y) := by
      rw [SpinAuxPotential.graphSpin_coe _ _ ((hn y).le.trans (by norm_num))]
      have hp := SpinAuxPotential.clipCoord_tangent e (σ ^ 20) x y
      have hz : spinProj (e : Amb n) (τ • u y) = τ • u y := by
        simp [spinProj, real_inner_smul_right, show inner ℝ (e : Amb n) (u y) = 0 from hp]
      change (D.chart.read V y x : Amb n) = _
      unfold SpinAuxPotential.ambientGraph
      rw [hz]
      change (D.chart.read V y x : Amb n) =
        Real.sqrt (1 - ‖τ • u y‖ ^ 2) • (e : Amb n) + τ • u y
      rw [norm_smul, Real.norm_of_nonneg hτ, mul_pow]
      exact SpinAuxPotential.chart_read_eq e hg.le hσ (ht.le.trans (by norm_num)) x y
    refine hh.congr ?_
    exact Filter.Eventually.of_forall he

end

end SigmaModel.PinSourceModerateProof

