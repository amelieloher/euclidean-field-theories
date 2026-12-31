module

public import SigmaModel.Proofs.Pin.SourceModerate.Source
public import SigmaModel.Proofs.Pin.SourceModerate.Readout

/-! The inverse chart projection and composition with the cut readout, L4409–L4411. -/

public section

namespace SigmaModel.PinSourceModerateProof

open Bg LiftFlatScore LiftUncutSmoothProof
open scoped Matrix

noncomputable section

variable {n L : ℕ} [NeZero L]

/-- Trace of the ambient source on the entire clipped input domain. -/
theorem read_source_trace (D : LiftStepData n L) (hr : RawReady D) (e : Sph n)
    (V : Config (Coarse D) n) (hV : D.chart.IsCoherent e V)
    (hs : ∀ z i j, DifferentiableAt ℝ (ambientUncut D e i j)
      (ambientConfig (Sum.elim (D.chart.read V z) V))) :
    ∀ S z i, ambientSource (ambientUncut D e) V S
        (ambientConfig (Sum.elim (D.chart.read V z) V)) i =
      pinSource D.uncut (D.chart.read V z) V S i := by
  intro S z i
  exact ambientSource_trace _ _ _ _ _ _ (hs z) fun a b =>
    ambientUncut_eventually D hr e a b _ (read_coherent D hr.chart e V hV z)

/-- Number of rotation labels in the two levels, including a unit for empty sums. -/
@[expose] def labelCount (D : LiftStepData n L) : ℝ :=
  1 + Fintype.card (LiftLabel (Fine D) n) + Fintype.card (LiftLabel (Coarse D) n)

/-- The inverse chart projection adds at most one power of strength to the quadratic
source estimate. The input jets and all sums have already been bounded before projection. -/
theorem chart_source_jet (n r : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ (L : ℕ) [NeZero L] (D : LiftStepData n L), ChartReady D →
      ∀ (G : AmbientKernel (Fine D) (Coarse D) n) (V : Config (Coarse D) n)
        (S : PinSource (Coarse D) n),
        (∀ y i, ambientSource G V S (ambientConfig (Sum.elim (D.chart.read V y) V)) i =
          pinSource D.uncut (D.chart.read V y) V S i) →
        ∀ (z : D.InputCoord → ℝ) (B : ℝ), 1 ≤ B →
        (∀ i j, LiftFlatScore.JetAt (r+1) (G i j)
          (ambientConfig (Sum.elim (D.chart.read V z) V)) B) →
        ∀ a, LiftFlatScore.JetAt r (fun y => D.pinChartSource V S y a) z
          (C * labelCount D * B^2 * D.strength) := by
  obtain ⟨A, hA, hread⟩ := read_jets n r
  obtain ⟨H, hH, hsource⟩ := ambientSource_jet n r
  obtain ⟨G₀, hG₀, hgen⟩ := generator_jet n
  let C₀ := r.factorial * H * A^r
  let C := 2^r * G₀ * C₀ * A
  have hC₀ : 1 ≤ C₀ := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.factorial_pos r) hH)
    (one_le_pow₀ hA)
  have hC : 1 ≤ C := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hG₀) hC₀) hA
  refine ⟨C, hC, ?_⟩
  intro L _ D hr G V S htrace z B hB hG a
  let Q := fun y => ambientConfig (Sum.elim (D.chart.read V y) V)
  let N := labelCount D
  have hN : 0 ≤ N := by dsimp [N,labelCount]; positivity
  have hQ := hread L D hr V z
  have hF (i : LiftLabel (Fine D) n) : LiftFlatScore.JetAt r
      (fun y => pinSource D.uncut (D.chart.read V y) V S i) z (C₀*N*B^2) := by
    have h := hQ.comp (hsource _ _ G (D.chart.read V z) V S i B hB hG)
    rw [max_eq_right hA] at h
    have he : (fun y => pinSource D.uncut (D.chart.read V y) V S i) =
        (fun u => ambientSource G V S u i) ∘ Q := funext fun y => (htrace y i).symm
    rw [he]
    refine h.mono ?_
    change r.factorial * (H*N*B^2) * A^r ≤ C₀*N*B^2
    dsimp [C₀]
    ring_nf
    exact le_rfl
  have hgen' := hgen (fun y => pinSource D.uncut (D.chart.read V y) V S)
    a.1 (show 0 ≤ C₀*N*B^2 by positivity) hF
  let P : (JointSite D → Amb n) →L[ℝ] Amb n := ContinuousLinearMap.proj (Sum.inl a.1)
  have hP : ‖P‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => by
    simpa [P] using norm_le_pi_norm u (Sum.inl a.1)
  have hq : LiftFlatScore.JetAt r (fun y => (D.chart.read V y a.1 : Amb n)) z A :=
    (hQ.map P).mono (by simpa using mul_le_mul_of_nonneg_right hP (show 0 ≤ A by linarith))
  have hv := jet_apply hgen' hq
  have hv' : LiftFlatScore.JetAt r (fun y =>
      liftGenerator (pinSource D.uncut (D.chart.read V y) V S) a.1 (D.chart.read V y a.1)) z
      (C*N*B^2) := hv.mono (by dsimp [C]; ring_nf; exact le_rfl)
  let P₀ := projection (V (D.chart.parent a.1))
  have hp := (hv'.map P₀).mono
    (mul_le_of_le_one_left (show 0 ≤ C*N*B^2 by positivity) (projection_norm _))
  have hg : ‖(spinNoise D.strength)⁻¹‖ ≤ D.strength := by
    rw [spinNoise, inv_inv, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_iff.mpr ⟨hr.positive.le, by nlinarith [hr.hb]⟩
  let P₁ := EuclideanSpace.proj (𝕜 := ℝ) a.2
  have hP₁ : ‖P₁‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => by
    simpa [P₁] using PiLp.norm_apply_le u a.2
  have h := (hp.smul (spinNoise D.strength)⁻¹).map P₁
  refine h.mono ?_
  calc
    _ ≤ 1 * (D.strength * (C*N*B^2)) := by gcongr
    _ = _ := by ring

end

end SigmaModel.PinSourceModerateProof
