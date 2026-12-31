module

public import SigmaModel.Proofs.Cal.CancelContraction.UniformLift
public import SigmaModel.Proofs.Cal.CancelContraction.EdgeAmplitude
public import SigmaModel.Proofs.Cal.CancelContraction.Scales
public import SigmaModel.Proofs.Loc.FreeMoment.Stein

/-!
# Scaled first moments for the lifted residual law, P2:L4941 and P2:L4945–4947
-/

public section

namespace SigmaModel.CalCancelContraction

open Compact Stiff Grad MeasureTheory

private theorem cutoff_powers {b : ℝ} (hb : 1 ≤ b) :
    (b^(-(1/4 : ℝ)))^3 ≤ b^(-(1/2 : ℝ)) ∧ b^(-(1/2 : ℝ)) ≤ b^(-(1/4 : ℝ)) := by
  have h : 0 ≤ b := zero_le_one.trans hb
  rw [← Real.rpow_natCast, ← Real.rpow_mul h]
  constructor <;> exact Real.rpow_le_rpow_of_exponent_le hb (by norm_num)

/-- First moments of the spin and velocity errors have the starting-strength scales.
The velocity error is linear in the amplitude of the coarse velocity. -/
theorem scaled_lift_moments {rate B c α C T : ℝ}
    (hrate : 0 < rate) (hB : 0 < B) (hc : 0 < c) (hα : 0 < α) (hC : 0 < C) (hT : 0 < T) :
    ∃ K : ℝ, 0 < K ∧ ∀ {g : Grid} {d : ℕ} {D : ConditionalData g d}
      {V : Config g.Y (d+1)} {w : g.Y → Amb (d+1)}
      {E : Frame d g.X} {u : EuclidCoords g.X d → EuclidCoords g.X d}
      {ν : Measure (EuclidCoords g.X d × Grad.SpinVelocity g d)}
      (_hν : LiftBounds D V w E u ν rate B c α C)
      (b U : ℝ), 1 ≤ b → 1 ≤ D.b → b/T ≤ D.b → 0 ≤ U →
      (∀ Y, ‖w Y‖ ≤ U) → (∀ e, chord V e ≤ 3*b^(-(1/4 : ℝ))) →
      ∀ x,
        (∫ z, ‖(z.2.1 x : Amb (d+1)) - D.pred V x‖ ∂ν) ≤ K*b^(-(1/2 : ℝ)) ∧
        Integrable (fun z => ‖z.2.2 x - meanGenerator D V w x (z.2.1 x : Amb (d+1))‖) ν ∧
        (∫ z, ‖z.2.2 x - meanGenerator D V w x (z.2.1 x : Amb (d+1))‖ ∂ν) ≤
          K*U*b^(-(1/4 : ℝ)) := by
  obtain ⟨Ks, hKs, hs⟩ := GradCoordinateMoments.exists_edgeAverage_le hα
  obtain ⟨Kv, hKv, hv⟩ := exists_edgeAverage_le_of_norm_le hα
  obtain ⟨Kh, hKh, hh⟩ := CompactLocalCentres.exp_siteDist_sum hrate
  let N := T^(1/2 : ℝ)
  let K := 1 + B*(T/c) + 2*C*((4*Ks)^3+N) +
    C*(N+4*Ks)*(2*Kv) + (B+B^2)*(T/c)*Kh
  refine ⟨K, by dsimp [K, N]; positivity, ?_⟩
  intro g d D V w E u ν hν b U hb hi hcomp hU hw hV x
  let ε := b^(-(1/4 : ℝ))
  let θ := b^(-(1/2 : ℝ))
  have hb0 : 0 ≤ b := zero_le_one.trans hb
  have hε : 0 < ε := Real.rpow_pos_of_pos (zero_lt_one.trans_le hb) _
  have hθ : 0 ≤ θ := Real.rpow_nonneg hb0 _
  have ⟨hp, hθε⟩ := cutoff_powers hb
  have ⟨hbi, he⟩ := comparable_noise hb hi hT hc hcomp
  have hbi0 : 0 ≤ D.b ^ (-(1/2 : ℝ)) := Real.rpow_nonneg (zero_le_one.trans hi) _
  have hchart : V ∈ chart (4*ε) := fun e => (hV e).trans_lt (by linarith)
  have hspin := hs g.coarse (d+1) (4*ε) (by positivity) V hchart (g.index x)
  have hm (Y : g.Y) : ‖generator V w Y‖ ≤ 2*U := by
    have ht := LocFreeMoment.spinGenerator_norm (V Y : Amb (d+1)) (w Y)
    rw [norm_eq_of_mem_sphere (V Y), mul_one] at ht
    exact ht.trans (mul_le_mul_of_nonneg_left (hw Y) zero_le_two)
  have hvel := hv g.coarse (2*U) (by positivity) (generator V w) hm (g.index x)
  have hH : D.H rate w x ≤ Kh*U := by
    unfold ConditionalData.H
    calc
      _ ≤ ∑ Y, Real.exp (-rate * siteDist (g.index x) Y)*U :=
        Finset.sum_le_sum fun Y _ => mul_le_mul_of_nonneg_left (hw Y) (Real.exp_nonneg _)
      _ ≤ _ := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (hh _ _) hU
  have hH0 : 0 ≤ D.H rate w x := by unfold ConditionalData.H; positivity
  have hspin0 := GradCoordinateMoments.edgeAverage_nonneg α (Bg.ambientConfig V) (g.index x)
  have hvel0 := GradCoordinateMoments.edgeAverage_nonneg α (generator V w) (g.index x)
  constructor
  · have h3 : edgeAverage α (Bg.ambientConfig V) (g.index x)^3 ≤ (4*Ks)^3*θ := by
      calc
        _ ≤ (Ks*(4*ε))^3 := pow_le_pow_left₀ hspin0 hspin 3
        _ = (4*Ks)^3*ε^3 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hp (by positivity)
    refine (hν.spin x).trans ?_
    calc
      _ ≤ B*((T/c)*θ) + 2*C*((4*Ks)^3*θ + N*θ) := by gcongr
      _ ≤ _ := by
        have hnon : 0 ≤ (1 + C*(N+4*Ks)*(2*Kv) + (B+B^2)*(T/c)*Kh)*θ := by positivity
        change _ ≤ K*θ
        dsimp only [K]
        nlinarith only [hnon]
  · have : IsProbabilityMeasure ν := hν.coupling.1
    obtain ⟨hvI, hv1⟩ := integral_norm_le_euclidLp_two (hν.velocity x).1
    refine ⟨hvI, (hv1.trans (hν.velocity x).2).trans ?_⟩
    have hscale : localScale D α V x ≤ (N+4*Ks)*ε := by
      unfold localScale
      have hb' : D.b^(-(1/2 : ℝ)) ≤ N*ε :=
        hbi.trans (mul_le_mul_of_nonneg_left hθε (by positivity))
      nlinarith only [hspin, hb']
    have hscale0 : 0 ≤ localScale D α V x := add_nonneg hbi0 hspin0
    have he' : Real.exp (-c*D.b) ≤ (T/c)*ε :=
      he.trans (mul_le_mul_of_nonneg_left hθε (by positivity))
    calc
      _ ≤ C*((N+4*Ks)*ε)*(Kv*(2*U)) + (B+B^2)*((T/c)*ε)*(Kh*U) := by gcongr
      _ ≤ _ := by
        have hnon : 0 ≤ (1 + B*(T/c) + 2*C*((4*Ks)^3+N))*U*ε := by positivity
        change _ ≤ K*U*ε
        dsimp only [K]
        nlinarith only [hnon]

end SigmaModel.CalCancelContraction

