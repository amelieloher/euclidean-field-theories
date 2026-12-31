module

public import SigmaModel.Proofs.Cal.CancelRemainder.Path
public import SigmaModel.Proofs.Stiff.RegularSize.PredictionDifference
public import SigmaModel.Defs.Stiff.Potential

/-!
# Adjacent normalized predictions and the aligned prediction, P2:L4939–4947
-/

public section

namespace SigmaModel.CalCancelContraction

open Compact Stiff Bg

/-- For large block side and short coarse chords, the predicted fine chords lie
inside half the pass plateau. The constants precede the block side. -/
theorem prediction_bonds {d : ℕ} {φ : ℝ → ℝ} {a B : ℝ} (ha : 0 < a) (hB : 0 < B) :
    ∃ (L₀ : ℕ) (η : ℝ), 0 < η ∧ ∀ {g : Grid} (D : ConditionalData g d),
      g.Legal → L₀ ≤ g.L → D.φ = φ →
      (∀ x, ∑ Y, g.P D.φ D.incoming.K x Y = 1) →
      g.PredictionBound D.φ D.incoming.K a B →
      ∀ {ε : ℝ}, 0 ≤ ε → ε ≤ η → ∀ V : Config g.Y (d+1),
      (∀ b, chord V b ≤ 3*ε) → ∀ b : Bond g.fine,
        ‖D.pred V b.1 - D.pred V b.tip‖ ≤ ε/2 := by
  obtain ⟨C, hC, hdiff⟩ := RegularSizeEstimate.prediction_chord_difference
    (n := d+1) ha hB.le
  obtain ⟨R, hR, hr⟩ := CompactForce.predict_radial (n := d+1) (φ := φ) ha hB
  let η := 1/(12*R)
  refine ⟨⌈8*C⌉₊, η, by positivity, ?_⟩
  intro g D hg hL hφ hrow hp ε hε hε' V hV b
  have hLr : 8*C ≤ (g.L : ℝ) := Nat.le_ceil (8*C) |>.trans (by exact_mod_cast hL)
  have hLpos : (0 : ℝ) < g.L := (by positivity : (0 : ℝ) < 8*C).trans_le hLr
  have hrad (x : g.X) : 3/4 ≤ ‖g.predict D.φ D.incoming.K V x‖ := by
    have hh := (hr g D.incoming.K (hφ ▸ hrow) (hφ ▸ hp) (3*ε) (by positivity) V hV x).1
    rw [← hφ] at hh
    have hh' : R*(3*ε) ≤ 1/4 := by
      have hu := (le_div_iff₀ (by positivity : 0 < 12*R)).1 hε'
      nlinarith
    have hz := norm_sub_le_norm_sub_add_norm_sub (V (g.index x) : Amb (d+1))
      (g.predict D.φ D.incoming.K V x) 0
    simp only [sub_zero, norm_eq_of_mem_sphere] at hz
    rw [norm_sub_rev] at hz
    linarith
  have hn := CalCancelRemainder.mul_norm_normalize_sub_le
    (g.predict D.φ D.incoming.K V b.1) (g.predict D.φ D.incoming.K V b.tip)
    (show 0 ≤ (3/4 : ℝ) by norm_num) (hrad _) (hrad _)
  change 3/4 * ‖D.pred V b.1 - D.pred V b.tip‖ ≤ _ at hn
  have hd := hdiff g hg D.φ D.incoming.K hrow hp (by positivity) V hV b.tip b.1
  rw [Bg.PathGeometry.dist_comm b.tip b.1] at hd
  have hb : (siteDist b.1 b.tip : ℝ) ≤ 1 := by
    exact_mod_cast Bg.PathGeometry.dist_step_le b
  have hs := mul_le_of_le_one_right (show 0 ≤ C*(3*ε)/g.L by positivity) hb
  have hc : C*(3*ε)/g.L ≤ (3/4)*(ε/2) := by
    rw [div_le_iff₀ hLpos]
    nlinarith [mul_le_mul_of_nonneg_right hLr hε]
  linarith [hn.trans (hd.trans (hs.trans hc))]

/-- A constant input predicts the same unit spin at every fine site. -/
theorem prediction_aligned {g : Grid} {d : ℕ} (D : ConditionalData g d)
    (hrow : ∀ x, ∑ Y, g.P D.φ D.incoming.K x Y = 1) (e : Sph (d+1)) (x : g.X) :
    D.pred (fun _ => e) x = (e : Amb (d+1)) := by
  have he : g.predict D.φ D.incoming.K (fun _ => e) x = (e : Amb (d+1)) := by
    unfold Grid.predict
    rw [← Finset.sum_smul, hrow, one_smul]
  change hat (g.predict D.φ D.incoming.K (fun _ => e) x) = _
  rw [he, CompactMinimumComparison.hat_coe]

end SigmaModel.CalCancelContraction
