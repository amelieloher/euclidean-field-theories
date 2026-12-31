module

public import SigmaModel.Statements.Tilt.Chord
import SigmaModel.Proofs.Compact.GridFacts.Weights
import SigmaModel.Proofs.Geom.ShortRotation.SpinChordProjection
import SigmaModel.Proofs.Hist.Interleaving.Main
import SigmaModel.Proofs.Tilt.Chord.Locality

/-! The paired-observation bound `TiltChord`, P2:L5589–5610. -/

public section

namespace SigmaModel.TiltChord

open Compact Hist Tilt

private theorem normalized_chord_le {n : ℕ} {a b : Amb n} (ha : 0 < ‖a‖) (hb : 0 < ‖b‖)
    {u v : Sph n} (hu : (u : Amb n) = hat a) (hv : (v : Amb n) = hat b) :
    dist u v ≤ Real.sqrt (‖a‖⁻¹ * ‖b‖⁻¹) * ‖a - b‖ := by
  have hau : ‖a‖ • (u : Amb n) = a := by
    rw [hu, hat, smul_smul, mul_inv_cancel₀ ha.ne', one_smul]
  have hbv : ‖b‖ • (v : Amb n) = b := by
    rw [hv, hat, smul_smul, mul_inv_cancel₀ hb.ne', one_smul]
  have hr := (SpinChordProjection.proof n u v).1 ‖a‖ ‖b‖ ha.le hb.le
  rw [hau, hbv] at hr
  apply (sq_le_sq₀ dist_nonneg (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  have hbound : (‖a‖ * ‖b‖) * dist u v ^ 2 ≤ ‖a - b‖ ^ 2 := by
    linarith only [hr, sq_nonneg (‖a‖ - ‖b‖)]
  rw [← mul_inv]
  rw [← div_eq_inv_mul]
  exact (le_div_iff₀ (mul_pos ha hb)).mpr (by simpa only [mul_comm] using hbound)

private theorem mean_diff_le {g : Grid} {n : ℕ} {φ : ℝ → ℝ} (hφ : IsBump φ)
    (v v' : Config g.X n) (y : g.Y) :
    ‖g.mean φ v y - g.mean φ v' y‖ ≤ ∑ x, g.Q φ y x * dist (v x) (v' x) := by
  simp only [Grid.mean, ← Finset.sum_sub_distrib, ← smul_sub]
  refine (norm_sum_le _ _).trans ?_
  refine Finset.sum_le_sum fun x _ => ?_
  rw [norm_smul, Real.norm_of_nonneg (CompactGridFacts.Q_nonneg hφ g y x),
    Subtype.dist_eq, dist_eq_norm]

private theorem rotated_observation_chord_le {n : ℕ} (w w' : Sph n)
    (O : Amb n →L[ℝ] Amb n) (hO : O w = (w' : Amb n)) :
    dist w w' ≤ ‖O - ContinuousLinearMap.id ℝ (Amb n)‖ := by
  rw [dist_comm, Subtype.dist_eq, dist_eq_norm, ← hO]
  simpa using (O - ContinuousLinearMap.id ℝ (Amb n)).le_opNorm (w : Amb n)

private theorem chord_le_two {n : ℕ} (a b : Sph n) : dist a b ≤ 2 := by
  rw [Subtype.dist_eq, dist_eq_norm]
  calc
    _ ≤ ‖(a : Amb n)‖ + ‖(b : Amb n)‖ := norm_sub_le _ _
    _ = 2 := by norm_num

theorem proof : TiltChord.Stmt := by
  intro n _ φ hφ g _ _ d _ hobs hl v v' w w' u u' hu O _ _ hO hw h h' hh hh' F Δ y
  have hsum : 0 ≤ ∑ x, g.Q φ y x * dist (v x) (v' x) :=
    Finset.sum_nonneg fun x _ => mul_nonneg (CompactGridFacts.Q_nonneg hφ g y x) dist_nonneg
  by_cases hy : y ∈ F.biUnion (fun j => (d.rules j).patch)
  · rw [ite_eq_left hy]
    exact (chord_le_two _ _).trans
      (le_add_of_nonneg_left (mul_nonneg (Real.sqrt_nonneg _) hsum))
  · rw [ite_eq_right hy, add_zero]
    have hfix (k : d.Word) (hk : k.Valid) (hF : k.1.failures ⊆ F) (r : State g.X g.Y n) :
        (runState r k.attempts).2 y = r.2 y := by
      refine observation_eq_of_no_failed_move k.attempts y (fun a ha hs state mark => ?_) r
      have hf := hF (HistoryInterleaving.mem_failures_of_isSome hk ha hs)
      refine (hl a.1).2.2.1 state mark y fun hm => hy (Finset.mem_biUnion.mpr ⟨_, hf, ?_⟩)
      rw [← show d.obsBlock y = y from congrFun hobs y]
      exact (hl a.1).1 hm
    obtain ⟨hm, hm', hu₀, hu₀'⟩ := hu y
    have hnorm := normalized_chord_le (by linarith : 0 < ‖g.mean φ v y‖)
      (by linarith : 0 < ‖g.mean φ v' y‖) hu₀ hu₀'
    calc
      Δ y = dist (w y) (w' y) := by
        dsimp only [Δ]
        rw [hfix h hh Finset.subset_union_left, hfix h' hh' Finset.subset_union_right]
      _ ≤ dist (u y) (u' y) := hO y ▸ rotated_observation_chord_le _ _ _ (hw y)
      _ ≤ Real.sqrt (gain g φ v y * gain g φ v' y) *
          ‖g.mean φ v y - g.mean φ v' y‖ := hnorm
      _ ≤ _ := mul_le_mul_of_nonneg_left (mean_diff_le hφ v v' y) (Real.sqrt_nonneg _)

end SigmaModel.TiltChord
