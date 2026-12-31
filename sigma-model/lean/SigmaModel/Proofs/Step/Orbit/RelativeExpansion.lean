module

public import SigmaModel.Proofs.Step.Orbit.RelativeRotation
public import SigmaModel.Proofs.Step.Orbit.Pole
public import SigmaModel.Proofs.Exp.TransferBound.Chart
public import SigmaModel.Proofs.Exp.TransferBound.Transport

/-! Relative tangent coordinates of two sampled spins at a fixed pole (L1831–L1835). -/

public section

namespace SigmaModel.Orbit

open LiftFlatScore Bg Filter DensityTransferBound
open scoped Topology

theorem relative_coordinate_expansion (n r : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
      (e : Sph n) (q₀ q₁ : D → Sph n) (p₀ p₁ : D → Amb n) (z₀ z₁ : Amb n)
      (x : D) (A B : ℝ), A ≤ 1 / 4 →
      LiftFlatScore.JetAt r (fun t => (q₀ t : Amb n) - e) x A →
      LiftFlatScore.JetAt r (fun t => (q₁ t : Amb n) - e) x A →
      LiftFlatScore.JetAt r (fun t => (q₀ t : Amb n) - p₀ t - z₀) x B →
      LiftFlatScore.JetAt r (fun t => (q₁ t : Amb n) - p₁ t - z₁) x B →
      let q := fun t => rotSpin (poleRotation (q₀ t) e) (q₁ t)
      let w := fun t => tang (e : Amb n) (q t : Amb n)
      LiftFlatScore.JetAt r
        (fun t => w t - tang (e : Amb n) (p₁ t - p₀ t) - tang (e : Amb n) (z₁ - z₀))
        x (C * A ^ 2 + 2 * B) ∧
      (∀ᶠ t in 𝓝 x, chartSpin e (w t) = q t) := by
  obtain ⟨C, hC, h⟩ := relative_rotation_error n r
  refine ⟨2 * C, by positivity, ?_⟩
  intro D _ _ e q₀ q₁ p₀ p₁ z₀ z₁ x A B hA hq₀ hq₁ he₀ he₁ q w
  have hrel : LiftFlatScore.JetAt r (fun t => (q₁ t : Amb n) - q₀ t) x (2 * A) := by
    have heq : (fun t => (q₁ t : Amb n) - q₀ t) =
        fun t => ((q₁ t : Amb n) - e) - ((q₀ t : Amb n) - e) := by funext t; abel
    rw [heq]
    exact (hq₁.sub hq₀).mono (by ring_nf; exact le_rfl)
  have hq₀v : ‖(q₀ x : Amb n) - e‖ ≤ A := by
    simpa only [norm_iteratedFDeriv_zero] using hq₀.norm_le 0 (Nat.zero_le r)
  have hdot : -1 < inner ℝ (q₀ x : Amb n) (e : Amb n) := by
    rw [real_inner_comm, inner_eq_one_sub_chord]
    nlinarith [hq₀v.trans hA, norm_nonneg ((q₀ x : Amb n) - e)]
  have hq₀c : ContinuousAt (fun t => (q₀ t : Amb n)) x := by
    convert hq₀.smooth.continuousAt.add
      (show ContinuousAt (fun _ : D => (e : Amb n)) x from continuousAt_const) using 1
    funext t
    simp
  have hnear := continuousAt_const.eventually_lt (hq₀c.inner continuousAt_const) hdot
  have herr : LiftFlatScore.JetAt r (fun t => (q t : Amb n) - e -
      ((q₁ t : Amb n) - q₀ t)) x (C * A * (2 * A)) :=
    (h e q₀ (fun t => (q₁ t : Amb n)) x A (2 * A) (hA.trans (by norm_num)) hq₀ hrel).congr
      (by
        filter_upwards [hnear] with t ht
        change poleRotation (q₀ t) e (q₁ t : Amb n) - e - _ = _
        rw [poleRotation_apply _ _ ht])
  let F := fun t => (q t : Amb n) - e - (p₁ t - p₀ t) - (z₁ - z₀)
  have hF : LiftFlatScore.JetAt r F x (2 * C * A ^ 2 + 2 * B) := by
    have heq : F = fun t => ((q t : Amb n) - e - ((q₁ t : Amb n) - q₀ t)) +
        (((q₁ t : Amb n) - p₁ t - z₁) - ((q₀ t : Amb n) - p₀ t - z₀)) := by
      funext t
      dsimp [F]
      abel
    rw [heq]
    exact (herr.add (he₁.sub he₀)).mono (by ring_nf; exact le_rfl)
  have hL : ‖tangL (e : Amb n)‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro v
    rw [one_mul]
    exact tang_norm_le e v
  have hEq : (fun t => w t - tang (e : Amb n) (p₁ t - p₀ t) -
      tang (e : Amb n) (z₁ - z₀)) = tangL (e : Amb n) ∘ F := by
    funext t
    change tangL (e : Amb n) (q t : Amb n) - tangL (e : Amb n) (p₁ t - p₀ t) -
      tangL (e : Amb n) (z₁ - z₀) = tangL (e : Amb n) (F t)
    have he : tangL (e : Amb n) (e : Amb n) = 0 := by
      change tang (e : Amb n) (e : Amb n) = 0
      simp [tang]
    simp only [F, map_sub, he, sub_zero]
  refine ⟨?_, ?_⟩
  · rw [hEq]
    exact (hF.map (tangL (e : Amb n))).mono
      (mul_le_of_le_one_left hF.nonneg hL)
  · have hq₁c : ContinuousAt (fun t => (q₁ t : Amb n)) x := by
      convert hq₁.smooth.continuousAt.add
        (show ContinuousAt (fun _ : D => (e : Amb n)) x from continuousAt_const) using 1
      funext t
      simp
    have hrel0 : ‖(q₁ x : Amb n) - q₀ x‖ ≤ 2 * A := by
      simpa only [norm_iteratedFDeriv_zero] using hrel.norm_le 0 (Nat.zero_le r)
    have hsmall := ((hq₁c.sub hq₀c).norm).eventually_lt continuousAt_const
      (show ‖(q₁ x : Amb n) - q₀ x‖ < 1 by linarith)
    filter_upwards [hnear, hsmall] with t ht hs
    have heq : ‖(q t : Amb n) - e‖ = ‖(q₁ t : Amb n) - q₀ t‖ := by
      have hsends := congrArg Subtype.val (poleRotation_sends (q₀ t) e ht)
      change poleRotation (q₀ t) e (q₀ t : Amb n) = (e : Amb n) at hsends
      change ‖poleRotation (q₀ t) e (q₁ t : Amb n) - e‖ = _
      rw [← hsends, ← map_sub, LinearIsometryEquiv.norm_map]
    change ‖(q₁ t : Amb n) - q₀ t‖ < 1 at hs
    have hpos : 0 ≤ inner ℝ (e : Amb n) (q t : Amb n) := by
      rw [inner_eq_one_sub_chord, heq]
      nlinarith [norm_nonneg ((q₁ t : Amb n) - q₀ t)]
    have hproj : tang (e : Amb n) (w t) = tang (e : Amb n) (q t : Amb n) := by
      dsimp [w]
      simp [tang, inner_sub_right, inner_smul_right]
    exact (chartSpin_congr_proj e hproj).trans (chartSpin_tang e (q t) hpos)

end SigmaModel.Orbit
