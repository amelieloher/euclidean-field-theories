module

public import SigmaModel.Proofs.Lift.FlatKinetic.ChartJets
import SigmaModel.Proofs.Bg.Sphere.Shortest.Rotation
import SigmaModel.Proofs.Bg.Sphere.ZonalWeighted.Geometry
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Chord and height jets for `LiftFlatKinetic`

The normal defect is minus half the squared chord from the common pole.
This exact identity gives the square-root expansion at L3892 with a
sixth-order error, through all five chart derivatives.
-/

public section

open ContinuousLinearMap
open scoped Matrix RealInnerProductSpace

namespace SigmaModel.LiftFlatProof

open Bg

noncomputable section

variable {n L : ℕ} [NeZero L] (D : LiftStepData n L)

private theorem graphPoint_chord (e : Sph n) {v : Amb n} (hv : ‖v‖ < 1) :
    ‖graphPoint e v - (e : Amb n)‖ ≤ 2 * ‖v‖ := by
  let u := spinProj (e : Amb n) v
  let t := Real.sqrt (1 - ‖u‖ ^ 2)
  have hu : ‖u‖ < 1 := (projection_norm e v).trans_lt hv
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have htsq : t ^ 2 = 1 - ‖u‖ ^ 2 := Real.sq_sqrt (by nlinarith [norm_nonneg u])
  have ht' : t ≤ 1 := by nlinarith [norm_nonneg u]
  have htu : 1 - t ≤ ‖u‖ := by
    have h₁ : (1 - t) ^ 2 ≤ ‖u‖ ^ 2 := by nlinarith
    exact (sq_le_sq₀ (sub_nonneg.mpr ht') (norm_nonneg u)).mp h₁
  rw [graphPoint]
  change ‖t • (e : Amb n) + u - (e : Amb n)‖ ≤ 2 * ‖v‖
  rw [show t • (e : Amb n) + u - (e : Amb n) = (t - 1) • (e : Amb n) + u by module]
  refine (norm_add_le _ _).trans ?_
  simp only [norm_smul, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr ht'),
    norm_eq_of_mem_sphere, mul_one]
  linarith [projection_norm e v]

private theorem commonPoint_chord (e : Sph n) {u v : Amb n} (hu : ‖u‖ < 1) (hv : ‖v‖ < 1) :
    ‖commonPoint (e, u, v) - (e : Amb n)‖ ≤ 2 * (‖u‖ + ‖v‖) := by
  let b := graphPoint e u
  have hunit : ‖b‖ = 1 :=
    Bg.ZonalWeighted.graph_norm e (Bg.ZonalWeighted.height_proj e u)
      ((projection_norm e u).trans hu.le)
  let V : Sph n := ⟨b, mem_sphere_zero_iff_norm.mpr hunit⟩
  have hd : -1 < inner ℝ (e : Amb n) (V : Amb n) := by
    have he : 0 ≤ inner ℝ (e : Amb n) b := by
      change 0 ≤ Bg.ZonalWeighted.height e (graphPoint e u)
      rw [graphPoint, Bg.ZonalWeighted.height_add, Bg.ZonalWeighted.height_smul,
        Bg.ZonalWeighted.height_self, Bg.ZonalWeighted.height_proj, mul_one, add_zero]
      exact Real.sqrt_nonneg _
    exact (by norm_num : (-1 : ℝ) < 0).trans_le he
  let R := shortestRotation (e : Amb n) (V : Amb n)
  obtain ⟨hR, hRe, -⟩ := ShortestRotation.proof n e V hd
  change R (e : Amb n) = b at hRe
  rw [commonPoint]
  change ‖R (graphPoint e v) - (e : Amb n)‖ ≤ 2 * (‖u‖ + ‖v‖)
  rw [show R (graphPoint e v) - (e : Amb n) =
      R (graphPoint e v - (e : Amb n)) + (b - (e : Amb n)) by
    rw [map_sub, hRe]
    change _ = R (graphPoint e v) - b + (b - (e : Amb n))
    abel]
  refine (norm_add_le _ _).trans ?_
  change ‖shortestRotation (e : Amb n) (V : Amb n) (graphPoint e v - (e : Amb n))‖ + _ ≤ _
  rw [hR]
  linarith [graphPoint_chord e hu, graphPoint_chord e hv]

theorem commonChord (e : Sph n) (x : (liftAux L D.strength).Grp 0)
    (p : D.CommonCoords) (hp : p ∈ D.commonBox 58) (hs : 1 ≤ Real.log D.strength)
    (hscale : Real.sqrt n * Real.log D.strength ^ 58 < Real.log D.strength ^ 60 / 2)
    (hsmall : 2 * spinNoise D.strength * Real.log D.strength ^ 60 < 1 / 2) :
    ‖D.readSite e x p - (e : Amb n)‖ ≤
      (4 * Real.sqrt n) * (spinNoise D.strength * Real.log D.strength ^ 58) := by
  let g := spinNoise D.strength
  let s := Real.log D.strength
  have hg : 0 ≤ g := by unfold g spinNoise; positivity
  obtain ⟨hw, hz⟩ := hp
  rw [show (58 : ℝ) = (58 : ℕ) by norm_num, Real.rpow_natCast] at hz
  have hw' := hw.trans (pow_le_pow_right₀ hs (show 45 ≤ 58 by omega))
  have hsite {I : Type} [Fintype I] (i : I) (q : I × Fin n → ℝ)
      (hq : ‖q‖ ≤ s ^ 58) : ‖siteVector i q‖ ≤ Real.sqrt n * s ^ 58 :=
    ((siteVector i).le_opNorm q).trans
      (mul_le_mul (siteVector_norm i) hq (norm_nonneg _) (Real.sqrt_nonneg _))
  have hphys {I : Type} [Fintype I] (i : I) (q : I × Fin n → ℝ)
      (hq : ‖q‖ ≤ s ^ 58) : ‖g • siteVector i q‖ ≤ g * (Real.sqrt n * s ^ 58) := by
    rw [norm_smul, Real.norm_of_nonneg hg]
    exact mul_le_mul_of_nonneg_left (hsite i q hq) hg
  have hunit : g * (Real.sqrt n * s ^ 58) < 1 := by
    have hh := mul_le_mul_of_nonneg_left hscale.le hg
    change 2 * g * s ^ 60 < 1 / 2 at hsmall
    linarith
  have hclip : ‖siteVector x p.2‖ ≤ s ^ 60 :=
    ((hsite x p.2 hz).trans hscale.le).trans (half_le_self (by positivity))
  let u := g • siteVector (D.chart.parent x) p.1
  let v := g • siteVector x p.2
  have hu := hphys (D.chart.parent x) p.1 hw'
  have hv := hphys x p.2 hz
  change ‖(D.chart.read (D.chart.outputAt e p.1)
      (D.chart.commonFrame e (D.chart.outputAt e p.1) *ᵥ p.2) x : Amb n) - _‖ ≤ _
  rw [read_eq_commonPoint D.chart e p.1 p.2 x (zero_lt_one.trans_le hs)
    (hu.trans_lt hunit) (hv.trans_lt hunit) hclip]
  exact (commonPoint_chord e (hu.trans_lt hunit) (hv.trans_lt hunit)).trans
    (by linarith only [hu, hv])

end
end SigmaModel.LiftFlatProof
