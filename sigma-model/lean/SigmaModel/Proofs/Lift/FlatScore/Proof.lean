module

public import SigmaModel.Proofs.Lift.FlatScore.CoordinateDerivative
import SigmaModel.Proofs.Lift.FlatScore.GaussianQuadratic
import SigmaModel.Proofs.Lift.FlatScore.ObservationDefect
import SigmaModel.Proofs.Lift.FlatScore.RemainderJets
import SigmaModel.Proofs.Lift.FlatScore.SmallTerms
import SigmaModel.Statements.Lift.FlatParts

/-!
# `LiftFlatScore`

The globally clipped perturbation score of L3883–L3888 and L3890–L3900 has
four small joint derivatives. Its action error is estimated after subtracting
the output-only constant, then differentiated in the input coordinates.
-/

public section

open Filter
open scoped Matrix RealInnerProductSpace

namespace SigmaModel

open LiftFlatScore

noncomputable section

private theorem perturbation_split {n L : ℕ} [NeZero L] (D : LiftStepData n L)
    (e : Sph n) (p : D.CommonCoords) :
    let V := (D.commonRead e p).2
    let q := (D.commonRead e p).1
    let y := clippedTangent D e p
    D.chart.perturbation V (D.chart.commonFrame e V *ᵥ p.2) -
        (frozenKinetic D V + frozenCost D e) =
      (LiftActionPart.value D .kinetic q V - frozenKinetic D V - kineticQuadratic D V y) +
      (D.chart.cost q V - frozenCost D e - costQuadratic D y) +
      LiftActionPart.value D .poly q V + LiftActionPart.value D .remainder q V +
      chartArea D e p := by
  intro V q y
  have hy x : inner ℝ (V (D.chart.parent x) : Amb n) (y x) = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp
      (spinChartClip (Real.log D.strength ^ 3)
        (spinChartProject (V (D.chart.parent x)) (D.chart.commonFrame e V *ᵥ p.2) x)).property
  have hD := gaussian_tangent_quadratic D.chart V y hy
  have hG : spinChartQuadratic (D.chart.precision V) (-D.chart.drift V) (flat y) =
      kineticQuadratic D V y + costQuadratic D y := by
    rw [hD, show D.chart.strength = D.strength from rfl]
    unfold kineticQuadratic costQuadratic
    ring
  change D.chart.action q + D.chart.cost q V + chartArea D e p -
    spinChartQuadratic (D.chart.precision V) (-D.chart.drift V) (flat y) -
    (frozenKinetic D V + frozenCost D e) = _
  rw [hG, ← LiftActionPart.sum_value D q V]
  change _ = _ + (LiftActionPart.value D .cost q V - _ - _) + _ + _ + _
  ring

theorem LiftFlatScore.proof : LiftFlatScore.Stmt := by
  intro n hn φ Ag F L _ hL σpoly Bpoly d hσpoly hBpoly
  obtain ⟨A, T, hA, hT, hdata⟩ := modelOffsets_control n
  obtain ⟨Cobs, hCobs, hobs⟩ := cost_residual_jets A hA
  obtain ⟨Cpoly, hCpoly, hpoly⟩ := polynomial_jets A hA
  obtain ⟨Carea, hCarea, harea⟩ := area_jets n
  let e₀ := 740 + d 6
  refine ⟨e₀, fun Cjet => ?_⟩
  let J := max 1 (Cjet 6)
  let Ckin : ℝ := 3 * (2 ^ (5 : ℕ)) ^ 2 * (2 * A) ^ 3 + (2 ^ (5 : ℕ)) ^ 3 * (2 * A) ^ 4
  let Crem : ℝ := 1 + 25 * 2 ^ (12 : ℕ) * (Fintype.card (Bg.RotPlane n) : ℝ) *
    2 ^ (10 : ℕ) * A ^ 2
  let Kkin := 4 * (L : ℝ) ^ 2 * (max F.upper 0) * Ckin
  let Kobs := 4 * (L : ℝ) ^ 2 * Cobs
  let Kpoly := 4 * (L : ℝ) ^ 2 * Cpoly * Bpoly
  let Karea := 4 * (L : ℝ) ^ 2 * Carea
  let Krem := 4 * (L : ℝ) ^ 2 * J * 2 ^ (d 6) * Crem ^ 5
  let K := Kkin + Kobs + Kpoly + Krem + Karea
  have hL₀ : 0 < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hJ : 1 ≤ J := le_max_left _ _
  have hKkin : 0 ≤ Kkin := by dsimp [Kkin, Ckin]; positivity
  have hKobs : 0 < Kobs := by dsimp [Kobs]; positivity
  have hKpoly : 0 ≤ Kpoly := by dsimp [Kpoly]; positivity
  have hKarea : 0 ≤ Karea := by dsimp [Karea]; positivity
  have hKrem : 0 ≤ Krem := by dsimp [Krem, Crem]; positivity
  refine ⟨K, T, by dsimp [K]; linarith, hT, ?_⟩
  intro D hD hlocal e
  obtain ⟨hg, hreg, hform, -, hcoef, -, hR, -, hwords⟩ := hlocal
  have H (p : D.CommonCoords) (hp : ‖p.1‖ ≤ Real.log D.strength ^ 45) :
      JetAt 5 (fun q =>
        let V := (D.commonRead e q).2
        D.chart.perturbation V (D.chart.commonFrame e V *ᵥ q.2) -
          (frozenKinetic D V + frozenCost D e)) p
        (K * D.strength⁻¹ * Real.log D.strength ^ e₀) := by
    obtain ⟨hs, hb, ht₀, ht₁, hclose, hfields⟩ := hdata L D hD e p hp
    have ht : |scale D| ≤ 1 / 16 := by rwa [abs_of_nonneg ht₀]
    have ht' : |scale D| * 2 ≤ 1 := by linarith
    have hc : coherent D e p := fun j => (hclose j).trans_lt (by norm_num)
    have hkin := kinetic_residual_jets D hform hA e hs hb ht' hc
      (fun x => ⟨(hfields x).1, (hfields x).2.1, (hfields x).2.2.1, (hfields x).2.2.2.1⟩)
    have hcost := hobs D hg hreg (by omega) e p hs hb ht hc
      (fun x => ⟨(hfields x).2.2.1, (hfields x).2.2.2.1⟩)
    have hP := hpoly D σpoly hBpoly.le hcoef e p hs hb ht₀ ht' hc (fun x => (hfields x).2.2.2.2)
    have harea' := harea L D e p hs hb ht hc
    have hRem := folded_remainder_jets D (d 6) hA hJ hs hb e
      (fun u => (D.commonRead e u).1) (fun u x => inputOffset D e x u)
      (fun x => (hfields x).2.2.2.2.2) (fun x => (hfields x).2.2.2.2.1)
      ((coherent_at D hc).mono fun _ hu => actual_readout D (zero_lt_one.trans_le hs) ht' hu)
      hR (fun q w hw len => ((hwords q w hw).2 (by omega)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (le_max_right _ _) (by unfold spinNoise; positivity)) (by positivity)))
    change JetAt 5 (fun u => LiftActionPart.value D .remainder
      (D.commonRead e u).1 (D.commonRead e u).2) p
      (Krem * D.strength⁻¹ * Real.log D.strength ^ e₀) at hRem
    have hsum := (((hkin.add hcost).add hP).add hRem).add harea'
    refine (hsum.congr (Eventually.of_forall (perturbation_split D e))).mono ?_
    have hb₀ : 0 ≤ D.strength⁻¹ := inv_nonneg.mpr (zero_le_one.trans hb)
    have hpows (r : ℕ) (hr : r ≤ e₀) : Real.log D.strength ^ r ≤ Real.log D.strength ^ e₀ :=
      pow_le_pow_right₀ hs hr
    change Kkin * D.strength⁻¹ * Real.log D.strength ^ 320 +
      Kobs * D.strength⁻¹ * Real.log D.strength ^ 320 +
      Kpoly * D.strength⁻¹ * Real.log D.strength ^ 440 +
      Krem * D.strength⁻¹ * Real.log D.strength ^ e₀ +
      Karea * D.strength⁻¹ * Real.log D.strength ^ 200 ≤ _
    have hfactor (M : ℝ) (hM : 0 ≤ M) (r : ℕ) (hr : r ≤ e₀) :
        M * D.strength⁻¹ * Real.log D.strength ^ r ≤
          M * D.strength⁻¹ * Real.log D.strength ^ e₀ :=
      mul_le_mul_of_nonneg_left (hpows r hr) (mul_nonneg hM hb₀)
    simp only [K, add_mul]
    exact add_le_add (add_le_add (add_le_add (add_le_add
      (hfactor Kkin hKkin 320 (by dsimp [e₀]; omega))
      (hfactor Kobs hKobs.le 320 (by dsimp [e₀]; omega)))
      (hfactor Kpoly hKpoly 440 (by dsimp [e₀]; omega))) le_rfl)
      (hfactor Karea hKarea 200 (by dsimp [e₀]; omega))
  dsimp only
  intro i
  exact coordDeriv_of_subtract_output
    (fun w => frozenKinetic D (D.chart.outputAt e w) + frozenCost D e)
    (fun p hp => (H p hp).smooth) (fun j hj p hp => (H p hp).norm_le j hj) i

end

end SigmaModel
