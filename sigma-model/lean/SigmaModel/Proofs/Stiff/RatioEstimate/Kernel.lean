module

public import SigmaModel.Defs.Pred.Matrix
public import SigmaModel.Proofs.Obs.FreeStep.Symbol
public import SigmaModel.Proofs.Drift.HighPrediction.Geometry
import SigmaModel.Proofs.Drift.Schur.Input
import SigmaModel.Proofs.Obs.EdgeLift.Geometry

/-!
# Scalar kernel bounds for `ReferenceRatioEstimate`

P2:L2987--L2991. A strip bound gives entry decay at any smaller rate, and hence a bound for
the periodised kernel at half the rate, uniformly in the period.
-/

public section

open scoped ENNReal

namespace SigmaModel.ReferenceRatioEstimate

open FreeStep DriftHighPrediction SigmaModel.Pred

/-- The graph norm in real coordinates. -/
theorem latticeSize_eq_stepNorm (x : Lattice) : latticeSize x = (stepNorm x : ℝ) := by
  simp [latticeSize, stepNorm, Fin.sum_univ_two, Nat.cast_natAbs]

/-- Entry decay at any rate below the width of the strip. -/
theorem strip_entry_decay {h r B : ℝ} {κ : Lattice → ℝ} (hh : 0 < h) (hB : 0 ≤ B)
    (hr : 0 ≤ r) (hrh : r < h)
    (hs : Summable (fun x => |κ x| * Real.exp (h * latticeSize x)))
    (he : ∀ x, κ (-x) = κ x) (hb : driftStripNorm κ h ≤ ENNReal.ofReal B) (x : Lattice) :
    |κ x| ≤ B * Real.exp (-r * latticeSize x) := by
  obtain ⟨_, hw, heq, hc⟩ := DriftSchur.stripKernel hh hs he
  have hsym : Bg.StripSymbol h B (waveSymbol κ) := by
    refine ⟨hw.1, hw.2.1, fun p hp => ?_⟩
    rw [heq p hp, ← ENNReal.ofReal_le_ofReal_iff hB]
    unfold driftStripNorm at hb
    exact (le_iSup₂_of_le p hp le_rfl).trans hb
  obtain ⟨_, _, hd⟩ := Bg.StripCoefficientDecay.proof h 0 le_rfl hh
  have hx := (hd B hB (waveSymbol κ) hsym).1 x r hr hrh
  rw [hc, Complex.norm_real, Real.norm_eq_abs] at hx
  exact hx

/-- A periodised kernel with decaying entries, at half the rate, on any square quotient. -/
theorem planeFold_entry_le {R : ℕ} [NeZero R] {r B : ℝ} {κ : Lattice → ℝ} (hr : 0 < r)
    (hB : 0 ≤ B) (hk : ∀ x, |κ x| ≤ B * Real.exp (-r * latticeSize x))
    (x y : Site R R) :
    |planeFold R (convKer κ) x y| ≤
      B * latticeExpSum (r / 2) * Real.exp (-(r / 2) * (Periods.square R R).dist x y) := by
  let T := Periods.square R R
  have hr2 : 0 < r / 2 := half_pos hr
  let f : {z : Lattice // T.proj z = y} → ℝ := fun z => κ ((z : Lattice) - T.lift x)
  let M : ℝ := B * Real.exp (-(r / 2) * T.dist x y)
  let g : {z : Lattice // T.proj z = y} → ℝ :=
    fun z => M * Real.exp (-(r / 2) * euclNorm ((z : Lattice) - T.lift x))
  have hinj : Function.Injective
      (fun z : {z : Lattice // T.proj z = y} => (z : Lattice) - T.lift x) :=
    fun a b hab => Subtype.ext (sub_left_injective hab)
  have hsum : Summable (fun z => Real.exp (-(r / 2) * euclNorm z)) := lattice_exp_summable hr2
  have hg : Summable g := (hsum.comp_injective hinj).mul_left M
  have hle (z : {z : Lattice // T.proj z = y}) : ‖f z‖ ≤ g z := by
    have hproj : T.proj ((z : Lattice) - T.lift x) = y - x := by
      rw [map_sub, z.property, T.proj_lift]
    have hdist : T.dist x y ≤ euclNorm ((z : Lattice) - T.lift x) := by
      refine ciInf_le ⟨0, ?_⟩ (⟨_, hproj⟩ : {w : Lattice // T.proj w = y - x})
      rintro a ⟨w, rfl⟩
      exact Real.sqrt_nonneg _
    have hsize : euclNorm ((z : Lattice) - T.lift x) ≤ latticeSize ((z : Lattice) - T.lift x) :=
      (ObsEdgeLift.euclNorm_le_size _).trans_eq
        (by simp [ObsEdgeLift.latticeSize, latticeSize, Fin.sum_univ_two])
    refine (hk _).trans ?_
    change B * _ ≤ B * _ * _
    rw [mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hB
    have h1 := mul_le_mul_of_nonneg_left hsize hr.le
    have h2 := mul_le_mul_of_nonneg_left hdist hr2.le
    linarith
  have hf : Summable (fun z => ‖f z‖) := hg.of_nonneg_of_le (fun _ => norm_nonneg _) hle
  have h1 := (norm_tsum_le_tsum_norm hf).trans (hf.tsum_le_tsum hle hg)
  have h2 : ∑' z, g z ≤ M * latticeExpSum (r / 2) := by
    change ∑' z, M * _ ≤ _
    rw [tsum_mul_left]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hB (Real.exp_nonneg _))
    exact (hsum.comp_injective hinj).tsum_le_tsum_of_inj _ hinj
      (fun _ _ => Real.exp_nonneg _) (fun _ => le_rfl) hsum
  change ‖∑' z, f z‖ ≤ _
  exact (h1.trans h2).trans_eq (by ring)

end SigmaModel.ReferenceRatioEstimate
