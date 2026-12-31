module

public import Phi44.Defs.P1.Gibbs
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Local convergence of centered bracket observables

At fixed scale and box radius the localized bracket is a bounded continuous
function of finitely many spins. The local convergence in Theorem 9.4
therefore transfers its centered absolute deviation at paper line 4987.
-/

open Filter MeasureTheory Topology

namespace Phi44.Proofs

/-- A finite weighted sum of translates of a bounded continuous local
observable is itself a bounded continuous local observable. -/
public theorem ou_local_translates (J s : Finset Site) (w : Site → ℝ)
    (f : (s → ℝ) → ℝ) (hf : Continuous f) {B : ℝ} (hB : ∀ z, |f z| ≤ B) :
    ∃ (S : Finset Site) (F : (S → ℝ) → ℝ),
      Continuous F ∧ (∀ z, |F z| ≤ ∑ x ∈ J, |w x| * B) ∧
        ∀ φ : Field, F (restrictTo S φ) =
          ∑ x ∈ J, w x * f (restrictTo s (shiftField x φ)) := by
  classical
  let S := J.biUnion (fun x => s.image (fun y => y + x))
  let p (x : J) (y : s) : S :=
    ⟨y.1 + x.1, Finset.mem_biUnion.mpr ⟨x.1, x.2, Finset.mem_image_of_mem _ y.2⟩⟩
  let F : (S → ℝ) → ℝ := fun z => ∑ x : J, w x.1 * f (fun y => z (p x y))
  refine ⟨S, F, ?_, ?_, ?_⟩
  · exact continuous_finsetSum _ fun x _ =>
      continuous_const.mul (hf.comp (continuous_pi fun y => continuous_apply (p x y)))
  · intro z
    calc
      |F z| ≤ ∑ x : J, |w x.1 * f (fun y => z (p x y))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ x : J, |w x.1| * B := Finset.sum_le_sum fun x _ => by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hB _) (abs_nonneg _)
      _ = _ := by
        rw [Finset.univ_eq_attach]
        exact Finset.sum_attach J (fun x => |w x| * B)
  · intro φ
    change (∑ x : J, w x.1 * f (fun y : s => φ (y.1 + x.1))) = _
    rw [Finset.univ_eq_attach]
    exact Finset.sum_attach J (fun x => w x * f (restrictTo s (shiftField x φ)))

/-- Local convergence with moments transfers the centered mean absolute
deviation of a bounded continuous cylinder function. -/
public theorem ou_local_centered_L1_tendsto
    {μ : ℕ → Measure Field} {ν : Measure Field} [∀ M, IsProbabilityMeasure (μ M)]
    (hLocal : ConvergesLocallyWithMoments μ ν)
    (S : Finset Site) (F : (S → ℝ) → ℝ) (hF : Continuous F)
    {B : ℝ} (hB : ∀ z, |F z| ≤ B) :
    let X := fun φ => F (restrictTo S φ)
    Tendsto (fun M => ∫ φ, |X φ - ∫ ψ, X ψ ∂μ M| ∂μ M) atTop
      (𝓝 (∫ φ, |X φ - ∫ ψ, X ψ ∂ν| ∂ν)) := by
  intro X
  have hPoly : PolyBounded F := ⟨B, 0, fun z => by simpa only [pow_zero, mul_one] using hB z⟩
  obtain ⟨_, _, hMean⟩ := hLocal S F hF hPoly
  let m := ∫ ψ, X ψ ∂ν
  let mM (M : ℕ) := ∫ ψ, X ψ ∂μ M
  have hPoly' : PolyBounded (fun z => |F z - m|) :=
    ⟨B + |m|, 0, fun z => by
      rw [abs_of_nonneg (abs_nonneg _), pow_zero, mul_one]
      exact (abs_sub _ _).trans (add_le_add_left (hB z) _)⟩
  obtain ⟨_, hInt, hCentered⟩ := hLocal S (fun z => |F z - m|) (hF.sub continuous_const).abs hPoly'
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hε' : 0 < ε / 2 := half_pos hε
  filter_upwards [hInt, Metric.tendsto_nhds.mp hCentered _ hε',
    Metric.tendsto_nhds.mp hMean _ hε'] with M hi hc hm
  change dist (∫ φ, |X φ - m| ∂μ M) (∫ φ, |X φ - m| ∂ν) < ε / 2 at hc
  change dist (mM M) m < ε / 2 at hm
  have hXmeas : AEStronglyMeasurable X (μ M) :=
    (hF.measurable.comp (measurable_pi_iff.mpr fun x => measurable_pi_apply x.1)).aestronglyMeasurable
  have hIm : Integrable (fun φ => |X φ - mM M|) (μ M) := by
    have hmMeas : AEStronglyMeasurable (fun φ => |X φ - mM M|) (μ M) := by
      simpa only [Real.norm_eq_abs, Pi.sub_apply] using
        (hXmeas.sub (aestronglyMeasurable_const (b := mM M))).norm
    refine (integrable_const (B + |mM M|)).mono' hmMeas ?_
    exact Eventually.of_forall fun φ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]
      exact (abs_sub _ _).trans (add_le_add_left (hB (restrictTo S φ)) _)
  have he : dist (∫ φ, |X φ - mM M| ∂μ M) (∫ φ, |X φ - m| ∂μ M) ≤ dist (mM M) m := by
    rw [Real.dist_eq, Real.dist_eq, ← integral_sub hIm hi, ← Real.norm_eq_abs]
    exact (norm_integral_le_integral_norm _).trans (by
      refine le_trans (integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
        (integrable_const |mM M - m|) ?_) ?_
      · exact Eventually.of_forall fun φ => by
          change ‖|X φ - mM M| - |X φ - m|‖ ≤ |mM M - m|
          rw [Real.norm_eq_abs]
          refine (abs_abs_sub_abs_le_abs_sub _ _).trans_eq ?_
          rw [show (X φ - mM M) - (X φ - m) = m - mM M by ring, abs_sub_comm (m : ℝ) (mM M)]
      · simp)
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add (he.trans_lt hm) hc).trans_eq (add_halves ε))

end Phi44.Proofs
