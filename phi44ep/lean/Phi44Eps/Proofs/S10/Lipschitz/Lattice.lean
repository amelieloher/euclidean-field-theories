module

public import Phi44Eps.Proofs.S10.Lipschitz.Riemann
public import Phi44Eps.Statements.S7.FlowStatements
import Phi44Eps.Proofs.S5.GrowingSource.Main
import Phi44Eps.Proofs.S9.LogZ.Jet
import Phi44Eps.Proofs.S9.LogZ.Cumulants
import Phi44Eps.Proofs.S9.Transfer.Values
import Phi44Eps.Proofs.S7.Running.Sums
import Phi44Eps.Proofs.S7.Series.Kernel

/-!
# Influence of a source in units of the cutoff

Paper line 3544. The lattice source-influence inequality is expressed using
the profile measure, also for sources of linear growth.
-/

open Filter MeasureTheory Finset
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.FixedLipschitz

public theorem isSource_unit {ε R : ℝ} (hR : 0 < R) {h : Space → ℝ}
    (hh : ∃ A : ℝ, ∀ z, |h z| ≤ A * (1 + ‖z‖)) :
    IsSource (unitSource ε R h) := by
  obtain ⟨A, hA⟩ := hh
  have hA0 : 0 ≤ A := by simpa using (abs_nonneg _).trans (hA 0)
  let c := R ^ (-((3 + alphaExp ε) / 2))
  let B := max 1 R⁻¹
  refine ⟨c * A * B, fun x => ?_⟩
  have hn : ‖scaledSite R x‖ = R⁻¹ * siteNorm x := by
    rw [scaledSite, norm_smul, norm_inv, Real.norm_of_nonneg hR.le, siteNorm]
  have hB : 0 ≤ B := zero_le_one.trans (le_max_left _ _)
  have hc : 0 ≤ c := Real.rpow_nonneg hR.le _
  have hx : 0 ≤ siteNorm x := norm_nonneg _
  rw [unitSource, abs_mul, abs_of_nonneg hc, pow_one]
  refine (mul_le_mul_of_nonneg_left (hA _) hc).trans ?_
  rw [hn]
  have h : 1 + R⁻¹ * siteNorm x ≤ B * (1 + siteNorm x) := by
    rw [mul_add, mul_one]
    exact add_le_add (le_max_left _ _) (mul_le_mul_of_nonneg_right (le_max_right _ _) hx)
  calc c * (A * (1 + R⁻¹ * siteNorm x)) ≤ c * (A * (B * (1 + siteNorm x))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h hA0) hc
    _ = _ := by ring

public theorem source_exists {ε R : ℝ} {g : ℝ≥0∞} (hp : IsFlowParam ε g (criticalMass ε g))
    (hcrit : CriticalObjectsWellDefined ε g) (hR : 0 < R) {h : Space → ℝ}
    (hh : ∃ A : ℝ, ∀ z, |h z| ≤ A * (1 + ‖z‖)) :
    LatticeLawExists ε g (criticalMass ε g) (cutKernel ε R) (unitSource ε R h) :=
  (LogZ.cutLaw_exists ⟨hp.1, hp.2.1.trans (by norm_num)⟩ hp.2.2 hR
    (hcrit.cutSusceptibility_lt_top _ hR) (isSource_unit hR hh)).1

private theorem scaled_add (R : ℝ) (x y : Site) : scaledSite R (x + y) = scaledSite R x + scaledSite R y := by
  ext i
  simp [scaledSite, siteToSpace, mul_add]

public theorem abs_difference_growth {h h' : Space → ℝ}
    (hh : ∃ A : ℝ, ∀ z, |h z| ≤ A * (1 + ‖z‖))
    (hh' : ∃ A : ℝ, ∀ z, |h' z| ≤ A * (1 + ‖z‖)) :
    ∃ B : ℝ, ∀ z, |(|h z - h' z|)| ≤ B * (1 + ‖z‖) := by
  obtain ⟨A, hA⟩ := hh
  obtain ⟨A', hA'⟩ := hh'
  refine ⟨A + A', fun z => ?_⟩
  rw [abs_abs, add_mul]
  exact (abs_sub _ _).trans (add_le_add (hA z) (hA' z))

public theorem latticeForm_nonneg {R : ℝ} (hR : 0 < R) {f d : Space → ℝ}
    (hf : ∀ a, 0 ≤ f a) (hd : ∀ a, 0 ≤ d a) : ∀ z, 0 ≤ latticeForm R f d z :=
  fun z => mul_nonneg (pow_nonneg (inv_nonneg.mpr hR.le) _) (tsum_nonneg fun x => mul_nonneg (hf (scaledSite R x)) (hd (scaledSite R x + z)))

/-- The finite-cutoff bound for a compact test and two arbitrary sources of linear growth. -/
public theorem abs_deriv_sub_le {ε : ℝ} {g : ℝ≥0∞} {R : ℝ}
    (hp : IsFlowParam ε g (criticalMass ε g)) (hcrit : CriticalObjectsWellDefined ε g) (hR : 0 < R)
    {h h' q : Space → ℝ}
    (hh : ∃ A : ℝ, ∀ z, |h z| ≤ A * (1 + ‖z‖))
    (hh' : ∃ A : ℝ, ∀ z, |h' z| ≤ A * (1 + ‖z‖))
    (hq : HasCompactSupport q)
    (hi : Integrable (latticeForm R (fun a => |q a|) (fun a => |h a - h' a|))
      (runningProfile ε g (criticalMass ε g) R)) :
    |runningWDeriv ε g (criticalMass ε g) R h ![q] -
      runningWDeriv ε g (criticalMass ε g) R h' ![q]| ≤
      scaledChi ε g (criticalMass ε g) R *
        ∫ z, latticeForm R (fun a => |q a|) (fun a => |h a - h' a|) z ∂runningProfile ε g (criticalMass ε g) R := by
  let lam := criticalMass ε g
  let ρ := cutLaw ε g lam R 0
  let χ := cutChi ε g lam R
  let c := R ^ (-((3 + alphaExp ε) / 2))
  let d (a : Space) := |h a - h' a|
  let s := (Transfer.finite_scaled hq hR).toFinset
  have hc : 0 ≤ c := Real.rpow_nonneg hR.le _
  have hχ : 0 < χ := ENNReal.toReal_pos (hcrit.cutSusceptibility_pos _ hR).ne'
    (hcrit.cutSusceptibility_lt_top _ hR).ne
  have hsc : 0 ≤ scaledChi ε g lam R := mul_nonneg (Real.rpow_nonneg hR.le _) hχ.le
  have hG (x : Site) : 0 ≤ twoPoint ρ x := FlowRunning.twoPoint_nonneg hp hR x
  have hs (x : Site) (hx : x ∉ s) : q (scaledSite R x) = 0 := by simpa [s] using hx
  have he (φ : Field) : fieldPairing (unitSource ε R q) φ = linearSum s (unitSource ε R q) φ :=
    LogZ.fieldPairing_eq_linearSum (fun x hx => by rw [unitSource, hs x hx, mul_zero]) φ
  have hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5) := ⟨hp.1, hp.2.1.trans (by norm_num)⟩
  have hχt := hcrit.cutSusceptibility_lt_top _ hR
  have key := (sourceInfluence.2 ε hε g lam (ENNReal.ofReal R) (unitSource ε R h) (unitSource ε R h')
    hp.2.2 (ENNReal.ofReal_pos.2 hR) (LogZ.admissible_of_isSource (isSource_unit hR hh) hχt hR)
    (LogZ.admissible_of_isSource (isSource_unit hR hh') hχt hR)
    s (fieldPairing (unitSource ε R q)) (fun x => |unitSource ε R q x|)
    (fun φ φ' => by simpa only [he] using GrowingSource.lipschitz_linearSum s (unitSource ε R q) φ φ')).2.2
  simp only [cutLawTop_ofReal ε g lam hR] at key
  have hpow : c * c = R ^ (-alphaExp ε) * R⁻¹ ^ 3 := by
    dsimp [c]
    rw [← Real.rpow_add hR, inv_pow, ← Real.rpow_natCast R 3, ← Real.rpow_neg hR.le, ← Real.rpow_add hR]
    congr 1
    push_cast
    ring
  have hrw (x z : Site) :
      ENNReal.ofReal |unitSource ε R q x| * ENNReal.ofReal (pairMoment ρ x (x + z)) *
          ENNReal.ofReal |unitSource ε R h (x + z) - unitSource ε R h' (x + z)| =
        ENNReal.ofReal (scaledChi ε g lam R) * ENNReal.ofReal (profileWeight ε g lam R z) *
          ENNReal.ofReal (R⁻¹ ^ 3 * (|q (scaledSite R x)| * d (scaledSite R x + scaledSite R z))) := by
    rw [FlowRunning.pairMoment_cut hp hR, add_sub_cancel_left]
    have hP : 0 ≤ profileWeight ε g lam R z := div_nonneg (hG z) hχ.le
    rw [← ENNReal.ofReal_mul hsc, ← ENNReal.ofReal_mul (mul_nonneg hsc hP),
      ← ENNReal.ofReal_mul (abs_nonneg _), ← ENNReal.ofReal_mul (mul_nonneg (abs_nonneg _) (hG z))]
    congr 1
    have hscP : scaledChi ε g lam R * profileWeight ε g lam R z =
        R ^ (-alphaExp ε) * twoPoint ρ z := by
      change R ^ (-alphaExp ε) * χ * (twoPoint ρ z / χ) = _
      field_simp [hχ.ne']
    change |c * q (scaledSite R x)| * twoPoint ρ z *
      |c * h (scaledSite R (x + z)) - c * h' (scaledSite R (x + z))| = _
    rw [← mul_sub, hscP, ← scaled_add]
    simp only [abs_mul, abs_of_nonneg hc, d]
    linear_combination (|q (scaledSite R x)| * twoPoint ρ z * |h (scaledSite R (x + z)) - h' (scaledSite R (x + z))|) * hpow
  have heq : (∑ x ∈ s, ∑' y : Site, ENNReal.ofReal |unitSource ε R q x| *
        ENNReal.ofReal (pairMoment ρ x y) *
        ENNReal.ofReal |unitSource ε R h y - unitSource ε R h' y|) =
      ENNReal.ofReal (scaledChi ε g lam R) *
        ∫⁻ z, ENNReal.ofReal (latticeForm R (fun a => |q a|) d z) ∂runningProfile ε g lam R := by
    calc
      _ = (∑ x ∈ s, ∑' z : Site, ENNReal.ofReal (scaledChi ε g lam R) *
          ENNReal.ofReal (profileWeight ε g lam R z) *
          ENNReal.ofReal (R⁻¹ ^ 3 * (|q (scaledSite R x)| * d (scaledSite R x + scaledSite R z)))) := by
        refine sum_congr rfl fun x _ => ?_
        rw [← (Equiv.addLeft x).tsum_eq]
        exact tsum_congr fun z => hrw x z
      _ = _ := by
        rw [← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable), lintegral_runningProfile, ← ENNReal.tsum_mul_left]
        refine tsum_congr fun z => ?_
        rw [← mul_sum, ← mul_assoc, ← ENNReal.ofReal_sum_of_nonneg (fun x _ => by positivity)]
        congr 2
        rw [latticeForm, tsum_eq_sum (s := s), mul_sum]
        intro x hx
        rw [hs x hx, abs_zero, zero_mul]
  rw [heq, ← ofReal_integral_eq_lintegral_ofReal hi
    (Eventually.of_forall (latticeForm_nonneg hR (fun _ => abs_nonneg _) fun _ => abs_nonneg _)),
    ← ENNReal.ofReal_mul hsc] at key
  have hnon : 0 ≤ scaledChi ε g lam R *
      ∫ z, latticeForm R (fun a => |q a|) d z ∂runningProfile ε g lam R :=
    mul_nonneg hsc (integral_nonneg (latticeForm_nonneg hR (fun _ => abs_nonneg _) fun _ => abs_nonneg _))
  have hle := (ENNReal.ofReal_le_ofReal_iff hnon).1 key
  simpa only [runningWDeriv, logZDeriv, jointCumulant_fin_one, Matrix.cons_val_zero] using hle

end Phi44Eps.Proofs.FixedLipschitz
