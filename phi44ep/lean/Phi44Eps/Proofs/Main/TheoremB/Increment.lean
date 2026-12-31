module

public import Phi44Eps.Statements.S8.GaussianComparison
public import Phi44Eps.Proofs.Main.TheoremB.MarginalBounds
import Phi44Eps.Proofs.S8.Cutoff.Flow
import Phi44Eps.Proofs.S8.Cutoff.ExpMoment
import Phi44Eps.Proofs.S7.Running.Proof
import Phi44Eps.Proofs.S7.Running.Sums
import Phi44Eps.Proofs.S7.Bounds.Numbers
import Phi44Eps.Proofs.S5.KernelBounds.TimeIntegral
import Phi44Eps.Proofs.S7.Bounds.KernelMoments
import Phi44Eps.Proofs.S8.Profile.Moments
import Phi44Eps.Proofs.Foundations.Kernels.Heat

/-! The increment equation and bounds in Theorem B (lines 2639–2662). -/

public section

open MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.TheoremB

open Comparison Present

variable {ε : ℝ} {g : ℝ≥0∞} {r : ℝ}

/-- The two cutoff covariances differ by this quantity. -/
@[expose] noncomputable def difference (ε : ℝ) (g : ℝ≥0∞) (x : Site) (r : ℝ) : ℝ :=
  twoPoint (criticalCutLaw ε g r 0) x - gaussianCutKernel ε r x

theorem cutDeriv_bound (hp : IsFlowParam ε g (criticalMass ε g)) (hr : 0 < r)
    (hχ : cutSusceptibility ε g (criticalMass ε g) r < ⊤) {P D : ℝ}
    (x : Site) (hker : ∀ v, smoothingKernel r v ≤ D)
    (hcompare : |siteConv (smoothingKernel r) (fun y =>
      siteConvPow (fun z => cutMass ε r * twoPoint (criticalCutLaw ε g r 0) z) 2 y -
      siteConvPow (fun z => cutMass ε r * gaussianCutKernel ε r z) 2 y) x| ≤ P) :
    ∃ d, HasDerivAt (difference ε g x) (r⁻¹ * d) r ∧
      |d| ≤ alphaExp ε / cutMass ε r * P + alphaExp ε * cutMass ε r / 2 * D * psi ε g (criticalMass ε g) x r := by
  have hε := hp.2.1.trans (by norm_num : (1 / 10 : ℝ) ≤ 1 / 5)
  have hd := Cutoff.cutMass_pos hp.1 hε hr
  have hα : 0 ≤ alphaExp ε := by unfold alphaExp; linarith [hp.1]
  let U := twoPoint (criticalCutLaw ε g r 0)
  let V := gaussianCutKernel ε r
  let K := smoothingKernel r
  let m := cutMass ε r
  let W := fun p : Site × Site => K (p.1 - p.2) * BlockSpin.quartic ε g (criticalMass ε g) r ![0, x, p.1, p.2]
  obtain ⟨hs, hU⟩ := twoPointFlow ε g (criticalMass ε g) r hp hr hχ
  have hV := (gaussianCutoffKernel ε hp.1 hε).1 r hr
  have hUs : Summable U := by
    refine (hs.profile.2.summable.mul_left (cutChi ε g (criticalMass ε g) r)).congr fun z => ?_
    change cutChi ε g (criticalMass ε g) r * (U z / cutChi ε g (criticalMass ε g) r) = U z
    field_simp [hs.chi_pos.ne']
  have hVs : Summable V := hV.2.1.summable
  have hKs : Summable K := (Kernels.hasSum_heatKernel (sq_nonneg r)).summable
  have h1 := (hU x).2
  have h2 := (hV.2.2.2.2.2 x).2
  have hV' : HasDerivAt (fun t => gaussianCutKernel ε t x) (r⁻¹ * (alphaExp ε * m * siteConv (siteConv V K) V x)) r := by
    refine h2.congr_deriv ?_
    rw [(siteConv_siteConv hVs hKs hVs x).2.1]
  refine ⟨alphaExp ε * m * (siteConv (siteConv U K) U x - siteConv (siteConv V K) V x) - alphaExp ε * m / 2 * ∑' p, W p,
    (h1.sub hV').congr_deriv ?_, ?_⟩
  · change r⁻¹ * (alphaExp ε * m * (siteConv (siteConv U K) U x - 1 / 2 * ∑' p, W p)) - r⁻¹ * (alphaExp ε * m * siteConv (siteConv V K) V x) = _
    ring
  · have he (f : Site → ℝ) (hf : Summable f) : siteConv K (siteConvPow (fun z => m * f z) 2) x = m ^ 2 * siteConv (siteConv f K) f x := by
      rw [siteConvPow, siteConvPow_one, siteConv_const_mul_left, siteConv_const_mul_right, siteConv_const_mul_right, siteConv_const_mul_right]
      rw [← siteConv_assoc hKs hf hf, siteConv_comm K f]
      ring
    have hcomp := hcompare
    change |siteConv K (fun y => siteConvPow (fun z => m * U z) 2 y - siteConvPow (fun z => m * V z) 2 y) x| ≤ P at hcomp
    have hUs2 : Summable (siteConvPow (fun z => m * U z) 2) := by
      rw [siteConvPow, siteConvPow_one]
      exact summable_siteConv (hUs.mul_left _) (hUs.mul_left _)
    have hVs2 : Summable (siteConvPow (fun z => m * V z) 2) := by
      rw [siteConvPow, siteConvPow_one]
      exact summable_siteConv (hVs.mul_left _) (hVs.mul_left _)
    rw [siteConv_sub_right hUs2 hVs2 hKs] at hcomp
    dsimp only at hcomp
    rw [he U hUs, he V hVs, ← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg _)] at hcomp
    have hW : 0 ≤ ∑' p, W p := tsum_nonneg fun p => mul_nonneg (FlowRunning.smoothingKernel_nonneg r _) (BlockSpin.quartic_nonneg hp hr _)
    have hWle := contact_le hp hr hχ hker x
    have hterm : |alphaExp ε * m * (siteConv (siteConv U K) U x - siteConv (siteConv V K) V x)| ≤ alphaExp ε / m * P := by
      rw [abs_mul, abs_of_nonneg (mul_nonneg hα hd.le)]
      calc _ = (alphaExp ε / m) * (m ^ 2 * |siteConv (siteConv U K) U x - siteConv (siteConv V K) V x|) := by have hm : m ≠ 0 := hd.ne'; field_simp [hm]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hcomp (div_nonneg hα hd.le)
    have hcontact : |alphaExp ε * m / 2 * ∑' p, W p| ≤ alphaExp ε * m / 2 * D * psi ε g (criticalMass ε g) x r := by
      rw [abs_of_nonneg (mul_nonneg (div_nonneg (mul_nonneg hα hd.le) (by norm_num)) hW)]
      exact (mul_le_mul_of_nonneg_left hWle (div_nonneg (mul_nonneg hα hd.le) (by norm_num))).trans_eq (by ring)
    exact (abs_sub _ _).trans (add_le_add hterm hcontact)

/-- The absolute constants in the inverse mass and the mass. -/
theorem exists_mass_bounds : ∃ J > (0 : ℝ), ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 / 10 → ∀ r : ℝ, 0 < r →
    alphaExp ε / cutMass ε r ≤ J * r ^ alphaExp ε ∧ alphaExp ε * cutMass ε r / 2 ≤ J * r ^ (-alphaExp ε) := by
  obtain ⟨a, ha, b, hb, hΓ⟩ := KernelBounds.exists_Gamma_bounds
  refine ⟨2 * b + a⁻¹, by positivity, fun ε he he' r hr => ?_⟩
  have hα : 0 ≤ alphaExp ε := by unfold alphaExp; linarith
  have hα' : alphaExp ε ≤ 2 := by unfold alphaExp; linarith
  obtain ⟨h1, h2⟩ := hΓ (1 - alphaExp ε / 2) (by constructor <;> unfold alphaExp <;> linarith)
  have hG := ha.trans_le h1
  have hR := Real.rpow_pos_of_pos hr (alphaExp ε)
  rw [cutMass, Real.rpow_neg hr.le]
  constructor
  · calc _ = (alphaExp ε * Real.Gamma (1 - alphaExp ε / 2)) * r ^ alphaExp ε := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right ((mul_le_mul hα' h2 hG.le (by norm_num)).trans (by linarith [inv_pos.2 ha])) hR.le
  · calc _ = (alphaExp ε / 2 * (Real.Gamma (1 - alphaExp ε / 2))⁻¹) * (r ^ alphaExp ε)⁻¹ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ((mul_le_mul (show alphaExp ε / 2 ≤ 1 by linarith) (inv_anti₀ ha h1) (inv_nonneg.2 hG.le) zero_le_one).trans (by linarith)) (inv_nonneg.2 hR.le)

end Phi44Eps.Proofs.TheoremB
