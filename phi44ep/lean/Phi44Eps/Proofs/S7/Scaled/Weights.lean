module

public import Phi44Eps.Statements.S7.FlowStatements
import Phi44Eps.Proofs.S7.Running.Proof
import Phi44Eps.Proofs.S7.Running.Sums
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Normalization in the running length

The prefactor in the weights of the measures, its derivative and the contact
normalization are from lines 1841–1851 of the paper. The profile equation is
line 1831.
-/

open Finset MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.Scaled

public noncomputable section

variable {ε : ℝ} {g : ℝ≥0∞} {lam R : ℝ}

/-- The exponent of the length in the weight at order `2n` (line 1841). -/
@[expose] def exponent (ε : ℝ) (n : ℕ) : ℝ := n * alphaExp ε - 3 * ((n : ℝ) - 1)

/-- The prefactor of the signed cumulant in the running units (line 1841). -/
@[expose] def prefactor (ε : ℝ) (g : ℝ≥0∞) (lam : ℝ) (n : ℕ) (R : ℝ) : ℝ :=
  R ^ exponent ε n / cutChi ε g lam R ^ (2 * n)

theorem weight_eq {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (h : Fintype.card ι = 2 * n) (x : ι → Site) :
    shapeWeight ε g lam R x = prefactor ε g lam n R * signedCumulant (cutLaw ε g lam R 0) x := by
  have hn : Fintype.card ι / 2 = n := by omega
  rw [shapeWeight, hn, prefactor, exponent]

theorem weight_fin {n : ℕ} (x : Fin (2 * n) → Site) :
    shapeWeight ε g lam R x = prefactor ε g lam n R * signedCumulant (cutLaw ε g lam R 0) x :=
  weight_eq (Fintype.card_fin _) x

theorem hasDerivAt_rpow (p : ℝ) (hR : 0 < R) :
    HasDerivAt (fun r : ℝ => r ^ p) (R⁻¹ * (p * R ^ p)) R := by
  refine (Real.hasDerivAt_rpow_const (p := p) (Or.inl hR.ne')).congr_deriv ?_
  rw [Real.rpow_sub_one hR.ne']
  ring

theorem hasDerivAt_prefactor {L : ℝ} (hR : 0 < R) (hC : 0 < cutChi ε g lam R)
    (hd : HasDerivAt (cutChi ε g lam) (R⁻¹ * (L * cutChi ε g lam R)) R) (n : ℕ) :
    HasDerivAt (prefactor ε g lam n)
      (R⁻¹ * ((exponent ε n - (2 * n : ℕ) * L) * prefactor ε g lam n R)) R := by
  have hdiv := (hasDerivAt_rpow (exponent ε n) hR).div (hd.pow (2 * n)) (pow_ne_zero _ hC.ne')
  refine hdiv.congr_deriv ?_
  have hn : cutChi ε g lam R ^ (2 * n - 1) * cutChi ε g lam R * (2 * n : ℕ) =
      cutChi ε g lam R ^ (2 * n) * (2 * n : ℕ) := by
    rcases n with _ | n
    · simp
    · rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ 2 * (n + 1))]
  have hpow : (2 * n : ℕ) * cutChi ε g lam R ^ (2 * n - 1) *
      (R⁻¹ * (L * cutChi ε g lam R)) =
      R⁻¹ * ((2 * n : ℕ) * L * cutChi ε g lam R ^ (2 * n)) := by
    linear_combination R⁻¹ * L * hn
  simp only [prefactor, Pi.pow_apply, hpow]
  field_simp

theorem contact_eq {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (h : Fintype.card ι = 2 * n) (x : ι → Site) :
    contactShape R (shapeWeight ε g lam R) x =
      (R ^ 3 * prefactor ε g lam (n + 1) R) * ∑' p : Site × Site,
        smoothingKernel R (p.1 - p.2) * signedCumulant (cutLaw ε g lam R 0)
          (attachSite (attachSite x p.1) p.2) := by
  have hc : Fintype.card (Option (Option ι)) = 2 * (n + 1) := by simp [h]; omega
  rw [contactShape, ← tsum_mul_left]
  refine tsum_congr fun p => ?_
  rw [weight_eq hc]
  ring

theorem contact_prefactor (hR : 0 < R) (hC : 0 < cutChi ε g lam R) (n : ℕ) :
    scaledChi ε g lam R * (R ^ 3 * prefactor ε g lam (n + 1) R) * cutChi ε g lam R =
      prefactor ε g lam n R := by
  simp only [scaledChi, prefactor]
  rw [show 2 * (n + 1) = 2 * n + 2 by omega, pow_add]
  have hpow : R ^ (-alphaExp ε) * R ^ (3 : ℕ) * R ^ exponent ε (n + 1) = R ^ exponent ε n := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hR, ← Real.rpow_add hR]
    congr 1
    simp only [exponent, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    ring
  rw [← hpow]
  field_simp

theorem join_prefactor (hR : 0 < R) (hC : 0 < cutChi ε g lam R)
    {n r s : ℕ} (hrs : r + s = n + 1) :
    scaledChi ε g lam R * (prefactor ε g lam r R * prefactor ε g lam s R) * cutChi ε g lam R =
      prefactor ε g lam n R := by
  simp only [scaledChi, prefactor]
  have hden : 2 * r + 2 * s = 2 * n + 2 := by omega
  have hden' : cutChi ε g lam R ^ (2 * r) * cutChi ε g lam R ^ (2 * s) =
      cutChi ε g lam R ^ (2 * n) * cutChi ε g lam R ^ 2 := by rw [← pow_add, hden, pow_add]
  have hnum : R ^ (-alphaExp ε) * R ^ exponent ε r * R ^ exponent ε s = R ^ exponent ε n := by
    rw [← Real.rpow_add hR, ← Real.rpow_add hR]
    congr 1
    have hc : (r : ℝ) + s = n + 1 := by exact_mod_cast hrs
    simp only [exponent]
    linear_combination (alphaExp ε - 3) * hc
  rw [← hnum, ← mul_div_mul_comm, hden']
  field_simp

private theorem conv_mul (c d : ℝ) (f h : Site → ℝ) (x : Site) :
    siteConv (fun z => c * f z) (fun z => d * h z) x = (c * d) * siteConv f h x := by
  rw [siteConv, siteConv, ← tsum_mul_left]
  exact tsum_congr fun _ => by ring

/-- The profile equation in line 1831. -/
theorem profile_deriv (hp : IsFlowParam ε g lam) (hR : 0 < R) (hχ : cutSusceptibility ε g lam R < ⊤)
    (x : Site) :
    HasDerivAt (fun r => profileWeight ε g lam r x)
      (R⁻¹ * (alphaExp ε * runningMass ε g lam R *
        (siteConv (jumpWeight ε g lam R) (profileWeight ε g lam R) x - profileWeight ε g lam R x) +
        profileDefect ε g lam R x)) R := by
  obtain ⟨hs, _, _, _, hC, _, _⟩ := runningEquations ε g lam R hp hR hχ
  have hG := ((twoPointFlow ε g lam R hp hR hχ).2 x).2
  refine (hG.div hC hs.chi_pos.ne').congr_deriv ?_
  let G := twoPoint (cutLaw ε g lam R 0)
  let C := cutChi ε g lam R
  have hP : profileWeight ε g lam R = fun z => C⁻¹ * G z := by
    funext z
    simp only [profileWeight, G, C, div_eq_mul_inv, mul_comm]
  have hQ : jumpWeight ε g lam R = fun z => C⁻¹ * siteConv G (smoothingKernel R) z := by
    rw [jumpWeight, hP]
    funext z
    have h := conv_mul C⁻¹ 1 G (smoothingKernel R) z
    simpa only [one_mul, mul_one] using h
  have hconv := conv_mul C⁻¹ C⁻¹ (siteConv G (smoothingKernel R)) G x
  have hct := contact_eq (ε := ε) (g := g) (lam := lam) (R := R) (n := 1) (by decide)
    (![0, x] : Fin 2 → Site)
  rw [profileDefect, hct]
  simp_rw [FlowRunning.cumulant_four]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hP, hQ, hconv]
  have hscale := contact_prefactor (ε := ε) (g := g) (lam := lam) hR hs.chi_pos 1
  have haux : scaledChi ε g lam R ^ 2 * (R ^ 3 * prefactor ε g lam 2 R) * C ^ 2 = 1 := by
    have h₁ : scaledChi ε g lam R * prefactor ε g lam 1 R * C = 1 := by
      simp only [scaledChi, prefactor, exponent, Nat.cast_one, one_mul, sub_self, mul_zero, sub_zero]
      rw [Real.rpow_neg hR.le]
      dsimp only [C]
      field_simp [hs.chi_pos.ne', (Real.rpow_pos_of_pos hR _).ne']
    calc
      _ = (scaledChi ε g lam R * (R ^ 3 * prefactor ε g lam 2 R) * C) *
          (scaledChi ε g lam R * C) := by ring
      _ = 1 := by
        rw [show 1 + 1 = 2 by decide] at hscale
        rw [hscale]
        linear_combination h₁
  have haux' : scaledChi ε g lam R ^ 2 * (R ^ 3 * prefactor ε g lam 2 R) = C⁻¹ ^ 2 := by
    field_simp [show C ≠ 0 from hs.chi_pos.ne']
    linear_combination haux
  dsimp only [C] at haux'
  simp only [runningMass, G, C]
  have hc := hs.chi_pos.ne'
  linear_combination (norm := (field_simp [hc]; ring))
    (R⁻¹ * alphaExp ε * cutMass ε R * cutChi ε g lam R / 2 *
      (∑' p : Site × Site, smoothingKernel R (p.1 - p.2) *
        signedCumulant (cutLaw ε g lam R 0) ![0, x, p.1, p.2])) * haux'

end

end Phi44Eps.Proofs.Scaled
