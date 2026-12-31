module

public import Phi44.Statements.S7.GaussianReference
public import Phi44.Proofs.S8b.Fixed.GaussianMass
import Phi44.Proofs.S8b.Fixed.AverageMassDerivative
import Phi44.Proofs.S8b.Fixed.GaussianStiffnessMove
import Phi44.Proofs.S8b.Fixed.MassDomination
import Phi44.Proofs.S7.Convex.Envelope
import Phi44.Proofs.S8b.Zstep.GaussianMoments
import Phi44.Proofs.S8b.Zstep.ReferenceEnvelopes
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Combined bare-mass, scheduled-mass and stiffness variations of the
reference averages in the fit, paper lines 2436–2444. -/

open MeasureTheory Set
open scoped ContDiff

namespace Phi44.Proofs.Fixed

/-- Uniform envelope control for Gaussian averages and their differences.
The three changes can be taken separately, keeping the same field envelope. -/
public theorem comparison_of_averages (hS : ReferenceSymbols.Stmt) (hG : GaussianReference.Stmt)
    (ha : GaussianReference.alias.Stmt) {ρ E : ℝ} (hρ : 0 < ρ) (hE : 0 ≤ E) :
    ∃ B > (0 : ℝ), ∀ (b N : ℕ) [NeZero b] [NeZero N], 3 ≤ b → Odd b → Even N →
    ∀ (m k : ℕ) {U : Set ℝ}, IsOpen U → Convex ℝ U →
    ∀ {F : ℝ → TorusField N → ℝ}, ContDiff ℝ ∞ (Function.uncurry F) →
    (∀ l ∈ U, DerivBound ρ k (F l) E) →
    (∀ l ∈ U, DerivBound ρ (k + 1) (F l) E) →
    (∀ l ∈ U, DerivBound ρ k (fun φ => deriv (fun u => F u φ) l) E) →
    ∀ {l l' ν ν' t t' : ℝ}, l ∈ U → l' ∈ U →
    ν ∈ Set.Icc (1 / 2 : ℝ) 2 → ν' ∈ Set.Icc (1 / 2 : ℝ) 2 →
    t ∈ Set.Ioc (0 : ℝ) 1 → t' ∈ Set.Ioc (0 : ℝ) 1 →
    1 ≤ t * (N : ℝ) ^ 2 → 1 ≤ t' * (N : ℝ) ^ 2 →
    ∀ xs : Fin k → TorusSite N,
      |refAvgDeriv b m N ν t k (F l) xs| ≤ B * env ρ 1 xs ∧
      |refAvgDeriv b m N ν' t' k (F l') xs - refAvgDeriv b m N ν t k (F l) xs| ≤
        B * (|l' - l| + |ν' - ν| + √(massModulus |t' - t|)) * env ρ 1 xs := by
  obtain ⟨Cm, hCm, hmass⟩ := refAvgDeriv_mass_move hS hG ha
  obtain ⟨_, _, V, hV, hRef⟩ := hG
  let W := ((2 * (1 - Real.exp (-(ρ / 2)))⁻¹) ^ 4) ^ 2
  let A := 2 * Real.exp (V / 2)
  let D := E * (A * convexExpMass ρ)
  let B := 1 + D + E * (4 * V + 2 * Real.exp (2 * V)) * W + E * Cm * W
  have hD : 0 ≤ D := mul_nonneg hE (mul_nonneg (by dsimp [A]; positivity) (convexExpMass_pos hρ).le)
  have hB : 0 < B := by dsimp [B, W]; positivity
  have hm₀ : 0 ≤ E * Cm * W := by dsimp [W]; positivity
  have hn₀ : 0 ≤ E * (4 * V + 2 * Real.exp (2 * V)) * W := by dsimp [W]; positivity
  have hBD : D ≤ B := by dsimp only [B]; linarith only [hm₀, hn₀]
  refine ⟨B, hB, ?_⟩
  intro b N _ _ hb ho hN m k U hU hconv F hF h₀ h₁ hmassJet l l' ν ν' t t' hl hl' hν hν' ht ht' hs hs' xs
  have get (v s : ℝ) (hv : v ∈ Set.Icc (1 / 2 : ℝ) 2) (hs : s ∈ Set.Ioc (0 : ℝ) 1) :=
    (hRef b hb ho).1 N hN m v hv s hs
  have var (v s : ℝ) (hv : v ∈ Set.Icc (1 / 2 : ℝ) 2) (hs : s ∈ Set.Ioc (0 : ℝ) 1)
      (hsize : 1 ≤ s * (N : ℝ) ^ 2) (u : TorusSite N) : refCov b m N v s u u ≤ V :=
    zstep_site_variance_le hV.le ((get v s hv hs).2.2.2.2.2.2.2.1 hsize) u
  have expm (v s : ℝ) (hv : v ∈ Set.Icc (1 / 2 : ℝ) 2) (hs : s ∈ Set.Ioc (0 : ℝ) 1)
      (hsize : 1 ≤ s * (N : ℝ) ^ 2) (u : TorusSite N) :
      Integrable (fun φ => Real.exp |φ u|) (refLaw b m N v s) ∧
        (∫ φ, Real.exp |φ u| ∂refLaw b m N v s) ≤ A := by
    simpa only [one_mul, one_pow, mul_one, A] using
      zstep_refLaw_site_exp_abs (q := 1) (get v s hv hs).1 u (var v s hv hs hsize u)
  have smooth {F : ℝ → TorusField N → ℝ} (hf : ContDiff ℝ ∞ (Function.uncurry F)) (a : ℝ) :
      ContDiff ℝ ∞ (F a) :=
    hf.comp (contDiff_const.prodMk contDiff_id)
  have avg (a : ℝ) (ha' : a ∈ U) (v s : ℝ) (hv : v ∈ Set.Icc (1 / 2 : ℝ) 2)
      (hs : s ∈ Set.Ioc (0 : ℝ) 1) (hsize : 1 ≤ s * (N : ℝ) ^ 2) :
      Integrable (fun φ => derivEntry k (F a) φ xs) (refLaw b m N v s) ∧
        |refAvgDeriv b m N v s k (F a) xs| ≤ D * env ρ 1 xs :=
    mean_entry_bound hρ hE (by dsimp [A]; positivity) (expm v s hv hs hsize)
      ((smooth hF a).of_le (by simp)) (h₀ a ha') xs
  have env_nonneg := convex_env_nonneg ρ xs
  refine ⟨(avg l hl ν t hν ht hs).2.trans (mul_le_mul_of_nonneg_right hBD env_nonneg), ?_⟩
  let G (a v s : ℝ) := refAvgDeriv b m N v s k (F a) xs
  have hbare : |G l' ν t - G l ν t| ≤ (D * env ρ 1 xs) * |l' - l| := by
    have hh := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun a => G a ν t)
      (f' := fun a => refAvgDeriv b m N ν t k (fun φ => deriv (fun u => F u φ) a) xs)
      (fun a ha' => (hasDerivAt_mean_entry hU hF xs
        (fun u => (expm ν t hν ht hs u).1) hmassJet ha' (avg a ha' ν t hν ht hs).1).hasDerivWithinAt)
      (fun a ha' => by
        rw [Real.norm_eq_abs]
        exact (mean_entry_bound hρ hE (by dsimp [A]; positivity) (expm ν t hν ht hs)
          ((smooth (F := fun u φ => deriv (fun v => F v φ) u) (mass_derivative_smooth hF) a).of_le (by simp)) (hmassJet a ha') xs).2) hl hl'
    simpa only [Real.norm_eq_abs] using hh
  have hνmove : |G l' ν' t - G l' ν t| ≤
      E * |ν' - ν| * (4 * V + 2 * Real.exp (2 * V)) * W * env ρ 1 xs :=
    refAvgDeriv_stiffness_move ht.1 hν hν' hρ hE hV.le (get ν t hν ht).1 (get ν' t hν' ht).1
      (var ν t hν ht hs) (var ν' t hν' ht hs)
      ((smooth hF l').of_le (by simp)) (h₁ l' hl') xs
      (avg l' hl' ν t hν ht hs).1 (avg l' hl' ν' t hν' ht hs).1
  have htmove : |G l' ν' t' - G l' ν' t| ≤
      E * √(massModulus |t' - t|) * Cm * W * env ρ 1 xs := by
    rw [abs_sub_comm t' t]
    exact hmass b N hb ho hN m k ν' hν' t t' ht ht' hs hs' hρ hE
      ((smooth hF l').of_le (by simp)) (h₁ l' hl') xs
      (avg l' hl' ν' t hν' ht hs).1 (avg l' hl' ν' t' hν' ht' hs').1
  change |G l' ν' t' - G l ν t| ≤ _
  rw [show G l' ν' t' - G l ν t =
    ((G l' ν' t' - G l' ν' t) + (G l' ν' t - G l' ν t)) + (G l' ν t - G l ν t) by ring]
  refine (abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans (add_le_add htmove hνmove)) hbare |>.trans ?_)
  have hm : E * Cm * W ≤ B := by dsimp only [B]; linarith only [hD, hn₀]
  have hνB : E * (4 * V + 2 * Real.exp (2 * V)) * W ≤ B := by dsimp only [B]; linarith only [hD, hm₀]
  have hml := mul_le_mul_of_nonneg_right hm (mul_nonneg (Real.sqrt_nonneg (massModulus |t' - t|)) env_nonneg)
  have hνl := mul_le_mul_of_nonneg_right hνB (mul_nonneg (abs_nonneg (ν' - ν)) env_nonneg)
  have hmassJetl := mul_le_mul_of_nonneg_right hBD (mul_nonneg (abs_nonneg (l' - l)) env_nonneg)
  nlinarith only [hml, hνl, hmassJetl]

end Phi44.Proofs.Fixed
