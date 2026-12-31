module

public import Phi44Eps.Defs.S5.Volume
import Phi44Eps.Proofs.S5.FiniteSet.Decay
import Phi44Eps.Proofs.S5.FiniteSet.Groups
import Phi44Eps.Proofs.S5.FiniteSet.Periodic
import Phi44Eps.Proofs.S5.FiniteSet.Torus
import Phi44Eps.Proofs.S5.Interaction.Monotone
import Phi44Eps.Proofs.S5.Sources.Decay
import Phi44Eps.Proofs.S5.Sources.Finite
import Phi44Eps.Proofs.S5.Sources.KernelMoments
import Phi44Eps.Proofs.S5.Sources.Main
import Phi44Eps.Proofs.S5.Sources.Test

/-!
# Exponential decay of the two-point function, uniform in the parameters and in large tori

Paper `paper/phi44eps.tex`, lines 994–1002 and 1060. The case `n = 1` of Lemma 5.7(ii), written as a bound of `E[φ(x)φ(z)]` by `C e^{c|z|} e^{-c|x|}` with constants that depend only on the bounds of `R` and
`χ_R`. The weight `e^{-c|x|}` is summable against every power of `|x|`, which is all that the laws in growing sources need.

* `exists_pairMoment_decay`: the bound, on `ℤ³` and on tori.
* `summable_exp_mul_pow`: the weight.
-/

public section

open Finset MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.SourceLimit

/-- For a law that is symmetric under `φ ↦ -φ` the signed cumulant of two spins is their second moment. -/
private theorem signedCumulant_pair {X : Type*} {μ : Measure (X → ℝ)} (hμ : μ.map (fun φ => -φ) = μ) (x : Fin 2 → X) :
    signedCumulant μ x = pairMoment μ (x 0) (x 1) := by
  have h0 : ∫ φ, φ (x 0) ∂μ = 0 := by
    have h1 : ∫ φ : X → ℝ, φ (x 0) ∂μ = ∫ φ : X → ℝ, -φ (x 0) ∂μ := by
      conv_lhs => rw [← hμ]
      exact integral_map measurable_neg.aemeasurable (measurable_pi_apply _).aestronglyMeasurable
    rw [integral_neg] at h1
    exact self_eq_neg.1 h1
  rw [signedCumulant, jointCumulant_fin_two, h0, zero_mul, sub_zero, Fintype.card_fin]
  norm_num [pairMoment]

/-- One term of (e.ferro.decay) for `n = 1`. -/
private theorem twoPoint_le {X : Type*} [Zero X] {n : X → ℝ} {μ : Measure (X → ℝ)} (hμ : μ.map (fun φ => -φ) = μ) {c C : ℝ} (hc : 0 < c)
    (H : ∑' x : PinnedFamily X (2 * 1), ENNReal.ofReal (signedCumulant μ x.1) * ENNReal.ofReal (Real.exp (c * ⨆ i, n (x.1 i))) ≤ ENNReal.ofReal C) (y : X) :
    twoPoint μ y ≤ |C| * Real.exp (-(c * n y)) := by
  let x : PinnedFamily X (2 * 1) := ⟨![0, y], fun i hi => by
    have : i = (0 : Fin 2) := Fin.ext hi
    subst this
    rfl⟩
  have h1 := (ENNReal.le_tsum (f := fun x : PinnedFamily X (2 * 1) =>
    ENNReal.ofReal (signedCumulant μ x.1) * ENNReal.ofReal (Real.exp (c * ⨆ i, n (x.1 i)))) x).trans H
  have h2 : signedCumulant μ x.1 = twoPoint μ y := signedCumulant_pair hμ x.1
  have h3 : n y ≤ ⨆ i, n (x.1 i) := le_ciSup (Finite.bddAbove_range fun i => n (x.1 i)) (1 : Fin 2)
  rw [h2, ← ENNReal.ofReal_mul' (Real.exp_pos _).le] at h1
  have h4 := (ENNReal.ofReal_le_ofReal_iff (abs_nonneg C)).1 (h1.trans (ENNReal.ofReal_le_ofReal (le_abs_self C)))
  rw [← le_div_iff₀ (Real.exp_pos _), div_eq_mul_inv, ← Real.exp_neg] at h4
  exact h4.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left h3 hc.le))) (abs_nonneg C))

/-- Decay from the origin gives decay from every site. -/
private theorem pairMoment_le {X : Type*} [AddCommGroup X] {n : X → ℝ} (hn : ∀ x y, n (x + y) ≤ n x + n y) {μ : Measure (X → ℝ)} {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C)
    (hinv : ∀ x y, pairMoment μ x y = twoPoint μ (y - x)) (h : ∀ y, twoPoint μ y ≤ C * Real.exp (-(c * n y))) (x z : X) :
    pairMoment μ x z ≤ C * Real.exp (c * n z) * Real.exp (-(c * n x)) := by
  rw [pairMoment_comm, hinv, mul_assoc, ← Real.exp_add]
  refine (h _).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC)
  have h1 := mul_le_mul_of_nonneg_left (hn z (x - z)) hc.le
  rw [add_sub_cancel, mul_add] at h1
  linarith

/-- **Exponential decay of the two-point function** on `ℤ³` and on large tori, with constants that depend only on the bounds of `R` and `χ_R`. -/
theorem exists_pairMoment_decay (R₁ Cchi : ℝ) : ∃ c > (0 : ℝ), ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ,
    ∀ ε ∈ Set.Icc (0 : ℝ) (1 / 5), ∀ (g : ℝ≥0∞) (lam : ℝ) (R : ℝ≥0∞), IsFerroParam g (-lam) → 0 < R → R < ⊤ → R.toReal ≤ R₁ →
      chiTop ε g lam R ≤ ENNReal.ofReal Cchi →
      (∀ x z : Site, pairMoment (cutLawTop ε g lam R 0) x z ≤ C * Real.exp (c * siteNorm z) * Real.exp (-(c * siteNorm x))) ∧
      ∀ (N : ℕ) [NeZero N], N₀ ≤ N → ∀ x z : TorusSite N,
        pairMoment (torusCutLawTop N ε g lam R 0) x z ≤ C * Real.exp (c * torusNorm z) * Real.exp (-(c * torusNorm x)) := by
  obtain ⟨c, hc, C, H⟩ := finiteSetTestDecay R₁ Cchi 1 le_rfl
  refine ⟨c, hc, |C|, abs_nonneg C, ⌈C⌉₊, fun ε hε g lam R hgb hR hRt hR₁ hχ => ?_⟩
  have hR' : 0 < R.toReal := ENNReal.toReal_pos hR.ne' hRt.ne
  have hJ := Sources.isInteractionKernel_cut hε lam hR
  have e1 := cutLawTop_ofReal ε g lam hR' 0
  have e2 := chiTop_ofReal ε g lam hR'
  rw [ENNReal.ofReal_toReal hRt.ne] at e1 e2
  obtain ⟨-, h1, h2⟩ := H ε hε g lam R.toReal hgb hR' hR₁ (e2 ▸ hχ)
  rw [← e1] at h1
  refine ⟨pairMoment_le Sources.siteNorm_add_le hc (abs_nonneg C) (Sources.pairMoment_freeState_eq hgb hJ) fun y => ?_, fun N _ hN => ?_⟩
  · exact twoPoint_le (spinFlip.2 g (-lam) _ hgb hJ) hc h1 y
  · have e3 : torusCutLawTop N ε g lam R 0 = torusCutLaw N ε g lam R.toReal 0 := by simp only [torusCutLawTop, torusCutKernelTop, hRt.ne, ite_false]
    have h3 := h2 N (Nat.ceil_le.1 hN)
    rw [← e3] at h3
    refine pairMoment_le FiniteSet.torusNorm_add_le hc (abs_nonneg C) FiniteSet.torus_pairMoment_eq fun y => twoPoint_le ?_ hc h3 y
    have h4 := Sources.ferroLaw_map_neg hgb.1 (-lam) (torusCutInteraction N ε lam R) 0
    rwa [neg_zero] at h4

/-- An exponential weight is summable against every power. -/
theorem summable_exp_mul_pow {c : ℝ} (hc : 0 < c) (p : ℕ) : Summable fun x : Site => Real.exp (-(c * siteNorm x)) * (1 + siteNorm x) ^ p := by
  have hd : 0 < c / 2 := half_pos hc
  have h1 : Summable fun x : Site => Real.exp (-(c / 2 * siteNorm x)) :=
    (ENNReal.summable_toReal (FiniteSet.tsum_exp_siteNorm_lt_top hd).ne).congr fun x => ENNReal.toReal_ofReal (Real.exp_pos _).le
  refine Summable.of_nonneg_of_le (fun x => ?_) (fun x => ?_) (h1.mul_left (p.factorial * Real.exp (c / 2) / (c / 2) ^ p))
  · have := FiniteSet.siteNorm_nonneg x
    positivity
  · have h0 := FiniteSet.siteNorm_nonneg x
    have h2 := Real.pow_div_factorial_le_exp (c / 2 * (1 + siteNorm x)) (by positivity) p
    rw [div_le_iff₀ (by positivity), mul_pow] at h2
    have h3 : (1 + siteNorm x) ^ p ≤ p.factorial * Real.exp (c / 2) / (c / 2) ^ p * Real.exp (c / 2 * siteNorm x) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm]
      refine h2.trans_eq ?_
      rw [mul_add, mul_one, Real.exp_add]
      ring
    refine (mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le).trans_eq ?_
    rw [mul_left_comm, ← Real.exp_add]
    ring_nf

end Phi44Eps.Proofs.SourceLimit
