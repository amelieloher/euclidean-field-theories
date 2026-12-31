module

public import Phi44Eps.Proofs.S10.Compare.Near
public import Phi44Eps.Statements.S10.Comparison
import Phi44Eps.Proofs.Foundations.Kernels.Heat
public import Phi44Eps.Proofs.S10.LateLaw.Late
import Phi44Eps.Proofs.S5.KernelBounds.TimeIntegral
import Phi44Eps.Proofs.S7.Bounds.KernelMoments
import Phi44Eps.Proofs.S7.Bounds.Numbers
import Phi44Eps.Proofs.S7.Bounds.PairMoments
import Phi44Eps.Proofs.S7.Bounds.Profile
import Phi44Eps.Proofs.S7.Bounds.Proof
import Phi44Eps.Proofs.S7.Bounds.Quartic

/-!
# Weak laws at late lengths

Paper `paper/phi44eps.tex`, lines 3432–3446. A law with the coupling `g` that is weak on `[R_*,R]` with `R ≥ ε⁻² R_g'` is a `LateIndex`, with one constant for all these laws.
-/

public section

open Filter
open scoped ENNReal

namespace Phi44Eps.Proofs.Compare

open LateFixed NormFlow Present

private theorem kernel_sum : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ R : ℝ, 1 ≤ R → siteSum R (smoothingKernel R) ≤ C := by
  obtain ⟨C, hC, h⟩ := exists_kernel_moment 400
  refine ⟨ENNReal.ofReal (3 ^ 400) * (1 + ENNReal.ofReal C), by finiteness, fun R hR => ?_⟩
  have hR0 : 0 < R := one_pos.trans_le hR
  have hK (x : Site) : 0 ≤ smoothingKernel R x := Kernels.heatKernel_nonneg (sq_nonneg R) x
  have h1 := Present.hasSum_kernel R
  have hw (y : Site) : siteWeight R y ≤ ENNReal.ofReal (3 ^ 400) * (1 + ENNReal.ofReal (R⁻¹ ^ 400) * ENNReal.ofReal (siteNorm y ^ 400)) := by
    have h2 := three_add_pow_le 400 zero_le_one (norm_nonneg (scaledSite R y)) le_rfl
    rw [add_zero, zero_pow (by norm_num), add_zero] at h2
    rw [siteWeight]
    refine (ENNReal.ofReal_le_ofReal h2).trans_eq ?_
    rw [one_pow, ENNReal.ofReal_mul (pow_nonneg (by norm_num) _), ENNReal.ofReal_add zero_le_one (pow_nonneg (norm_nonneg _) _), ENNReal.ofReal_one, norm_scaled hR0, mul_pow,
      ENNReal.ofReal_mul (pow_nonneg (inv_nonneg.2 hR0.le) _)]
  have h2 (y : Site) : ENNReal.ofReal |smoothingKernel R y| * siteWeight R y ≤
      ENNReal.ofReal (3 ^ 400) * (ENNReal.ofReal (smoothingKernel R y) + ENNReal.ofReal (R⁻¹ ^ 400) * (ENNReal.ofReal (smoothingKernel R y) * ENNReal.ofReal (siteNorm y ^ 400))) := by
    rw [abs_of_nonneg (hK y)]
    exact (mul_le_mul' le_rfl (hw y)).trans_eq (by ring)
  refine (ENNReal.tsum_le_tsum h2).trans ?_
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_add, ENNReal.tsum_mul_left]
  refine mul_le_mul' le_rfl (add_le_add ?_ ?_)
  · rw [← ENNReal.ofReal_tsum_of_nonneg hK h1.summable, h1.tsum_eq, ENNReal.ofReal_one]
  · refine (mul_le_mul' le_rfl (h R hR)).trans_eq ?_
    rw [← ENNReal.ofReal_mul (pow_nonneg (inv_nonneg.2 hR0.le) _), mul_left_comm, ← mul_pow, inv_mul_cancel₀ hR0.ne', one_pow, mul_one]

private theorem scale_bound : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 / 10 → ‖(cutMass ε 1)⁻¹‖ₑ ≤ C := by
  obtain ⟨m, hm, M, hM, h⟩ := KernelBounds.exists_Gamma_bounds
  refine ⟨ENNReal.ofReal M, ENNReal.ofReal_ne_top, fun ε h0 h1 => ?_⟩
  obtain ⟨h2, h3⟩ := h (1 - alphaExp ε / 2) (by constructor <;> unfold alphaExp <;> linarith only [h0, h1])
  rw [cutMass, Real.one_rpow, one_div, inv_inv, Real.enorm_of_nonneg (hm.le.trans h2)]
  exact ENNReal.ofReal_le_ofReal h3

/-- **Weak laws at late lengths.** -/
theorem exists_lateIndex : ∀ᶠ Cw : ℝ in atTop, ForStaticConstants Cw fun K => 1 ≤ K.Rstar ∧ ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∃ εstar > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ε < εstar →
    ∀ (g : ℝ≥0∞) (lam : ℝ), IsFerroParam g (-lam) → ∀ R : ℝ, WeakOn K ε g lam (Set.Icc K.Rstar R) → ε ^ (-2 : ℝ) * earlyLateLength K.Rstar ε g ≤ R →
      LateBounds 0 C.toReal ε g lam R ∧ ∃ j : LateIndex C, j.ε = ε ∧ j.g = g ∧ j.lam = lam ∧ j.R = R := by
  obtain ⟨θ, hθ0, hθ1, hθ2, -⟩ := boundsByCoupling
  have hθ : SmallLoops θ := ⟨hθ1, hθ2⟩
  obtain ⟨A₁, hA₁, hkernel⟩ := kernel_sum
  obtain ⟨A₂, hA₂, hscale⟩ := scale_bound
  filter_upwards [exists_lateBounds] with Cw h1
  refine (h1.and (forStaticConstants_bounds Cw (δ₀ := 1 / 10) (by norm_num) (G := fun _ => θ) (fun _ _ => hθ0) fun _ _ => 1)).mono
    fun K _ ⟨⟨c, hc, D, hD, ε₁, hε₁, H1⟩, ⟨hδ0, hδ⟩, ⟨hgw0, hgw⟩, hK⟩ => ⟨hK, ?_⟩
  obtain ⟨S, hS, hsize⟩ := exists_sizes hθ hK
  set A : ℝ≥0∞ := A₁ + A₂ + S + ENNReal.ofReal D with hA
  have hAt : A ≠ ⊤ := by finiteness
  have a1 : A₁ ≤ A := by simp only [hA, add_assoc]; exact le_self_add
  have a2 : A₂ ≤ A := by simp only [hA, add_assoc]; exact le_self_add.trans (le_add_of_nonneg_left zero_le)
  have a3 : S ≤ A := by simp only [hA, add_assoc]; exact (le_self_add.trans (le_add_of_nonneg_left zero_le)).trans (le_add_of_nonneg_left zero_le)
  have a4 : ENNReal.ofReal D ≤ A := le_add_of_nonneg_left zero_le
  have a5 : D ≤ A.toReal := (ENNReal.ofReal_le_iff_le_toReal hAt).1 a4
  refine ⟨A, hAt, min ε₁ (1 / 10), by positivity, fun ε h0 hε g lam hf R hw hR => ?_⟩
  obtain ⟨e1, e2⟩ := lt_min_iff.1 hε
  obtain ⟨-, H⟩ := H1 ε h0 e1 g lam hf R hw hR
  have hRR : R ∈ Set.Icc K.Rstar R := by
    refine ⟨?_, le_rfl⟩
    have h2 : 1 ≤ ε ^ (-2 : ℝ) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos h0 (by linarith) (by norm_num)
    have h3 : K.Rstar ≤ earlyLateLength K.Rstar ε g := by
      refine le_mul_of_one_le_right (zero_le_one.trans hK) (Real.one_le_exp (mul_nonneg (by positivity) (add_nonneg (Real.log_nonneg ?_) Real.posLog_nonneg)))
      rw [le_div_iff₀ h0]
      linarith
    exact h3.trans ((le_mul_of_one_le_left (zero_le_one.trans (hK.trans h3)) h2).trans hR)
  have hh : InRange θ K.Rstar ε g lam R := ⟨H.param, fun r hr => ⟨(hw r hr).chi_lt_top, (hw r hr).mass.trans hδ⟩, fun r hr => (hw r hr).coupling.trans hgw⟩
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, -, -⟩ := hh.at hθ hK hRR
  have hs := hsize hh R hRR
  have up {k : ℕ} {x : ℝ≥0∞} (hx : x ≤ ENNReal.ofReal (D * ε ^ k)) : x ≤ A * ENNReal.ofReal ε ^ k := by
    rw [ENNReal.ofReal_mul hD, ENNReal.ofReal_pow h0.le] at hx
    exact hx.trans (mul_le_mul' a4 le_rfl)
  have mono {x : ℝ} (hx : x ≤ D * ε) : x ≤ A.toReal * ε := hx.trans (mul_le_mul_of_nonneg_right a5 h0.le)
  refine ⟨⟨H.one_le, H.param, H.finite, H.mass, by rw [zero_mul]; exact b5.le, mono H.coupling_le, H.profile.trans (ENNReal.ofReal_le_ofReal a5),
    fun n hn => (H.shape n hn).trans (ENNReal.ofReal_le_ofReal ?_), H.quartic.trans (ENNReal.ofReal_le_ofReal ?_), H.sextic.trans (ENNReal.ofReal_le_ofReal ?_),
    fun l hl => (H.jet_low l hl).trans (ENNReal.ofReal_le_ofReal a5), fun l hl => (H.jet_high l hl).trans (ENNReal.ofReal_le_ofReal ?_)⟩, ?_⟩
  · exact mul_le_mul_of_nonneg_right a5 (by positivity)
  · exact mul_le_mul_of_nonneg_right a5 (by positivity)
  · exact mul_le_mul_of_nonneg_right a5 (by positivity)
  · exact mul_le_mul_of_nonneg_right a5 (by positivity)
  · refine ⟨⟨ε, g, lam, R, H.param, b1, b2, ?_, b3, b8, ?_, up H.quartic, (hscale ε h0.le e2.le).trans a2, (hkernel R b1).trans a1⟩, rfl, rfl, rfl, rfl⟩
    · exact ⟨hs.profile.trans a3, hs.jump.trans a3, hs.defect.trans (mul_le_mul' a3 le_rfl), fun n h1 h2 => (hs.shape n h1 h2).trans (mul_le_mul' a3 le_rfl),
        hs.quartic.trans (mul_le_mul' a3 le_rfl), hs.sextic.trans (mul_le_mul' a3 le_rfl), hs.forcing.trans (mul_le_mul' a3 le_rfl)⟩
    · have := up (k := 1) (x := ENNReal.ofReal (runningCoupling ε g lam R)) (ENNReal.ofReal_le_ofReal (by rw [pow_one]; exact H.coupling_le))
      rwa [pow_one] at this

end Phi44Eps.Proofs.Compare
