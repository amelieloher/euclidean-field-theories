module

public import Phi44Eps.Statements.S7.WeakStatements
import Phi44Eps.Proofs.S7.Series.Kernel
import Phi44Eps.Proofs.S7.Start.Remainders
import Phi44Eps.Proofs.S7.Start.Uniform

/-!
# A fixed length

Paper `paper/phi44eps.tex`, Lemma 7.5 (`l.flow.start`, line 1920). The proof is that of the paper: the bonds of a finite box are switched on (`BondFlow.lean`), the cumulants are bounded in a weighted norm by Grönwall's inequality
(`Size.lean`), their leading terms solve the same equations up to higher order (`Leading.lean`, `Expansion.lean`), and the box grows to `ℤ³` (`Volume.lean`, `Lattice.lean`).

* `fixedLengthBounds`: the target.
-/

public section

open Finset MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs

namespace FixedLength

variable {n : ℕ} {ε : ℝ} {g : ℝ≥0∞} {lam R c C : ℝ}

/-- The two remainders in the weighted norm. -/
private theorem remainder_bounds (hp : IsFlowParam ε g lam) (hR : 1 ≤ R) (hχ : cutSusceptibility ε g lam R < ⊤) (hc : 0 ≤ c) (hC : 1 ≤ C)
    (h : UniformBounds n c C ε g lam R) :
    SumBound c (quarticRemainder ε g lam R : (Fin 4 → Site) → ℝ) ((R * C ^ 5 + 6 * C ^ 5 * (R * C ^ 5)) * (min g 1).toReal ^ 2) ∧
    SumBound c (sexticRemainder ε g lam R) ((R ^ 2 * C ^ 7 + 360 * C ^ 7 * (R * C ^ 5) * (R + C)) * (min g 1).toReal ^ 3) ∧
    shapeMass (quarticRemainder ε g lam R : (Fin 4 → Site) → ℝ) = 0 := by
  have hR0 : 0 < R := one_pos.trans_le hR
  have hC0 : 0 < C := one_pos.trans_le hC
  have hK := FlowSeries.isInteractionKernel_cutKernel (ε := ε) ⟨hp.1, by linarith [hp.2.1]⟩ lam hR0
  have hχ0 : 0 < cutChi ε g lam R := (inv_pos.2 hC0).trans_le h.chi_ge
  have hS := (h.star.mass hc hC0.le).1
  have hmul := h.quartic
  have hu := h.coupling_le
  have hl := h.coupling_ge
  have h6 := h.sextic
  have hm : min g 1 ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  set γ := (min g 1).toReal
  have hγ : 0 ≤ γ := ENNReal.toReal_nonneg
  have hg0 : 0 ≤ runningCoupling ε g lam R := le_trans (by positivity) hl
  have hV : Summable fun x : PinnedFamily Site 4 => signedCumulant (cutLaw ε g lam R 0) x.1 := by
    refine ((hmul.mass hc (by positivity)).1.add (hS.mul_left (6 * γ))).congr fun x => ?_
    ring
  have hδ := coupling_sub hp hR0 hχ hχ0 hc (by positivity) hV hS hmul
  have hinv : (cutChi ε g lam R)⁻¹ ≤ C := inv_le_of_inv_le₀ hC0 h.chi_ge
  have h4i : (cutChi ε g lam R ^ 4)⁻¹ ≤ C ^ 4 := by rw [← inv_pow]; exact pow_le_pow_left₀ (inv_pos.2 hχ0).le hinv 4
  have h6i : (cutChi ε g lam R ^ 6)⁻¹ ≤ C ^ 6 := by rw [← inv_pow]; exact pow_le_pow_left₀ (inv_pos.2 hχ0).le hinv 6
  have h4p : 0 < (cutChi ε g lam R ^ 4)⁻¹ := by positivity
  have h6p : 0 < (cutChi ε g lam R ^ 6)⁻¹ := by positivity
  have hrp : 0 < R ^ ε := Real.rpow_pos_of_pos hR0 _
  have hr : R ^ ε ≤ R := (Real.rpow_le_rpow_of_exponent_le hR (by linarith [hp.2.1])).trans_eq (Real.rpow_one R)
  have hsp : 0 < R ^ (-alphaExp ε) := Real.rpow_pos_of_pos hR0 _
  have hs : R ^ (-alphaExp ε) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hR (by unfold alphaExp; linarith [hp.1])
  have e4 (x : PinnedFamily Site 4) := quarticRemainder_eq (ε := ε) (g := g) (lam := lam) (R := R) (γ := γ) x.1
  have e6 (x : PinnedFamily Site 6) := sexticRemainder_eq (γ := γ) hp hK hR0 hχ0 x.1
  set i4 := (cutChi ε g lam R ^ 4)⁻¹
  set i6 := (cutChi ε g lam R ^ 6)⁻¹
  set r := R ^ ε
  set s := R ^ (-alphaExp ε)
  have h1 : r * i4 ≤ R * C ^ 4 := mul_le_mul hr h4i h4p.le hR0.le
  have hδ' : |γ * r - runningCoupling ε g lam R| ≤ R * C ^ 5 * γ ^ 2 := by
    refine hδ.trans ((mul_le_mul_of_nonneg_right h1 (by positivity)).trans_eq ?_)
    ring
  have hsum : |γ * r + runningCoupling ε g lam R| ≤ (R + C) * γ := by
    rw [abs_of_nonneg (by positivity)]
    have h2 := mul_le_mul_of_nonneg_left hr hγ
    linarith
  refine ⟨?_, ?_, quarticRemainder_mass hp hR0 hχ hχ0 hV hS⟩
  · refine (((hmul.const_mul (r * i4)).add (h.star.const_mul (6 * i4 * (γ * r - runningCoupling ε g lam R))) (by positivity) (by positivity)).mono le_rfl ?_).congr e4
    rw [abs_of_pos (by positivity : 0 < r * i4), abs_mul, abs_of_pos (by positivity : 0 < 6 * i4)]
    calc _ ≤ R * C ^ 4 * (C * γ ^ 2) + 6 * C ^ 4 * (R * C ^ 5 * γ ^ 2) * C := by gcongr
      _ = _ := by ring
  · have hp6 := SumBound.sum tripleSplits (fun B _ => h.pair B) fun _ _ => hC0.le
    rw [sum_const, card_tripleSplits, nsmul_eq_mul] at hp6
    refine (((h6.const_mul (s * r ^ 2 * i6)).add (hp6.const_mul (36 * s * i6 * ((γ * r - runningCoupling ε g lam R) * (γ * r + runningCoupling ε g lam R))))
      (by positivity) (by positivity)).mono le_rfl ?_).congr e6
    rw [abs_of_pos (by positivity : 0 < s * r ^ 2 * i6), abs_mul, abs_of_pos (by positivity : 0 < 36 * s * i6), abs_mul]
    calc _ ≤ 1 * R ^ 2 * C ^ 6 * (C * γ ^ 3) + 36 * 1 * C ^ 6 * ((R * C ^ 5 * γ ^ 2) * ((R + C) * γ)) * (((10 : ℕ) : ℝ) * C) := by gcongr
      _ = _ := by push_cast; ring

end FixedLength

open FixedLength

/-- **Lemma 7.5, A fixed length** (`Phi44Eps.FixedLengthBounds.Stmt`, line 1920). -/
theorem fixedLengthBounds : Phi44Eps.FixedLengthBounds.Stmt := by
  intro R hR n hn
  obtain ⟨c, hc, C, hC, H⟩ := exists_uniform hR n hn
  have hR0 : 0 < R := one_pos.trans_le hR
  have hC0 : 0 < C := one_pos.trans_le hC
  let K₄ := R * C ^ 5 + 6 * C ^ 5 * (R * C ^ 5)
  let K₆ := R ^ 2 * C ^ 7 + 360 * C ^ 7 * (R * C ^ 5) * (R + C)
  have hK₄ : 0 ≤ K₄ := by positivity
  have hK₆ : 0 ≤ K₆ := by positivity
  have hL : 0 ≤ ((4 : ℕ) : ℝ) / (R * c) * K₄ := by positivity
  refine ⟨min c C⁻¹, lt_min hc (inv_pos.2 hC0), C + ((4 : ℕ) : ℝ) / (R * c) * K₄ + K₆, fun ε g lam hp hχ hy => ?_⟩
  have h := H ε g lam hp hχ hy
  obtain ⟨h4, h6, h0⟩ := remainder_bounds hp hR hχ hc.le hC h
  have hγ : 0 ≤ (min g 1).toReal := ENNReal.toReal_nonneg
  refine ⟨(mul_le_mul_of_nonneg_right (min_le_right _ _) hγ).trans h.coupling_ge, h.coupling_le.trans (mul_le_mul_of_nonneg_right (by linarith) hγ), ?_, ?_, ?_⟩
  · refine le_trans (ENNReal.tsum_le_tsum fun x => ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le))
      (h.size.mono (min_le_left _ _) (mul_le_mul_of_nonneg_right (by linarith) (by positivity)))
  · refine (h4.lipNorm_le hc (by positivity) hR0 h0).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · exact (h6.blNorm_le hc.le (by positivity) R).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by linarith) (by positivity)))

end Phi44Eps.Proofs
