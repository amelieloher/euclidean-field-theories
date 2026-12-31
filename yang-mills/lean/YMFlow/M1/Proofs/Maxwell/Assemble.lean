module

public import YMFlow.M1.Proofs.Maxwell.Tail
public import YMFlow.Lib.Gaussian.Gaussian01
public import YMFlow.Lib.Gaussian.Gaussian07
public import YMFlow.Lib.Laplace.Laplace01

/-!
# The box integral of `I_m e_R` (helper of Maxwell)

`I_m = χ I + T + Φ` on `ℝ⁴` (`Ĝ = Ĝ^r + Ĝ^s`), `∫_{[-π,π]⁴} χ I e_R = ∫_{ℝ⁴} I e_R - ∫_{ℝ⁴} (1-χ) I e_R`,
and the four estimates (Gaussian model, tail, `T`, `Φ`) give
`|∫_{[-π,π]⁴} I_m e_R - 16π²/R⁴| ≤ C R⁻⁵` with `C` independent of `m`.
-/

@[expose] public section

noncomputable section

open Set Metric Filter Topology MeasureTheory

namespace YMFlow.M1.Maxwell

open YMFlow

/-- `I_m(k) = a₁ Ĝ₀₀ + a₀ Ĝ₁₁` on `ℝ⁴`. -/
def Gk (b r m : ℕ) (k : Dir → ℝ) : ℂ := Gz b r m (hsqc (k 0)) (hsqc (k 1)) (realK k)

theorem Gk_split {b : ℕ} (r m : ℕ) (hb : 1 ≤ b) (ρ : ℝ) (k : Dir → ℝ) :
    Gk b r m k = (chiK ρ k : ℂ) * (Lib.Gaussian.Imod k : ℂ) + Tk b r m ρ k + Pk b r m ρ k := by
  unfold Gk Tk Pk
  rw [Gz_eq b r m hb, Mz_realK]
  push_cast
  ring

theorem integrableOn_chiImod (ρ R : ℝ) :
    IntegrableOn (fun k => (chiK ρ k : ℂ) * (Lib.Gaussian.Imod k : ℂ) * Lib.Gaussian.wave R (k 3)) kbox := by
  have h : (fun k => (chiK ρ k : ℂ) * (Lib.Gaussian.Imod k : ℂ) * Lib.Gaussian.wave R (k 3)) =
      fun k => (Lib.Gaussian.Imod k : ℂ) * Lib.Gaussian.wave R (k 3) - Lk ρ k * Lib.Gaussian.wave R (k 3) := by
    funext k
    unfold Lk
    push_cast
    ring
  rw [h]
  exact ((integrable_Imod_wave R).sub (integrable_Lk R)).integrableOn

/-- The constant of the bound on the box integral. -/
def Ctot (CA CE Cb ρ2 w0 wa Bχ : ℝ) : ℝ :=
  128 * Real.pi ^ 2 +
    KL (ρ2 / 2) Bχ * (∫ y : Fin 3 → ℝ, ∏ j, gau (y j)) * (∫ x, gau x) +
    KT Cb (ρ2 / 2) Bχ * (∫ y in Lib.Laplace.box3, ∏ j, |y j| ^ (-(3 / 4) : ℝ)) *
      (∫ x in (-Real.pi)..Real.pi, |x| ^ (-(3 / 4) : ℝ)) +
    KP CA CE Cb (ρ2 / 2) ρ2 w0 wa Bχ * (2 * Real.pi) * volume.real Lib.Laplace.box3

private lemma integrableOn_Pk {b r m : ℕ} (hb : 1 ≤ b) {ρ R : ℝ}
    (hG : IntegrableOn (fun k => Gk b r m k * Lib.Gaussian.wave R (k 3)) kbox)
    (hT : IntegrableOn (fun k => Tk b r m ρ k * Lib.Gaussian.wave R (k 3)) kbox) :
    IntegrableOn (fun k => Pk b r m ρ k * Lib.Gaussian.wave R (k 3)) kbox := by
  have h : (fun k => Pk b r m ρ k * Lib.Gaussian.wave R (k 3)) = fun k => Gk b r m k * Lib.Gaussian.wave R (k 3) -
      (chiK ρ k : ℂ) * (Lib.Gaussian.Imod k : ℂ) * Lib.Gaussian.wave R (k 3) - Tk b r m ρ k * Lib.Gaussian.wave R (k 3) := by
    funext k
    rw [Gk_split r m hb ρ k]
    ring
  rw [h]
  exact (hG.sub (integrableOn_chiImod ρ R)).sub hT

private lemma split_integral {b r m : ℕ} (hb : 1 ≤ b) {ρ R : ℝ} (hρ : 0 < ρ)
    (hρπ : ρ ≤ Real.pi) (hG : IntegrableOn (fun k => Gk b r m k * Lib.Gaussian.wave R (k 3)) kbox)
    (hT : IntegrableOn (fun k => Tk b r m ρ k * Lib.Gaussian.wave R (k 3)) kbox) :
    ∫ k in kbox, Gk b r m k * Lib.Gaussian.wave R (k 3) =
      ((∫ k, (Lib.Gaussian.Imod k : ℂ) * Lib.Gaussian.wave R (k 3)) - ∫ k, Lk ρ k * Lib.Gaussian.wave R (k 3)) +
        (∫ k in kbox, Tk b r m ρ k * Lib.Gaussian.wave R (k 3)) + ∫ k in kbox, Pk b r m ρ k * Lib.Gaussian.wave R (k 3) := by
  have hCT : IntegrableOn (fun k => (chiK ρ k : ℂ) * (Lib.Gaussian.Imod k : ℂ) * Lib.Gaussian.wave R (k 3) +
      Tk b r m ρ k * Lib.Gaussian.wave R (k 3)) kbox := (integrableOn_chiImod ρ R).add hT
  rw [← integral_box_chi hρ hρπ R, ← integral_add (integrableOn_chiImod ρ R) hT,
    ← integral_add hCT (integrableOn_Pk hb hG hT)]
  congr 1
  funext k
  rw [Gk_split r m hb ρ k]
  ring

/-- **The box integral**: `|∫_{[-π,π]⁴} I_m e_R - 16π²/R⁴| ≤ C R⁻⁵`. -/
theorem box_main {b r m : ℕ} {w0 CA ρ2 wa CE Cb : ℝ} (HP : HypP b r m w0 CA ρ2 wa CE)
    (H3 : Hyp3 b r m Cb ρ2) (hM : Facts.Gauss.ModelIntegralStmt) {Bχ : ℝ}
    (hB : ∀ i ≤ 5, ∀ t, ‖iteratedDeriv i chi1 t‖ ≤ Bχ) (R : ℤ) (hR : 1 ≤ R)
    (hG : IntegrableOn (fun k => Gk b r m k * Lib.Gaussian.wave (-(R : ℝ)) (k 3)) kbox) :
    ‖(∫ k in kbox, Gk b r m k * Lib.Gaussian.wave (-(R : ℝ)) (k 3)) -
        ((16 * Real.pi ^ 2 / (R : ℝ) ^ 4 : ℝ) : ℂ)‖ ≤
      Ctot CA CE Cb ρ2 w0 wa Bχ / (R : ℝ) ^ 5 := by
  have hρ2 := H3.2.1
  have hρ21 := H3.2.2.1
  have hρ : 0 < ρ2 / 2 := by positivity
  have hρlt : ρ2 / 2 < ρ2 := by linarith
  have hρ1 : ρ2 / 2 ≤ 1 := by linarith
  have hρπ : ρ2 / 2 ≤ Real.pi := by linarith [Real.two_le_pi]
  have hR0 : R ≠ 0 := by omega
  have hRr : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hRabs : |(R : ℝ)| = R := abs_of_pos (by linarith)
  have hT := integrableOn_Tk H3 hρ hρlt (-(R : ℝ))
  rw [split_integral HP.hb hρ hρπ hG hT]
  have e0 := gauss_model hM (R : ℝ) (by positivity)
  have e1 := line_L hρ hρ1 hB R hR0
  have e2 := box_T H3 hρ hρlt hB R hR0
  have e3 := box_P HP H3 hρ hρlt hB R hR0 (integrableOn_Pk HP.hb hG hT)
  rw [hRabs] at e1 e2 e3
  set I := ∫ k, (Lib.Gaussian.Imod k : ℂ) * Lib.Gaussian.wave (-(R : ℝ)) (k 3)
  set L := ∫ k, Lk (ρ2 / 2) k * Lib.Gaussian.wave (-(R : ℝ)) (k 3)
  set T := ∫ k in kbox, Tk b r m (ρ2 / 2) k * Lib.Gaussian.wave (-(R : ℝ)) (k 3)
  set P := ∫ k in kbox, Pk b r m (ρ2 / 2) k * Lib.Gaussian.wave (-(R : ℝ)) (k 3)
  set M := ((16 * Real.pi ^ 2 / (R : ℝ) ^ 4 : ℝ) : ℂ)
  have hsplit : I - L + T + P - M = (I - M) - L + T + P := by ring
  rw [hsplit]
  have h6 : 128 * Real.pi ^ 2 / (R : ℝ) ^ 6 ≤ 128 * Real.pi ^ 2 / (R : ℝ) ^ 5 :=
    div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_right₀ hRr (by norm_num))
  have hC : Ctot CA CE Cb ρ2 w0 wa Bχ / (R : ℝ) ^ 5 = 128 * Real.pi ^ 2 / (R : ℝ) ^ 5 +
      ((R : ℝ) ^ 5)⁻¹ * (KL (ρ2 / 2) Bχ * (∫ y : Fin 3 → ℝ, ∏ j, gau (y j)) * ∫ x, gau x) +
      ((R : ℝ) ^ 5)⁻¹ * (KT Cb (ρ2 / 2) Bχ * (∫ y in Lib.Laplace.box3, ∏ j, |y j| ^ (-(3 / 4) : ℝ)) *
        ∫ x in (-Real.pi)..Real.pi, |x| ^ (-(3 / 4) : ℝ)) +
      ((R : ℝ) ^ 5)⁻¹ * (KP CA CE Cb (ρ2 / 2) ρ2 w0 wa Bχ * (2 * Real.pi) * volume.real Lib.Laplace.box3) := by
    unfold Ctot
    ring
  rw [hC]
  have n1 := norm_add_le (I - M - L + T) P
  have n2 := norm_add_le (I - M - L) T
  have n3 := norm_sub_le (I - M) L
  linarith

end YMFlow.M1.Maxwell
