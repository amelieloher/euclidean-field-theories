module

public import YMFlow.M3.Proofs.Annulus.VarComm
public import YMFlow.M3.Proofs.Annulus.Bump
public import YMFlow.Lib.Misc.PE1

/-!
# l.annulus, helper: the growth of the varied lines

`n3([t]𝒢̇(y)) ≤ K_G(1 + |y|)²`, `n3([t]𝒢^χ) ≤ K(1 + R)²` (l.insert), hence `LineGrowth` of the varied lines with
`a = 2`.
-/

@[expose] public section

noncomputable section

open Finset
open scoped ContDiff

namespace YMFlow.M3.Proofs.Annulus

variable {N : ℕ} {χ : ℝ → ℝ}

/-- A bound of the entries of `ad_X` and `ad_X²`. -/
def KG (X : Lie N) : ℝ := ∑ γ, ∑ ρ, (|adMat X γ ρ| + |(adMat X * adMat X) γ ρ|)

lemma KG_nonneg (X : Lie N) : 0 ≤ KG X := sum_nonneg fun _ _ => sum_nonneg fun _ _ => by positivity

lemma le_KG (X : Lie N) (γ ρ : LieIdx N) : |adMat X γ ρ| + |(adMat X * adMat X) γ ρ| ≤ KG X :=
  (single_le_sum (f := fun ρ => |adMat X γ ρ| + |(adMat X * adMat X) γ ρ|) (fun _ _ => by positivity)
    (mem_univ ρ)).trans (single_le_sum (f := fun γ => ∑ ρ, (|adMat X γ ρ| + |(adMat X * adMat X) γ ρ|))
      (fun _ _ => sum_nonneg fun _ _ => by positivity) (mem_univ γ))

lemma abs_Omega_le (i j : Dir) : |OmegaM i j| ≤ 1 ∧ |(OmegaM * OmegaM) i j| ≤ 1 := by
  fin_cases i <;> fin_cases j <;> simp [OmegaM, Matrix.mul_apply]

lemma n3_tT_pow (m : ℕ) (hm : 1 ≤ m) (hm2 : m ≤ 2) (a : ℝ) : Lib.Ward.n3 (Lib.Ward.tT (fun t => t ^ m * a)) = |a| := by
  unfold Lib.Ward.n3
  simp only [Lib.Ward.tT_pow_mul]
  interval_cases m <;> simp

/-- **The growth of `𝒢̇`.** -/
lemma n3_Gdot (X : Lie N) (i j : Dir) (y : Dir → ℝ) (γ ρ : LieIdx N) :
    Lib.Ward.n3 (Lib.Ward.tT (fun t => Gdot X t i j y γ ρ)) ≤ KG X * (1 + enorm4 y) ^ 2 := by
  set c := (if i = j then qfrak y / 48 else 0) - esq y / 4 * (OmegaM * OmegaM) i j
  set A := 1 / (4 * Real.pi ^ 2) * (OmegaM i j * adMat X γ ρ)
  set B := 1 / (4 * Real.pi ^ 2) * (c * (adMat X * adMat X) γ ρ)
  have e : (fun t => Gdot X t i j y γ ρ) = fun t => t ^ 1 * A + t ^ 2 * B := by
    funext t
    simp only [Gdot, zz]
    simp only [zfrak, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, A, B, c]
    ring
  rw [e, Lib.Ward.tT_add (by fun_prop) (by fun_prop)]
  refine (Lib.Ward.n3_add_le _ _).trans ?_
  rw [n3_tT_pow 1 le_rfl (by norm_num), n3_tT_pow 2 (by norm_num) le_rfl]
  have hpi : 1 / (4 * Real.pi ^ 2) ≤ 1 := by
    rw [div_le_one (by positivity)]; nlinarith [Real.pi_gt_three]
  have hpi0 : 0 ≤ 1 / (4 * Real.pi ^ 2) := by positivity
  obtain ⟨h1, h2⟩ := abs_Omega_le i j
  have hq := YMFlow.Lib.Misc.gs_qfrak_le y
  have hE := YMFlow.Lib.Misc.esq_nonneg y
  have hc : |c| ≤ esq y := by
    have : |(if i = j then qfrak y / 48 else 0)| ≤ esq y / 48 := by
      split_ifs
      · rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 48)]; linarith
      · simp; positivity
    have h3 : |esq y / 4 * (OmegaM * OmegaM) i j| ≤ esq y / 4 := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ esq y / 4)]
      exact mul_le_of_le_one_right (by positivity) h2
    calc |c| ≤ _ := abs_sub _ _
      _ ≤ esq y := by linarith
  have hK := le_KG X γ ρ
  have ha := abs_nonneg (adMat X γ ρ)
  have hb := abs_nonneg ((adMat X * adMat X) γ ρ)
  have hA : |A| ≤ KG X := by
    simp only [A, abs_mul, abs_of_nonneg hpi0]
    calc 1 / (4 * Real.pi ^ 2) * (|OmegaM i j| * |adMat X γ ρ|) ≤ 1 * (1 * |adMat X γ ρ|) := by gcongr
      _ ≤ KG X := by linarith
  have hB : |B| ≤ KG X * esq y := by
    simp only [B, abs_mul, abs_of_nonneg hpi0]
    calc 1 / (4 * Real.pi ^ 2) * (|c| * |(adMat X * adMat X) γ ρ|) ≤ 1 * (esq y * KG X) := by
          gcongr; linarith
      _ = KG X * esq y := by ring
  have hy := YMFlow.Lib.Misc.enorm4_nonneg y
  rw [Lib.Misc.esq_eq_sq] at hB
  have hK0 := KG_nonneg X
  have hKy := mul_nonneg hK0 hy
  calc |A| + |B| ≤ KG X + KG X * enorm4 y ^ 2 := add_le_add hA hB
    _ ≤ KG X * (1 + enorm4 y) ^ 2 := by
      rw [show KG X * (1 + enorm4 y) ^ 2 = KG X + KG X * enorm4 y ^ 2 + 2 * (KG X * enorm4 y) by ring]
      linarith

lemma tT_frame_Gdot (X : Lie N) (e f : Link ℤ) (γ ρ : LieIdx N) :
    Lib.Ward.tT (fun t => (GdotKer X).frame X linkSites linkSites t e f γ ρ) =
      Lib.Ward.tT (fun t => Gdot X t e.2 f.2 (midpt e - midpt f) γ ρ) :=
  Lib.Ward.T3.ext fun j => by rw [Lib.Ward.tT_apply, Lib.Ward.tT_apply, tc_frame_Gdot]

/-- **The growth of `𝒢^χ`** (l.insert). -/
lemma n3_frame_Gchi (hχ : IsCutoff χ) (X : Lie N) {FI : FGIns N} {Cd : ℕ → ℝ} (hb : InsBd FI Cd) :
    ∃ KC : ℝ, 0 ≤ KC ∧ ∀ R : ℝ, 2 ≤ R → InsAgree χ X FI R → InsSupp χ X R → ∀ (e f : Link ℤ) (γ ρ : LieIdx N),
      Lib.Ward.n3 (Lib.Ward.tT (fun t => (GchiKer χ X R).frame X linkSites linkSites t e f γ ρ)) ≤
        KC * (1 + R) ^ 2 := by
  have hs := fun (i j : Dir) (n : Fin 3) (α β : LieIdx N) =>
    scaleBd_GchiCirc X hχ.1 i j (1 / 2) (by norm_num) 3 n 0 α β
  choose C hC0 hC using hs
  set K := ∑ i, ∑ j, ∑ n, ∑ α, ∑ β, C i j n α β
  have hK : ∀ i j n α β, C i j n α β ≤ K := fun i j n α β => by
    have h5 := fun (i : Dir) (j : Dir) (n : Fin 3) (α : LieIdx N) =>
      single_le_sum (f := fun β => C i j n α β) (fun _ _ => hC0 _ _ _ _ _) (mem_univ β)
    have h4 := fun (i : Dir) (j : Dir) (n : Fin 3) =>
      single_le_sum (f := fun α => ∑ β, C i j n α β) (fun _ _ => sum_nonneg fun _ _ => hC0 _ _ _ _ _) (mem_univ α)
    have h3 := fun (i : Dir) (j : Dir) =>
      single_le_sum (f := fun n => ∑ α, ∑ β, C i j n α β)
        (fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => hC0 _ _ _ _ _) (mem_univ n)
    have h2 := fun (i : Dir) =>
      single_le_sum (f := fun j => ∑ n, ∑ α, ∑ β, C i j n α β)
        (fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => hC0 _ _ _ _ _) (mem_univ j)
    have h1 := single_le_sum (f := fun i => ∑ j, ∑ n, ∑ α, ∑ β, C i j n α β)
      (fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => hC0 _ _ _ _ _)
      (mem_univ i)
    linarith [h5 i j n α, h4 i j n, h3 i j, h2 i]
  have hK0 : 0 ≤ K := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    sum_nonneg fun _ _ => hC0 _ _ _ _ _
  refine ⟨3 * (K + |Cd 0|), by positivity, fun R hR hI hA e f γ ρ => ?_⟩
  have hR0 : 0 < R := by linarith
  have hR1 : 1 ≤ R := by linarith
  have hP : 0 ≤ (K + |Cd 0|) * (1 + R) ^ 2 := by positivity
  by_cases hy : enorm4 (midpt e - midpt f) ≤ R - 1 ∨ 2 * R + 1 ≤ enorm4 (midpt e - midpt f)
  · have h0 : (fun t => (GchiKer χ X R).frame X linkSites linkSites t e f γ ρ) = fun _ => 0 := by
      funext t
      simp [TKer.frame, TKer.eval, GchiKer_zero hA hy]
    rw [h0, Lib.Ward.tT_zero, Lib.Ward.n3_zero]
    positivity
  rw [not_or, not_le, not_le] at hy
  have hy0 : midpt e - midpt f ≠ 0 := ne_zero_of_enorm4 (by linarith)
  have hcoef : ∀ n : Fin 3, |taylorCoeff n (fun t => (GchiKer χ X R).frame X linkSites linkSites t e f γ ρ)| ≤
      (K + |Cd 0|) * (1 + R) ^ 2 := by
    intro n
    have hn : (n : ℕ) ≤ 2 := by omega
    have h3 := hI n e f γ ρ
    simp only [extZero, if_neg hy0, Matrix.sub_apply] at h3
    rw [YMFlow.Lib.Taylor.taylorCoeff_sub (YMFlow.Lib.Ward.contDiff_frame (n := 2) X linkSites linkSites _ e f γ ρ)
      ((cd_t_GchiCirc hχ X R e.2 f.2 hy0 γ ρ).of_le (WithTop.coe_le_coe.2 le_top)) hn] at h3
    have h4 : taylorCoeff n (fun t => (GchiKer χ X R).frame X linkSites linkSites t e f γ ρ) =
        taylorCoeff n (fun t => GchiCirc χ X t R e.2 f.2 (midpt e - midpt f) γ ρ) +
          FI R n e.2 f.2 γ ρ (midpt e - midpt f) := by linarith
    rw [h4]
    have hc := hC e.2 f.2 n γ ρ R hR0 (midpt e - midpt f) (by linarith) (by linarith)
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at hc
    have hF := hb 0 R (by linarith) n e.2 f.2 γ ρ (midpt e - midpt f)
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at hF
    have hn' : ((n : ℕ) : ℝ) ≤ 2 := by exact_mod_cast hn
    have hpow : R ^ (-4 + 2 * ((n : ℕ) : ℝ) - ((0 : ℕ) : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hR1 (by rw [Nat.cast_zero, sub_zero]; linarith)
    have hpow0 : 0 ≤ R ^ (-4 + 2 * ((n : ℕ) : ℝ) - ((0 : ℕ) : ℝ)) := Real.rpow_nonneg hR0.le _
    have hF' : |FI R n e.2 f.2 γ ρ (midpt e - midpt f)| ≤ |Cd 0| := by
      refine hF.trans ?_
      calc Cd 0 * R ^ (-4 + 2 * ((n : ℕ) : ℝ) - ((0 : ℕ) : ℝ))
          ≤ |Cd 0| * R ^ (-4 + 2 * ((n : ℕ) : ℝ) - ((0 : ℕ) : ℝ)) := mul_le_mul_of_nonneg_right (le_abs_self _) hpow0
        _ ≤ |Cd 0| * 1 := mul_le_mul_of_nonneg_left hpow (abs_nonneg _)
        _ = |Cd 0| := mul_one _
    have hRn : (R ^ 2)⁻¹ * R ^ (2 * (n : ℕ)) * R⁻¹ ^ 0 ≤ (1 + R) ^ 2 := by
      rw [pow_zero, mul_one, inv_mul_le_iff₀ (by positivity)]
      calc R ^ (2 * (n : ℕ)) ≤ R ^ 4 := pow_le_pow_right₀ hR1 (by omega)
        _ = R ^ 2 * R ^ 2 := by ring
        _ ≤ R ^ 2 * (1 + R) ^ 2 := by gcongr; linarith
    have hc' : |taylorCoeff n (fun t => GchiCirc χ X t R e.2 f.2 (midpt e - midpt f) γ ρ)| ≤ K * (1 + R) ^ 2 := by
      refine hc.trans ?_
      rw [mul_assoc, mul_assoc]
      rw [mul_assoc] at hRn
      exact mul_le_mul (hK _ _ _ _ _) hRn (by positivity) hK0
    have h1 : 1 ≤ (1 + R) ^ 2 := one_le_pow₀ (by linarith)
    calc |taylorCoeff n (fun t => GchiCirc χ X t R e.2 f.2 (midpt e - midpt f) γ ρ) +
          FI R n e.2 f.2 γ ρ (midpt e - midpt f)| ≤ K * (1 + R) ^ 2 + |Cd 0| := (abs_add_le _ _).trans (add_le_add hc' hF')
      _ ≤ (K + |Cd 0|) * (1 + R) ^ 2 := by
        rw [add_mul]
        have := mul_le_mul_of_nonneg_left h1 (abs_nonneg (Cd 0))
        rw [mul_one] at this
        exact add_le_add le_rfl this
  unfold Lib.Ward.n3
  rw [Lib.Ward.tT_apply, Lib.Ward.tT_apply, Lib.Ward.tT_apply]
  linarith [hcoef 0, hcoef 1, hcoef 2]

end YMFlow.M3.Proofs.Annulus
