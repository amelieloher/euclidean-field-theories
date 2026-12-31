module

public import YMFlow.M3.Proofs.Insert.Ne

/-!
# l.insert, helper: `N̊^χ` and the splitting of the moment sums

`[t^j]N̊^χ = ec(0, N₁, N₂, j)A^j` (zero at `z = 0`, where `extZero` puts `0`); `𝒩^χ = -MK χ_R`; a sum
`Σ_e r_eG_{e.2}(d_e)` with `|r_e| ≤ 2dom(f,e)` and `G_i(v) = P_i(v) + Rm_i(v)` (`P_i` a cubic) is
`Σ_iΣ_e w_i(e)r_eP_i(d_e) + Σ_e r_eRm_{e.2}(d_e)`.
-/

@[expose] public section

noncomputable section

open scoped ContDiff

namespace YMFlow.M3.Proofs.Insert

open YMFlow YMFlow.M3 YMFlow.LocalTerms

variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem NchiCirc_eq (χ : ℝ → ℝ) (X : Lie N) (t R : ℝ) (i : Dir) (z : Dir → ℝ) :
    NchiCirc χ X t R i z = YMFlow.Lib.Critical.Pf X (YMFlow.Lib.Laplace.kap * ((esq z)⁻¹ * ((6 * chiBr χ R 1 z + 2 * chiBr χ R 2 z) * perpV z i)))
      (-(YMFlow.Lib.Laplace.kap * ((esq z)⁻¹ * (chiBr χ R 1 z * esq (perpV z) * z i / 2)))) t := by
  have hz : zfrak X t * zfrak X t = (t ^ 2) • adMat X ^ 2 := by
    simp only [zfrak, smul_mul_smul_comm, pow_two]
  rw [NchiCirc, hz]
  simp only [YMFlow.Lib.Critical.Pf, zfrak, YMFlow.Lib.Laplace.kap]
  module

theorem Np_eq (χ : ℝ → ℝ) {R : ℝ} (hR : R ≠ 0) (i : Dir) {z : Dir → ℝ} (hz : z ≠ 0) :
    YMFlow.Lib.Laplace.kap * ((esq z)⁻¹ * ((6 * chiBr χ R 1 z + 2 * chiBr χ R 2 z) * perpV z i)) = Np χ R i z := by
  have h : esq z ≠ 0 := fun h => hz (esq_eq_zero h)
  rw [Np, chiBr, chiBr, pow_one, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one]
  field_simp

theorem Nq_eq (χ : ℝ → ℝ) {R : ℝ} (hR : R ≠ 0) (i : Dir) {z : Dir → ℝ} (hz : z ≠ 0) :
    -(YMFlow.Lib.Laplace.kap * ((esq z)⁻¹ * (chiBr χ R 1 z * esq (perpV z) * z i / 2))) = Nq χ R i z := by
  have h : esq z ≠ 0 := fun h => hz (esq_eq_zero h)
  rw [Nq, chiBr, pow_one, iteratedDeriv_one]
  field_simp

theorem perpV_zero : perpV (0 : Dir → ℝ) = 0 := by
  simp [perpV]

theorem tc_Ncirc (χ : ℝ → ℝ) (X : Lie N) {R : ℝ} (hR : R ≠ 0) {j : ℕ} (hj : j ≤ 2) (i : Dir) (z : Dir → ℝ)
    (α β : LieIdx N) :
    taylorCoeff j (fun t => extZero (NchiCirc χ X t R i) z α β) = YMFlow.Lib.Critical.ec 0 (Np χ R i z) (Nq χ R i z) j *
      (adMat X ^ j) α β := by
  by_cases hz : z = 0
  · subst hz
    simp only [extZero, if_true, Matrix.zero_apply]
    rw [YMFlow.Lib.Misc.tc_const]
    have h1 : Np χ R i 0 = 0 := by simp [Np, perpV_zero]
    have h2 : Nq χ R i 0 = 0 := by simp [Nq]
    rw [h1, h2]
    unfold YMFlow.Lib.Critical.ec
    split_ifs <;> simp
  · simp only [extZero, if_neg hz]
    have h := congrFun (congrFun (YMFlow.Lib.Critical.tcM_Pf X
      (YMFlow.Lib.Laplace.kap * ((esq z)⁻¹ * ((6 * chiBr χ R 1 z + 2 * chiBr χ R 2 z) * perpV z i)))
      (-(YMFlow.Lib.Laplace.kap * ((esq z)⁻¹ * (chiBr χ R 1 z * esq (perpV z) * z i / 2)))) hj) α) β
    simp only [YMFlow.Lib.Taylor.tcM, Matrix.smul_apply, smul_eq_mul] at h
    simp only [NchiCirc_eq]
    rw [h, Np_eq χ hR i hz, Nq_eq χ hR i hz]

theorem smoothM_Ncirc (χ : ℝ → ℝ) (X : Lie N) (R : ℝ) (i : Dir) (z : Dir → ℝ) :
    YMFlow.Lib.Taylor.SmoothM fun t => extZero (NchiCirc χ X t R i) z := by
  by_cases hz : z = 0
  · simp only [extZero, if_pos hz]; exact YMFlow.Lib.Taylor.SmoothM.const 0
  · simp only [extZero, if_neg hz, NchiCirc_eq]; exact YMFlow.Lib.Critical.smoothM_Pf X _ _

/-! ## Splitting a moment sum -/

theorem summable_rem {L : ℕ} {f : Dir → (Dir → ℝ) → ℝ} (hf : ∀ i, ContDiff ℝ ∞ (f i)) {b : ℝ}
    (hb : ∀ i y, ‖iteratedFDeriv ℝ L (f i) y‖ ≤ b) (W : LocalTerms N c Cj) (g : Link ℤ) (r : Link ℤ → ℝ)
    (hr : ∀ e, |r e| ≤ 2 * YMFlow.Lib.Taylor.dom W g e) (z : Dir → ℝ) :
    Summable fun e => r e * Rem L (f e.2) (-YMFlow.Lib.Misc.dv g e) z := by
  refine ((dom_weight2 W g L).mul_left b).of_norm_bounded fun e => ?_
  have h1 := rem_iter_bound L 0 (hf e.2) (fun y => by rw [Nat.zero_add]; exact hb e.2 y) (-YMFlow.Lib.Misc.dv g e) z
  rw [norm_iteratedFDeriv_zero, norm_neg] at h1
  have hb0 : 0 ≤ b := (norm_nonneg _).trans (hb e.2 0)
  have h2 : ‖YMFlow.Lib.Misc.dv g e‖ ^ L ≤ (1 + ‖YMFlow.Lib.Misc.dv g e‖) ^ L := pow_le_pow_left₀ (norm_nonneg _) (by linarith [norm_nonneg (YMFlow.Lib.Misc.dv g e)]) L
  rw [Real.norm_eq_abs, abs_mul]
  calc |r e| * |Rem L (f e.2) (-YMFlow.Lib.Misc.dv g e) z| ≤ 2 * YMFlow.Lib.Taylor.dom W g e * (b * (1 + ‖YMFlow.Lib.Misc.dv g e‖) ^ L) :=
        mul_le_mul (hr e) ((Real.norm_eq_abs _ ▸ h1).trans (mul_le_mul_of_nonneg_left h2 hb0)) (abs_nonneg _)
          ((abs_nonneg _).trans (hr e))
    _ = b * (2 * YMFlow.Lib.Taylor.dom W g e * (1 + ‖YMFlow.Lib.Misc.dv g e‖) ^ L) := by ring

theorem mom_split (W : LocalTerms N c Cj) (g : Link ℤ) (r : Link ℤ → ℝ) (hr : ∀ e, |r e| ≤ 2 * YMFlow.Lib.Taylor.dom W g e)
    (G Rm : Dir → (Dir → ℝ) → ℝ) (a0 : Dir → ℝ) (a1 : Dir → Dir → ℝ) (a2 : Dir → Dir → Dir → ℝ)
    (a3 : Dir → Dir → Dir → Dir → ℝ) (hT : ∀ i v, G i v = pe (a0 i) (a1 i) (a2 i) (a3 i) v + Rm i v)
    (hRs : Summable fun e => r e * Rm e.2 (YMFlow.Lib.Misc.dv g e)) :
    Summable (fun e => r e * G e.2 (YMFlow.Lib.Misc.dv g e)) ∧
      ∑' e, r e * G e.2 (YMFlow.Lib.Misc.dv g e) = ∑ i, ∑' e, YMFlow.Lib.OneStep.wv i e * r e * pe (a0 i) (a1 i) (a2 i) (a3 i) (YMFlow.Lib.Misc.dv g e) +
        ∑' e, r e * Rm e.2 (YMFlow.Lib.Misc.dv g e) := by
  have hw : ∀ i e, |YMFlow.Lib.OneStep.wv i e * r e| ≤ 2 * YMFlow.Lib.Taylor.dom W g e := fun i e => by
    rw [abs_mul]
    have : |YMFlow.Lib.OneStep.wv i e| ≤ 1 := by unfold YMFlow.Lib.OneStep.wv; split_ifs <;> simp
    nlinarith [abs_nonneg (r e), hr e, abs_nonneg (YMFlow.Lib.OneStep.wv i e)]
  have hs : ∀ i, Summable fun e => YMFlow.Lib.OneStep.wv i e * r e * pe (a0 i) (a1 i) (a2 i) (a3 i) (YMFlow.Lib.Misc.dv g e) := fun i =>
    summable_pe (dom_weight2 W g) (hw i) _ _ _ _
  have hp : ∀ e, r e * G e.2 (YMFlow.Lib.Misc.dv g e) =
      ∑ i, YMFlow.Lib.OneStep.wv i e * r e * pe (a0 i) (a1 i) (a2 i) (a3 i) (YMFlow.Lib.Misc.dv g e) + r e * Rm e.2 (YMFlow.Lib.Misc.dv g e) := by
    intro e
    rw [hT, mul_add]
    congr 1
    rw [← YMFlow.Lib.Series.sum_wv e (fun i => r e * pe (a0 i) (a1 i) (a2 i) (a3 i) (YMFlow.Lib.Misc.dv g e))]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hS : Summable fun e => ∑ i, YMFlow.Lib.OneStep.wv i e * r e * pe (a0 i) (a1 i) (a2 i) (a3 i) (YMFlow.Lib.Misc.dv g e) :=
    summable_sum fun i _ => hs i
  refine ⟨(hS.add hRs).congr fun e => (hp e).symm, ?_⟩
  simp only [hp]
  rw [(hS).tsum_add hRs, Summable.tsum_finsetSum fun i _ => hs i]

end YMFlow.M3.Proofs.Insert
