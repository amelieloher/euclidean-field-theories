module

public import YMFlow.M2.Proofs.BlockSymbols.Low
public import YMFlow.M2.Proofs.BlockSymbols.Prim
public import YMFlow.M2.Proofs.BlockSymbols.Cancel
public import YMFlow.Lib.Torus.PJ3

/-!
# x.blocksymbols: the bounds used on the box, and the projections (11:371-379)

`lowI`, `lowII`: the lower bounds of the symbols of `□`, `□'` at `t = 0` in the form of (e.weighted). `VA_iso`, `VB_iso`: the
low modes are embedded isometrically; `VA_ad`, `VB_ad`: the embeddings commute with `ad_X`, so `ad_X` preserves the low modes.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.BlockSymbols

open YMFlow YMFlow.M2 Matrix
open scoped Matrix

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}
variable {K : Construction N ε} {W0 : LocalAction N c Cj} {X : Lie N} {c₀ α : ℝ}
  {Ai : (Dir → ℝ) → Matrix (FreeIdx K.b N ⊕ (IntIdx K.b N ⊕ CellIdx 1 N)) (CellIdx K.b N ⊕ CellIdx 1 N) ℂ}
  {Bi : (Dir → ℝ) → Matrix (IntIdx K.b N ⊕ FunIdx 1 N) (FunIdx K.b N) ℂ}

/-- One covariant `t`-kernel with a covariant inverse: the symbol of the inverse, the bounds, and `(𝒜𝒜*)⁻¹ = F*F`. -/
theorem exists_inv {ι ι' : Type} [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι'] {a : Matrix ι ι ℝ}
    {a' : Matrix ι' ι' ℝ} (hC : Covariant.Stmt) (ha : a.transpose = -a) (ha' : a'.transpose = -a') {A : TKernel ι ι'}
    (cA : IsCov a a' A) (hA : HasCovInv a a' A) : ∃ (α : ℝ) (Ai : (Dir → ℝ) → Matrix ι' ι ℂ), 0 < α ∧
      (∀ k, rs A k * Ai k = 1) ∧ (∀ k, Ai k * rs A k = 1) ∧ (∀ k x, nsq (rs A k *ᵥ x) ≤ α * nsq x) ∧
      (∀ k x, nsq (Ai k *ᵥ x) ≤ α * nsq x) ∧ ∀ k, rs (A.mul A.adj).inv k = (Ai k)ᴴ * Ai k := by
  obtain ⟨B, cB, h1, h2⟩ := hA
  obtain ⟨Az, hAz⟩ := id cA
  obtain ⟨Bz, hBz⟩ := id cB
  obtain ⟨α₁, p1, b1⟩ := rs_bound hC hAz
  obtain ⟨α₂, p2, b2⟩ := rs_bound hC hBz
  obtain ⟨⟨Bz', hBz'⟩, hadj⟩ := rs_adj hC ha' ha hBz
  refine ⟨max α₁ α₂, rs B, lt_max_of_lt_left p1, fun k => ?_, fun k => ?_, fun k x => (b1 k x).trans ?_,
    fun k x => (b2 k x).trans ?_, fun k => ?_⟩
  · rw [← (rs_mul hC ha ha' ha hAz hBz).2 k, h1, rs_one]
  · rw [← (rs_mul hC ha' ha ha' hBz hAz).2 k, h2, rs_one]
  · exact mul_le_mul_of_nonneg_right (le_max_left _ _) (nsq_nonneg x)
  · exact mul_le_mul_of_nonneg_right (le_max_right _ _) (nsq_nonneg x)
  · rw [YMFlow.Lib.Misc.inv_AA ha ha' cA cB h1 h2, (rs_mul hC ha ha' ha hBz' hBz).2 k, hadj k]

theorem exists_Sy (d : Data1 K W0 X c₀) (hB : HasCovInv (adFun X K.b) (adFunPair X K.b) (changeB K.b X)) :
    ∃ α Ai Bi, Sy K W0 X α Ai Bi ∧ (∀ k, rs (AAstar K W0 X).inv k = (Ai k)ᴴ * Ai k) ∧
      ∀ k, rs (BBstar K.b X).inv k = (Bi k)ᴴ * Bi k := by
  obtain ⟨α₁, Ai, p1, a1, a2, a3, a4, a5⟩ := exists_inv d.d0.hC (anti_pair X K.b) (YMFlow.Lib.SUChart.anti_triple X K.b) d.d0.covA d.d0.invA
  obtain ⟨α₂, Bi, p2, b1, b2, b3, b4, b5⟩ := exists_inv d.d0.hC (YMFlow.Lib.Taylor.adFun_transpose X K.b)
    (anti_funPair X K.b) d.d0.covB hB
  have m1 : ∀ {ι : Type} [Fintype ι] (x : ι → ℂ), α₁ * nsq x ≤ max α₁ α₂ * nsq x := fun x =>
    mul_le_mul_of_nonneg_right (le_max_left _ _) (nsq_nonneg x)
  have m2 : ∀ {ι : Type} [Fintype ι] (x : ι → ℂ), α₂ * nsq x ≤ max α₁ α₂ * nsq x := fun x =>
    mul_le_mul_of_nonneg_right (le_max_right _ _) (nsq_nonneg x)
  exact ⟨max α₁ α₂, Ai, Bi, ⟨lt_max_of_lt_left p1, a1, a2, b1, b2, fun k x => (a3 k x).trans (m1 x),
    fun k x => (a4 k x).trans (m1 x), fun k x => (b3 k x).trans (m2 x), fun k x => (b4 k x).trans (m2 x)⟩, a5, b5⟩

/-- `m(k) ≥ a|k|²` on the box. -/
theorem mk_ge (hb : 0 < K.b) {k : Dir → ℝ} (hk : k ∈ kbox) :
    min (1 / 81) (1 / (4 * (K.b : ℝ) ^ 2)) * ∑ i, k i ^ 2 ≤ mlow K k := by
  have hb' : (0 : ℝ) < K.b := by exact_mod_cast hb
  have hs : 0 ≤ ∑ i, k i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine le_min ?_ ?_
  · have h1 := pow_le_pow_left₀ (YMFlow.Lib.Torus.jw_pos one_pos k).le (YMFlow.Lib.Torus.jw_le one_pos le_rfl hk) 2
    rw [YMFlow.Lib.Torus.jw_sq] at h1
    have h2 := mul_le_mul_of_nonneg_right (min_le_left (1 / 81 : ℝ) (1 / (4 * (K.b : ℝ) ^ 2))) hs
    linarith
  · have h1 := YMFlow.Lib.Torus.hSq_ge hk
    have h2 := mul_le_mul_of_nonneg_right (min_le_right (1 / 81 : ℝ) (1 / (4 * (K.b : ℝ) ^ 2))) hs
    refine h2.trans ?_
    rw [le_div_iff₀ (by positivity)]
    calc 1 / (4 * (K.b : ℝ) ^ 2) * (∑ i, k i ^ 2) * (K.b : ℝ) ^ 2 = 1 / 4 * ∑ i, k i ^ 2 := by field_simp
      _ ≤ _ := h1

/-! ## The isometries -/

theorem iso_of_nsq {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] {V : Matrix ι κ ℂ}
    (h : ∀ B, nsq (V *ᵥ B) = nsq B) : Vᴴ * V = 1 := by
  have hz : ∀ w ∈ (⊤ : Submodule ℂ (κ → ℂ)), star w ⬝ᵥ ((Vᴴ * V - 1) *ᵥ w) = 0 := fun w _ => by
    have hH : (Vᴴ * V - 1).IsHermitian := by
      show (Vᴴ * V - 1)ᴴ = _
      rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_one]
    have h1 := herm_swap hH w w
    rw [Complex.star_def, eq_comm, Complex.conj_eq_iff_real] at h1
    obtain ⟨r, hr⟩ := h1
    have h2 : qf (Vᴴ * V - 1) w = 0 := by
      have : qf (Vᴴ * V - 1) w = qf (Vᴴ * V) w - nsq w := by simp [qf, nsq, sub_mulVec, dotProduct_sub]
      rw [this, qf_gram, h, sub_self]
    rw [qf, hr, Complex.ofReal_re] at h2
    rw [hr, h2, Complex.ofReal_zero]
  have h0 : Vᴴ * V - 1 = 0 := by
    ext i j
    simpa using polar_zero _ ⊤ hz (w₁ := Pi.single i 1) (w₂ := Pi.single j 1) trivial trivial
  exact sub_eq_zero.1 h0

theorem VA_iso (d : Data0 K W0 X) (hb : 0 < K.b) : (VA K W0 X)ᴴ * VA K W0 X = 1 :=
  iso_of_nsq fun B => by rw [VA_mulVec d hb, nsq_fBv hb]

/-- The entries of `V'`. -/
theorem VB_apply (d : Data0 K W0 X) (a : FunIdx K.b N) (a' : FunIdx 1 N) :
    VB K X a a' = if a.2 = a'.2 then ((K.b : ℂ) ^ 2)⁻¹ else 0 := by
  have h : VB K X = (((K.b : ℝ) ^ 2)⁻¹ : ℝ) • rs (barExt K.b N) 0 := by
    rw [VB, rs_changeB d, hcol_zero, EB]
    ext i j
    simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
  rw [h, Matrix.smul_apply, rs_barExt]
  split_ifs <;> simp

theorem VB_iso (d : Data0 K W0 X) (hb : 0 < K.b) : (VB K X)ᴴ * VB K X = 1 := by
  have hb' : (K.b : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  ext i j
  have e : ∀ a : FunIdx K.b N, (VB K X)ᴴ i a * VB K X a j =
      if a.2 = i.2 then (if i.2 = j.2 then ((K.b : ℂ) ^ 4)⁻¹ else 0) else 0 := fun a => by
    rw [conjTranspose_apply, VB_apply d, VB_apply d]
    by_cases h1 : a.2 = i.2
    · by_cases h2 : i.2 = j.2
      · rw [if_pos h1, if_pos (h1.trans h2), if_pos h1, if_pos h2]
        simp only [Complex.star_def, map_inv₀, map_pow, Complex.conj_natCast]
        rw [← mul_inv]; congr 1; ring
      · rw [if_pos h1, if_neg (fun h => h2 (h1.symm.trans h)), if_pos h1, if_neg h2, mul_zero]
    · rw [if_neg h1, if_neg h1, star_zero, zero_mul]
  rw [Matrix.mul_apply]
  simp only [e]
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ, card_offsets,
    nsmul_eq_mul]
  have e1 : i.1 = j.1 := Subsingleton.elim _ _
  by_cases h : i.2 = j.2
  · rw [if_pos h, Prod.ext e1 h, Matrix.one_apply_eq]
    push_cast
    exact mul_inv_cancel₀ (pow_ne_zero _ hb')
  · rw [if_neg h, mul_zero, Matrix.one_apply_ne (fun h' => h (by rw [h']))]

end YMFlow.M2.Proofs.BlockSymbols
