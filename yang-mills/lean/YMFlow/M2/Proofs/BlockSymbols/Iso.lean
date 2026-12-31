module

public import YMFlow.M2.Proofs.BlockSymbols.Second

/-!
# x.blocksymbols: `𝒜̂_0(0)(0,0,B) = (b⁻²B̄, 0)` (11:372-374)

The paper takes the linear function `φ(y) = b Σ_i y_i B_i`, with `b⁻¹∇φ = B` and `ℬ(0,φ) = b⁻² Σ_i x_i B_i`, and reads
(e.blockform). In symbols at `t = 0`: apply the identity `(∇̃̂ ⊕ 0)ℬ̂ = 𝒜̂𝒴̂` (`sym_second`) at `k = s e_j` to `(0, φ)`
with `φ` constant of colour `β`. Both sides are `e^{is} - 1` times an explicit vector, the left side
`b⁻³(e^{is}-1)(δ_{ij}δ_{αβ}, 0)` (a gradient of the cell function `b⁻²(1 + (r_j/b)(e^{is}-1))`), the right side
`b⁻¹(e^{is}-1)𝒜̂(se_j)(0,0,e_j ⊗ u_β)`. Dividing and letting `s → 0` (the symbol is continuous, l.covariant (0)):
`𝒜̂(0)(0,0,e_j ⊗ u_β) = b⁻²(e_j ⊗ u_β on every offset, 0)`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.BlockSymbols

open YMFlow YMFlow.M2
open scoped Matrix

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

/-- The constant coarse function of colour `β`. -/
def phiB (β : LieIdx N) : FunIdx 1 N → ℂ := fun a => if a.2 = β then 1 else 0

/-- The momentum `s e_j`. -/
def kj (j : Dir) (s : ℝ) : Dir → ℝ := Pi.single j s

theorem barExt_mulVec (b : ℕ) (k : Dir → ℝ) (β : LieIdx N) (a : FunIdx b N) :
    (rs (barExt b N) k *ᵥ phiB β) a = if a.2 = β then 1 else 0 := by
  simp only [Matrix.mulVec, dotProduct, rs_barExt, phiB, Fintype.sum_prod_type]
  by_cases h : a.2 = β
  · subst h; simp
  · simp [h]

theorem hcol_mulVec (k : Dir → ℝ) (β : LieIdx N) (c' : CellIdx 1 N) :
    (YMFlow.Lib.Taylor.hcol k *ᵥ phiB β) c' =
      if c'.2.2 = β then Complex.exp ((k c'.2.1 : ℂ) * Complex.I) - 1 else 0 := by
  simp only [Matrix.mulVec, dotProduct, YMFlow.Lib.Taylor.hcol, Matrix.of_apply, phiB, Fintype.sum_prod_type]
  by_cases h : c'.2.2 = β
  · subst h; simp
  · simp [h]

theorem chiMap_mulVec (b : ℕ) (k : Dir → ℝ) (β : LieIdx N) (g : Dir → ℂ) (c₁ : IntIdx b N) :
    (rs (chiMap b N) k *ᵥ fun c' : CellIdx 1 N => if c'.2.2 = β then g c'.2.1 else 0) c₁ =
      if c₁.1.2 = β then ∑ l, (((c₁.1.1 l : ℕ) : ℂ) / b) * g l else 0 := by
  simp only [Matrix.mulVec, dotProduct, rs_chiMap, Fintype.sum_prod_type]
  by_cases h : c₁.1.2 = β
  · subst h; simp
  · simp [h]

theorem injInt_mulVec (b : ℕ) (k : Dir → ℝ) (G : FunIdx b N → ℂ) (hG : ∀ a, (∀ i, (a.1 i : ℕ) = 0) → G a = 0)
    (a : FunIdx b N) : (rs (injInt b N) k *ᵥ fun c₁ : IntIdx b N => G c₁.1) a = G a := by
  simp only [Matrix.mulVec, dotProduct, rs_injInt, ite_mul, one_mul, zero_mul]
  by_cases ha : ∃ i, (a.1 i : ℕ) ≠ 0
  · rw [Finset.sum_eq_single (⟨a, ha⟩ : IntIdx b N)]
    · simp
    · intro c₁ _ hc
      rw [if_neg]
      intro e
      exact hc (Subtype.ext e.symm)
    · simp
  · push Not at ha
    rw [hG a ha]
    refine Finset.sum_eq_zero fun c₁ _ => ?_
    split_ifs with e
    · subst e; exact hG _ ha
    · rfl

/-- The vector `ℬ̂_0(k)(0, φ_β)`: `b⁻²(1 + Σ_l (r_l/b)(e^{ik_l} - 1))` in the colour `β`. -/
theorem psi_eq {K : Construction N ε} {W0 : LocalAction N c Cj} {X : Lie N} (d : Data0 K W0 X) (k : Dir → ℝ)
    (β : LieIdx N) (a : FunIdx K.b N) :
    (rs (changeB K.b X) k *ᵥ Sum.elim 0 (phiB β)) a =
      (((K.b : ℂ) ^ 2)⁻¹) * (if a.2 = β then
        1 + ∑ l, (((a.1 l : ℕ) : ℂ) / K.b) * (Complex.exp ((k l : ℂ) * Complex.I) - 1) else 0) := by
  rw [rs_changeB d, Matrix.fromCols_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.mulVec_zero, zero_add,
    Matrix.smul_mulVec, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have h1 : YMFlow.Lib.Taylor.hcol k *ᵥ phiB β = fun c' : CellIdx 1 N =>
      if c'.2.2 = β then Complex.exp ((k c'.2.1 : ℂ) * Complex.I) - 1 else 0 :=
    funext (hcol_mulVec k β)
  have h2 : rs (chiMap K.b N) k *ᵥ (fun c' : CellIdx 1 N =>
      if c'.2.2 = β then Complex.exp ((k c'.2.1 : ℂ) * Complex.I) - 1 else 0) =
      fun c₁ : IntIdx K.b N => if c₁.1.2 = β then
        ∑ l, (((c₁.1.1 l : ℕ) : ℂ) / K.b) * (Complex.exp ((k l : ℂ) * Complex.I) - 1) else 0 :=
    funext fun c₁ => chiMap_mulVec K.b k β (fun l => Complex.exp ((k l : ℂ) * Complex.I) - 1) c₁
  have h3 : (rs (injInt K.b N) k *ᵥ fun c₁ : IntIdx K.b N => if c₁.1.2 = β then
        ∑ l, (((c₁.1.1 l : ℕ) : ℂ) / K.b) * (Complex.exp ((k l : ℂ) * Complex.I) - 1) else 0) a =
      if a.2 = β then ∑ l, (((a.1 l : ℕ) : ℂ) / K.b) * (Complex.exp ((k l : ℂ) * Complex.I) - 1) else 0 :=
    injInt_mulVec K.b k (fun a : FunIdx K.b N => if a.2 = β then
      ∑ l, (((a.1 l : ℕ) : ℂ) / K.b) * (Complex.exp ((k l : ℂ) * Complex.I) - 1) else 0)
      (fun a ha => by simp [ha]) a
  rw [h1, h2, Pi.smul_apply, Pi.add_apply, barExt_mulVec, h3]
  rw [Complex.real_smul]
  push_cast
  split_ifs <;> ring

theorem sum_kj (j : Dir) (s : ℝ) (f : Dir → ℂ) :
    ∑ l, f l * (Complex.exp ((kj j s l : ℂ) * Complex.I) - 1) =
      f j * (Complex.exp ((s : ℂ) * Complex.I) - 1) := by
  rw [Finset.sum_eq_single j]
  · simp [kj]
  · intro l _ hl; simp [kj, Pi.single_eq_of_ne hl]
  · simp

theorem ewave_kj (j : Dir) (s : ℝ) (z : Pt ℤ) :
    ewave (kj j s) z = Complex.exp (((s * (z j : ℝ) : ℝ) : ℂ) * Complex.I) := by
  simp only [ewave, kdot]
  congr 2
  rw [Finset.sum_eq_single j]
  · simp [kj]
  · intro l _ hl; simp [kj, Pi.single_eq_of_ne hl]
  · simp

/-- The value `1 + (m/b)(e^{is} - 1)` of the cell function at the offset `m` in the direction `j`. -/
def psiv (b : ℕ) (s : ℝ) (m : ℕ) : ℂ := 1 + ((m : ℂ) / b) * (Complex.exp ((s : ℂ) * Complex.I) - 1)

theorem psi_kj {K : Construction N ε} {W0 : LocalAction N c Cj} {X : Lie N} (d : Data0 K W0 X) (j : Dir)
    (s : ℝ) (β : LieIdx N) (a : FunIdx K.b N) :
    (rs (changeB K.b X) (kj j s) *ᵥ Sum.elim 0 (phiB β)) a =
      (((K.b : ℂ) ^ 2)⁻¹) * (if a.2 = β then psiv K.b s (a.1 j) else 0) := by
  rw [psi_eq d, sum_kj j s (fun l => ((a.1 l : ℕ) : ℂ) / K.b)]
  rfl

/-- The cell function is affine across the cell boundary: `e^{is z_j}ψ(r') - ψ(r) = (e^{is}-1)/b` for
`r + e_j = bz + r'`. -/
theorem psiv_step {b : ℕ} (hb : 0 < b) (r : Dir → Fin b) (i j : Dir) (s : ℝ) :
    Complex.exp (((s * (stepZ r i j : ℝ) : ℝ) : ℂ) * Complex.I) * psiv b s (shiftR r i j) - psiv b s (r j) =
      if i = j then (Complex.exp ((s : ℂ) * Complex.I) - 1) / b else 0 := by
  have hb' : (b : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl]
    by_cases h : (r i : ℕ) + 1 = b
    · have hz : stepZ r i i = 1 := by simp [stepZ, h, unit]
      have hs : (shiftR r i i : ℕ) = 0 := by simp [shiftR, h]
      have hr : ((r i : ℕ) : ℂ) = b - 1 := by
        have := congrArg (fun n : ℕ => (n : ℂ)) h
        push_cast at this
        linear_combination this
      rw [hz, hs, psiv, psiv, hr]
      simp only [Int.cast_one, mul_one, Nat.cast_zero, zero_div, zero_mul, add_zero]
      field_simp
      ring
    · have hz : stepZ r i i = 0 := by simp [stepZ, h]
      have hs : (shiftR r i i : ℕ) = (r i : ℕ) + 1 := by simp [shiftR, h]
      rw [hz, hs, psiv, psiv]
      simp only [Int.cast_zero, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul]
      field_simp
      push_cast
      ring
  · rw [if_neg hij]
    have hz : stepZ r i j = 0 := by
      unfold stepZ; split_ifs <;> simp [unit, Pi.single_eq_of_ne (Ne.symm hij)]
    have hs : shiftR r i j = r j := by simp [shiftR, Ne.symm hij]
    rw [hz, hs]
    simp

/-- `∇̃̂_0(se_j)ℬ̂_0(se_j)(0,φ_β) = b⁻³(e^{is} - 1)` on the coordinates `(r, j, β)`, zero elsewhere. -/
theorem grad_psi {K : Construction N ε} {W0 : LocalAction N c Cj} {X : Lie N} (d : Data0 K W0 X)
    (hb : 0 < K.b) (j : Dir) (s : ℝ) (β : LieIdx N) (a : CellIdx K.b N) :
    (rs (gradTilde K.b X) (kj j s) *ᵥ (rs (changeB K.b X) (kj j s) *ᵥ Sum.elim 0 (phiB β))) a =
      (((K.b : ℂ) ^ 2)⁻¹) * ((Complex.exp ((s : ℂ) * Complex.I) - 1) / K.b) *
        (if a.2.1 = j ∧ a.2.2 = β then 1 else 0) := by
  rw [rs_gradTilde_mulVec hb, psi_kj d, psi_kj d, ewave_kj]
  have e := psiv_step hb a.1 a.2.1 j s
  by_cases hβ : a.2.2 = β
  · simp only [hβ, if_true]
    rw [← mul_assoc, mul_comm (Complex.exp _) _, mul_assoc, ← mul_sub, e]
    by_cases hj : a.2.1 = j <;> simp [hj]
  · simp [hβ]

/-- The coarse vector `e_j ⊗ u_β` in the third slot of a triple. -/
def eB (b : ℕ) (j : Dir) (β : LieIdx N) : FreeIdx b N ⊕ (IntIdx b N ⊕ CellIdx 1 N) → ℂ :=
  Sum.elim 0 (Sum.elim 0 fun c' => if c'.2.1 = j ∧ c'.2.2 = β then 1 else 0)

/-- The constant fine field `e_j ⊗ u_β` and zero. -/
def fB (b : ℕ) (j : Dir) (β : LieIdx N) : CellIdx b N ⊕ CellIdx 1 N → ℂ :=
  Sum.elim (fun a => if a.2.1 = j ∧ a.2.2 = β then 1 else 0) 0

theorem Y_mulVec (b : ℕ) (j : Dir) (s : ℝ) (β : LieIdx N) :
    Matrix.fromRows (0 : Matrix (FreeIdx b N) (IntIdx b N ⊕ FunIdx 1 N) ℂ)
        (Matrix.fromRows (Matrix.fromCols (1 : Matrix (IntIdx b N) (IntIdx b N) ℂ) 0)
          (Matrix.fromCols (0 : Matrix (CellIdx 1 N) (IntIdx b N) ℂ)
            ((((b : ℝ)⁻¹ : ℝ) : ℂ) • YMFlow.Lib.Taylor.hcol (kj j s)))) *ᵥ Sum.elim 0 (phiB β) =
      (((b : ℂ)⁻¹) * (Complex.exp ((s : ℂ) * Complex.I) - 1)) • eB b j β := by
  ext x
  rcases x with x | x | x
  · simp only [Matrix.fromRows_mulVec, Sum.elim_inl, Matrix.zero_mulVec, Pi.zero_apply, eB, Pi.smul_apply,
      smul_zero]
  · simp only [Matrix.fromRows_mulVec, Sum.elim_inr, Sum.elim_inl, Matrix.fromCols_mulVec, Sum.elim_comp_inl,
      Sum.elim_comp_inr, Matrix.mulVec_zero, Matrix.zero_mulVec, add_zero, Pi.zero_apply, eB, Pi.smul_apply,
      smul_zero]
  · simp only [Matrix.fromRows_mulVec, Sum.elim_inr, Matrix.fromCols_mulVec, Sum.elim_comp_inl,
      Sum.elim_comp_inr, Matrix.zero_mulVec, zero_add, Matrix.smul_mulVec, Pi.smul_apply, hcol_mulVec, eB,
      smul_eq_mul]
    simp only [kj]
    by_cases h1 : x.2.1 = j <;> by_cases h2 : x.2.2 = β <;> simp [h1, h2]

/-- **11:372-374 off `k = 0`**: `𝒜̂_0(se_j)(0,0,e_j ⊗ u_β) = b⁻²(e_j ⊗ u_β, 0)` when `e^{is} ≠ 1`. -/
theorem A_eB_ne {K : Construction N ε} {W0 : LocalAction N c Cj} {X : Lie N} (d : Data0 K W0 X)
    (hb : 0 < K.b) (j : Dir) (β : LieIdx N) (s : ℝ) (hs : Complex.exp ((s : ℂ) * Complex.I) ≠ 1) :
    rs (changeA K W0 X) (kj j s) *ᵥ eB K.b j β = (((K.b : ℂ) ^ 2)⁻¹) • fB K.b j β := by
  have hb' : (K.b : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  have hE : Complex.exp ((s : ℂ) * Complex.I) - 1 ≠ 0 := sub_ne_zero.mpr hs
  have e := congrArg (fun M => M *ᵥ Sum.elim 0 (phiB β)) (sym_second d (kj j s))
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Y_mulVec, Matrix.mulVec_smul,
    Matrix.fromRows_mulVec, Matrix.zero_mulVec] at e
  have e2 : Sum.elim (rs (gradTilde K.b X) (kj j s) *ᵥ (rs (changeB K.b X) (kj j s) *ᵥ Sum.elim 0 (phiB β)))
      (0 : CellIdx 1 N → ℂ) =
      ((((K.b : ℂ))⁻¹) * (Complex.exp ((s : ℂ) * Complex.I) - 1)) • ((((K.b : ℂ) ^ 2)⁻¹) • fB K.b j β) := by
    ext x
    rcases x with x | x
    · simp only [Sum.elim_inl, grad_psi d hb, fB, Pi.smul_apply, smul_eq_mul]
      field_simp
    · simp [fB]
  rw [e2] at e
  exact (smul_right_injective _ (mul_ne_zero (inv_ne_zero hb') hE) e).symm

theorem continuous_kj (j : Dir) : Continuous (kj j) := by
  refine continuous_pi fun l => ?_
  by_cases h : l = j
  · subst h; simp only [kj, Pi.single_eq_same]; exact continuous_id'
  · simpa [kj, Pi.single_eq_of_ne h] using continuous_const

theorem exp_ne_one {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) : Complex.exp ((s : ℂ) * Complex.I) ≠ 1 := by
  intro h
  have e := congrArg Complex.im h
  rw [Complex.exp_ofReal_mul_I_im, Complex.one_im] at e
  have : 0 < Real.sin s := Real.sin_pos_of_pos_of_lt_pi hs.1 (hs.2.trans (by linarith [Real.pi_gt_three]))
  linarith

/-- **11:372-374**: `𝒜̂_0(0)(0,0,e_j ⊗ u_β) = b⁻²(e_j ⊗ u_β on every offset, 0)`. -/
theorem A_eB {K : Construction N ε} {W0 : LocalAction N c Cj} {X : Lie N} (d : Data0 K W0 X)
    (hb : 0 < K.b) (j : Dir) (β : LieIdx N) :
    rs (changeA K W0 X) 0 *ᵥ eB K.b j β = (((K.b : ℂ) ^ 2)⁻¹) • fB K.b j β := by
  obtain ⟨Az, hA⟩ := d.covA
  have hcont : ∀ i l, Continuous fun k => rs (changeA K W0 X) k i l := by
    intro i l
    rw [← sym0_eq hA]
    exact (((d.hC.1.2 _ _ _ _ _ _ hA).2 0).1 i l 0).continuous
  have hf : Continuous fun s => rs (changeA K W0 X) (kj j s) *ᵥ eB K.b j β := by
    refine continuous_pi fun i => ?_
    simp only [Matrix.mulVec, dotProduct]
    exact continuous_finsetSum _ fun l _ => ((hcont i l).comp (continuous_kj j)).mul continuous_const
  have h1 := (hf.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  have h2 : (fun s => rs (changeA K W0 X) (kj j s) *ᵥ eB K.b j β) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
      fun _ => (((K.b : ℂ) ^ 2)⁻¹) • fB K.b j β := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with s hs
    exact A_eB_ne d hb j β s (exp_ne_one hs)
  have h3 := tendsto_nhds_unique (h1.congr' h2) tendsto_const_nhds
  have h0 : kj j 0 = 0 := by simp [kj]
  simpa [h0] using h3

end YMFlow.M2.Proofs.BlockSymbols
