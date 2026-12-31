module

public import YMFlow.M2.Proofs.BlockSymbols.Low2

/-!
# x.blocksymbols: the symbols of `□`, `□'` at `t = 0` satisfy the hypotheses of the weighted estimate (11:371-389)

`Box S P a`: `S(k)` Hermitian and nonnegative, `S(k) ≥ a|k|²` on the box, `S(0) ≥ a(1-P)`, `S(0)P = 0`. `boxI`, `boxII`: this
holds for `𝒮̂_0`, `𝒮'̂_0` with `a` independent of `ϑ`. `VA_comm`, `VB_comm`: the projections commute with `ad_X`. `VA_gen`,
`VB_gen`: `P(Q̂-1)P = 0` at `k = 0`, the vanishing of the generators on the low modes (11:385-387).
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

structure Box {ι : Type} [Fintype ι] [DecidableEq ι] (S : (Dir → ℝ) → Matrix ι ι ℂ) (P : Matrix ι ι ℂ) (a : ℝ) :
    Prop where
  herm : ∀ k, (S k).IsHermitian
  nonneg : ∀ k v, 0 ≤ qf (S k) v
  low : ∀ k ∈ kbox, ∀ v, a * (∑ i, k i ^ 2) * nsq v ≤ qf (S k) v
  low0 : ∀ v, a * nsq ((1 - P) *ᵥ v) ≤ qf (S 0) v
  zero : S 0 * P = 0

/-- The constant of `Box` from a bound with the constant `C`. -/
def aLow (b : ℕ) (C : ℝ) : ℝ := min (1 / 81) (1 / (4 * (b : ℝ) ^ 2)) * C⁻¹

theorem aLow_pos {b : ℕ} (hb : 0 < b) {C : ℝ} (hC : 0 < C) : 0 < aLow b C := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  unfold aLow; positivity

/-- From bounds with `m(k)`. -/
theorem Box.mk' {ι : Type} [Fintype ι] [DecidableEq ι] {S : (Dir → ℝ) → Matrix ι ι ℂ} {P : Matrix ι ι ℂ} {C : ℝ}
    (hb : 0 < K.b) (hC : 0 < C) (h1 : ∀ k, (S k).IsHermitian) (h2 : ∀ k v, mlow K k * nsq v ≤ C * qf (S k) v)
    (h3 : ∀ v, nsq ((1 - P) *ᵥ v) ≤ C * qf (S 0) v) (h4 : S 0 * P = 0) :
    Box S P (aLow K.b C) := by
  unfold aLow
  have hb' : (0 : ℝ) < K.b := by exact_mod_cast hb
  set m := min (1 / 81 : ℝ) (1 / (4 * (K.b : ℝ) ^ 2))
  have hm : 0 < m := by positivity
  have hm1 : m ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have h5 : ∀ {x y : ℝ}, x ≤ C * y → C⁻¹ * x ≤ y := fun h => by rwa [inv_mul_le_iff₀ hC]
  refine ⟨h1, fun k v => ?_, fun k hk v => ?_, fun v => ?_, h4⟩
  · exact (mul_nonneg (inv_pos.2 hC).le (mul_nonneg (mk_nonneg k) (nsq_nonneg v))).trans (h5 (h2 k v))
  · refine le_trans ?_ (h5 (h2 k v))
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mk_ge hb hk) (nsq_nonneg v)) (inv_pos.2 hC).le
    calc _ = C⁻¹ * (m * (∑ i, k i ^ 2) * nsq v) := by ring
      _ ≤ _ := this
  · refine le_trans ?_ (h5 (h3 v))
    have := mul_le_mul_of_nonneg_right hm1 (mul_nonneg (inv_pos.2 hC).le (nsq_nonneg ((1 - P) *ᵥ v)))
    rwa [one_mul, ← mul_assoc] at this

/-! ## The operator `□` -/

theorem cLow_pos (hα : 0 < α) (hc : 0 < c₀) : 0 < cLow α c₀ := by unfold cLow; positivity

theorem Gh_herm (d : Data1 K W0 X c₀) (hK : (Ktilde K.b W0 X).adj = Ktilde K.b W0 X) (k : Dir → ℝ) :
    (Gh K W0 X k)ᴴ = Gh K W0 X k := by
  obtain ⟨Oz, hO⟩ := d.Kt
  have h := (rs_adj d.d0.hC (YMFlow.Lib.Taylor.adCell_transpose X K.b) (YMFlow.Lib.Taylor.adCell_transpose X K.b) hO).2 k
  rw [hK] at h
  rw [Gh, fromBlocks_conjTranspose, ← h, conjTranspose_zero, conjTranspose_zero, conjTranspose_one]

/-- The symbol of `□` in the coordinates of 11:371. -/
def Sh1 (K : Construction N ε) (W0 : LocalAction N c Cj) (X : Lie N)
    (M : Matrix (CellIdx K.b N ⊕ CellIdx 1 N) (CellIdx K.b N ⊕ CellIdx 1 N) ℂ)
    (R : Matrix (FunIdx K.b N) (FunIdx K.b N) ℂ) (k : Dir → ℝ) :
    Matrix (CellIdx K.b N ⊕ CellIdx 1 N) (CellIdx K.b N ⊕ CellIdx 1 N) ℂ :=
  Gh K W0 X k + M * (Dh K X k * (R * (Dh K X k)ᴴ)) * M

theorem boxI (d : Data1 K W0 X c₀) (hK : (Ktilde K.b W0 X).adj = Ktilde K.b W0 X) (hb : 0 < K.b)
    (s : Sy K W0 X α Ai Bi) : ∃ a : ℝ, 0 < a ∧ ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      ∀ R : (Dir → ℝ) → Matrix (FunIdx K.b N) (FunIdx K.b N) ℂ, (∀ k, Nh θ (Bi k) * R k = 1) →
        Box (fun k => Sh1 K W0 X (Nh θ (Ai k)) (R k) k) (VA K W0 X * (VA K W0 X)ᴴ) a := by
  have hC := mul_pos (show 0 < 1 + α by linarith [s.pos]) (cLow_pos s.pos d.c0)
  refine ⟨_, aLow_pos hb hC, fun θ hθ R hR => ?_⟩
  have hn := fun k => nbdA s hθ k
  have hB := fun k => nbdB s hθ k
  have hq : ∀ k w, qf (Gh K W0 X k) w + nsq ((Dh K X k)ᴴ *ᵥ (Nh θ (Ai k) *ᵥ w)) ≤
      (1 + α) * qf (Sh1 K W0 X (Nh θ (Ai k)) (R k) k) w := fun k w => by
    rw [Sh1, qf_box (hn k).herm]
    have h1 := (hB k).inv_low (hR k) ((Dh K X k)ᴴ *ᵥ (Nh θ (Ai k) *ᵥ w))
    rw [inv_mul_le_iff₀ (hB k).pos] at h1
    have h2 := mul_nonneg s.pos.le (qf_Gh_nonneg d hb k w)
    linarith
  have hcl := (cLow_pos s.pos d.c0).le
  refine Box.mk' hb hC (fun k => ?_) (fun k v => ?_) (fun v => ?_) ?_
  · show (Sh1 K W0 X (Nh θ (Ai k)) (R k) k)ᴴ = _
    have hRh : (R k)ᴴ = R k := isHermitian_inv_of (hB k).herm (hR k)
    simp only [Sh1, conjTranspose_add, conjTranspose_mul, conjTranspose_conjTranspose, (hn k).herm.eq, hRh,
      Gh_herm d hK, Matrix.mul_assoc]
  · refine (boxI_k d hb s hθ k v).trans ?_
    have := mul_le_mul_of_nonneg_left (hq k v) hcl
    linarith
  · obtain ⟨B, h⟩ := boxI_0 d hb s hθ v
    refine (nsq_compl_le (VA_iso d.d0 hb) v B).trans (h.trans ?_)
    have := mul_le_mul_of_nonneg_left (hq 0 v) hcl
    linarith
  · have h1 := DNVA d.d0 hb s θ
    have h2 := GVA d s
    rw [← Matrix.mul_assoc]
    have : Sh1 K W0 X (Nh θ (Ai 0)) (R 0) 0 * VA K W0 X = Gh K W0 X 0 * VA K W0 X +
        Nh θ (Ai 0) * (Dh K X 0 * (R 0 * ((Dh K X 0)ᴴ * (Nh θ (Ai 0) * VA K W0 X)))) := by
      simp only [Sh1, Matrix.add_mul, Matrix.mul_assoc]
    rw [this, h1, h2, Matrix.mul_zero, Matrix.mul_zero, Matrix.mul_zero, add_zero, Matrix.zero_mul]

/-! ## The operator `□'` -/

theorem DVB (d : Data0 K W0 X) (s : Sy K W0 X α Ai Bi) : Dh K X 0 * VB K X = 0 := by
  rw [D_eq d s 0, Matrix.mul_assoc, Matrix.mul_assoc, BiVB s, Yh_zero_EB, Matrix.mul_zero]

theorem boxII (d : Data0 K W0 X) (hb : 0 < K.b) (s : Sy K W0 X α Ai Bi) : ∃ a : ℝ, 0 < a ∧
    ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      Box (fun k => (Dh K X k)ᴴ * (Nh θ (Ai k) * Dh K X k)) (VB K X * (VB K X)ᴴ) a := by
  have hα := s.pos
  have hC : 0 < (1 + α) * α ^ 2 := by positivity
  refine ⟨_, aLow_pos hb hC, fun θ hθ => ?_⟩
  have hn := fun k => nbdA s hθ k
  have hq : ∀ k ψ, α ^ 2 * nsq (Dh K X k *ᵥ ψ) ≤
      (1 + α) * α ^ 2 * qf ((Dh K X k)ᴴ * (Nh θ (Ai k) * Dh K X k)) ψ := fun k ψ => by
    rw [qf_conj']
    have h1 := (hn k).low (Dh K X k *ᵥ ψ)
    rw [inv_mul_le_iff₀ (hn k).pos] at h1
    have := mul_le_mul_of_nonneg_left h1 (sq_nonneg α)
    linarith
  refine Box.mk' hb hC (fun k => ?_) (fun k v => (psi_low d s k v).trans (hq k v)) (fun v => ?_) ?_
  · show ((Dh K X k)ᴴ * (Nh θ (Ai k) * Dh K X k))ᴴ = _
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, (hn k).herm.eq, Matrix.mul_assoc]
  · obtain ⟨χ', φ, e, -, h⟩ := psi_zero d s v
    refine (nsq_compl_le (VB_iso d hb) v φ).trans ?_
    rw [show v - VB K X *ᵥ φ = χ' by rw [e]; abel]
    exact h.trans (hq 0 v)
  · have e : (Dh K X 0)ᴴ * (Nh θ (Ai 0) * Dh K X 0) * (VB K X * (VB K X)ᴴ) =
        (Dh K X 0)ᴴ * (Nh θ (Ai 0) * ((Dh K X 0 * VB K X) * (VB K X)ᴴ)) := by simp only [Matrix.mul_assoc]
    rw [e, DVB d s, Matrix.zero_mul, Matrix.mul_zero, Matrix.mul_zero]

/-! ## The generators on the low modes -/

theorem gen_zero {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν] [DecidableEq ι] [DecidableEq ν]
    {F : Matrix κ ι ℂ} {V : Matrix ι ν ℂ} {E : Matrix κ ν ℂ} (hV : Vᴴ * V = 1) (hF : F * V = E) (hE : Eᴴ * E = 1) :
    (V * Vᴴ) * (Fᴴ * F - 1) * (V * Vᴴ) = 0 := by
  have h : Vᴴ * (Fᴴ * F - 1) * V = 0 := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hV]
    have : Vᴴ * (Fᴴ * F) * V = (F * V)ᴴ * (F * V) := by rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
    rw [this, hF, hE, sub_self]
  have e : (V * Vᴴ) * (Fᴴ * F - 1) * (V * Vᴴ) = V * (Vᴴ * (Fᴴ * F - 1) * V) * Vᴴ := by simp only [Matrix.mul_assoc]
  rw [e, h, Matrix.mul_zero, Matrix.zero_mul]

theorem VA_gen (d : Data0 K W0 X) (hb : 0 < K.b) (s : Sy K W0 X α Ai Bi) :
    (VA K W0 X * (VA K W0 X)ᴴ) * ((Ai 0)ᴴ * Ai 0 - 1) * (VA K W0 X * (VA K W0 X)ᴴ) = 0 :=
  gen_zero (VA_iso d hb) (AiVA s) (iso_of_nsq fun B => by
    rw [EA_mulVec, eBv, nsq_sumElim, nsq_sumElim]; simp [nsq])

theorem VB_gen (d : Data0 K W0 X) (hb : 0 < K.b) (s : Sy K W0 X α Ai Bi) :
    (VB K X * (VB K X)ᴴ) * ((Bi 0)ᴴ * Bi 0 - 1) * (VB K X * (VB K X)ᴴ) = 0 :=
  gen_zero (VB_iso d hb) (BiVB s) (iso_of_nsq fun φ => by
    rw [EB, Matrix.fromRows_mulVec, zero_mulVec, one_mulVec, nsq_sumElim]; simp [nsq])

/-! ## `ad_X` preserves the low modes -/

theorem proj_comm {ι κ : Type} [Fintype ι] [Fintype κ] {a : Matrix ι ι ℝ} {a' : Matrix κ κ ℝ}
    (ha : a.transpose = -a) (ha' : a'.transpose = -a') {V : Matrix ι κ ℂ}
    (h : a.map ((↑) : ℝ → ℂ) * V = V * a'.map ((↑) : ℝ → ℂ)) :
    a.map ((↑) : ℝ → ℂ) * (V * Vᴴ) = V * Vᴴ * a.map ((↑) : ℝ → ℂ) := by
  have hs : ∀ {ν : Type} {m : Matrix ν ν ℝ}, m.transpose = -m →
      (m.map ((↑) : ℝ → ℂ))ᴴ = -(m.map ((↑) : ℝ → ℂ)) := fun {ν m} hm => by
    ext i j
    have := congrFun (congrFun hm i) j
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at this
    simp [this]
  have h2 := congrArg conjTranspose h
  rw [conjTranspose_mul, conjTranspose_mul, hs ha, hs ha', Matrix.mul_neg, Matrix.neg_mul, neg_inj] at h2
  rw [← Matrix.mul_assoc, h, Matrix.mul_assoc, ← h2, Matrix.mul_assoc]

theorem VA_apply (d : Data0 K W0 X) (hb : 0 < K.b) (i : CellIdx K.b N ⊕ CellIdx 1 N) (c' : CellIdx 1 N) :
    VA K W0 X i c' = Sum.elim (fun a => if cIdx a = c' then ((K.b : ℂ) ^ 2)⁻¹ else 0) (fun _ => 0) i := by
  have h := congrFun (VA_mulVec d hb (Pi.single c' 1)) i
  rw [mulVec_single_one] at h
  rw [show VA K W0 X i c' = (VA K W0 X).col c' i from rfl, h]
  rcases i with a | a
  · simp [fBv, Pi.single_apply]
  · simp [fBv]

theorem VA_comm (d : Data0 K W0 X) (hb : 0 < K.b) : (adPair X K.b).map ((↑) : ℝ → ℂ) * (VA K W0 X * (VA K W0 X)ᴴ) =
    VA K W0 X * (VA K W0 X)ᴴ * (adPair X K.b).map ((↑) : ℝ → ℂ) := by
  refine proj_comm (anti_pair X K.b) (YMFlow.Lib.Taylor.adCell_transpose X 1) ?_
  ext i c'
  rw [Matrix.mul_apply, Matrix.mul_apply]
  rcases i with a | a
  · rw [Finset.sum_eq_single (Sum.inl (a.1, a.2.1, c'.2.2)), Finset.sum_eq_single (cIdx a)]
    · simp only [VA_apply d hb, Sum.elim_inl, if_true, Matrix.map_apply, adPair, adSum, Matrix.fromBlocks_apply₁₁,
        adCell, adIdx, cIdx]
      by_cases h : a.2.1 = c'.2.1
      · have e : ((fun _ => 0, a.2.1, c'.2.2) : CellIdx 1 N) = c' := cell1_ext h rfl
        have e2 : ((fun _ => 0, a.2.1) : (Dir → Fin 1) × Dir) = (c'.1, c'.2.1) := Prod.ext (Subsingleton.elim _ _) h
        rw [if_pos e, if_pos e2, mul_comm]
      · rw [if_neg (fun e => h (congrArg (fun x : CellIdx 1 N => x.2.1) e)), if_neg (fun e => h (congrArg Prod.snd e))]
        simp
    · intro x _ hx
      rw [VA_apply d hb, Sum.elim_inl, if_neg (fun e => hx e.symm), zero_mul]
    · simp
    · intro x _ hx
      rcases x with x | x
      · rw [VA_apply d hb, Sum.elim_inl]
        by_cases h : cIdx x = c'
        · have : (adPair X K.b).map ((↑) : ℝ → ℂ) (Sum.inl a) (Sum.inl x) = 0 := by
            simp only [Matrix.map_apply, adPair, adSum, Matrix.fromBlocks_apply₁₁, adCell, adIdx]
            rw [if_neg, Complex.ofReal_zero]
            intro e
            refine hx (congrArg Sum.inl ?_)
            have h2 : x.2.2 = c'.2.2 := congrArg (fun x : CellIdx 1 N => x.2.2) h
            exact Prod.ext (congrArg Prod.fst e).symm (Prod.ext (congrArg Prod.snd e).symm h2)
          rw [this, zero_mul]
        · rw [if_neg h, mul_zero]
      · rw [VA_apply d hb, Sum.elim_inr, mul_zero]
    · simp
  · rw [Finset.sum_eq_zero, Finset.sum_eq_zero]
    · intro x _; rw [VA_apply d hb, Sum.elim_inr, zero_mul]
    · intro x _
      rcases x with x | x
      · simp [adPair, adSum]
      · rw [VA_apply d hb, Sum.elim_inr, mul_zero]

theorem VB_comm (d : Data0 K W0 X) : (adFun X K.b).map ((↑) : ℝ → ℂ) * (VB K X * (VB K X)ᴴ) =
    VB K X * (VB K X)ᴴ * (adFun X K.b).map ((↑) : ℝ → ℂ) := by
  refine proj_comm (YMFlow.Lib.Taylor.adFun_transpose X K.b) (YMFlow.Lib.Taylor.adFun_transpose X 1) ?_
  ext a a'
  rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_eq_single (a.1, a'.2), Finset.sum_eq_single (a'.1, a.2)]
  · simp [VB_apply d, adFun, adIdx, mul_comm]
  · intro x _ hx
    rw [VB_apply d, if_neg, zero_mul]
    exact fun e => hx (Prod.ext (Subsingleton.elim _ _) e.symm)
  · simp
  · intro x _ hx
    by_cases h : x.2 = a'.2
    · have : (adFun X K.b).map ((↑) : ℝ → ℂ) a x = 0 := by
        simp only [Matrix.map_apply, adFun, adIdx]
        rw [if_neg fun e => hx (Prod.ext e.symm h), Complex.ofReal_zero]
      rw [this, zero_mul]
    · rw [VB_apply d, if_neg h, mul_zero]
  · simp

end YMFlow.M2.Proofs.BlockSymbols
