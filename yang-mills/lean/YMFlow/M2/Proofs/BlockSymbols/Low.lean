module

public import YMFlow.M2.Proofs.BlockSymbols.LowM
public import YMFlow.M2.Proofs.BlockSymbols.Glow
public import YMFlow.M2.Proofs.BlockSymbols.Orth0
import YMFlow.Lib.Torus.PJ2

/-!
# x.blocksymbols: the lower bounds at `t = 0` (11:371-379), uniform in `ϑ`

`Gh = 𝒦̃̂ ⊕ 1`, `Dh = ∇̃̂ ⊕ 0`, `Nh ϑ F = (1-ϑ) + ϑF*F` with `F = 𝒜̂⁻¹` (so `F*F` is the symbol of `(𝒜𝒜*)⁻¹`),
`mlow k = min(1, |h|²/b²)`. `lowI`: `Gh + Nh Dh R Dh* Nh ≥ a·mlow(k)` at every `k`, and `≥ a(1-VV*)` at `k = 0`, `V = 𝒜̂(0)(0,0,·)`;
`lowII`: the same for `Dh* Nh Dh` with `V' = ℬ̂(0)(0,·)`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.BlockSymbols

open YMFlow YMFlow.M2 Matrix
open scoped Matrix

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

/-! ## Notation -/

section Defs

variable (K : Construction N ε) (W0 : LocalAction N c Cj) (X : Lie N)

def Dh (k : Dir → ℝ) : Matrix (CellIdx K.b N ⊕ CellIdx 1 N) (FunIdx K.b N) ℂ :=
  Matrix.fromRows (rs (gradTilde K.b X) k) 0

def Gh (k : Dir → ℝ) : Matrix (CellIdx K.b N ⊕ CellIdx 1 N) (CellIdx K.b N ⊕ CellIdx 1 N) ℂ :=
  Matrix.fromBlocks (rs (Ktilde K.b W0 X) k) 0 0 1

/-- The symbol of `(χ,φ) ↦ (0, χ, b⁻¹∇φ)`. -/
def Yh (k : Dir → ℝ) : Matrix (FreeIdx K.b N ⊕ (IntIdx K.b N ⊕ CellIdx 1 N)) (IntIdx K.b N ⊕ FunIdx 1 N) ℂ :=
  Matrix.fromRows 0 (Matrix.fromRows (Matrix.fromCols 1 0)
    (Matrix.fromCols 0 ((((K.b : ℝ)⁻¹ : ℝ) : ℂ) • YMFlow.Lib.Taylor.hcol k)))

def mlow (k : Dir → ℝ) : ℝ := min 1 (hSq k / (K.b : ℝ) ^ 2)

/-- The inclusion of `B` in the triples `(a,χ,B)`. -/
def EA : Matrix (FreeIdx K.b N ⊕ (IntIdx K.b N ⊕ CellIdx 1 N)) (CellIdx 1 N) ℂ :=
  Matrix.fromRows 0 (Matrix.fromRows 0 1)

/-- The inclusion of `φ` in the pairs `(χ,φ)`. -/
def EB : Matrix (IntIdx K.b N ⊕ FunIdx 1 N) (FunIdx 1 N) ℂ := Matrix.fromRows 0 1

/-- The low modes of `□`: `B ↦ 𝒜̂(0)(0,0,B) = b⁻²(B̄,0)`. -/
def VA : Matrix (CellIdx K.b N ⊕ CellIdx 1 N) (CellIdx 1 N) ℂ := rs (changeA K W0 X) 0 * EA K

/-- The low modes of `□'`: `φ ↦ ℬ̂(0)(0,φ) = b⁻²φ̄`. -/
def VB : Matrix (FunIdx K.b N) (FunIdx 1 N) ℂ := rs (changeB K.b X) 0 * EB K

end Defs

def Nh {ι κ : Type} [Fintype κ] [DecidableEq ι] (θ : ℝ) (F : Matrix κ ι ℂ) : Matrix ι ι ℂ :=
  ((1 - θ : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) + ((θ : ℝ) : ℂ) • (Fᴴ * F)

theorem nsq_sumElim {ι κ : Type} [Fintype ι] [Fintype κ] (u : ι → ℂ) (v : κ → ℂ) :
    nsq (Sum.elim u v) = nsq u + nsq v := by
  simp only [nsq_eq, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]

/-- The inverses of the symbols of `𝒜`, `ℬ`, with one constant. -/
structure Sy (K : Construction N ε) (W0 : LocalAction N c Cj) (X : Lie N) (α : ℝ)
    (Ai : (Dir → ℝ) → Matrix (FreeIdx K.b N ⊕ (IntIdx K.b N ⊕ CellIdx 1 N)) (CellIdx K.b N ⊕ CellIdx 1 N) ℂ)
    (Bi : (Dir → ℝ) → Matrix (IntIdx K.b N ⊕ FunIdx 1 N) (FunIdx K.b N) ℂ) : Prop where
  pos : 0 < α
  AAi : ∀ k, rs (changeA K W0 X) k * Ai k = 1
  AiA : ∀ k, Ai k * rs (changeA K W0 X) k = 1
  BBi : ∀ k, rs (changeB K.b X) k * Bi k = 1
  BiB : ∀ k, Bi k * rs (changeB K.b X) k = 1
  bA : ∀ k x, nsq (rs (changeA K W0 X) k *ᵥ x) ≤ α * nsq x
  bAi : ∀ k x, nsq (Ai k *ᵥ x) ≤ α * nsq x
  bB : ∀ k x, nsq (rs (changeB K.b X) k *ᵥ x) ≤ α * nsq x
  bBi : ∀ k x, nsq (Bi k *ᵥ x) ≤ α * nsq x

variable {K : Construction N ε} {W0 : LocalAction N c Cj} {X : Lie N} {c₀ α : ℝ}
  {Ai : (Dir → ℝ) → Matrix (FreeIdx K.b N ⊕ (IntIdx K.b N ⊕ CellIdx 1 N)) (CellIdx K.b N ⊕ CellIdx 1 N) ℂ}
  {Bi : (Dir → ℝ) → Matrix (IntIdx K.b N ⊕ FunIdx 1 N) (FunIdx K.b N) ℂ}

theorem mk_nonneg (k : Dir → ℝ) : 0 ≤ mlow K k := le_min zero_le_one (div_nonneg (Lib.Torus.hSq_nonneg k) (by positivity))

theorem hcol_zero : (YMFlow.Lib.Taylor.hcol 0 : Matrix (CellIdx 1 N) (FunIdx 1 N) ℂ) = 0 := by
  ext i j; simp [YMFlow.Lib.Taylor.hcol]

theorem nsq_hcol (k : Dir → ℝ) (φ : FunIdx 1 N → ℂ) : nsq (YMFlow.Lib.Taylor.hcol k *ᵥ φ) = hSq k * nsq φ := by
  rw [← qf_gram, YMFlow.Lib.Taylor.hcolH_mul_hcol]
  simp [qf, nsq, smul_mulVec, dotProduct_smul]

theorem nsq_Yh (k : Dir → ℝ) (y : IntIdx K.b N ⊕ FunIdx 1 N → ℂ) : mlow K k * nsq y ≤ nsq (Yh K k *ᵥ y) := by
  obtain ⟨χ, φ, rfl⟩ : ∃ χ φ, y = Sum.elim χ φ := ⟨_, _, (Sum.elim_comp_inl_inr y).symm⟩
  have e : Yh K k *ᵥ Sum.elim χ φ =
      Sum.elim (0 : FreeIdx K.b N → ℂ)
        (Sum.elim χ ((((K.b : ℝ)⁻¹ : ℝ) : ℂ) • (YMFlow.Lib.Taylor.hcol k *ᵥ φ))) := by
    rw [Yh, Matrix.fromRows_mulVec, Matrix.fromRows_mulVec, Matrix.fromCols_mulVec, Matrix.fromCols_mulVec,
      Sum.elim_comp_inl, Sum.elim_comp_inr, zero_mulVec, zero_mulVec, zero_mulVec, one_mulVec, add_zero, zero_add,
      smul_mulVec]
  have e0 : nsq (0 : FreeIdx K.b N → ℂ) = 0 := by simp [nsq]
  rw [e, nsq_sumElim, nsq_sumElim, nsq_sumElim, nsq_smul, nsq_hcol, e0]
  have h1 : mlow K k ≤ 1 := min_le_left _ _
  have h2 : mlow K k ≤ hSq k / (K.b : ℝ) ^ 2 := min_le_right _ _
  have h3 := mul_le_mul_of_nonneg_right h1 (nsq_nonneg χ)
  have h4 := mul_le_mul_of_nonneg_right h2 (nsq_nonneg φ)
  have e1 : (K.b : ℝ)⁻¹ ^ 2 * (hSq k * nsq φ) = hSq k / (K.b : ℝ) ^ 2 * nsq φ := by rw [inv_pow]; ring
  rw [e1]; linarith

/-- `D̂ψ = 𝒜̂Ŷℬ̂⁻¹ψ`. -/
theorem D_eq (d : Data0 K W0 X) (s : Sy K W0 X α Ai Bi) (k : Dir → ℝ) :
    Dh K X k = rs (changeA K W0 X) k * (Yh K k * Bi k) := by
  have h := sym_second d k
  rw [← Matrix.mul_assoc]
  show Dh K X k = rs (changeA K W0 X) k * Yh K k * Bi k
  rw [show rs (changeA K W0 X) k * Yh K k = Dh K X k * rs (changeB K.b X) k from h.symm, Matrix.mul_assoc, s.BBi,
    Matrix.mul_one]

theorem AiD (d : Data0 K W0 X) (s : Sy K W0 X α Ai Bi) (k : Dir → ℝ) : Ai k * Dh K X k = Yh K k * Bi k := by
  rw [D_eq d s k, ← Matrix.mul_assoc, s.AiA, Matrix.one_mul]

/-- `m(k)|ψ|² ≤ α²|D̂ψ|²`. -/
theorem psi_low (d : Data0 K W0 X) (s : Sy K W0 X α Ai Bi) (k : Dir → ℝ) (ψ : FunIdx K.b N → ℂ) :
    mlow K k * nsq ψ ≤ α ^ 2 * nsq (Dh K X k *ᵥ ψ) := by
  have h1 := s.bAi k (Dh K X k *ᵥ ψ)
  rw [mulVec_mulVec, AiD d s k, ← mulVec_mulVec] at h1
  have h2 := (nsq_Yh k (Bi k *ᵥ ψ)).trans h1
  have h3 := s.bB k (Bi k *ᵥ ψ)
  rw [mulVec_mulVec, s.BBi, one_mulVec] at h3
  have h4 := mul_le_mul_of_nonneg_left h3 (mk_nonneg (K := K) k)
  have h5 := mul_le_mul_of_nonneg_left h2 s.pos.le
  nlinarith

theorem Yh_zero_EB : Yh K (0 : Dir → ℝ) * EB (N := N) K = 0 := by
  rw [Yh, EB, hcol_zero]
  ext i j
  rcases i with i | i | i <;> simp [Matrix.mul_apply, Fintype.sum_sum_type]

/-- At `k = 0` every `ψ` is the sum of a low mode and of a part controlled by `D̂ψ`. -/
theorem psi_zero (d : Data0 K W0 X) (s : Sy K W0 X α Ai Bi) (ψ : FunIdx K.b N → ℂ) :
    ∃ (χ' : FunIdx K.b N → ℂ) (φ : FunIdx 1 N → ℂ), ψ = χ' + VB K X *ᵥ φ ∧ Dh K X 0 *ᵥ χ' = Dh K X 0 *ᵥ ψ ∧
      nsq χ' ≤ α ^ 2 * nsq (Dh K X 0 *ᵥ ψ) := by
  obtain ⟨χ, φ, hy⟩ : ∃ χ φ, Bi 0 *ᵥ ψ = Sum.elim χ φ := ⟨_, _, (Sum.elim_comp_inl_inr _).symm⟩
  have e1 : Sum.elim χ φ = Sum.elim χ 0 + EB K *ᵥ φ := by
    ext i; rcases i with i | i <;> simp [EB, Matrix.fromRows_mulVec]
  have e2 : ψ = rs (changeB K.b X) 0 *ᵥ Sum.elim χ 0 + VB K X *ᵥ φ := by
    rw [VB, ← mulVec_mulVec, ← mulVec_add, ← e1, ← hy, mulVec_mulVec, s.BBi, one_mulVec]
  have e3 : Dh K X 0 * VB K X = 0 := by
    rw [VB, D_eq d s 0]
    have : rs (changeA K W0 X) 0 * (Yh K 0 * Bi 0) * (rs (changeB K.b X) 0 * EB K) =
        rs (changeA K W0 X) 0 * (Yh K 0 * ((Bi 0 * rs (changeB K.b X) 0) * EB K)) := by simp only [Matrix.mul_assoc]
    rw [this, s.BiB, Matrix.one_mul, Yh_zero_EB, Matrix.mul_zero]
  have e4 : Dh K X 0 *ᵥ (rs (changeB K.b X) 0 *ᵥ Sum.elim χ 0) = Dh K X 0 *ᵥ ψ := by
    conv_rhs => rw [e2, mulVec_add, mulVec_mulVec _ _ (VB K X), e3, zero_mulVec, add_zero]
  refine ⟨_, φ, e2, e4, ?_⟩
  have h1 := s.bAi 0 (Dh K X 0 *ᵥ ψ)
  have e5 : Ai 0 *ᵥ (Dh K X 0 *ᵥ ψ) =
      Sum.elim (0 : FreeIdx K.b N → ℂ) (Sum.elim χ (0 : CellIdx 1 N → ℂ)) := by
    rw [mulVec_mulVec, AiD d s 0, ← mulVec_mulVec, hy, Yh, hcol_zero, Matrix.fromRows_mulVec, Matrix.fromRows_mulVec,
      Matrix.fromCols_mulVec, Matrix.fromCols_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, smul_zero, zero_mulVec,
      zero_mulVec, zero_mulVec, zero_mulVec, one_mulVec, add_zero, add_zero]
  have e0 : ∀ {ι : Type} [Fintype ι], nsq (0 : ι → ℂ) = 0 := by intro ι _; simp [nsq]
  rw [e5, nsq_sumElim, nsq_sumElim, e0, e0] at h1
  have h2 := s.bB 0 (Sum.elim χ 0)
  rw [nsq_sumElim, e0] at h2
  have := mul_le_mul_of_nonneg_left h1 s.pos.le
  nlinarith

/-! ## The low modes of `□` -/

theorem EA_mulVec (B : CellIdx 1 N → ℂ) : EA K *ᵥ B = eBv K.b B := by
  ext i; rcases i with i | i | i <;> simp [EA, eBv, Matrix.fromRows_mulVec]

theorem VA_mulVec (d : Data0 K W0 X) (hb : 0 < K.b) (B : CellIdx 1 N → ℂ) :
    VA K W0 X *ᵥ B = (((K.b : ℂ) ^ 2)⁻¹) • fBv K.b B := by
  rw [VA, ← mulVec_mulVec, EA_mulVec, A_eBv d hb]

theorem mulVec_ext {ι κ : Type} [Fintype κ] {M M' : Matrix ι κ ℂ} (h : ∀ v, M *ᵥ v = M' *ᵥ v) : M = M' := by
  classical
  ext i j
  simpa using congrFun (h (Pi.single j 1)) i

theorem DVA (d : Data0 K W0 X) (hb : 0 < K.b) : (Dh K X 0)ᴴ * VA K W0 X = 0 := by
  refine mulVec_ext fun B => ?_
  rw [← mulVec_mulVec, VA_mulVec d hb, mulVec_smul, zero_mulVec]
  have h : star ((Dh K X 0)ᴴ *ᵥ fBv K.b B) = 0 := by
    refine dotProduct_eq_zero _ fun ψ => ?_
    rw [← dot_mulVec_adj]; exact orth_v hb X B ψ
  rw [star_eq_zero.1 h, smul_zero]

theorem AiVA (s : Sy K W0 X α Ai Bi) : Ai 0 * VA K W0 X = EA K := by
  rw [VA, ← Matrix.mul_assoc, s.AiA, Matrix.one_mul]

theorem BiVB (s : Sy K W0 X α Ai Bi) : Bi 0 * VB K X = EB K := by
  rw [VB, ← Matrix.mul_assoc, s.BiB, Matrix.one_mul]

/-- `D̂*N̂` vanishes on the low modes. -/
theorem DNVA (d : Data0 K W0 X) (hb : 0 < K.b) (s : Sy K W0 X α Ai Bi) (θ : ℝ) :
    (Dh K X 0)ᴴ * (Nh θ (Ai 0) * VA K W0 X) = 0 := by
  have h1 : (Dh K X 0)ᴴ * ((Ai 0)ᴴ * EA K) = 0 := by
    rw [← Matrix.mul_assoc, ← conjTranspose_mul, AiD d s 0, conjTranspose_mul, Matrix.mul_assoc]
    have : (Yh K (0 : Dir → ℝ))ᴴ * EA (N := N) K = 0 := by
      rw [Yh, EA, hcol_zero]
      ext i j
      simp [Matrix.mul_apply, Fintype.sum_sum_type]
    rw [this, Matrix.mul_zero]
  rw [Nh, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_assoc, AiVA s, Matrix.mul_add,
    Matrix.mul_smul, Matrix.mul_smul, DVA d hb, h1, smul_zero, smul_zero, add_zero]

theorem GVA (d : Data1 K W0 X c₀) (s : Sy K W0 X α Ai Bi) : Gh K W0 X 0 * VA K W0 X = 0 := by
  have h := rs_block d 0
  rw [rs_Kc_zero d, smul_zero] at h
  have h1 : (rs (changeA K W0 X) 0)ᴴ * (Gh K W0 X 0 * VA K W0 X) = 0 := by
    have e : (rs (changeA K W0 X) 0)ᴴ * (Gh K W0 X 0 * VA K W0 X) =
        ((rs (changeA K W0 X) 0)ᴴ * (Gh K W0 X 0 * rs (changeA K W0 X) 0)) * EA K := by
      simp only [VA, Matrix.mul_assoc]
    rw [e]
    simp only [Gh]
    rw [h, EA]
    ext i j
    rcases i with i | i | i <;> simp [Matrix.mul_apply, Fintype.sum_sum_type]
  have h2 := congrArg (fun M => (Ai 0)ᴴ * M) h1
  simpa only [← Matrix.mul_assoc, ← conjTranspose_mul, s.AAi, conjTranspose_one, Matrix.one_mul, Matrix.mul_zero] using h2

/-! ## The bounds of `□` -/

/-- The constant of the two lower bounds. -/
def cLow (α c₀ : ℝ) : ℝ := 8 * (1 + α) ^ 2 * α ^ 2 + (8 * (1 + α) ^ 4 + 2) * (α / c₀)

theorem nbdA (s : Sy K W0 X α Ai Bi) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (k : Dir → ℝ) :
    NBd (Nh θ (Ai k)) (1 + α) := nbd_path (s.AAi k) s.pos (s.bAi k) (s.bA k) hθ

theorem nbdB (s : Sy K W0 X α Ai Bi) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (k : Dir → ℝ) :
    NBd (Nh θ (Bi k)) (1 + α) := nbd_path (s.BBi k) s.pos (s.bBi k) (s.bB k) hθ

theorem qf_Gh_nonneg (d : Data1 K W0 X c₀) (hb : 0 < K.b) (k : Dir → ℝ) (w : CellIdx K.b N ⊕ CellIdx 1 N → ℂ) :
    0 ≤ qf (Gh K W0 X k) w := by
  obtain ⟨a, B, z, -, -, h⟩ := glow_core d hb k w
  have h1 := d.c0
  have h2 := Lib.Torus.hSq_nonneg k
  exact (add_nonneg (mul_nonneg h1.le (nsq_nonneg a)) (mul_nonneg (by positivity) (nsq_nonneg B))).trans h

/-- The arithmetic of the two bounds. -/
theorem low_arith {m μ g y z x t : ℝ} (hα : 0 < α) (hc : 0 < c₀) (hμ : μ = m / α ^ 2) (hg : 0 ≤ g) (hy : 0 ≤ y)
    (hz : m * z ≤ α / c₀ * g) (hx : μ * x ≤ 4 * (1 + α) ^ 2 * y + 4 * (1 + α) ^ 4 * μ * z)
    (ht : m * t ≤ 2 * (m * x) + 2 * (m * z)) : m * t ≤ cLow α c₀ * (g + y) := by
  have h1 : m * x ≤ 4 * (1 + α) ^ 2 * α ^ 2 * y + 4 * (1 + α) ^ 4 * (m * z) := by
    have h2 := mul_le_mul_of_nonneg_left hx (sq_nonneg α)
    have e1 : α ^ 2 * (μ * x) = m * x := by rw [hμ]; field_simp
    have e2 : α ^ 2 * (4 * (1 + α) ^ 2 * y + 4 * (1 + α) ^ 4 * μ * z) =
        4 * (1 + α) ^ 2 * α ^ 2 * y + 4 * (1 + α) ^ 4 * (m * z) := by rw [hμ]; field_simp
    rwa [e1, e2] at h2
  have h3 := mul_le_mul_of_nonneg_left hz (show 0 ≤ 8 * (1 + α) ^ 4 + 2 by positivity)
  have h4 : 0 ≤ 8 * (1 + α) ^ 2 * α ^ 2 * g := by positivity
  have h5 : 0 ≤ (8 * (1 + α) ^ 4 + 2) * (α / c₀) * y := by positivity
  have e : cLow α c₀ * (g + y) = 8 * (1 + α) ^ 2 * α ^ 2 * y + (8 * (1 + α) ^ 4 + 2) * (α / c₀ * g) +
      8 * (1 + α) ^ 2 * α ^ 2 * g + (8 * (1 + α) ^ 4 + 2) * (α / c₀) * y := by rw [cLow]; ring
  rw [e]; nlinarith

/-- `□`, every `k`. -/
theorem boxI_k (d : Data1 K W0 X c₀) (hb : 0 < K.b) (s : Sy K W0 X α Ai Bi) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    (k : Dir → ℝ) (w : CellIdx K.b N ⊕ CellIdx 1 N → ℂ) : mlow K k * nsq w ≤
      cLow α c₀ * (qf (Gh K W0 X k) w + nsq ((Dh K X k)ᴴ *ᵥ (Nh θ (Ai k) *ᵥ w))) := by
  obtain ⟨a, B, χ, -, hw, hg⟩ := glow_core d hb k w
  have hm := mk_nonneg (K := K) k
  have hα := s.pos
  have hc := d.c0
  set z := rs (changeA K W0 X) k *ᵥ Sum.elim a (Sum.elim 0 B)
  have hw' : w = Dh K X k *ᵥ χ + 0 + z := by rw [hw, add_zero, add_comm]; rfl
  have hy := young_core (nbdA s hθ k) hw' (by simp) (μ := mlow K k / α ^ 2) (by positivity)
    ⟨χ, rfl, by rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), mul_comm (nsq _)]; exact psi_low d.d0 s k χ⟩
  refine low_arith hα hc rfl (qf_Gh_nonneg d hb k w) (nsq_nonneg _) ?_ hy ?_
  · have h1 := s.bA k (Sum.elim a (Sum.elim 0 B))
    rw [nsq_elim3] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 hm
    have h3 : mlow K k * (nsq a + nsq B) ≤ c₀⁻¹ * qf (Gh K W0 X k) w := by
      rw [le_inv_mul_iff₀ hc]
      refine le_trans ?_ hg
      have m1 : mlow K k ≤ 1 := min_le_left _ _
      have m2 : mlow K k ≤ hSq k / (K.b : ℝ) ^ 2 := min_le_right _ _
      have h4 := mul_le_mul_of_nonneg_right m1 (nsq_nonneg a)
      have h5 := mul_le_mul_of_nonneg_right m2 (nsq_nonneg B)
      have h6 := mul_le_mul_of_nonneg_left (add_le_add h4 h5) hc.le
      calc _ = c₀ * (mlow K k * nsq a + mlow K k * nsq B) := by ring
        _ ≤ _ := h6
        _ = _ := by ring
    have h7 := mul_le_mul_of_nonneg_left h3 hα.le
    calc mlow K k * nsq z ≤ mlow K k * (α * (nsq a + nsq B)) := h2
      _ = α * (mlow K k * (nsq a + nsq B)) := by ring
      _ ≤ _ := h7
      _ = _ := by ring
  · have h1 := mul_le_mul_of_nonneg_left (nsq_add_le (Dh K X k *ᵥ χ) z) hm
    rw [hw', add_zero]; linarith

/-- `□` at `k = 0`. -/
theorem boxI_0 (d : Data1 K W0 X c₀) (hb : 0 < K.b) (s : Sy K W0 X α Ai Bi) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    (w : CellIdx K.b N ⊕ CellIdx 1 N → ℂ) : ∃ B : CellIdx 1 N → ℂ, nsq (w - VA K W0 X *ᵥ B) ≤
      cLow α c₀ * (qf (Gh K W0 X 0) w + nsq ((Dh K X 0)ᴴ *ᵥ (Nh θ (Ai 0) *ᵥ w))) := by
  obtain ⟨a, B, χ, -, hw, hg⟩ := glow_core d hb 0 w
  have hα := s.pos
  have hc := d.c0
  set z := rs (changeA K W0 X) 0 *ᵥ Sum.elim a 0
  have ea : Sum.elim a (Sum.elim 0 B) = EA K *ᵥ B + Sum.elim a (0 : IntIdx K.b N ⊕ CellIdx 1 N → ℂ) := by
    ext i; rcases i with i | i | i <;> simp [EA, Matrix.fromRows_mulVec]
  have hw' : w = Dh K X 0 *ᵥ χ + VA K W0 X *ᵥ B + z := by
    rw [hw, ea, mulVec_add, mulVec_mulVec]
    show VA K W0 X *ᵥ B + z + Dh K X 0 *ᵥ χ = _
    abel
  obtain ⟨χ', -, -, hχ, hχ2⟩ := psi_zero d.d0 s χ
  have hy := young_core (nbdA s hθ 0) hw' (by rw [mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc, DNVA d.d0 hb s, zero_mulVec])
    (μ := 1 / α ^ 2) (by positivity)
    ⟨χ', hχ, by rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), mul_comm (nsq _), one_mul]; exact hχ2⟩
  refine ⟨B, ?_⟩
  have h := low_arith (m := 1) (t := nsq (w - VA K W0 X *ᵥ B)) hα hc rfl (qf_Gh_nonneg d hb 0 w) (nsq_nonneg _) ?_ hy ?_
  · rwa [one_mul] at h
  · have h1 := s.bA 0 (Sum.elim a 0)
    have e0 : nsq (0 : IntIdx K.b N ⊕ CellIdx 1 N → ℂ) = 0 := by simp [nsq]
    rw [nsq_sumElim, e0, add_zero] at h1
    have h3 : nsq a ≤ c₀⁻¹ * qf (Gh K W0 X 0) w := by
      rw [le_inv_mul_iff₀ hc]
      refine le_trans (le_add_of_nonneg_right ?_) hg
      exact mul_nonneg (by have := Lib.Torus.hSq_nonneg (0 : Dir → ℝ); positivity) (nsq_nonneg B)
    have h7 := mul_le_mul_of_nonneg_left h3 hα.le
    rw [one_mul]
    calc nsq z ≤ α * nsq a := h1
      _ ≤ _ := h7
      _ = _ := by ring
  · have h1 := nsq_add_le (Dh K X 0 *ᵥ χ) z
    have e : w - VA K W0 X *ᵥ B = Dh K X 0 *ᵥ χ + z := by rw [hw']; abel
    rw [e]; linarith

end YMFlow.M2.Proofs.BlockSymbols
