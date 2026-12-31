module

public import YMFlow.M2.Proofs.BlockSymbols.Orth0
public import YMFlow.M2.Proofs.BlockSymbols.OrthSum
import YMFlow.Lib.Torus.PJ2

/-!
# x.blocksymbols: (e.blockform) and the bounds of x.covops at `t = 0`

`𝒜̂ᴴ(𝒦̃̂ ⊕ 1)𝒜̂ = 𝒞̂⁻¹ ⊕ 0 ⊕ b⁻²𝒦̂` (l.changevariables), `𝒞̂⁻¹ ≥ c₀`, and for the coarse `𝒦̂` (x.covops, 11:297):
`𝒦̂` is Hermitian, `𝒦̂ĥ = 0`, `𝒦̂ ≥ c₀|h|²` on the orthogonal complement of the range of `ĥ`, `𝒦̂ ≥ 0`, `𝒦̂(0) = 0`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.BlockSymbols

open YMFlow YMFlow.M2 Matrix
open scoped Matrix ComplexOrder

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

section General

variable {ι ι' κ κ' : Type} [Fintype ι] [Fintype ι'] {adE : Matrix ι ι ℝ} {adE' : Matrix ι' ι' ℝ}

theorem rs_adj (hC : Covariant.Stmt) (h1 : adE.transpose = -adE) (h2 : adE'.transpose = -adE')
    {O : TKernel ι ι'} {Oz : Pt ℤ → Fin 3 → Matrix ι ι' ℝ} (hO : O.IsCovariantWith adE adE' Oz) :
    IsCov adE' adE O.adj ∧ ∀ k, rs O.adj k = (rs O k)ᴴ := by
  have hZ : (0 : TKernel ι' ι').IsCovariantWith adE' adE' (fun z n => if z = 0 ∧ n = 0 then 0 else 0) :=
    YMFlow.Lib.Taylor.isCovariantWith_const 0 (by simp) (fun n y y' => by simp)
  have P := hC.2.1 ι ι' ι' adE adE' adE' h1 h2 h2 O 0 Oz _ hO hZ
  refine ⟨P.2.1, fun k => ?_⟩
  obtain ⟨Pz, hP⟩ := P.2.1
  have e := P.2.2.1 Pz hP 0 k
  rwa [sym0_eq hP, sym0_eq hO] at e

omit [Fintype ι] [Fintype ι'] in
theorem rs_tkSum (O : TKernel ι ι') (O' : TKernel κ κ') (k : Dir → ℝ) :
    rs (tkSum O O') k = Matrix.fromBlocks (rs O k) 0 0 (rs O' k) := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> simp [rs, tkSum]

theorem qf_of_psd [DecidableEq ι] {M : Matrix ι ι ℂ} {a : ℝ} (h : (M - (a : ℂ) • (1 : Matrix ι ι ℂ)).PosSemidef)
    (v : ι → ℂ) : a * nsq v ≤ qf M v := by
  have h1 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp h).2 v
  rw [Complex.nonneg_iff] at h1
  have e : (star v ⬝ᵥ ((M - (a : ℂ) • 1) *ᵥ v)).re = qf M v - a * nsq v := by
    simp [qf, nsq, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul]
  linarith [h1.1, e]

end General

/-- The clauses of x.covops and l.changevariables read at `t = 0` for one `X`, with the constant `c₀`. -/
structure Data1 (K : Construction N ε) (W0 : LocalAction N c Cj) (X : Lie N) (c₀ : ℝ) : Prop where
  d0 : Data0 K W0 X
  c0 : 0 < c₀
  Kt : IsCov (adCell X K.b) (adCell X K.b) (Ktilde K.b W0 X)
  Kc : IsCov (adCell X 1) (adCell X 1) (Kcoarse W0 X)
  Ci : IsCov (adFree X K.b) (adFree X K.b) (CinvOp K W0 X)
  KcSum : IsCov (adCell X 1) (adCell X 1) (Kcoarse W0 X + (gradCoarse X).mul (gradCoarse X).adj)
  KcSelf : (Kcoarse W0 X).adj = Kcoarse W0 X
  CiLow : ∀ Pz, (CinvOp K W0 X).IsCovariantWith (adFree X K.b) (adFree X K.b) Pz →
    ∀ k, (tSymbol Pz 0 k - (c₀ : ℂ) • (1 : Matrix (FreeIdx K.b N) (FreeIdx K.b N) ℂ)).PosSemidef
  KcGrad : (Kcoarse W0 X).mul (gradCoarse X) = 0
  KcLow : ∀ Pz, (Kcoarse W0 X + (gradCoarse X).mul (gradCoarse X).adj).IsCovariantWith
      (adCell X 1) (adCell X 1) Pz →
    ∀ k, (tSymbol Pz 0 k - ((c₀ * hSq k : ℝ) : ℂ) • (1 : Matrix (CellIdx 1 N) (CellIdx 1 N) ℂ)).PosSemidef
  block : (changeA K W0 X).adj.mul ((tkSum (Ktilde K.b W0 X) TKernel.one).mul (changeA K W0 X)) =
    tkSum (CinvOp K W0 X)
      (tkSum (0 : TKernel (IntIdx K.b N) (IntIdx K.b N)) (((K.b : ℝ) ^ 2)⁻¹ • Kcoarse W0 X))

theorem data1 (K : Construction N ε) (hC : Covariant.Stmt) (hCV : ChangeVariables.Stmt N ε K)
    (hCO : CovOps.Stmt N ε K) (q : ℕ) (hq : 1 ≤ q) (Fd : PertFlow K q) :
    ∃ c₀ : ℝ, ∀ X : Lie N, ‖X‖ = 1 → Data1 K (Fd.Winf 0) X c₀ := by
  obtain ⟨c₀, hc0, hc⟩ := hCO q hq Fd
  refine ⟨c₀, fun X hX => ?_⟩
  have h := hc X hX
  have v := hCV q hq Fd X hX
  refine ⟨data0 K hC hCV hCO q hq Fd X hX, hc0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact h.1.1
  · exact h.1.2.1
  · exact h.1.2.2.2.2.2.1
  · exact h.1.2.2.2.2.2.2.1
  · exact h.2.2.1.2.1
  · exact h.2.2.2.1
  · exact h.2.2.2.2.1.2.2
  · exact h.2.2.2.2.2.1
  · exact v.2.2.2.2.2.2.1

section

variable {K : Construction N ε} {W0 : LocalAction N c Cj} {X : Lie N} {c₀ : ℝ}

/-- **(e.blockform) at `t = 0`**: `𝒜̂ᴴ(𝒦̃̂ ⊕ 1)𝒜̂ = 𝒞̂⁻¹ ⊕ 0 ⊕ b⁻²𝒦̂`. -/
theorem rs_block (d : Data1 K W0 X c₀) (k : Dir → ℝ) :
    (rs (changeA K W0 X) k)ᴴ * (Matrix.fromBlocks (rs (Ktilde K.b W0 X) k) 0 0 1 * rs (changeA K W0 X) k) =
      Matrix.fromBlocks (rs (CinvOp K W0 X) k) 0 0
        (Matrix.fromBlocks 0 0 0 ((((K.b : ℝ) ^ 2)⁻¹ : ℝ) • rs (Kcoarse W0 X) k)) := by
  obtain ⟨Az, hA⟩ := d.d0.covA
  obtain ⟨Tz, hT⟩ := d.Kt
  have hOne : (TKernel.one : TKernel (CellIdx 1 N) (CellIdx 1 N)).IsCovariantWith (adCell X 1) (adCell X 1)
      (fun z n => if z = 0 ∧ n = 0 then 1 else 0) :=
    YMFlow.Lib.Taylor.isCovariantWith_const 1 (by simp) (fun n y y' => by simp [TKernel.one])
  have hS := YMFlow.Lib.Misc.cov_blk hT hOne
  have m1 := rs_mul d.d0.hC (anti_pair X K.b) (anti_pair X K.b) (YMFlow.Lib.SUChart.anti_triple X K.b) hS hA
  obtain ⟨Pz, hP⟩ := m1.1
  have a1 := rs_adj d.d0.hC (anti_pair X K.b) (YMFlow.Lib.SUChart.anti_triple X K.b) hA
  obtain ⟨Qz, hQ⟩ := a1.1
  have m2 := rs_mul d.d0.hC (YMFlow.Lib.SUChart.anti_triple X K.b) (anti_pair X K.b) (YMFlow.Lib.SUChart.anti_triple X K.b) hQ hP
  have e := m2.2 k
  rw [d.block, m1.2, a1.2, rs_tkSum, rs_tkSum, rs_tkSum, rs_one, rs_zero, rs_smul] at e
  exact e.symm

theorem rs_Kc_herm (d : Data1 K W0 X c₀) (k : Dir → ℝ) : (rs (Kcoarse W0 X) k)ᴴ = rs (Kcoarse W0 X) k := by
  obtain ⟨Kz, hK⟩ := d.Kc
  have a := (rs_adj d.d0.hC (YMFlow.Lib.Taylor.adCell_transpose X 1) (YMFlow.Lib.Taylor.adCell_transpose X 1)
    hK).2 k
  rw [d.KcSelf] at a
  exact a.symm

theorem rs_Kc_hcol (d : Data1 K W0 X c₀) (k : Dir → ℝ) :
    rs (Kcoarse W0 X) k * YMFlow.Lib.Taylor.hcol (N := N) k = (0 : Matrix (CellIdx 1 N) (FunIdx 1 N) ℂ) := by
  obtain ⟨Kz, hK⟩ := d.Kc
  obtain ⟨Gz, hG⟩ := YMFlow.Lib.Taylor.gradCoarse_cov X
  have m := rs_mul d.d0.hC (YMFlow.Lib.Taylor.adCell_transpose X 1) (YMFlow.Lib.Taylor.adCell_transpose X 1)
    (YMFlow.Lib.Taylor.adFun_transpose X 1) hK hG
  have e := m.2 k
  rw [d.KcGrad, rs_zero, ← sym0_eq hG, (YMFlow.Lib.Taylor.tSymbol_gradCoarse X hG k).1] at e
  exact e.symm

theorem rs_KcSum (d : Data1 K W0 X c₀) (k : Dir → ℝ) :
    rs (Kcoarse W0 X + (gradCoarse X).mul (gradCoarse X).adj) k =
      rs (Kcoarse W0 X) k + YMFlow.Lib.Taylor.hcol k * (YMFlow.Lib.Taylor.hcol k)ᴴ := by
  obtain ⟨Kz, hK⟩ := d.Kc
  obtain ⟨Gz, hG⟩ := YMFlow.Lib.Taylor.gradCoarse_cov X
  have a := rs_adj d.d0.hC (YMFlow.Lib.Taylor.adCell_transpose X 1) (YMFlow.Lib.Taylor.adFun_transpose X 1) hG
  obtain ⟨Hz, hH⟩ := a.1
  have m := rs_mul d.d0.hC (YMFlow.Lib.Taylor.adCell_transpose X 1) (YMFlow.Lib.Taylor.adFun_transpose X 1)
    (YMFlow.Lib.Taylor.adCell_transpose X 1) hG hH
  obtain ⟨Mz, hM⟩ := m.1
  have hg : rs (gradCoarse X) k = YMFlow.Lib.Taylor.hcol k := by
    rw [← sym0_eq hG]; exact (YMFlow.Lib.Taylor.tSymbol_gradCoarse X hG k).1
  rw [rs_add d.d0.hC hK hM, m.2, a.2, hg]

theorem qf_hhH (k : Dir → ℝ) (v : CellIdx 1 N → ℂ) :
    qf (YMFlow.Lib.Taylor.hcol k * (YMFlow.Lib.Taylor.hcol k)ᴴ) v =
      nsq ((YMFlow.Lib.Taylor.hcol k)ᴴ *ᵥ v) := by
  rw [qf, ← Matrix.mulVec_mulVec, dot_mulVec_adj, nsq]

/-- **11:297**: `𝒦̂ ≥ c₀|h|²` on the orthogonal complement of the range of `ĥ`. -/
theorem qf_Kc_low (d : Data1 K W0 X c₀) (k : Dir → ℝ) (v : CellIdx 1 N → ℂ)
    (hv : (YMFlow.Lib.Taylor.hcol k)ᴴ *ᵥ v = 0) : c₀ * hSq k * nsq v ≤ qf (rs (Kcoarse W0 X) k) v := by
  obtain ⟨Pz, hP⟩ := d.KcSum
  have h := qf_of_psd (d.KcLow Pz hP k) v
  rw [sym0_eq hP, rs_KcSum d, qf, Matrix.add_mulVec, dotProduct_add, Complex.add_re, ← qf, ← qf, qf_hhH, hv]
    at h
  simpa [nsq] using h

theorem qf_Ci_low (d : Data1 K W0 X c₀) (k : Dir → ℝ) (a : FreeIdx K.b N → ℂ) :
    c₀ * nsq a ≤ qf (rs (CinvOp K W0 X) k) a := by
  obtain ⟨Pz, hP⟩ := d.Ci
  have h := qf_of_psd (d.CiLow Pz hP k) a
  rwa [sym0_eq hP] at h

end

end YMFlow.M2.Proofs.BlockSymbols
