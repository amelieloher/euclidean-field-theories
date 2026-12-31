module

public import YMFlow.M2.Proofs.BlockSymbols.Grad0
public import YMFlow.Lib.Misc.Misc17
public import YMFlow.Lib.SUChart.XM2
import YMFlow.Lib.OneStep.OneStep01

/-!
# x.blocksymbols: the second identity of l.changevariables at `t = 0`

`𝒜⁻¹(∇̃ ⊕ 0)ℬ = 𝒴` with `𝒴(χ,φ) = (0, χ, b⁻¹∇^{(t)}φ)` (11:317) gives, for the symbols at `t = 0`,
`(∇̃̂ ⊕ 0)ℬ̂ = 𝒜̂𝒴̂` at every `k`. The symbols of `ℬ` and `𝒴` are explicit (11:311, x.covops).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.BlockSymbols

open YMFlow YMFlow.M2
open scoped Matrix

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

/-- The symbol of a `t`-kernel whose row `y = 0` at `t⁰` is concentrated at `z = 0`. -/
theorem rs_of_const {ι ι' : Type} (O : TKernel ι ι') (h : ∀ z : Pt ℤ, z ≠ 0 → O 0 0 z = 0) (k : Dir → ℝ) :
    rs O k = fun i j => ((O 0 0 0 i j : ℝ) : ℂ) := by
  ext i j
  simp only [rs]
  rw [tsum_eq_single 0 (fun z hz => by simp [h z hz])]
  simp [Lib.OneStep.ewave_zero]

theorem rs_injInt (b : ℕ) (k : Dir → ℝ) (a : FunIdx b N) (c : IntIdx b N) :
    rs (injInt b N) k a c = if a = c.1 then 1 else 0 := by
  rw [rs_of_const _ (fun z hz => by funext i j; simp [injInt, Ne.symm hz])]
  simp only [injInt, true_and]
  split_ifs <;> simp

theorem rs_barExt (b : ℕ) (k : Dir → ℝ) (a : FunIdx b N) (a' : FunIdx 1 N) :
    rs (barExt b N) k a a' = if a.2 = a'.2 then 1 else 0 := by
  rw [rs_of_const _ (fun z hz => by funext i j; simp [barExt, Ne.symm hz])]
  simp only [barExt, true_and]
  split_ifs <;> simp

theorem rs_chiMap (b : ℕ) (k : Dir → ℝ) (c : IntIdx b N) (a' : CellIdx 1 N) :
    rs (chiMap b N) k c a' = if c.1.2 = a'.2.2 then (((c.1.1 a'.2.1 : ℕ) : ℂ) / b) else 0 := by
  rw [rs_of_const _ (fun z hz => by funext i j; simp [chiMap, Ne.symm hz])]
  simp only [chiMap, true_and]
  split_ifs <;> simp

/-- The data of x.covops and l.changevariables used at `t = 0`, for one `X`. -/
structure Data0 (K : Construction N ε) (W0 : LocalAction N c Cj) (X : Lie N) : Prop where
  hC : Covariant.Stmt
  gradT : IsCov (adCell X K.b) (adFun X K.b) (gradTilde K.b X)
  injInt : ConstCov (adFun X K.b) (adInt X K.b) (injInt K.b N)
  barExt : ConstCov (adFun X K.b) (adFun X 1) (barExt K.b N)
  chiMap : ConstCov (adInt X K.b) (adCell X 1) (chiMap K.b N)
  covA : IsCov (adPair X K.b) (adTriple X K.b) (changeA K W0 X)
  invA : HasCovInv (adPair X K.b) (adTriple X K.b) (changeA K W0 X)
  covB : IsCov (adFun X K.b) (adFunPair X K.b) (changeB K.b X)
  second : ∀ Ainv : TKernel (FreeIdx K.b N ⊕ (IntIdx K.b N ⊕ CellIdx 1 N)) (CellIdx K.b N ⊕ CellIdx 1 N),
      IsCov (adTriple X K.b) (adPair X K.b) Ainv →
      (changeA K W0 X).mul Ainv = TKernel.one → Ainv.mul (changeA K W0 X) = TKernel.one →
      Ainv.mul ((TKernel.fromRows (gradTilde K.b X) (0 : TKernel (CellIdx 1 N) (FunIdx K.b N))).mul
          (changeB K.b X)) =
        TKernel.fromRows (0 : TKernel (FreeIdx K.b N) (IntIdx K.b N ⊕ FunIdx 1 N))
          (TKernel.fromRows (TKernel.fromCols TKernel.one (0 : TKernel (IntIdx K.b N) (FunIdx 1 N)))
            (TKernel.fromCols (0 : TKernel (CellIdx 1 N) (IntIdx K.b N)) ((K.b : ℝ)⁻¹ • gradCoarse X)))

theorem data0 (K : Construction N ε) (hC : Covariant.Stmt) (hCV : ChangeVariables.Stmt N ε K)
    (hCO : CovOps.Stmt N ε K) (q : ℕ) (hq : 1 ≤ q) (Fd : PertFlow K q) (X : Lie N) (hX : ‖X‖ = 1) :
    Data0 K (Fd.Winf 0) X := by
  obtain ⟨c₀, -, hc⟩ := hCO q hq Fd
  have h := hc X hX
  have v := hCV q hq Fd X hX
  refine ⟨hC, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact h.1.2.2.2.1
  · exact h.2.1.2.2.1
  · exact h.2.1.2.2.2.1
  · exact h.2.1.2.2.2.2.2
  · exact v.1
  · exact v.2.1
  · exact v.2.2.1
  · exact v.2.2.2.2.2.2.2

section

variable {K : Construction N ε} {W0 : LocalAction N c Cj} {X : Lie N}

theorem anti_pair (X : Lie N) (b : ℕ) : (adPair X b).transpose = -adPair X b :=
  YMFlow.Lib.Misc.adS_anti (YMFlow.Lib.Taylor.adCell_transpose X b) (YMFlow.Lib.Taylor.adCell_transpose X 1)

theorem anti_funPair (X : Lie N) (b : ℕ) : (adFunPair X b).transpose = -adFunPair X b :=
  YMFlow.Lib.Misc.adS_anti (YMFlow.Lib.Taylor.adInt_transpose X b) (YMFlow.Lib.Taylor.adFun_transpose X 1)

/-- The `t⁰` symbol of `ℬ` (11:311): `ℬ̂(χ,φ) = χ + b⁻²(φ̄ + χ_{ĥφ})`. -/
theorem rs_changeB (d : Data0 K W0 X) (k : Dir → ℝ) :
    rs (changeB K.b X) k = Matrix.fromCols (rs (injInt K.b N) k)
      ((((K.b : ℝ) ^ 2)⁻¹ : ℝ) • (rs (barExt K.b N) k +
        rs (injInt K.b N) k * (rs (chiMap K.b N) k * YMFlow.Lib.Taylor.hcol k))) := by
  obtain ⟨Iz, hI, -⟩ := d.injInt
  obtain ⟨Ez, hE, -⟩ := d.barExt
  obtain ⟨Xz, hX, -⟩ := d.chiMap
  obtain ⟨Gz, hG⟩ := YMFlow.Lib.Taylor.gradCoarse_cov X
  have hg : rs (gradCoarse X) k = YMFlow.Lib.Taylor.hcol k := by
    rw [← sym0_eq hG]; exact (YMFlow.Lib.Taylor.tSymbol_gradCoarse X hG k).1
  have m1 := rs_mul d.hC (YMFlow.Lib.Taylor.adInt_transpose X K.b) (YMFlow.Lib.Taylor.adCell_transpose X 1)
    (YMFlow.Lib.Taylor.adFun_transpose X 1) hX hG
  obtain ⟨Pz, hP⟩ := m1.1
  have m2 := rs_mul d.hC (YMFlow.Lib.Taylor.adFun_transpose X K.b) (YMFlow.Lib.Taylor.adInt_transpose X K.b)
    (YMFlow.Lib.Taylor.adFun_transpose X 1) hI hP
  obtain ⟨Qz, hQ⟩ := m2.1
  unfold changeB
  rw [rs_fromCols, rs_smul, rs_add d.hC hE hQ, m2.2, m1.2, hg]
  rfl

/-- The `t⁰` symbol of `𝒴`. -/
theorem rs_Y (k : Dir → ℝ) :
    rs (TKernel.fromRows (0 : TKernel (FreeIdx K.b N) (IntIdx K.b N ⊕ FunIdx 1 N))
          (TKernel.fromRows (TKernel.fromCols TKernel.one (0 : TKernel (IntIdx K.b N) (FunIdx 1 N)))
            (TKernel.fromCols (0 : TKernel (CellIdx 1 N) (IntIdx K.b N)) ((K.b : ℝ)⁻¹ • gradCoarse X)))) k =
      Matrix.fromRows 0 (Matrix.fromRows (Matrix.fromCols 1 0)
        (Matrix.fromCols 0 ((((K.b : ℝ)⁻¹ : ℝ) : ℂ) • YMFlow.Lib.Taylor.hcol k))) := by
  obtain ⟨Gz, hG⟩ := YMFlow.Lib.Taylor.gradCoarse_cov X
  have hg : rs (gradCoarse X) k = YMFlow.Lib.Taylor.hcol k := by
    rw [← sym0_eq hG]; exact (YMFlow.Lib.Taylor.tSymbol_gradCoarse X hG k).1
  rw [rs_fromRows, rs_fromRows, rs_fromCols, rs_fromCols, rs_zero, rs_zero, rs_zero, rs_one, rs_smul, hg]

/-- **The second identity at `t = 0`**: `(∇̃̂ ⊕ 0)ℬ̂ = 𝒜̂𝒴̂`. -/
theorem sym_second (d : Data0 K W0 X) (k : Dir → ℝ) :
    Matrix.fromRows (rs (gradTilde K.b X) k) 0 * rs (changeB K.b X) k =
      rs (changeA K W0 X) k *
        Matrix.fromRows 0 (Matrix.fromRows (Matrix.fromCols 1 0)
          (Matrix.fromCols 0 ((((K.b : ℝ)⁻¹ : ℝ) : ℂ) • YMFlow.Lib.Taylor.hcol k))) := by
  obtain ⟨Az, hA⟩ := d.covA
  obtain ⟨Ainv, ⟨Aiz, hAi⟩, hAAi, hAiA⟩ := d.invA
  obtain ⟨Bz, hB⟩ := d.covB
  obtain ⟨Gz, hG⟩ := d.gradT
  have hZ : (0 : TKernel (CellIdx 1 N) (FunIdx K.b N)).IsCovariantWith (adCell X 1) (adFun X K.b)
      (fun z n => if z = 0 ∧ n = 0 then 0 else 0) :=
    YMFlow.Lib.Taylor.isCovariantWith_const 0 (by simp) (fun n y y' => by simp)
  have hD := cov_fromRows hG hZ
  have m1 := rs_mul d.hC (anti_pair X K.b) (YMFlow.Lib.Taylor.adFun_transpose X K.b) (anti_funPair X K.b) hD hB
  obtain ⟨Pz, hP⟩ := m1.1
  have m2 := rs_mul d.hC (YMFlow.Lib.SUChart.anti_triple X K.b) (anti_pair X K.b) (anti_funPair X K.b) hAi hP
  have m3 := rs_mul d.hC (anti_pair X K.b) (YMFlow.Lib.SUChart.anti_triple X K.b) (anti_pair X K.b) hA hAi
  have e2 := m2.2 k
  rw [d.second Ainv ⟨Aiz, hAi⟩ hAAi hAiA, rs_Y, m1.2, rs_fromRows, rs_zero] at e2
  have e3 := m3.2 k
  rw [hAAi, rs_one] at e3
  rw [e2, ← Matrix.mul_assoc, ← e3, Matrix.one_mul]

end

end YMFlow.M2.Proofs.BlockSymbols
