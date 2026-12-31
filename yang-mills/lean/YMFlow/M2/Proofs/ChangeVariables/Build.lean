module

public import YMFlow.M2.Proofs.ChangeVariables.Facts
import YMFlow.Lib.Taylor.Taylor05

/-!
# l.changevariables: the facts from x.covops, l.fixedfield (ii) and l.covariant (iii)

`𝒞 = (𝒞⁻¹)⁻¹` is covariant and a two-sided inverse: the symbol of `𝒞⁻¹` at `t = 0` is at least `c₀ > 0`, so
positive definite and invertible (11:173). The constant operators intertwine `ad_X` (their symbols are
constant).
-/

public section

noncomputable section

namespace YMFlow.M2.Proofs.ChangeVariables

open YMFlow ComplexOrder

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

theorem intw_const {ι ι' : Type} [Fintype ι] [Fintype ι'] {adE : Matrix ι ι ℝ} {adE' : Matrix ι' ι' ℝ}
    {M : Matrix ι ι' ℝ} {O : TKernel ι ι'} (hO : O = cst M) (h : M2.ConstCov adE adE' O) :
    adE * M = M * adE' := by
  obtain ⟨Oz, h1, -⟩ := h
  rw [hO] at h1
  exact intw_of_isCov_cst ⟨Oz, h1⟩

/-- **The facts**, at `W_{∞,0}` of a flow and `‖X‖ = 1`. -/
theorem build (hC : M2.Covariant.Stmt) (hF : M2.FixedField.Stmt N ε K) (hO : M2.CovOps.Stmt N ε K) {q : ℕ}
    (hq : 1 ≤ q) (Fd : PertFlow K q) (X : Lie N) (hX : ‖X‖ = 1) : Facts K (Fd.Winf 0) X := by
  obtain ⟨c₀, hc₀, hO'⟩ := hO q hq Fd
  obtain ⟨⟨cKt, cK, cQ, -, -, cCi, -⟩, ⟨kI, kIs, kInt, kE, kR, kChi⟩, ⟨aKt, aK, aCi⟩, hpsd, ⟨t1, t2, t3⟩, -⟩ :=
    hO' X hX
  obtain ⟨Oz, hOz⟩ := cCi
  have hU : ∀ k, IsUnit (tSymbol Oz 0 k) := fun k => by
    have h1 : ((c₀ : ℂ) • (1 : Matrix (FreeIdx K.b N) (FreeIdx K.b N) ℂ)).PosDef :=
      Matrix.PosDef.one.smul (Complex.zero_lt_real.mpr hc₀)
    have h2 := Matrix.PosDef.posSemidef_add (hpsd Oz hOz k) h1
    rw [sub_add_cancel] at h2
    exact h2.isUnit
  obtain ⟨covC, cc1, cc2⟩ := hC.2.2.2.1.2.1 _ (M2.adFree X K.b) (Lib.Taylor.adFree_transpose X K.b) _ Oz hOz hU
  exact ⟨cKt, cK, cQ, ⟨Oz, hOz⟩, covC, cc1, cc2, intw_const injI_eq kI, intw_const injIstar_eq kIs,
    intw_const injInt_eq kInt,
    intw_const barExt_eq kE, intw_const restrB_eq kR, intw_const chiMap_eq kChi, aKt, aK, aCi, t1, t2, t3,
    hF.2 q hq Fd X hX⟩

end YMFlow.M2.Proofs.ChangeVariables
