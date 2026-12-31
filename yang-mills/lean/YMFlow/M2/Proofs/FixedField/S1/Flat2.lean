module

public import YMFlow.M2.Proofs.FixedField.S1.Flat

/-!
# l.fixedfield, Step 1: `γ(A*) = 0`, `γ(A(a)) = ιa`, and `A*` is a flat critical point

`φ_σ(A) = Fphi(A, σB) = Φ(exp A, V_σ)` equals `Ψ_σ(γ(A))` near `A*`, so `Dφ_σ(A*) = DΨ_σ(0) ∘ Dγ(A*)`; `Dγ(A*)`
keeps the fields which vanish on the tree, and `DΨ_σ(0)` vanishes on them.
-/

@[expose] public section

noncomputable section

open scoped Topology
open Filter Metric

open YMFlow.Lib.SUChart (expSU_mul_neg expSU_zero')
open YMFlow.Lib.Taylor (Fphi)

namespace YMFlow.M2.Proofs.FixedField.S1

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

variable {K : Construction N ε} {q : ℕ} {W : Fin (q + 1) → LocalAction N c Cj} {Lc : ℕ+}
  {Ustar : Field (Torus Lc) (SU N) → Field (Torus (K.fineSide Lc)) (SU N)} {B : Field (Torus Lc) (Lie N)}
  {H : HaarChart N} {δ C r r' cH σ : ℝ}

/-- `φ_σ(A) = Fphi(A, σB)`. -/
def phiS (K : Construction N ε) (W : Fin (q + 1) → LocalAction N c Cj) (B : Field (Torus Lc) (Lie N))
    (σ : ℝ) (A : Fld K Lc) : ℝ := Fphi K (W 0) Lc (A, σ • B)

theorem SigOK.gam_spec (h : SigOK K W Ustar B H δ C r r' cH σ) {A : Fld K Lc} (hA : ‖A‖ ≤ δ) :
    (∀ e, expSU (gam K Ustar B σ A e) = expSU (A e) * expSU (-(Lfull K Ustar B σ e))) ∧
      ‖gam K Ustar B σ A‖ ≤ C * max ‖A‖ r := by
  have hL := h.normL
  have hC := h.hR.one_le_C
  have hp : ‖((A, -Lfull K Ustar B σ) : Fld K Lc × Fld K Lc)‖ ≤ max ‖A‖ r := by
    rw [Prod.norm_def, norm_neg]; exact max_le_max le_rfl hL
  have hp2 : ‖((A, -Lfull K Ustar B σ) : Fld K Lc × Fld K Lc)‖ ≤ 2 * δ := by
    refine hp.trans (max_le (by linarith [h.hR.δ_pos]) ?_)
    have := h.hrδ; nlinarith [h.hr]
  exact ⟨fun e => h.hR.bch_mul _ hp2 e,
    (h.hR.bch_norm_le hp2).trans (mul_le_mul_of_nonneg_left hp (by linarith))⟩

theorem SigOK.gam_Ast (h : SigOK K W Ustar B H δ C r r' cH σ) (hrδ2 : 3 * C ^ 2 * r ≤ δ) :
    gam K Ustar B σ (Ast K Ustar B σ) = 0 := by
  obtain ⟨d1, d2, d3⟩ := h.rad_le hrδ2
  obtain ⟨hexp, hn, -, -⟩ := h.Ast_spec hrδ2
  have hC := h.hR.one_le_C
  have hr := h.r_nonneg
  obtain ⟨hg, hgn⟩ := h.gam_spec (A := Ast K Ustar B σ) (by linarith)
  have hm : max ‖Ast K Ustar B σ‖ r ≤ C * r := max_le hn (by nlinarith)
  funext e
  refine h.hR.inj _ _ ((norm_le_pi_norm _ e).trans (hgn.trans ?_)) (by simpa using h.hR.δ_pos.le) ?_
  · have := mul_le_mul_of_nonneg_left hm (by linarith : (0 : ℝ) ≤ C); linarith
  · rw [hg, hexp, ← h.expL e, expSU_mul_neg]
    exact expSU_zero'.symm

theorem SigOK.gam_A (h : SigOK K W Ustar B H δ C r r' cH σ) (hrδ2 : 3 * C ^ 2 * r ≤ δ) {a : FE K Lc}
    (ha : a ∈ Rg K Ustar B (3 * r) r σ) :
    gam K Ustar B σ (Bch (iotaF K Lc a, Lfull K Ustar B σ)) = iotaF K Lc a := by
  obtain ⟨d1, d2, d3⟩ := h.rad_le hrδ2
  obtain ⟨hexp, hn, -, -⟩ := h.A_spec ha
  have hC := h.hR.one_le_C
  have hr := h.r_nonneg
  have hι := h.iota_norm ha
  obtain ⟨hg, hgn⟩ := h.gam_spec (A := Bch (iotaF K Lc a, Lfull K Ustar B σ)) (by linarith)
  have hm : max ‖Bch (iotaF K Lc a, Lfull K Ustar B σ)‖ r ≤ 3 * C * r := max_le hn (by nlinarith)
  funext e
  refine h.hR.inj _ _ ((norm_le_pi_norm _ e).trans (hgn.trans ?_))
    ((norm_le_pi_norm _ e).trans (by linarith)) ?_
  · have := mul_le_mul_of_nonneg_left hm (by linarith : (0 : ℝ) ≤ C); linarith
  · rw [hg, hexp, ← h.expL e, mul_assoc, expSU_mul_neg, mul_one]

end YMFlow.M2.Proofs.FixedField.S1
