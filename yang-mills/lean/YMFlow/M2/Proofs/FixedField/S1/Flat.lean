module

public import YMFlow.M2.Proofs.FixedField.S1.Coord

/-!
# l.fixedfield, Step 1: flat coordinates around `U₀(σ)`

`A* = Bch(0, L)` (so `exp A* = U₀(σ)`), `γ(A) = Bch(A, -L)`, and for `a` in the region
`A(a) = Bch(ιa, L)` (so `exp A(a) = exp(a)U₀(σ)`): all vanish on the tree, `‖A*_e‖, ‖A(a)_e‖ ≤ 2r`,
`γ(A*) = 0`, `γ(A(a)) = ιa`. Radius: `3C²r ≤ δ`.
-/

@[expose] public section

noncomputable section

open scoped Topology Matrix.Norms.Frobenius
open Filter Metric

open YMFlow.Lib.SUChart (expSU_zero')

namespace YMFlow.M2.Proofs.FixedField.S1

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

variable {K : Construction N ε} {q : ℕ} {W : Fin (q + 1) → LocalAction N c Cj} {Lc : ℕ+}
  {Ustar : Field (Torus Lc) (SU N) → Field (Torus (K.fineSide Lc)) (SU N)} {B : Field (Torus Lc) (Lie N)}
  {H : HaarChart N} {δ C r r' cH σ : ℝ}

/-- `A* = Bch(0, L(σ))`. -/
def Ast (K : Construction N ε) (Ustar : Field (Torus Lc) (SU N) → Field (Torus (K.fineSide Lc)) (SU N))
    (B : Field (Torus Lc) (Lie N)) (σ : ℝ) : Fld K Lc := Bch ((0 : Fld K Lc), Lfull K Ustar B σ)

/-- `γ(A) = Bch(A, -L(σ))`. -/
def gam (K : Construction N ε) (Ustar : Field (Torus Lc) (SU N) → Field (Torus (K.fineSide Lc)) (SU N))
    (B : Field (Torus Lc) (Lie N)) (σ : ℝ) (A : Fld K Lc) : Fld K Lc := Bch (A, -Lfull K Ustar B σ)

theorem SigOK.r_nonneg (h : SigOK K W Ustar B H δ C r r' cH σ) : 0 ≤ r := h.hr.le

theorem SigOK.rad_le (h : SigOK K W Ustar B H δ C r r' cH σ) (hrδ2 : 3 * C ^ 2 * r ≤ δ) :
    3 * r ≤ δ ∧ 3 * (C * r) ≤ δ ∧ 3 * (C * (C * r)) ≤ δ := by
  have hC := h.hR.one_le_C
  have hr := h.hr.le
  have hCr : 0 ≤ C * r := mul_nonneg (by linarith) hr
  have h1 : C * r ≤ C * (C * r) := by have := mul_le_mul_of_nonneg_right hC hCr; linarith
  have h2 : r ≤ C * r := by nlinarith
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith

theorem SigOK.normL (h : SigOK K W Ustar B H δ C r r' cH σ) : ‖Lfull K Ustar B σ‖ ≤ r :=
  Lfull_norm h.hR h.hT h.hrδ h.vs

theorem SigOK.expL (h : SigOK K W Ustar B H δ C r r' cH σ) (e : Link (Torus (K.fineSide Lc))) :
    expSU (Lfull K Ustar B σ e) = U0 K Ustar B σ e := (Lfull_exp h.hR h.hT h.hrδ h.vs e).1

/-- `‖x‖ ≤ δ` and `|exp x| ≤ ρ` give `‖x‖ ≤ (π/2)ρ`. -/
theorem SigOK.norm_le_of_exp (h : SigOK K W Ustar B H δ C r r' cH σ) {x : Lie N} (hx : ‖x‖ ≤ δ) {ρ : ℝ}
    (hρ : absSU (expSU x) ≤ ρ) : ‖x‖ ≤ Real.pi / 2 * ρ :=
  (CC.SU.norm_le_absSU_expSU h.hN x (hx.trans h.hR.δ_le)).trans
    (mul_le_mul_of_nonneg_left hρ (by positivity))

theorem SigOK.Ast_spec (h : SigOK K W Ustar B H δ C r r' cH σ) (hrδ2 : 3 * C ^ 2 * r ≤ δ) :
    (∀ e, expSU (Ast K Ustar B σ e) = U0 K Ustar B σ e) ∧ ‖Ast K Ustar B σ‖ ≤ C * r ∧
      (∀ e, inTreeT K.b e → Ast K Ustar B σ e = 0) ∧ ∀ e, ‖Ast K Ustar B σ e‖ ≤ 2 * r := by
  have hL := h.normL
  have hr := h.r_nonneg
  have hC := h.hR.one_le_C
  have hp : ‖(((0 : Fld K Lc), Lfull K Ustar B σ) : Fld K Lc × Fld K Lc)‖ ≤ r := by
    rw [Prod.norm_def]; exact max_le (by simpa using hr) hL
  obtain ⟨d1, d2, d3⟩ := h.rad_le hrδ2
  have hp2 : ‖(((0 : Fld K Lc), Lfull K Ustar B σ) : Fld K Lc × Fld K Lc)‖ ≤ 2 * δ := by
    linarith [h.hR.δ_pos]
  have hexp : ∀ e, expSU (Ast K Ustar B σ e) = U0 K Ustar B σ e := fun e => by
    rw [Ast, h.hR.bch_mul _ hp2 e, ← h.expL e]
    simp [expSU_zero']
  have hn : ‖Ast K Ustar B σ‖ ≤ C * r :=
    (h.hR.bch_norm_le hp2).trans (mul_le_mul_of_nonneg_left hp (by linarith))
  have hδ : C * r ≤ δ := by linarith
  have hne : ∀ e, ‖Ast K Ustar B σ e‖ ≤ δ := fun e => (norm_le_pi_norm _ e).trans (hn.trans hδ)
  refine ⟨hexp, hn, fun e he => ?_, fun e => ?_⟩
  · refine h.hR.inj _ _ (hne e) (by simpa using h.hR.δ_pos.le) ?_
    rw [hexp, U0_tree h.hT h.vs e he, expSU_zero']
  · have := h.norm_le_of_exp (hne e) (ρ := r / 2) (by rw [hexp]; exact h.hT.half _ h.vs e)
    nlinarith [Real.pi_le_four]

theorem SigOK.iota_norm (h : SigOK K W Ustar B H δ C r r' cH σ) {a : FE K Lc}
    (ha : a ∈ Rg K Ustar B (3 * r) r σ) : ‖iotaF K Lc a‖ ≤ 3 * r := by
  refine (pi_norm_le_iff_of_nonneg (by linarith [h.r_nonneg])).2 fun e => ?_
  by_cases he : inTreeT K.b e
  · rw [iotaF_tree K Lc a he, norm_zero]; linarith [h.r_nonneg]
  · rw [iotaF_free K Lc a ⟨e, he⟩]; exact (ha ⟨e, he⟩).1

theorem SigOK.A_spec (h : SigOK K W Ustar B H δ C r r' cH σ) {a : FE K Lc}
    (ha : a ∈ Rg K Ustar B (3 * r) r σ) :
    (∀ e, expSU (Bch (iotaF K Lc a, Lfull K Ustar B σ) e) = expSU (iotaF K Lc a e) * U0 K Ustar B σ e) ∧
      ‖Bch (iotaF K Lc a, Lfull K Ustar B σ)‖ ≤ 3 * C * r ∧
      (∀ e, inTreeT K.b e → Bch (iotaF K Lc a, Lfull K Ustar B σ) e = 0) ∧
      ∀ e, ‖Bch (iotaF K Lc a, Lfull K Ustar B σ) e‖ ≤ 2 * r := by
  have hL := h.normL
  have hr := h.r_nonneg
  have hC := h.hR.one_le_C
  have hι := h.iota_norm ha
  have hp : ‖((iotaF K Lc a, Lfull K Ustar B σ) : Fld K Lc × Fld K Lc)‖ ≤ 3 * r := by
    rw [Prod.norm_def]; exact max_le hι (by linarith)
  have hp2 := rep_ok h.hR h.hT h.hrδ h.vs hι
  have hexp : ∀ e, expSU (Bch (iotaF K Lc a, Lfull K Ustar B σ) e) =
      expSU (iotaF K Lc a e) * U0 K Ustar B σ e := fun e => by
    rw [h.hR.bch_mul _ hp2 e, ← h.expL e]
  have hn : ‖Bch (iotaF K Lc a, Lfull K Ustar B σ)‖ ≤ 3 * C * r := by
    have := (h.hR.bch_norm_le hp2).trans (mul_le_mul_of_nonneg_left hp (by linarith))
    linarith
  have hδ : 3 * C * r ≤ δ := h.hrδ
  have hne : ∀ e, ‖Bch (iotaF K Lc a, Lfull K Ustar B σ) e‖ ≤ δ := fun e =>
    (norm_le_pi_norm _ e).trans (hn.trans hδ)
  refine ⟨hexp, hn, fun e he => ?_, fun e => ?_⟩
  · refine h.hR.inj _ _ (hne e) (by simpa using h.hR.δ_pos.le) ?_
    rw [hexp, U0_tree h.hT h.vs e he, iotaF_tree K Lc a he, expSU_zero', mul_one]
  · by_cases he : inTreeT K.b e
    · have h0 : Bch (iotaF K Lc a, Lfull K Ustar B σ) e = 0 := by
        refine h.hR.inj _ _ (hne e) (by simpa using h.hR.δ_pos.le) ?_
        rw [hexp, U0_tree h.hT h.vs e he, iotaF_tree K Lc a he, expSU_zero', mul_one]
      rw [h0, norm_zero]; linarith
    · have := h.norm_le_of_exp (hne e) (ρ := r) (by
        rw [hexp, iotaF_free K Lc a ⟨e, he⟩]; exact (ha ⟨e, he⟩).2)
      nlinarith [Real.pi_le_four]

end YMFlow.M2.Proofs.FixedField.S1
