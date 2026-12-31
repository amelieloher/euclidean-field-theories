module

public import YMFlow.M2.Statements.OneLoop
public import YMFlow.Lib.Resolvent.Resolvent06
public import YMFlow.Lib.OneStep.OneStep12
public import YMFlow.Lib.SUChart.XM1
import YMFlow.Lib.Misc.Misc01
import YMFlow.Lib.Torus.RAE2

/-!
# l.fixedfield (i), helper: the Maxwell coefficient of `D²W_{∞,1}(1) + a D²W_{∞,0}(1)`

A form of degree two which is a scalar kernel times the inner product has the full Maxwell property of its kernel
(`hmf_scalar`); the property is linear (`hmf_add`). With l.flowseries (iv) (`HasMaxwell 1` for `W_{∞,0}`, `0` for
`W_{∞,1}`) and `Lib.Resolvent.coverForm_scalar`: `actionForms W 1 2 + a·actionForms W 0 2` has the full Maxwell
property with `π = a` (`hmf_limit`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.FixedField.P1

open YMFlow

variable {N : ℕ} {ε : ℝ}

theorem summable_symbol_term {F : Form N 2} {p q : Dir × LieIdx N}
    (h : Summable fun z : Pt ℤ => |F ![((0 : Pt ℤ), p.1), (z, q.1)] ![lieBasis N p.2, lieBasis N q.2]|)
    (k : Dir → ℝ) :
    Summable fun z : Pt ℤ =>
      ((F ![((0 : Pt ℤ), p.1), (z, q.1)] ![lieBasis N p.2, lieBasis N q.2] : ℝ) : ℂ) * ewave k z := by
  refine Summable.of_norm_bounded h fun z => ?_
  rw [norm_mul, Lib.Misc.norm_wave, mul_one, Complex.norm_real, Real.norm_eq_abs]

/-- The full Maxwell property is linear. -/
theorem hmf_add {F G : Form N 2} {π ρ : ℝ} (a : ℝ) (hF : F.HasMaxwellFull π) (hG : G.HasMaxwellFull ρ) :
    Form.HasMaxwellFull (fun es => F es + a • G es : Form N 2) (π + a * ρ) := by
  obtain ⟨hsF, CF, hCF⟩ := hF
  obtain ⟨hsG, CG, hCG⟩ := hG
  set H : Form N 2 := fun es => F es + a • G es with hH
  have hval : ∀ es Xs, H es Xs = F es Xs + a * G es Xs := fun es Xs => rfl
  have hs : ∀ p q : Dir × LieIdx N, Summable fun z : Pt ℤ =>
      |H ![((0 : Pt ℤ), p.1), (z, q.1)] ![lieBasis N p.2, lieBasis N q.2]| := fun p q => by
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun z => ?_)
      ((hsF p q).add ((hsG p q).mul_left |a|))
    rw [hval]
    exact (abs_add_le _ _).trans (by rw [abs_mul])
  refine ⟨hs, CF + |a| * CG, fun k => ?_⟩
  have hent : ∀ p q : Dir × LieIdx N,
      (H.symbolMat k - ((π + a * ρ : ℝ) : ℂ) • symbolK0Full N k) p q =
        (F.symbolMat k - (π : ℂ) • symbolK0Full N k) p q +
          (a : ℂ) * (G.symbolMat k - (ρ : ℂ) • symbolK0Full N k) p q := by
    intro p q
    simp only [Matrix.sub_apply, Matrix.smul_apply, Form.symbolMat, Matrix.of_apply, hval, smul_eq_mul]
    have h1 := summable_symbol_term (hsF p q) k
    have h2 := (summable_symbol_term (hsG p q) k).mul_left (a : ℂ)
    have e1 : (fun z : Pt ℤ => (((F ![((0 : Pt ℤ), p.1), (z, q.1)] ![lieBasis N p.2, lieBasis N q.2] +
        a * G ![((0 : Pt ℤ), p.1), (z, q.1)] ![lieBasis N p.2, lieBasis N q.2] : ℝ) : ℂ) * ewave k z)) =
        fun z => ((F ![((0 : Pt ℤ), p.1), (z, q.1)] ![lieBasis N p.2, lieBasis N q.2] : ℝ) : ℂ) * ewave k z +
          (a : ℂ) * (((G ![((0 : Pt ℤ), p.1), (z, q.1)] ![lieBasis N p.2, lieBasis N q.2] : ℝ) : ℂ) *
            ewave k z) := by
      funext z; push_cast; ring
    rw [e1, h1.tsum_add h2, tsum_mul_left]
    push_cast
    ring
  have hF0 : ∀ p q, ‖(F.symbolMat k - (π : ℂ) • symbolK0Full N k) p q‖ ≤ CF * kEuc k ^ 3 := fun p q =>
    ((norm_le_pi_norm (fun q => (F.symbolMat k - (π : ℂ) • symbolK0Full N k) p q) q).trans
      (norm_le_pi_norm (fun p q => (F.symbolMat k - (π : ℂ) • symbolK0Full N k) p q) p)).trans (hCF k)
  have hG0 : ∀ p q, ‖(G.symbolMat k - (ρ : ℂ) • symbolK0Full N k) p q‖ ≤ CG * kEuc k ^ 3 := fun p q =>
    ((norm_le_pi_norm (fun q => (G.symbolMat k - (ρ : ℂ) • symbolK0Full N k) p q) q).trans
      (norm_le_pi_norm (fun p q => (G.symbolMat k - (ρ : ℂ) • symbolK0Full N k) p q) p)).trans (hCG k)
  have hk0 : 0 ≤ CF * kEuc k ^ 3 := (norm_nonneg _).trans (hCF k)
  have hk1 : 0 ≤ CG * kEuc k ^ 3 := (norm_nonneg _).trans (hCG k)
  have hb : 0 ≤ (CF + |a| * CG) * kEuc k ^ 3 := by
    rw [add_mul, mul_assoc]; exact add_nonneg hk0 (mul_nonneg (abs_nonneg _) hk1)
  refine (pi_norm_le_iff_of_nonneg hb).2 fun p => (pi_norm_le_iff_of_nonneg hb).2 fun q => ?_
  show ‖(H.symbolMat k - ((π + a * ρ : ℝ) : ℂ) • symbolK0Full N k) p q‖ ≤ _
  rw [hent]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, add_mul, mul_assoc]
  exact add_le_add (hF0 p q) (mul_le_mul_of_nonneg_left (hG0 p q) (abs_nonneg _))

variable {c : ℝ} {Cj : ℕ → ℝ}

theorem actionForms_two {q : ℕ} (W : Fin (q + 1) → LocalAction N c Cj) (h : Fin (q + 1)) :
    actionForms W h 2 = coverForm (W h).a 2 one_le_two := by
  simp only [actionForms]
  rw [dif_pos one_le_two, dif_pos h.isLt]

/-- **The Maxwell coefficient of the limit form** `D²W_{∞,1}(1) + a_{∞,1} D²W_{∞,0}(1)` is `a_{∞,1}`. -/
theorem hmf_limit {K : Construction N ε} (hFS : FlowSeries.Stmt N ε K) {q : ℕ} (hq : 1 ≤ q)
    (Fd : PertFlow K q) :
    Form.HasMaxwellFull (fun es => actionForms Fd.Winf 1 2 es + Fd.ainf 1 • actionForms Fd.Winf 0 2 es : Form N 2)
      (Fd.ainf 1) := by
  obtain ⟨-, -, hM0, hM1, -⟩ := (hFS q hq Fd).2.2 Fd.Winf Fd.ainf Fd.isLimit
  have h1 : (1 : ℕ) < q + 1 := by omega
  have hA1 : actionForms Fd.Winf 1 2 = coverForm (Fd.Winf ⟨1, h1⟩).a 2 one_le_two := by
    simp only [actionForms]
    rw [dif_pos one_le_two, dif_pos h1]
  have hA0 : actionForms Fd.Winf 0 2 = coverForm (Fd.Winf 0).a 2 one_le_two := actionForms_two Fd.Winf 0
  rw [hA1, hA0]
  have h := hmf_add (Fd.ainf 1) (Lib.Torus.hmf_coverForm _ (hM1 ⟨1, h1⟩ (by simp)))
    (Lib.Torus.hmf_coverForm (Fd.Winf 0) hM0)
  simpa using h

end YMFlow.M2.Proofs.FixedField.P1
