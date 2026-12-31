module

public import YMFlow.M2.Statements.Linear
public import YMFlow.M1.Statements.Basics
import YMFlow.Lib.Misc.Misc08
public import YMFlow.Lib.Resolvent.Resolvent02

/-!
# YMFlow.Lib.Resolvent.XU1

Library subject `Resolvent`: the kernel `diagK` of a form of degree two, lemmas with the same type in M1 `KForm` and
M2 `QuadForm` (45 lines of the same text), copied here from QuadForm unchanged except for the namespace (and `private` dropped), with
its helper `update_one_finsupp`. Sources:

- `YMFlow.M2.Proofs.QuadForm` (`QuadForm.lean`, this text)
- `YMFlow.M1.Proofs.KForm` (`Scalar.lean`, `Inv.lean`)
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace YMFlow.Lib.Resolvent

open YMFlow

variable {N : ℕ}

theorem diagK_transInv {F : Form N 2} (h : F.TransInv) : (Lib.Resolvent.diagK_KForm F).TransInv := by
  intro v e e'
  have : (fun i : Fin 2 => (((![e, e'] : Fin 2 → Link ℤ) i).1 + v, ((![e, e'] : Fin 2 → Link ℤ) i).2)) =
      ![(e.1 + v, e.2), (e'.1 + v, e'.2)] := by
    funext i; fin_cases i <;> rfl
  have h2 := h v ![e, e']
  rw [this] at h2
  simp only [Lib.Resolvent.diagK_KForm, h2]

theorem diagK_isSymm {F : Form N 2}
    (h : ∀ (e e' : Link ℤ) (X X' : Lie N), F ![e', e] ![X', X] = F ![e, e'] ![X, X']) :
    (Lib.Resolvent.diagK_KForm F).IsSymm := by
  intro e e'
  simp only [Lib.Resolvent.diagK_KForm, h e e']

theorem diagK_pull (σ : PointSym) (F : Form N 2) : Lib.Resolvent.diagK_KForm (F.pull σ) = Kern.pull σ (Lib.Resolvent.diagK_KForm F) := by
  funext e e'
  have : ∀ (e e' : Link ℤ) (X Y : Lie N), (F.pull σ) ![e, e'] ![X, Y] =
      (σ.toSym : Sym ℤ).linkSign e * (σ.toSym : Sym ℤ).linkSign e' *
        F ![((σ.toSym : Sym ℤ).applyLink e).1, ((σ.toSym : Sym ℤ).applyLink e').1] ![X, Y] := by
    intro e e' X Y
    have h1 : (fun i : Fin 2 => ((σ.toSym : Sym ℤ).applyLink ((![e, e'] : Fin 2 → Link ℤ) i)).1) =
        ![((σ.toSym : Sym ℤ).applyLink e).1, ((σ.toSym : Sym ℤ).applyLink e').1] := by
      funext i; fin_cases i <;> rfl
    simp only [Form.pull, smul_apply, smul_eq_mul, Fin.prod_univ_two, h1]
    rfl
  simp only [Lib.Resolvent.diagK_KForm, Kern.pull, this, ← Finset.mul_sum]
  ring

theorem abs_diagK_le (F : Form N 2) (e e' : Link ℤ) : |Lib.Resolvent.diagK_KForm F e e'| ≤ ‖F ![e, e']‖ := by
  by_cases h0 : Module.finrank ℝ (Lie N) = 0
  · simp only [Lib.Resolvent.diagK_KForm, h0, Nat.cast_zero, inv_zero, zero_mul, abs_zero]
    exact ContinuousMultilinearMap.opNorm_nonneg _
  · have hpos : (0 : ℝ) < Module.finrank ℝ (Lie N) := Nat.cast_pos.2 (Nat.pos_of_ne_zero h0)
    have hb : ∀ a, |F ![e, e'] ![stdOrthonormalBasis ℝ (Lie N) a, stdOrthonormalBasis ℝ (Lie N) a]| ≤
        ‖F ![e, e']‖ := by
      intro a
      have := (F ![e, e']).le_opNorm ![stdOrthonormalBasis ℝ (Lie N) a, stdOrthonormalBasis ℝ (Lie N) a]
      simpa [Fin.prod_univ_two, OrthonormalBasis.norm_eq_one] using this
    unfold Lib.Resolvent.diagK_KForm
    rw [abs_mul, abs_inv, abs_of_pos hpos]
    calc _ ≤ (Module.finrank ℝ (Lie N) : ℝ)⁻¹ * ∑ _a : Fin (Module.finrank ℝ (Lie N)), ‖F ![e, e']‖ := by
          gcongr
          exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => hb a)
      _ = ‖F ![e, e']‖ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp

theorem coe_nnnorm_diagK_le (F : Form N 2) (e e' : Link ℤ) :
    (‖Lib.Resolvent.diagK_KForm F e e'‖₊ : ℝ≥0∞) ≤ ‖F ![e, e']‖₊ := by
  rw [ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
  simpa using abs_diagK_le F e e'

theorem ldist_le_tupleDiam (es : Fin 2 → Link ℤ) : ldist (es 0) (es 1) ≤ tupleDiam es := by
  unfold tupleDiam
  exact Finset.le_sup (f := fun st : Fin 2 × Fin 2 => ldist (es st.1) (es st.2))
    (Finset.mem_univ ((0 : Fin 2), (1 : Fin 2)))

theorem update_one_finsupp {α M : Type} [Zero M] (a b g : α →₀ M) :
    Function.update (![a, b] : Fin 2 → (α →₀ M)) 1 g = ![a, g] := by
  funext i; fin_cases i <;> simp

/-- A form of degree two which vanishes on gradients and is `diagK F ⟨·,·⟩` gives a kernel which
vanishes on gradients. -/
theorem diagK_vanishesOnGrad {F : Form N 2} (hF : F.VanishesOnGrad)
    (hF2 : ∀ (e e' : Link ℤ) (X X' : Lie N), F ![e, e'] ![X, X'] = Lib.Resolvent.diagK_KForm F e e' * inner ℝ X X') :
    (Lib.Resolvent.diagK_KForm F).VanishesOnGrad := by
  intro φ e
  by_cases h0 : Module.finrank ℝ (Lie N) = 0
  · have : ∀ e', Lib.Resolvent.diagK_KForm F e e' = 0 := fun e' => by simp [Lib.Resolvent.diagK_KForm, h0]
    simp [this]
  · set X0 : Lie N := stdOrthonormalBasis ℝ (Lie N) ⟨0, Nat.pos_of_ne_zero h0⟩ with hX0
    have hX1 : inner ℝ X0 X0 = (1 : ℝ) := by simp [hX0]
    have hXne : X0 ≠ 0 := fun h => by simp [h] at hX1
    set φL : Pt ℤ →₀ Lie N := Finsupp.mapRange (fun r : ℝ => r • X0) (zero_smul ℝ X0) φ with hφL
    have hg : ∀ e', gradFin φL e' = gradFin φ e' • X0 := by
      intro e'
      simp [gradFin_apply, grad, hφL, sub_smul]
    have h1 := hF ![Finsupp.single e X0, 0] 1 φL
    rw [update_one_finsupp] at h1
    unfold Form.evalFin at h1
    set S : Finset (Link ℤ) := (gradFin φL).support with hS
    have hmem : ∀ es ∈ Fintype.piFinset (fun j => ((![Finsupp.single e X0, gradFin φL] :
        Fin 2 → (Link ℤ →₀ Lie N)) j).support), es 0 = e ∧ es 1 ∈ S := by
      intro es hes
      rw [Fintype.mem_piFinset] at hes
      refine ⟨?_, hes 1⟩
      have := hes 0
      simpa using Finsupp.support_single_subset this
    have hsum1 : ∑ es ∈ Fintype.piFinset (fun j => ((![Finsupp.single e X0, gradFin φL] :
        Fin 2 → (Link ℤ →₀ Lie N)) j).support), F es
          (fun j => (![Finsupp.single e X0, gradFin φL] : Fin 2 → (Link ℤ →₀ Lie N)) j (es j)) =
        ∑ e' ∈ S, F ![e, e'] ![X0, gradFin φL e'] := by
      refine Finset.sum_nbij' (fun es => es 1) (fun e' => ![e, e']) ?_ ?_ ?_ ?_ ?_
      · exact fun es hes => (hmem es hes).2
      · intro e' he'
        rw [Fintype.mem_piFinset]
        intro j; fin_cases j
        · simpa using hXne
        · exact he'
      · intro es hes
        funext j; fin_cases j
        · exact (hmem es hes).1.symm
        · rfl
      · intro e' _; rfl
      · intro es hes
        have h0 := (hmem es hes).1
        have : es = ![e, es 1] := by
          funext j; fin_cases j
          · exact h0
          · rfl
        rw [this]
        congr 1
        funext j; fin_cases j <;> simp
    rw [hsum1] at h1
    have hz : ∀ e' ∉ S, Lib.Resolvent.diagK_KForm F e e' * gradFin φ e' = 0 := by
      intro e' he'
      have : gradFin φL e' = 0 := by simpa [hS] using he'
      rw [hg] at this
      rcases smul_eq_zero.1 this with h | h
      · rw [h, mul_zero]
      · exact absurd h hXne
    rw [tsum_eq_sum hz, ← h1]
    refine Finset.sum_congr rfl fun e' _ => ?_
    rw [hF2, hg, inner_smul_right, hX1, mul_one, mul_comm]

end YMFlow.Lib.Resolvent
