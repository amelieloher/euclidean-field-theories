module

public import YMFlow.M1.Proofs.Fluctuation.SBnd
import YMFlow.Lib.Misc.Misc04
import YMFlow.Lib.Misc.Misc09
import YMFlow.Lib.Misc.Misc10
public import YMFlow.Lib.Torus.Torus06
import YMFlow.Lib.Torus.Torus13

/-!
# Two-sided bounds on `K̂'` (helper of Fluctuation)

If `Y` is Hermitian, `Yh = 0`, `Π(1+S)Π Y = Π` and `σ|u|² ≤ u*Su ≤ τ|u|²` on `u = Πu`, then
`σ x*Yx ≤ |Πx|² ≤ (1+τ) x*Yx`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Fluctuation

open YMFlow Matrix
open scoped ComplexOrder MatrixOrder

theorem herm_sum {ι : Type} (s : Finset ι) (M : ι → Matrix Dir Dir ℂ)
    (h : ∀ i ∈ s, (M i).IsHermitian) : (∑ i ∈ s, M i).IsHermitian := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [IsHermitian]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem conjSymbol_herm (b r : ℕ) (Y : (Dir → ℝ) → Matrix Dir Dir ℂ) (k : Dir → ℝ)
    (hY : ∀ z ∈ centredCube (b ^ 1), (Y (fineMom b 1 k z)).IsHermitian) :
    (conjSymbol b r 1 Y k).IsHermitian := by
  rw [conjSymbol, ellC_inv_pow]
  refine IsHermitian.smul (herm_sum _ _ fun z hz => isHermitian_mul_mul_conjTranspose _ (hY z hz))
    (Complex.conj_ofReal _)

theorem prime_bounds {Y S : Matrix Dir Dir ℂ} {h : Dir → ℂ} (hH : Y.IsHermitian)
    (hY : Y *ᵥ h = 0) (hS : S.IsHermitian) (hX : piOf h * (1 + S) * piOf h * Y = piOf h)
    {σ τ : ℝ} (hσ : 0 ≤ σ) (hτ : 0 ≤ τ)
    (hSl : ∀ u, piOf h *ᵥ u = u → σ * Lib.Torus.nsq u ≤ Lib.Torus.qf S u)
    (hSu : ∀ u, piOf h *ᵥ u = u → Lib.Torus.qf S u ≤ τ * Lib.Torus.nsq u) (x : Dir → ℂ) :
    σ * Lib.Torus.qf Y x ≤ Lib.Torus.nsq (piOf h *ᵥ x) ∧ Lib.Torus.nsq (piOf h *ᵥ x) ≤ (1 + τ) * Lib.Torus.qf Y x := by
  set P := piOf h
  have eX : P * (1 + S) * P = P * (1 + S) * Pᴴ := by rw [Lib.Misc.piOf_herm]
  have hYP : Y * P = Y := Lib.Misc.Y_mul_pi hY
  have hPY : P * Y = Y := by
    have := congrArg conjTranspose hYP
    rwa [conjTranspose_mul, hH.eq, Lib.Misc.piOf_herm] at this
  set w := P *ᵥ x
  set u := Y *ᵥ x
  have hPu : P *ᵥ u = u := by rw [mulVec_mulVec, hPY]
  have hXu : (P * (1 + S) * P) *ᵥ u = w := by rw [mulVec_mulVec, hX]
  have hXq : ∀ y, Lib.Torus.qf (P * (1 + S) * P) y = Lib.Torus.nsq (P *ᵥ y) + Lib.Torus.qf S (P *ᵥ y) := fun y => by
    rw [eX, Lib.Torus.qf_conj, Lib.Misc.piOf_herm, Lib.Torus.qf_add, Lib.Torus.qf_one]
  have ha : Lib.Torus.qf Y x = (star w ⬝ᵥ u).re := by
    show (star x ⬝ᵥ u).re = (star (P *ᵥ x) ⬝ᵥ u).re
    conv_lhs => rw [← hPu]
    rw [dotProduct_mulVec, star_mulVec, Lib.Misc.piOf_herm]
  have ha2 : (star w ⬝ᵥ u).re = Lib.Torus.nsq u + Lib.Torus.qf S u := by
    have e := hXq u
    rw [hPu] at e
    rw [Lib.Misc.re_swap, ← hXu]; exact e
  have hcs := Lib.Torus.re_dot_sq_le w u
  have hnu := Lib.Torus.nsq_nonneg u
  have hnw := Lib.Torus.nsq_nonneg w
  have hl := hSl u hPu
  rw [ha, ha2]
  rw [ha2] at hcs
  constructor
  · have h1 : σ * Lib.Torus.nsq u ≤ Lib.Torus.nsq u + Lib.Torus.qf S u := by nlinarith
    have h2 : σ * (Lib.Torus.nsq u + Lib.Torus.qf S u) * (Lib.Torus.nsq u + Lib.Torus.qf S u) ≤ Lib.Torus.nsq w * (Lib.Torus.nsq u + Lib.Torus.qf S u) := by
      nlinarith [mul_le_mul_of_nonneg_left hcs hσ, mul_le_mul_of_nonneg_left h1 hnw]
    have h0 : 0 ≤ Lib.Torus.nsq u + Lib.Torus.qf S u := by nlinarith
    rcases h0.lt_or_eq with hpos | h0
    · exact le_of_mul_le_mul_right h2 hpos
    · rw [← h0, mul_zero]; exact hnw
  · have hXH : (P * (1 + S) * P).IsHermitian := by
      rw [eX]; exact isHermitian_mul_mul_conjTranspose P (isHermitian_one.add hS)
    have hpsd : (P * (1 + S) * P).PosSemidef := Lib.Torus.psd_of_qf hXH fun y => by
      rw [hXq]
      have := hSl (P *ᵥ y) (Lib.Misc.piOf_piOf h y)
      have := Lib.Torus.nsq_nonneg (P *ᵥ y)
      nlinarith
    have hle : ∀ y, Lib.Torus.qf (P * (1 + S) * P) y ≤ (1 + τ) * Lib.Torus.nsq y := fun y => by
      rw [hXq]
      have h1 := hSu (P *ᵥ y) (Lib.Misc.piOf_piOf h y)
      have h2 := Lib.Torus.nsq_piOf_le h y
      nlinarith
    have := Lib.Torus.nsq_mulVec_le hpsd hle u
    rw [hXu, hXq, hPu] at this
    exact this

end YMFlow.M1.Fluctuation
