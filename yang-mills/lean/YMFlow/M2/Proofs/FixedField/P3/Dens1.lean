module

public import YMFlow.M2.Proofs.FixedField.P3.Density
public import YMFlow.M2.Proofs.FixedField.P2.Coef
import YMFlow.Lib.Misc.Misc12

/-!
# l.fixedfield (i), helper: `densityForm`, `evalFin` and `densityCoeff` of a sum `𝔣₂ = F + G`

All three split over the two summands, for `F`, `G` with `‖F(e₁,e₂)‖ ≤ Ce^{-m(|e₁|+|e₂|)}`; and
`2 · [t²]𝔣 = Q_{𝔣₂}(A¹, A¹)`.
-/

@[expose] public section

noncomputable section

open scoped Topology
open Filter

namespace YMFlow.M2.Proofs.FixedField.P3

open YMFlow YMFlow.M2 YMFlow.M2.Proofs.FixedField.P1 YMFlow.M2.Proofs.FixedField.P2

variable {N : ℕ}

/-- `densityForm` of `dens (F + G)`, termwise. -/
theorem densityForm_dens_fadd {F G : Form N 2} {C m C' m' : ℝ} (hm : 0 < m) (hm' : 0 < m')
    (hF : ∀ es : Fin 2 → Link ℤ, ‖F es‖ ≤ C * Real.exp (-(m * ((pdist (es 0).1 0 : ℝ) + pdist (es 1).1 0))))
    (hG : ∀ es : Fin 2 → Link ℤ, ‖G es‖ ≤ C' * Real.exp (-(m' * ((pdist (es 0).1 0 : ℝ) + pdist (es 1).1 0))))
    (es : Fin 2 → Link ℤ) (Ys : Fin 2 → Lie N) :
    densityForm (dens (fadd F G)) es Ys =
      ∑' x : Pt ℤ, F (fun i => (es i).shiftBy x) Ys + ∑' x : Pt ℤ, G (fun i => (es i).shiftBy x) Ys := by
  have h1 := Summable.of_norm (E := ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Lie N) ℝ)
    (f := fun x : Pt ℤ => F (fun i => (es i).shiftBy x)) (summable_shift hm hF es)
  have h2 := Summable.of_norm (E := ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Lie N) ℝ)
    (f := fun x : Pt ℤ => G (fun i => (es i).shiftBy x)) (summable_shift hm' hG es)
  have e1 : densityForm (dens (fadd F G)) es =
      ∑' x : Pt ℤ, (F (fun i => (es i).shiftBy x) + G (fun i => (es i).shiftBy x)) := rfl
  rw [e1, Summable.tsum_add h1 h2]
  exact congrArg₂ (· + ·) (ContinuousMultilinearMap.tsum_eval h1 Ys) (ContinuousMultilinearMap.tsum_eval h2 Ys)

/-- `evalFin` of a sum. -/
theorem evalFin_fadd (F G : Form N 2) (A : Fin 2 → (Link ℤ →₀ Lie N)) :
    (fadd F G).evalFin A = F.evalFin A + G.evalFin A := by
  unfold Form.evalFin
  rw [← Finset.sum_add_distrib]
  rfl

/-- `[t²]` of `dens (F + G)`. -/
theorem densityCoeff_dens_fadd {F G : Form N 2} {C m C' m' : ℝ} (hm : 0 < m) (hm' : 0 < m')
    (hF : ∀ es : Fin 2 → Link ℤ, ‖F es‖ ≤ C * Real.exp (-(m * ((pdist (es 0).1 0 : ℝ) + pdist (es 1).1 0))))
    (hG : ∀ es : Fin 2 → Link ℤ, ‖G es‖ ≤ C' * Real.exp (-(m' * ((pdist (es 0).1 0 : ℝ) + pdist (es 1).1 0))))
    (X : Lie N) :
    2 * densityCoeff X (dens (fadd F G)) 2 =
      ∑' es : Fin 2 → Link ℤ, F es (fun i => magA1 X (es i)) +
        ∑' es : Fin 2 → Link ℤ, G es (fun i => magA1 X (es i)) := by
  have h1 := summable_eval hm hF (norm_magA1_le X)
  have h2 := summable_eval hm' hG (norm_magA1_le X)
  have e1 : ∑' es : Fin 2 → Link ℤ, dens (fadd F G) 2 es (fun i => magA1 X (es i)) =
      ∑' es : Fin 2 → Link ℤ, (F es (fun i => magA1 X (es i)) + G es (fun i => magA1 X (es i))) := rfl
  simp only [densityCoeff, OfNat.ofNat_ne_zero, if_false]
  have hf : ((Nat.factorial 2 : ℕ) : ℝ)⁻¹ = 1 / 2 := by norm_num [Nat.factorial]
  rw [e1, Summable.tsum_add h1 h2, hf]
  ring

/-- `2 · [t²]𝔣 = Q_{𝔣₂}(A¹, A¹)`. -/
theorem two_densityCoeff_eq_Qp (f : (l : ℕ) → Form N l) (X : Lie N) :
    2 * densityCoeff X f 2 = Qp (f 2) (magA1 X) (magA1 X) := by
  simp only [densityCoeff, OfNat.ofNat_ne_zero, if_false, Qp]
  have e1 : ∀ es : Fin 2 → Link ℤ, f 2 es (fun i => magA1 X (es i)) =
      (fun g g' : Link ℤ => f 2 ![g, g'] ![magA1 X g, magA1 X g']) (es 0) (es 1) := fun es => by
    simp only
    conv_lhs => rw [Lib.Misc.fin2_eta es]
    congr 1
    funext i; fin_cases i <;> rfl
  have hf : ((Nat.factorial 2 : ℕ) : ℝ)⁻¹ = 1 / 2 := by norm_num [Nat.factorial]
  rw [tsum_congr e1, tsum_fin2 (fun g g' : Link ℤ => f 2 ![g, g'] ![magA1 X g, magA1 X g']), hf]
  ring

end YMFlow.M2.Proofs.FixedField.P3
