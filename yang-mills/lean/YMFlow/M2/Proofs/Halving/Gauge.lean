module

public import YMFlow.M2.Proofs.Halving.Lift
import YMFlow.Lib.OneStep.OneStep02
import YMFlow.Lib.Taylor.Taylor24

/-!
# x.halving: l.gauge with scalar coefficients (10:316-328)

l.gauge bounds `Σ_{e_2,e_3} D³𝓡(A)(e,e_2,e_3)[X₁, (A_2)_{e_2}, (∇φ)_{e_3}]` for Lie algebra valued `A_2`
and `φ`. With `A_2 = b·Z₁` and `φ = (ψ - ψ(x))·Z₂` (`x` the initial point of `e`) the series is
`Σ b(e_2) ∇ψ(e_3) D³𝓡(A)(e,e_2,e_3)[X₁, Z₁, Z₂]` (`deriv_smul`); the growth of `φ` follows from
`|∇ψ| ≤ G` by the path bound.
-/

public section

noncomputable section

open scoped ENNReal NNReal

namespace YMFlow.M2.Proofs.Halving

open YMFlow YMFlow.M2

variable {N : ℕ}

theorem grad_smul_const (ψ : Pt ℤ → ℝ) (c : ℝ) (Z : Lie N) (g : Link ℤ) :
    grad (fun y => (ψ y - c) • Z) g = grad ψ g • Z := by
  simp only [grad, ← sub_smul]; congr 1; ring

theorem deriv_three_smul {β : ℝ} (R : WeaklyLocal N β) (Y : Field ℤ (Lie N)) (es : Fin 3 → Link ℤ)
    (Z0 Z1 Z2 : Lie N) (b c : ℝ) :
    R.deriv Y es ![Z0, b • Z1, c • Z2] = b * c * R.deriv Y es ![Z0, Z1, Z2] := by
  have h := Lib.Taylor.deriv_smul R le_rfl Y es ![1, b, c] ![Z0, Z1, Z2]
  have e1 : (fun i => (![1, b, c] : Fin 3 → ℝ) i • (![Z0, Z1, Z2] : Fin 3 → Lie N) i) =
      ![Z0, b • Z1, c • Z2] := by
    funext i; fin_cases i <;> simp
  rw [e1, Fin.prod_univ_three] at h
  rw [h]; simp

/-- **l.gauge with scalar coefficients**: `hgs` is the first conjunct of l.gauge at `A = Y`, `e = f`. -/
theorem gauge_scalar {β : ℝ} (R : WeaklyLocal N β) {Y : Field ℤ (Lie N)} {f : Link ℤ} {D' Gg Cg : ℝ}
    (hD' : 1 ≤ D') (hGg : 0 ≤ Gg) (h4 : 4 * Gg ≤ Real.log β ^ D')
    (hgs : ∀ φ : Pt ℤ → Lie N, (∀ y, ‖φ y‖ ≤ Real.log β ^ D' * (1 + (pdist f.1 y : ℝ)) ^ D') →
      ∀ A₂ : Field ℤ (Lie N), weightedSup A₂ f D' ≤ ENNReal.ofReal (Real.log β ^ D') →
        ∀ X₁ : Lie N, ‖X₁‖ ≤ 1 →
          |∑' p : Link ℤ × Link ℤ, R.deriv Y ![f, p.1, p.2] ![X₁, A₂ p.1, grad φ p.2]| ≤ Cg)
    (Z0 Z1 Z2 : Lie N) (h0 : ‖Z0‖ ≤ 1) (h1 : ‖Z1‖ ≤ 1) (h2 : ‖Z2‖ ≤ 1)
    (b : Link ℤ → ℝ) (ψ : Pt ℤ → ℝ) (hb : ∀ g, |b g| ≤ Gg) (hψ : ∀ g, |grad ψ g| ≤ Gg) :
    ‖∑' p : Link ℤ × Link ℤ, b p.1 * grad ψ p.2 * R.deriv Y ![f, p.1, p.2] ![Z0, Z1, Z2]‖ₑ ≤
      ENNReal.ofReal Cg := by
  set K := Real.log β ^ D'
  have hK : 0 ≤ K := by linarith
  have hφ : ∀ y, ‖(ψ y - ψ f.1) • Z2‖ ≤ K * (1 + (pdist f.1 y : ℝ)) ^ D' := by
    intro y
    have hp : (0 : ℝ) ≤ pdist f.1 y := Nat.cast_nonneg _
    have hl := lip_of_grad ψ hGg (fun g => by rw [Real.norm_eq_abs]; exact hψ g) f.1 y
    rw [Real.norm_eq_abs] at hl
    have h3 : (pdist f.1 y : ℝ) ≤ (1 + (pdist f.1 y : ℝ)) ^ D' := by
      calc (pdist f.1 y : ℝ) ≤ (1 + (pdist f.1 y : ℝ)) ^ (1 : ℝ) := by rw [Real.rpow_one]; linarith
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by linarith) hD'
    rw [norm_smul, Real.norm_eq_abs]
    calc |ψ y - ψ f.1| * ‖Z2‖ ≤ 4 * Gg * (pdist f.1 y : ℝ) * 1 :=
          mul_le_mul hl h2 (norm_nonneg _) (by positivity)
      _ ≤ K * (1 + (pdist f.1 y : ℝ)) ^ D' := by
          rw [mul_one]; exact mul_le_mul h4 h3 hp hK
  have hA : weightedSup (fun g => b g • Z1) f D' ≤ ENNReal.ofReal K := by
    refine Lib.OneStep.weightedSup_le_of fun g => ?_
    have h3 : 1 ≤ (1 + (ldist f g : ℝ)) ^ D' :=
      Real.one_le_rpow (le_add_of_nonneg_right (Nat.cast_nonneg _)) (by linarith)
    rw [norm_smul, Real.norm_eq_abs]
    calc |b g| * ‖Z1‖ ≤ Gg * 1 := mul_le_mul (hb g) h1 (norm_nonneg _) hGg
      _ ≤ K * 1 := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 hK
  have hmain := hgs (fun y => (ψ y - ψ f.1) • Z2) hφ (fun g => b g • Z1) hA Z0 h0
  have e : ∀ p : Link ℤ × Link ℤ,
      R.deriv Y ![f, p.1, p.2] ![Z0, b p.1 • Z1, grad (fun y => (ψ y - ψ f.1) • Z2) p.2] =
        b p.1 * grad ψ p.2 * R.deriv Y ![f, p.1, p.2] ![Z0, Z1, Z2] := fun p => by
    rw [grad_smul_const, deriv_three_smul]
  simp_rw [e] at hmain
  rw [Real.enorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal hmain

end YMFlow.M2.Proofs.Halving
