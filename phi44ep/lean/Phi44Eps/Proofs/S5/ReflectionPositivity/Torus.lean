module

public import Phi44Eps.Statements.S5.CriticalStatements
import Phi44Eps.Proofs.Foundations.FerroLaw.Probability
import Phi44Eps.Proofs.Foundations.Fourier.TorusCharacter
import Phi44Eps.Proofs.Foundations.GaussianDomination.Torus
import Phi44Eps.Proofs.S5.KernelRP.Reflection
import Phi44Eps.Proofs.S5.ReflectionPositivity.Approximation
import Phi44Eps.Proofs.S5.ReflectionPositivity.FiniteVolume
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Abel

/-!
# Reflection positivity on tori of even side

`paper/phi44eps.tex`, line 1095. The reflection `x_i ↦ k - x_i`, `k ∈ {0,1}`, has the open half `0 < x_i < N/2 + k`; it fixes the sites with `x_i ∈ {0, N/2}` if `k = 0`, and no site if `k = 1`. It preserves the
matrix of the law and a uniform field, and the matrix `-A(x,ϑy)` on the half is positive semidefinite (`TorusKernelReflectionPositive`). So `FiniteVolume` and `Approximation` apply.
-/

public section

open Finset MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs

namespace ReflectedLaws

variable {N : ℕ} [NeZero N]

/-- The representatives of `t` and `k - t`. -/
private theorem val_reflect (hN : Even N) (k : Fin 2) (t : ZMod N) :
    (((k : ℕ) : ZMod N) - t).val + t.val = k ∨ (((k : ℕ) : ZMod N) - t).val + t.val = k + N := by
  have h0 := NeZero.ne N
  obtain ⟨m, hm⟩ := hN
  have h1 := ZMod.val_lt (((k : ℕ) : ZMod N) - t)
  have h2 := ZMod.val_lt t
  have h : ((((k : ℕ) : ZMod N) - t).val + t.val) % N = k := by
    rw [← ZMod.val_add, sub_add_cancel, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  obtain hs | hs := lt_or_ge ((((k : ℕ) : ZMod N) - t).val + t.val) N
  · rw [Nat.mod_eq_of_lt hs] at h
    exact .inl h
  · rw [Nat.mod_eq_sub_mod hs, Nat.mod_eq_of_lt (by omega)] at h
    omega

/-- The reflection `x_i ↦ k - x_i`. -/
private def turn (i : Fin 3) (k : Fin 2) (x : TorusSite N) : TorusSite N := fun j => if j = i then ((k : ℕ) : ZMod N) - x j else x j

/-- The sign change of one coordinate. -/
private def flip (i : Fin 3) (x : TorusSite N) : TorusSite N := fun j => if j = i then -x j else x j

omit [NeZero N] in
private theorem flip_flip (i : Fin 3) (x : TorusSite N) : flip i (flip i x) = x := by
  funext j
  by_cases h : j = i <;> simp [flip, h]

private theorem torusLaplaceKernel_flip (F : ℝ → ℝ) (i : Fin 3) (x : TorusSite N) : torusLaplaceKernel N F (flip i x) = torusLaplaceKernel N F x := by
  apply Complex.ofReal_injective
  rw [Fourier.torusLaplaceKernel_eq_sum_char, Fourier.torusLaplaceKernel_eq_sum_char]
  congr 1
  let e : TorusSite N ≃ TorusSite N := ⟨flip i, flip i, flip_flip i, flip_flip i⟩
  rw [← Equiv.sum_comp e]
  refine sum_congr rfl fun k _ => ?_
  have h1 : Fourier.torusChar (flip i k) (flip i x) = Fourier.torusChar k x := by
    refine prod_congr rfl fun j _ => ?_
    by_cases h : j = i <;> simp [flip, h]
  have h2 : lapSymbol (torusMomentum (flip i k)) = lapSymbol (torusMomentum k) := by
    simp only [lapSymbol, Fourier.cos_torusMomentum]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    by_cases h : j = i
    · simp only [flip, h, ite_true, AddChar.map_neg_eq_conj, Complex.conj_re]
    · simp only [flip, h, ite_false]
  change (F (lapSymbol (torusMomentum (flip i k))) : ℂ) * Fourier.torusChar (flip i k) (flip i x) = _
  rw [h1, h2]

omit [NeZero N] in
private theorem turn_turn (i : Fin 3) (k : Fin 2) (x : TorusSite N) : turn i k (turn i k x) = x := by
  funext j
  by_cases h : j = i <;> simp [turn, h]

private theorem torusMatrix_turn (ε lam : ℝ) (i : Fin 3) (k : Fin 2) (x y : TorusSite N) :
    torusMatrix N ε lam 0 (turn i k x) (turn i k y) = torusMatrix N ε lam 0 x y := by
  have h : turn i k x - turn i k y = flip i (x - y) := by
    funext j
    by_cases h : j = i
    · simp only [turn, flip, h, ite_true, Pi.sub_apply]
      abel
    · simp only [turn, flip, h, ite_false, Pi.sub_apply]
  have h' : turn i k x = turn i k y ↔ x = y := ⟨fun h => by rw [← turn_turn i k x, h, turn_turn], fun h => by rw [h]⟩
  simp only [torusMatrix, h, h', torusKineticKernel, torusLaplaceKernel_flip, Pi.zero_apply]

private theorem torusMatrix_isSymm (ε lam : ℝ) : (torusMatrix N ε lam 0).IsSymm := by
  refine Matrix.IsSymm.ext fun x y => ?_
  have h : torusKineticKernel N ε (y - x) = torusKineticKernel N ε (x - y) :=
    neg_injective ((GaussianDomination.kineticMatrix_isSymm (N := N) ε).apply x y)
  simp only [torusMatrix, h, eq_comm (a := y), Pi.zero_apply]

/-- The open half. -/
private def Half (i : Fin 3) (k : Fin 2) (x : TorusSite N) : Prop := 0 < (x i).val ∧ (x i).val < N / 2 + (k : ℕ)

private theorem half_disjoint (hN : Even N) (i : Fin 3) (k : Fin 2) (x : TorusSite N) (h : Half i k x) : ¬Half i k (turn i k x) := by
  have h1 := val_reflect hN k (x i)
  simp only [Half, turn, ite_true] at h ⊢
  obtain ⟨m, hm⟩ := hN
  omega

private theorem half_fixed (hN : Even N) (i : Fin 3) (k : Fin 2) (x : TorusSite N) (h : ¬Half i k x) (h' : ¬Half i k (turn i k x)) : turn i k x = x := by
  have h1 := val_reflect hN k (x i)
  have h2 := ZMod.val_lt (x i)
  have h3 := ZMod.val_lt (((k : ℕ) : ZMod N) - x i)
  simp only [Half, turn, ite_true] at h h'
  obtain ⟨m, hm⟩ := hN
  funext j
  by_cases hj : j = i
  · subst hj
    simp only [turn, ite_true]
    exact ZMod.val_injective N (by omega)
  · simp [turn, hj]

private theorem not_half_turn (hN : Even N) (i : Fin 3) (k : Fin 2) (x : TorusSite N) (h1 : (k : ℕ) ≤ (x i).val) (h2 : (x i).val ≤ N / 2) :
    ¬Half i k (turn i k x) := by
  have h3 := val_reflect hN k (x i)
  simp only [Half, turn, ite_true]
  obtain ⟨m, hm⟩ := hN
  omega

private theorem posSemidef_half {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (lam : ℝ) (hN : Even N) (i : Fin 3) (k : Fin 2) :
    Matrix.PosSemidef fun x y : {x : TorusSite N // Half i k x} => torusMatrix N ε lam 0 x (turn i k y) := by
  classical
  refine .of_dotProduct_mulVec_nonneg ?_ fun a => ?_
  · ext x y
    change torusMatrix N ε lam 0 y (turn i k x) = torusMatrix N ε lam 0 x (turn i k y)
    rw [← torusMatrix_turn ε lam i k, turn_turn]
    exact (torusMatrix_isSymm ε lam).apply _ _
  · have hinj : Function.Injective (Subtype.val : {x : TorusSite N // Half i k x} → TorusSite N) := Subtype.val_injective
    let a' : TorusField N := Function.extend Subtype.val a 0
    have ha (x : {x : TorusSite N // Half i k x}) : a' x = a x := hinj.extend_apply _ _ _
    have ha0 (x : TorusSite N) (hx : x ∉ Set.range (Subtype.val : {x : TorusSite N // Half i k x} → TorusSite N)) : a' x = 0 :=
      Function.extend_apply' _ _ _ hx
    have hpos := torusKernelReflectionPositive ε hε N hN i k a' fun x hx => by
      by_contra h
      exact hx (ha0 x fun ⟨y, hy⟩ => h (hy ▸ y.2))
    refine hpos.trans_eq ?_
    simp only [dotProduct, Matrix.mulVec, star_trivial, mul_sum]
    refine (Fintype.sum_of_injective _ hinj _ _ (fun x hx => sum_eq_zero fun y _ => by rw [ha0 x hx, zero_mul, zero_mul]) fun x => ?_).symm
    refine Fintype.sum_of_injective _ hinj _ _ (fun y hy => by rw [ha0 y hy, mul_zero]) fun y => ?_
    have hne : (x : TorusSite N) ≠ turn i k y := fun h => half_disjoint hN i k y y.2 (h ▸ x.2)
    rw [ha, ha, mul_assoc]
    simp only [torusMatrix, hne, ite_false, Pi.zero_apply, add_zero]
    rfl

end ReflectedLaws

open ReflectedLaws

/-- **Reflection positivity on tori** (line 1095). -/
theorem torusReflectionPositivity : Phi44Eps.TorusReflectionPositivity.Stmt := by
  classical
  intro ε hε g lam h hg N _ hN i k F hF ϑ μ hdep hL
  have hP : IsProbabilityMeasure μ := isProbabilityMeasure_ferroLaw hg.1 _ _ _
  refine integrable_and_nonneg_of_continuous (q := fun x : TorusSite N => (k : ℕ) ≤ (x i).val ∧ (x i).val ≤ N / 2) (μ := μ) (T := fun φ x => φ (ϑ x))
    (measurePreserving_reflect (turn_turn i k) (torusMatrix_turn ε lam i k) (fun _ => rfl) g (-lam)) (fun G hG => ?_) hF
    (fun φ φ' H => hdep φ φ' fun x h1 h2 => H x ⟨h1, h2⟩) hL
  exact integral_reflect_nonneg (p := Half i k) (turn_turn i k) (half_disjoint hN i k) (half_fixed hN i k) (torusMatrix_isSymm ε lam)
    (torusMatrix_turn ε lam i k) (fun _ => rfl) (posSemidef_half hε lam hN i k) hg.1 (-lam) G
    fun φ φ' H => hG φ φ' fun x hx => H x (not_half_turn hN i k x hx.1 hx.2)

end Phi44Eps.Proofs
