module

public import Phi44Eps.Statements.Foundations.FndA.LeeYang
public import Phi44Eps.Proofs.S5.Signs.SignSum
import Phi44Eps.Proofs.Foundations.LeeYang.Hurwitz
import Phi44Eps.Proofs.Foundations.LeeYang.Ising
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Topology.UniformSpace.CompactConvergence

/-!
# The zeros of the Laplace transform for signs

Target `leeYangZeros : Phi44Eps.LeeYangZeros.Stmt` (background F7; paper `paper/phi44eps.tex`, line 831).

* `signProb J s`: the probability of the sign vector `s` in the Ising model with the matrix `J`, `b = 1` and no field.
* `integral_ferroLaw_one`: complex expectations are finite sums; `integral_exp_ferroLaw_one` is the case of the Laplace transform of `⟨f,φ⟩`.
* `leeYangZeros`: for `f > 0` and `Re z > 0` this is `sum_signWeight_mul_exp_ne_zero`; for `f ≥ 0` take `f + t`, `t ↓ 0`, in Hurwitz's theorem; for `Re z < 0` replace
  `s` by `-s`.
-/

public section

open MeasureTheory Filter Finset
open scoped ENNReal Topology

namespace Phi44Eps.Proofs

namespace LeeYang

open Signs

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The probability of the sign vector `s` in the Ising model with the matrix `J`. -/
@[expose] noncomputable def signProb (J : Matrix X X ℝ) (s : X → ℤˣ) : ℝ := signWeight 1 J 0 s / ∑ t : X → ℤˣ, signWeight 1 J 0 t

theorem signProb_pos (J : Matrix X X ℝ) (s : X → ℤˣ) : 0 < signProb J s := div_pos (signWeight_pos _ _ _ _) (sum_signWeight_pos _ _ _)

theorem sum_signProb (J : Matrix X X ℝ) : ∑ s, signProb J s = 1 := by
  simp only [signProb]
  rw [← Finset.sum_div, div_self (sum_signWeight_pos _ _ _).ne']

theorem signProb_neg (J : Matrix X X ℝ) (s : X → ℤˣ) : signProb J (-s) = signProb J s := by
  simp only [signProb, signWeight, ferroExponent, signField_one_apply, Pi.neg_apply, Pi.zero_apply, zero_mul, Units.val_neg, Int.cast_neg, mul_neg, neg_mul,
    neg_neg, neg_zero]

/-- Expectations in the Ising model are finite sums over the sign vectors. -/
theorem integral_ferroLaw_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (J : Matrix X X ℝ) (F : (X → ℝ) → E) :
    ∫ φ, F φ ∂ferroLaw ⊤ 1 J 0 = ∑ s : X → ℤˣ, signProb J s • F fun x => ((s x : ℤ) : ℝ) := by
  rw [ferroLaw_top, integral_finsetSum_measure fun s _ => (integrable_dirac enorm_lt_top).smul_measure ENNReal.ofReal_ne_top]
  refine Finset.sum_congr rfl fun s _ => ?_
  change ∫ φ, F φ ∂(ENNReal.ofReal (signProb J s) • Measure.dirac (signField 1 s)) = _
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (signProb_pos J s).le]
  have : signField 1 s = fun x => ((s x : ℤ) : ℝ) := funext fun x => signField_one_apply s x
  rw [this]

/-- The Laplace transform of `⟨f,φ⟩` in the Ising model. -/
theorem integral_exp_ferroLaw_one (J : Matrix X X ℝ) (f : X → ℝ) (z : ℂ) :
    ∫ φ, Complex.exp (z * ((∑ x, f x * φ x : ℝ) : ℂ)) ∂ferroLaw ⊤ 1 J 0 =
      ∑ s : X → ℤˣ, (signProb J s : ℂ) * Complex.exp (z * ((∑ x, f x * ((s x : ℤ) : ℝ) : ℝ) : ℂ)) := by
  rw [integral_ferroLaw_one]
  simp only [Complex.real_smul]

/-- The Laplace transform of `⟨f,s⟩`, the finite sum of `integral_exp_ferroLaw_one`. -/
@[expose] noncomputable def laplaceSum (J : Matrix X X ℝ) (f : X → ℝ) (z : ℂ) : ℂ :=
  ∑ s : X → ℤˣ, (signProb J s : ℂ) * Complex.exp (z * ((∑ x, f x * ((s x : ℤ) : ℝ) : ℝ) : ℂ))

theorem laplaceSum_neg (J : Matrix X X ℝ) (f : X → ℝ) (z : ℂ) : laplaceSum J f (-z) = laplaceSum J f z := by
  rw [laplaceSum, ← Equiv.sum_comp (Equiv.neg (X → ℤˣ))]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [Equiv.neg_apply, signProb_neg, Pi.neg_apply, Units.val_neg, Int.cast_neg, mul_neg, Finset.sum_neg_distrib, Complex.ofReal_neg, neg_mul, neg_neg]

private theorem laplaceSum_ne_zero_of_pos {J : Matrix X X ℝ} (hJ : IsFerromagnetic J) {f : X → ℝ} (hf : ∀ x, 0 < f x) {z : ℂ} (hz : 0 < z.re) :
    laplaceSum J f z ≠ 0 := by
  have h := sum_signWeight_mul_exp_ne_zero J hJ.2 (fun x => z * f x) fun x => by
    rw [Complex.re_mul_ofReal]
    exact mul_pos hz (hf x)
  have hS : ((∑ t : X → ℤˣ, signWeight 1 J 0 t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (sum_signWeight_pos _ _ _).ne'
  have e : laplaceSum J f z = (∑ s : X → ℤˣ, (signWeight 1 J 0 s : ℂ) * Complex.exp (∑ x, z * f x * ((s x : ℤ) : ℂ))) /
      ((∑ t : X → ℤˣ, signWeight 1 J 0 t : ℝ) : ℂ) := by
    rw [laplaceSum, Finset.sum_div]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [signProb, Complex.ofReal_div, div_mul_eq_mul_div]
    congr 3
    push_cast
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => (mul_assoc _ _ _).symm
  rw [e]
  exact div_ne_zero h hS

private theorem laplaceSum_ne_zero_of_re_pos {J : Matrix X X ℝ} (hJ : IsFerromagnetic J) {f : X → ℝ} (hf : ∀ x, 0 ≤ f x) {z : ℂ} (hz : 0 < z.re) :
    laplaceSum J f z ≠ 0 := by
  have hd : ∀ g : X → ℝ, Differentiable ℂ (laplaceSum J g) := fun g => by unfold laplaceSum; fun_prop
  let G : C(ℝ × ℂ, ℂ) := ⟨fun p => laplaceSum J (fun x => f x + p.1) p.2, by unfold laplaceSum; fun_prop⟩
  have h0 : TendstoLocallyUniformly (fun (t : ℝ) (w : ℂ) => laplaceSum J (fun x => f x + t) w) (laplaceSum J f) (𝓝[>] 0) := by
    have h := (ContinuousMap.tendsto_iff_tendstoLocallyUniformly.1 ((G.curry.continuous.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))))
    have e : (G.curry 0 : ℂ → ℂ) = laplaceSum J f := by
      funext w
      simp [G]
    rw [e] at h
    exact h
  have h1 : laplaceSum J f 1 ≠ 0 := by
    have e : laplaceSum J f 1 = ((∑ s : X → ℤˣ, signProb J s * Real.exp (∑ x, f x * ((s x : ℤ) : ℝ)) : ℝ) : ℂ) := by
      rw [laplaceSum]
      push_cast
      simp only [one_mul]
    rw [e]
    exact Complex.ofReal_ne_zero.2 (Finset.sum_pos (fun s _ => mul_pos (signProb_pos J s) (Real.exp_pos _)) Finset.univ_nonempty).ne'
  refine entire_limit_ne_zero (U := {w : ℂ | 0 < w.re}) (isOpen_lt continuous_const Complex.continuous_re) (fun _ => hd _) (hd f) h0 ?_ h1 hz
  filter_upwards [self_mem_nhdsWithin] with t ht w hw
  exact laplaceSum_ne_zero_of_pos hJ (fun x => add_pos_of_nonneg_of_pos (hf x) ht) hw

end LeeYang

/-- **The theorem of Lee and Yang** (background F7). -/
theorem leeYangZeros : Phi44Eps.LeeYangZeros.Stmt := by
  classical
  intro X _ J f hJ hf z hz
  rw [LeeYang.integral_exp_ferroLaw_one]
  change LeeYang.laplaceSum J f z ≠ 0
  rcases hz.lt_or_gt with h | h
  · rw [← LeeYang.laplaceSum_neg]
    exact LeeYang.laplaceSum_ne_zero_of_re_pos hJ hf (by simpa using h)
  · exact LeeYang.laplaceSum_ne_zero_of_re_pos hJ hf h

end Phi44Eps.Proofs
