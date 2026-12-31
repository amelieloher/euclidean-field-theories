module

public import Phi44Eps.Defs.S19.Block
public import Phi44Eps.Proofs.S19.Chaos.Propagator
public import Phi44Eps.Proofs.S19.Kernels.Setup
public import Phi44Eps.Proofs.S19.Kernels.Sigma
import Phi44Eps.Proofs.Foundations.HeatBath.Exp
import Phi44Eps.Proofs.S15.GoodBounds.Sums
import Phi44Eps.Proofs.S19.Kernels.Symbol
import Phi44Eps.Proofs.S19.Transport.Block
import Phi44Eps.Proofs.S9.Tangent.Exponential
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# The modes of a block

Paper `paper/phi44eps.tex`, lines 8449–8489. The characters of the torus are joint eigenvectors of `𝒮`, `e^{-t𝒮}`, `(1-𝒮)e^{-t𝒮}` and of the covariance `D_{r,R} 𝒮⁻¹` of `k̃(0)`, with the eigenvalues `σ`, `e^{-tσ}`, `(1-σ)e^{-tσ}` and
`d_r (1-s)/σ`. All these matrices have nonnegative entries and are invariant under translations. This gives the two instances `modelOne` (linear part of `Ψ`) and `modelTwo` (quadratic part) of `Model`.
-/

public section

open MeasureTheory Finset
open scoped ComplexConjugate Matrix Nat

namespace Phi44Eps.Proofs.Chaos

open _root_.Phi44Eps.Proofs.Fourier BlockSymbol

/-! ### Characters -/

section Torus

variable {N : ℕ} [NeZero N]

private theorem char_eq (a : ZMod N) (x z : ℤ) (hx : (x : ZMod N) = a) :
    ZMod.stdAddChar (a * (z : ZMod N)) = Complex.exp (((2 * Real.pi / N * (x : ℝ) * (z : ℝ) : ℝ) : ℂ) * Complex.I) := by
  have h : (((x * z : ℤ)) : ZMod N) = a * z := by push_cast; rw [hx]
  rw [← h, ZMod.stdAddChar_coe]
  congr 1
  push_cast
  ring

omit [NeZero N] in
private theorem rep_cast (x : TorusSite N) (i : Fin 3) : ((torusRep x i : ℤ) : ZMod N) = x i := congrFun (torusProj_torusRep x) i

/-- (As in `S19/Kernels/Sigma.lean`, where it is private.) -/
private theorem cos_zone (k x : TorusSite N) : Real.cos (momentumDot (zoneMomentum k) (torusRep x)) = (torusChar k x).re := by
  have h (i : Fin 3) := char_eq (k i) (torusRep k i) (torusRep x i) (rep_cast k i)
  simp only [rep_cast] at h
  have e : Complex.exp ((momentumDot (zoneMomentum k) (torusRep x) : ℂ) * Complex.I) = torusChar k x := by
    simp only [torusChar, h, ← Complex.exp_sum]
    congr 1
    simp only [momentumDot, zoneMomentum, siteToSpace, PiLp.smul_apply, smul_eq_mul]
    push_cast
    rw [Finset.sum_mul]
  rw [← e, Complex.exp_ofReal_mul_I_re]

theorem char_mul_conj (k x : TorusSite N) : torusChar k x * conj (torusChar k x) = 1 := by
  rw [conj_torusChar, ← torusChar_add_right, add_neg_cancel, torusChar_zero_right]

theorem norm_char (k x : TorusSite N) : ‖torusChar k x‖ = 1 := by
  have h := char_mul_conj k x
  rw [Complex.mul_conj'] at h
  have h2 : ‖torusChar k x‖ ^ 2 = 1 := by exact_mod_cast h
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h2

/-- A character is an eigenvector of an even convolution. -/
private theorem conv_char {A : Matrix (TorusSite N) (TorusSite N) ℝ} (hA : ∀ x y, A x y = A (x - y) 0) (he : ∀ x, A (-x) 0 = A x 0) (k x : TorusSite N) :
    ∑ y, (A x y : ℂ) * torusChar k y = (cosSum (fun x => A x 0) k : ℂ) * torusChar k x := by
  have h1 : conj (∑ z, (A z 0 : ℂ) * torusChar k z) = ∑ z, (A z 0 : ℂ) * torusChar k z := by
    rw [map_sum, ← Equiv.sum_comp (Equiv.neg (TorusSite N))]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [Equiv.neg_apply, map_mul, Complex.conj_ofReal, conj_torusChar, neg_neg, he]
  have h2 : ∑ z, (A z 0 : ℂ) * torusChar k z = (cosSum (fun x => A x 0) k : ℂ) := by
    rw [← Complex.conj_eq_iff_re.1 h1]
    congr 1
    rw [Complex.re_sum, cosSum]
    exact Finset.sum_congr rfl fun z _ => by rw [Complex.re_ofReal_mul, cos_zone]
  rw [← h2, ← h1, map_sum, sum_mul, ← Equiv.sum_comp (Equiv.subLeft x)]
  refine sum_congr rfl fun z _ => ?_
  rw [Equiv.subLeft_apply, hA, sub_sub_cancel, map_mul, Complex.conj_ofReal, conj_torusChar, sub_eq_add_neg, torusChar_add_right]
  ring

end Torus

private theorem sum_one_mul {X : Type} [Fintype X] [DecidableEq X] (v : X → ℂ) (x : X) : ∑ y, (((1 : Matrix X X ℝ) x y : ℝ) : ℂ) * v y = v x := by
  rw [Finset.sum_eq_single x (fun y _ hy => by rw [Matrix.one_apply_ne' hy, Complex.ofReal_zero, zero_mul]) fun h => absurd (mem_univ x) h, Matrix.one_apply_eq, Complex.ofReal_one, one_mul]

/-- The exponential of a matrix on an eigenvector. -/
private theorem exp_eigen {X : Type} [Fintype X] [DecidableEq X] {A : Matrix X X ℝ} {v : X → ℂ} {l : ℝ} (h : ∀ x, ∑ y, (A x y : ℂ) * v y = l * v x) (x : X) :
    ∑ y, (NormedSpace.exp A x y : ℂ) * v y = (Real.exp l : ℂ) * v x := by
  have hp (n : ℕ) : ∀ x, ∑ y, ((A ^ n) x y : ℂ) * v y = (l : ℂ) ^ n * v x := by
    induction n with
    | zero => intro x; simp only [pow_zero, one_mul, sum_one_mul]
    | succ n ih =>
      intro x
      calc ∑ y, ((A ^ (n + 1)) x y : ℂ) * v y = ∑ z, ((A ^ n) x z : ℂ) * ∑ y, (A z y : ℂ) * v y := by
            simp only [pow_succ, Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul, sum_mul, mul_sum]
            rw [sum_comm]
            exact sum_congr rfl fun z _ => sum_congr rfl fun y _ => by ring
        _ = _ := by
            simp only [h, mul_left_comm _ (l : ℂ), ← mul_sum, ih]
            ring
  have h1 : HasSum (fun n : ℕ => ∑ y, (((n ! : ℝ)⁻¹ * (A ^ n) x y : ℝ) : ℂ) * v y) (∑ y, (NormedSpace.exp A x y : ℂ) * v y) :=
    hasSum_sum fun y _ => (Complex.hasSum_ofReal.2 (HeatBath.hasSum_exp_apply A x y)).mul_right _
  have h2 : HasSum (fun n : ℕ => (((l ^ n / n ! : ℝ)) : ℂ) * v x) ((Real.exp l : ℂ) * v x) := by
    have h3 : HasSum (fun n : ℕ => l ^ n / n !) (Real.exp l) := by
      rw [Real.exp_eq_exp_ℝ]
      exact NormedSpace.expSeries_div_hasSum_exp l
    exact (Complex.hasSum_ofReal.2 h3).mul_right _
  refine h1.unique (h2.congr_fun fun n => ?_)
  calc ∑ y, (((n ! : ℝ)⁻¹ * (A ^ n) x y : ℝ) : ℂ) * v y = ((n ! : ℝ)⁻¹ : ℂ) * ∑ y, ((A ^ n) x y : ℂ) * v y := by
        rw [mul_sum]
        exact sum_congr rfl fun y _ => by push_cast; ring
    _ = _ := by rw [hp]; push_cast; ring

/-! ### The matrices of a block -/

variable {B : UpperBlock} {C₀ c₀ : ℝ}

private theorem D_shift (B : UpperBlock) (a x y : TorusSite B.N) : B.D (x + a) (y + a) = B.D x y := by rw [D_apply, D_apply B x y, add_sub_add_right_eq_sub]

private theorem G_shift (B : UpperBlock) (a x y : TorusSite B.N) : B.G 0 (x + a) (y + a) = B.G 0 x y := by rw [G_apply, G_apply B x y, add_sub_add_right_eq_sub]

private theorem DG_shift (B : UpperBlock) (a x y : TorusSite B.N) : (B.D * B.G 0) (x + a) (y + a) = (B.D * B.G 0) x y := by
  rw [Matrix.mul_apply, Matrix.mul_apply, ← Equiv.sum_comp (Equiv.addRight a)]
  exact sum_congr rfl fun z _ => by rw [Equiv.coe_addRight, D_shift, G_shift]

private theorem S_shift (B : UpperBlock) (a x y : TorusSite B.N) : B.S (x + a) (y + a) = B.S x y := by
  simp only [UpperBlock.S, Matrix.sub_apply, DG_shift, Matrix.one_apply, add_left_inj]

private theorem of_shift {N : ℕ} {A : Matrix (TorusSite N) (TorusSite N) ℝ} (h : ∀ a x y, A (x + a) (y + a) = A x y) (x y : TorusSite N) : A x y = A (x - y) 0 := by
  rw [← h y (x - y) 0, sub_add_cancel, zero_add]

private theorem S_even (hB : BlockFacts C₀ c₀ B) (x : TorusSite B.N) : B.S (-x) 0 = B.S x 0 := by
  have h1 : (B.D * B.G 0) (-x) 0 = (B.D * B.G 0) x 0 := by
    rw [DG_apply, DG_apply, ← Equiv.sum_comp (Equiv.neg (TorusSite B.N))]
    refine sum_congr rfl fun z _ => ?_
    rw [Equiv.neg_apply, G_even, ← D_even hB (x - z)]
    congr 2
    abel
  simp only [UpperBlock.S, Matrix.sub_apply, h1, Matrix.one_apply, neg_eq_zero]

private theorem S_char (hB : BlockFacts C₀ c₀ B) (k x : TorusSite B.N) : ∑ y, (B.S x y : ℂ) * torusChar k y = (B.σ k : ℂ) * torusChar k x :=
  conv_char (of_shift (S_shift B)) (S_even hB) k x

private theorem D_char (hB : BlockFacts C₀ c₀ B) (k x : TorusSite B.N) : ∑ y, (B.D x y : ℂ) * torusChar k y = ((B.d * (1 - B.s (B.mom k)) : ℝ) : ℂ) * torusChar k x := by
  rw [conv_char (D_apply B) (D_even hB) k x, cosSum_D hB]

theorem sigma_pos (hB : BlockFacts C₀ c₀ B) (k : TorusSite B.N) : 0 < B.σ k :=
  lt_of_lt_of_le (by linarith [rho_pos hB, half_rho_le hB]) (sigma_bounds hB k).2.1

variable (B) in
/-- `e^{-t𝒮}`. -/
@[expose] noncomputable def heat (t : ℝ) : B.Mat := NormedSpace.exp (-t • B.S)

theorem heat_nonneg (hB : BlockFacts C₀ c₀ B) {t : ℝ} (ht : 0 ≤ t) (x y : TorusSite B.N) : 0 ≤ heat B t x y := by
  have e : -t • B.S = t • (B.D * B.G 0) + (-t) • (1 : B.Mat) := by
    rw [UpperBlock.S, smul_sub, neg_smul, neg_smul]
    abel
  rw [heat, e, HeatBath.exp_add_smul_one, Matrix.smul_apply, smul_eq_mul]
  refine mul_nonneg (Real.exp_pos _).le (HeatBath.exp_apply_nonneg (fun x y => ?_) x y)
  exact mul_nonneg ht (sum_nonneg fun z _ => mul_nonneg (Transport.D_nonneg hB.contractive x z) (Transport.G_nonneg hB.contractive 0 z y))

theorem heat_shift (B : UpperBlock) (t : ℝ) (a x y : TorusSite B.N) : heat B t (x + a) (y + a) = heat B t x y :=
  SourceTangent.exp_translate (fun a x y => by rw [Matrix.smul_apply, Matrix.smul_apply, S_shift]) a x y

theorem heat_char (hB : BlockFacts C₀ c₀ B) (t : ℝ) (k x : TorusSite B.N) : ∑ y, (heat B t x y : ℂ) * torusChar k y = (Real.exp (-(t * B.σ k)) : ℂ) * torusChar k x :=
  exp_eigen (fun x => by
    simp only [Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul, mul_assoc, ← mul_sum, S_char hB]
    push_cast
    ring) x

private theorem continuous_heat (B : UpperBlock) (x y : TorusSite B.N) : Continuous fun t => heat B t x y := by
  have h := (HeatBath.continuous_exp_smul_apply B.S x y).comp continuous_neg
  exact h

/-- `(1-𝒮) e^{-t𝒮}`. -/
@[expose] noncomputable def heatW (B : UpperBlock) (t : ℝ) : B.Mat := (1 - B.S) * heat B t

private theorem one_sub_S (B : UpperBlock) : 1 - B.S = B.D * B.G 0 := by rw [UpperBlock.S, sub_sub_cancel]

private theorem one_sub_S_nonneg (hB : BlockFacts C₀ c₀ B) (x y : TorusSite B.N) : 0 ≤ (1 - B.S) x y := by
  rw [one_sub_S]
  exact sum_nonneg fun z _ => mul_nonneg (Transport.D_nonneg hB.contractive x z) (Transport.G_nonneg hB.contractive 0 z y)

theorem heatW_nonneg (hB : BlockFacts C₀ c₀ B) {t : ℝ} (ht : 0 ≤ t) (x y : TorusSite B.N) : 0 ≤ heatW B t x y :=
  sum_nonneg fun z _ => mul_nonneg (one_sub_S_nonneg hB x z) (heat_nonneg hB ht z y)

theorem heatW_shift (B : UpperBlock) (t : ℝ) (a x y : TorusSite B.N) : heatW B t (x + a) (y + a) = heatW B t x y := by
  rw [heatW, Matrix.mul_apply, Matrix.mul_apply, ← Equiv.sum_comp (Equiv.addRight a)]
  exact sum_congr rfl fun z _ => by rw [Equiv.coe_addRight, heat_shift, one_sub_S, DG_shift]

theorem heatW_char (hB : BlockFacts C₀ c₀ B) (t : ℝ) (k x : TorusSite B.N) :
    ∑ y, (heatW B t x y : ℂ) * torusChar k y = (((1 - B.σ k) * Real.exp (-(t * B.σ k)) : ℝ) : ℂ) * torusChar k x := by
  have h1 : ∑ y, (((1 - B.S) x y : ℝ) : ℂ) * torusChar k y = ((1 - B.σ k : ℝ) : ℂ) * torusChar k x := by
    simp only [Matrix.sub_apply, Complex.ofReal_sub, sub_mul, sum_sub_distrib, S_char hB, sum_one_mul, Complex.ofReal_one, one_mul]
  calc ∑ y, (heatW B t x y : ℂ) * torusChar k y = ∑ z, (((1 - B.S) x z : ℝ) : ℂ) * ∑ y, (heat B t z y : ℂ) * torusChar k y := by
        simp only [heatW, Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul, sum_mul, mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun z _ => sum_congr rfl fun y _ => by ring
    _ = _ := by
        simp only [heat_char hB, mul_left_comm _ (Real.exp _ : ℂ), ← mul_sum, h1]
        push_cast
        ring

private theorem continuous_heatW (B : UpperBlock) (x y : TorusSite B.N) : Continuous fun t => heatW B t x y := by
  simp only [heatW, Matrix.mul_apply]
  exact continuous_finsetSum _ fun z _ => continuous_const.mul (continuous_heat B z y)

/-- The row sums of the heat matrices. -/
private theorem heat_sum (hB : BlockFacts C₀ c₀ B) (t : ℝ) (x : TorusSite B.N) : ∑ y, heat B t x y = Real.exp (-(t * B.σ 0)) := by
  have h := heat_char hB t 0 x
  simp only [torusChar_zero_left, mul_one] at h
  exact_mod_cast h

private theorem heatW_sum (hB : BlockFacts C₀ c₀ B) (t : ℝ) (x : TorusSite B.N) : ∑ y, heatW B t x y = (1 - B.σ 0) * Real.exp (-(t * B.σ 0)) := by
  have h := heatW_char hB t 0 x
  simp only [torusChar_zero_left, mul_one] at h
  exact_mod_cast h

private theorem heat_le_one (hB : BlockFacts C₀ c₀ B) {t : ℝ} (ht : 0 ≤ t) (x y : TorusSite B.N) : heat B t x y ≤ 1 := by
  refine (single_le_sum (f := fun y => heat B t x y) (fun y _ => heat_nonneg hB ht x y) (mem_univ y)).trans ?_
  rw [heat_sum hB, Real.exp_le_one_iff]
  exact neg_nonpos.2 (mul_nonneg ht (sigma_pos hB 0).le)

private theorem heatW_le (hB : BlockFacts C₀ c₀ B) {t : ℝ} (ht : 0 ≤ t) (x y : TorusSite B.N) : heatW B t x y ≤ Real.exp (-B.σ 0 * t) := by
  refine (single_le_sum (f := fun y => heatW B t x y) (fun y _ => heatW_nonneg hB ht x y) (mem_univ y)).trans ?_
  rw [heatW_sum hB, show -(t * B.σ 0) = -B.σ 0 * t by ring]
  exact mul_le_of_le_one_left (Real.exp_pos _).le (by linarith [sigma_pos hB 0])

/-- Products of `(1-𝒮)e^{-t𝒮}` with a bounded continuous function are integrable. -/
theorem integrableOn_heatW (hB : BlockFacts C₀ c₀ B) (x y : TorusSite B.N) {f : ℝ → ℝ} (hf : Continuous f) (h : ∀ t, 0 < t → |f t| ≤ 1) :
    IntegrableOn (fun t => heatW B t x y * f t) (Set.Ioi 0) := by
  refine (integrableOn_exp_mul_Ioi (neg_lt_zero.2 (sigma_pos hB 0)) 0).mono' ((continuous_heatW B x y).mul hf).aestronglyMeasurable.restrict
    ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun t ht => ?_))
  have ht0 : 0 ≤ t := le_of_lt ht
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (heatW_nonneg hB ht0 x y)]
  exact (mul_le_of_le_one_right (heatW_nonneg hB ht0 x y) (h t ht)).trans (heatW_le hB ht0 x y)

/-- The entries of `e^{-t𝒮}` are integrable, also after multiplication with a bounded continuous function. -/
theorem integrableOn_heat (hB : BlockFacts C₀ c₀ B) (x y : TorusSite B.N) {f : ℝ → ℝ} (hf : Continuous f) (h : ∀ t, 0 < t → |f t| ≤ 1) :
    IntegrableOn (fun t => heat B t x y * f t) (Set.Ioi 0) := by
  refine (integrableOn_exp_mul_Ioi (neg_lt_zero.2 (sigma_pos hB 0)) 0).mono' ((continuous_heat B x y).mul hf).aestronglyMeasurable.restrict
    ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun t ht => ?_))
  have ht0 : 0 ≤ t := le_of_lt ht
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (heat_nonneg hB ht0 x y)]
  refine (mul_le_of_le_one_right (heat_nonneg hB ht0 x y) (h t ht)).trans ((single_le_sum (f := fun y => heat B t x y) (fun y _ => heat_nonneg hB ht0 x y) (mem_univ y)).trans ?_)
  rw [heat_sum hB]
  exact le_of_eq (congrArg _ (by ring))

theorem heat_mul_bounds (hB : BlockFacts C₀ c₀ B) (i j : TorusSite B.N × TorusSite B.N) :
    (Continuous fun t => heat B t i.1 j.1 * heat B t i.2 j.2) ∧ ∀ t, 0 < t → |heat B t i.1 j.1 * heat B t i.2 j.2| ≤ 1 := by
  refine ⟨(continuous_heat B _ _).mul (continuous_heat B _ _), fun t ht => ?_⟩
  rw [abs_of_nonneg (mul_nonneg (heat_nonneg hB ht.le _ _) (heat_nonneg hB ht.le _ _))]
  exact (mul_le_of_le_one_right (heat_nonneg hB ht.le _ _) (heat_le_one hB ht.le _ _)).trans (heat_le_one hB ht.le _ _)

theorem heat_bounds (hB : BlockFacts C₀ c₀ B) (x y : TorusSite B.N) : (Continuous fun t => heat B t x y) ∧ ∀ t, 0 < t → |heat B t x y| ≤ 1 :=
  ⟨continuous_heat B x y, fun t ht => by rw [abs_of_nonneg (heat_nonneg hB ht.le x y)]; exact heat_le_one hB ht.le x y⟩

/-! ### The covariance -/

/-- The covariance `D_{r,R} 𝒮⁻¹` of `k̃(0)`. -/
@[expose] noncomputable def cov (B : UpperBlock) : B.Mat := B.D * B.S⁻¹

/-- The variance of a mode, `n⁻³ d_r (1-s(p))/σ(p)`. -/
@[expose] noncomputable def modeVar (B : UpperBlock) (k : TorusSite B.N) : ℝ := ((B.N : ℝ) ^ 3)⁻¹ * (B.d * (1 - B.s (B.mom k)) / B.σ k)

theorem modeVar_nonneg (hB : BlockFacts C₀ c₀ B) (k : TorusSite B.N) : 0 ≤ modeVar B k :=
  mul_nonneg (by positivity) (div_nonneg (mul_nonneg (mass_pos hB).le (one_sub_bounds hB _).1) (sigma_pos hB k).le)

private theorem cov_char (hB : BlockFacts C₀ c₀ B) (hS : IsUnit B.S.det) (k x : TorusSite B.N) :
    ∑ y, (cov B x y : ℂ) * torusChar k y = ((B.d * (1 - B.s (B.mom k)) / B.σ k : ℝ) : ℂ) * torusChar k x := by
  have hσ : (B.σ k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (sigma_pos hB k).ne'
  have h1 (z : TorusSite B.N) : ∑ y, (B.S⁻¹ z y : ℂ) * torusChar k y = (B.σ k : ℂ)⁻¹ * torusChar k z := by
    have h2 : ∑ y, (B.S⁻¹ z y : ℂ) * ∑ u, (B.S y u : ℂ) * torusChar k u = torusChar k z := by
      calc _ = ∑ u, (((B.S⁻¹ * B.S) z u : ℝ) : ℂ) * torusChar k u := by
            simp only [Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul, sum_mul, mul_sum]
            rw [sum_comm]
            exact sum_congr rfl fun z _ => sum_congr rfl fun y _ => by ring
        _ = _ := by rw [Matrix.nonsing_inv_mul _ hS]; exact sum_one_mul _ z
    simp only [S_char hB, mul_left_comm _ (B.σ k : ℂ), ← mul_sum] at h2
    rw [← h2, inv_mul_cancel_left₀ hσ]
  calc _ = ∑ z, (B.D x z : ℂ) * ∑ y, (B.S⁻¹ z y : ℂ) * torusChar k y := by
        simp only [cov, Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul, sum_mul, mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun z _ => sum_congr rfl fun y _ => by ring
    _ = _ := by
        simp only [h1, mul_left_comm _ (B.σ k : ℂ)⁻¹, ← mul_sum, D_char hB]
        push_cast
        ring

/-- The covariance is a combination of characters. -/
theorem cov_eq (hB : BlockFacts C₀ c₀ B) (hS : IsUnit B.S.det) (x y : TorusSite B.N) : (cov B x y : ℂ) = ∑ k, (modeVar B k : ℂ) * (torusChar k x * conj (torusChar k y)) := by
  have hN : (B.N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne B.N)
  have h1 : ∑ z, (cov B x z : ℂ) * ∑ k, torusChar k z * conj (torusChar k y) = (B.N : ℂ) ^ 3 * cov B x y := by
    have h2 (z : TorusSite B.N) : ∑ k, torusChar k z * conj (torusChar k y) = if z = y then (B.N : ℂ) ^ 3 else 0 := by
      simp only [conj_torusChar, ← torusChar_add_right, sum_torusChar, ← sub_eq_add_neg, sub_eq_zero]
    simp only [h2, mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true]
    ring
  have h3 : ∑ z, (cov B x z : ℂ) * ∑ k, torusChar k z * conj (torusChar k y) =
      ∑ k, ((B.d * (1 - B.s (B.mom k)) / B.σ k : ℝ) : ℂ) * (torusChar k x * conj (torusChar k y)) := by
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [← mul_assoc, ← cov_char hB hS, sum_mul]
    exact sum_congr rfl fun z _ => by ring
  rw [← mul_right_inj' (pow_ne_zero 3 hN), ← h1, h3, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [modeVar]
  push_cast
  field_simp

theorem cov_symm (hB : BlockFacts C₀ c₀ B) (hS : IsUnit B.S.det) (x y : TorusSite B.N) : cov B x y = cov B y x := by
  apply Complex.ofReal_injective
  rw [← Complex.conj_ofReal (cov B y x), cov_eq hB hS, cov_eq hB hS, map_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [map_mul, map_mul, Complex.conj_conj, Complex.conj_ofReal]
  ring

theorem cov_posSemidef (hB : BlockFacts C₀ c₀ B) (hS : IsUnit B.S.det) : (cov B).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v => ?_
  · ext x y
    rw [Matrix.conjTranspose_apply, star_trivial]
    exact cov_symm hB hS y x
  · have h : ((star v ⬝ᵥ (cov B *ᵥ v) : ℝ) : ℂ) = ((∑ k, modeVar B k * ‖∑ x, (v x : ℂ) * torusChar k x‖ ^ 2 : ℝ) : ℂ) := by
      have h1 (k : TorusSite B.N) : (‖∑ x, (v x : ℂ) * torusChar k x‖ : ℂ) ^ 2 = ∑ x, ∑ y, (v x : ℂ) * v y * (torusChar k x * conj (torusChar k y)) := by
        rw [← Complex.mul_conj', map_sum, sum_mul_sum]
        refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
        rw [map_mul, Complex.conj_ofReal]
        ring
      push_cast
      simp only [h1, dotProduct, Matrix.mulVec, star_trivial, Complex.ofReal_sum, Complex.ofReal_mul, cov_eq hB hS, mul_sum, sum_mul]
      rw [sum_comm' (t' := univ) (s' := fun _ => univ) (by simp)]
      calc _ = ∑ x, ∑ y, ∑ k, (v x : ℂ) * v y * ((modeVar B k : ℂ) * (torusChar k x * conj (torusChar k y))) := by
            rw [sum_comm]
            exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun k _ => by ring
        _ = ∑ x, ∑ k, ∑ y, (v x : ℂ) * v y * ((modeVar B k : ℂ) * (torusChar k x * conj (torusChar k y))) := sum_congr rfl fun x _ => sum_comm
        _ = ∑ k, ∑ x, ∑ y, (v x : ℂ) * v y * ((modeVar B k : ℂ) * (torusChar k x * conj (torusChar k y))) := sum_comm
        _ = _ := sum_congr rfl fun k _ => sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
    rw [Complex.ofReal_injective h]
    exact sum_nonneg fun k _ => mul_nonneg (modeVar_nonneg hB k) (sq_nonneg _)

theorem cov_shift (hB : BlockFacts C₀ c₀ B) (hS : IsUnit B.S.det) (a x y : TorusSite B.N) : cov B (x + a) (y + a) = cov B x y := by
  apply Complex.ofReal_injective
  rw [cov_eq hB hS, cov_eq hB hS]
  refine sum_congr rfl fun k _ => ?_
  rw [torusChar_add_right, torusChar_add_right, map_mul]
  linear_combination (modeVar B k : ℂ) * (torusChar k x * conj (torusChar k y)) * char_mul_conj k a

theorem cov_nonneg (hB : BlockFacts C₀ c₀ B) (hSi : ∀ x y, 0 ≤ B.S⁻¹ x y) (x y : TorusSite B.N) : 0 ≤ cov B x y :=
  sum_nonneg fun z _ => mul_nonneg (Transport.D_nonneg hB.contractive x z) (hSi z y)

/-! ### The two models -/

/-- The model of the linear part. -/
@[expose] noncomputable def modelOne (hB : BlockFacts C₀ c₀ B) (hS : IsUnit B.S.det) (hSi : ∀ x y, 0 ≤ B.S⁻¹ x y) : Model B.N (TorusSite B.N) (TorusSite B.N) where
  shift a := Equiv.addRight a
  χ := torusChar
  mom k := k
  W := heatW B
  E := heat B
  P := cov B
  σ := B.σ
  τ := B.σ
  c := modeVar B
  W_nonneg _ ht := heatW_nonneg hB ht.le
  E_nonneg _ ht := heat_nonneg hB ht.le
  P_nonneg := cov_nonneg hB hSi
  P_symm := cov_symm hB hS
  W_shift := heatW_shift B
  E_shift := heat_shift B
  P_shift := cov_shift hB hS
  integrable x a i j := integrableOn_heatW hB x a (heat_bounds hB i j).1 (heat_bounds hB i j).2
  W_char := heatW_char hB
  E_char := heat_char hB
  σ_pos := sigma_pos hB
  σ_le k := (sigma_bounds hB k).2.2
  τ_pos := sigma_pos hB
  c_nonneg := modeVar_nonneg hB
  χ_shift k a j := by rw [Equiv.coe_addRight, torusChar_add_right, mul_comm]
  χ_norm k j := (norm_char k j).le
  P_eq := cov_eq hB hS

/-- The model of the quadratic part. -/
@[expose] noncomputable def modelTwo (hB : BlockFacts C₀ c₀ B) (hS : IsUnit B.S.det) (hSi : ∀ x y, 0 ≤ B.S⁻¹ x y) :
    Model B.N (TorusSite B.N × TorusSite B.N) (TorusSite B.N × TorusSite B.N) where
  shift a := (Equiv.addRight a).prodCongr (Equiv.addRight a)
  χ k j := torusChar k.1 j.1 * torusChar k.2 j.2
  mom k := k.1 + k.2
  W := heatW B
  E t i j := heat B t i.1 j.1 * heat B t i.2 j.2
  P i j := cov B i.1 j.1 * cov B i.2 j.2
  σ := B.σ
  τ k := B.σ k.1 + B.σ k.2
  c k := modeVar B k.1 * modeVar B k.2
  W_nonneg _ ht := heatW_nonneg hB ht.le
  E_nonneg _ ht i j := mul_nonneg (heat_nonneg hB ht.le _ _) (heat_nonneg hB ht.le _ _)
  P_nonneg i j := mul_nonneg (cov_nonneg hB hSi _ _) (cov_nonneg hB hSi _ _)
  P_symm i j := by rw [cov_symm hB hS i.1, cov_symm hB hS i.2]
  W_shift := heatW_shift B
  E_shift t a i j := congrArg₂ _ (heat_shift B t a _ _) (heat_shift B t a _ _)
  P_shift a i j := congrArg₂ _ (cov_shift hB hS a _ _) (cov_shift hB hS a _ _)
  integrable x a i j := integrableOn_heatW hB x a (heat_mul_bounds hB i j).1 (heat_mul_bounds hB i j).2
  W_char := heatW_char hB
  E_char t k i := by
    have h1 : ∑ j : TorusSite B.N × TorusSite B.N, ((heat B t i.1 j.1 * heat B t i.2 j.2 : ℝ) : ℂ) * (torusChar k.1 j.1 * torusChar k.2 j.2) =
        (∑ y, (heat B t i.1 y : ℂ) * torusChar k.1 y) * ∑ y, (heat B t i.2 y : ℂ) * torusChar k.2 y := by
      rw [sum_mul_sum, Fintype.sum_prod_type]
      exact sum_congr rfl fun y _ => sum_congr rfl fun z _ => by push_cast; ring
    rw [h1, heat_char hB, heat_char hB, mul_add, neg_add, Real.exp_add]
    push_cast
    ring
  σ_pos := sigma_pos hB
  σ_le k := (sigma_bounds hB k).2.2
  τ_pos k := add_pos (sigma_pos hB _) (sigma_pos hB _)
  c_nonneg k := mul_nonneg (modeVar_nonneg hB _) (modeVar_nonneg hB _)
  χ_shift k a j := by
    change torusChar k.1 (j.1 + a) * torusChar k.2 (j.2 + a) = _
    rw [torusChar_add_right, torusChar_add_right, torusChar_add_left]
    ring
  χ_norm k j := by rw [norm_mul, norm_char, norm_char, one_mul]
  P_eq i j := by
    rw [Complex.ofReal_mul, cov_eq hB hS, cov_eq hB hS, sum_mul_sum, Fintype.sum_prod_type]
    refine sum_congr rfl fun k _ => sum_congr rfl fun k' _ => ?_
    push_cast
    rw [map_mul]
    ring

end Phi44Eps.Proofs.Chaos
