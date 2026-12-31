module

public import Phi44Eps.Statements.S8.GaussianCutoff
public import Phi44Eps.Statements.S19.KernelStatements
public import Phi44Eps.Proofs.S19.Kernels.Setup
public import Mathlib.Analysis.Complex.Basic
import Phi44Eps.Proofs.Foundations.Fourier.Lattice
import Phi44Eps.Proofs.Foundations.Fourier.TorusCharacter
import Phi44Eps.Proofs.S15.GoodBounds.Sums
import Phi44Eps.Proofs.S19.Kernels.Symbol
import Phi44Eps.Proofs.S19.Transport.Block
import Phi44Eps.Proofs.S20.Kernels.Calculus
import Phi44Eps.Proofs.S5.FieldCovariance.Basic
import Phi44Eps.Proofs.S5.FreeInequalities.Invariant

/-!
# The symbol `σ` of `𝒮`, and Lemma 19.5(i)

Paper `paper/phi44eps.tex`, lines 8234–8240 and 8280–8284. For even functions on the torus the cosine transform `cosSum` turns convolutions into products, so `σ(p) = 1 - d_r (1 - s(p)) Ĝ_r(p)`, and `0 ≤ Ĝ_r(p) ≤ χ_r`, since `G_r` is a
covariance with nonnegative entries.
-/

public section

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix ComplexConjugate

namespace Phi44Eps.Proofs.BlockSymbol

/-! ### Cosine sums on the torus -/

section Torus

variable {N : ℕ} [NeZero N]

/-- The momentum `2πk/N` in the cube `[-π,π)³`. -/
@[expose] noncomputable def zoneMomentum (k : TorusSite N) : Space := (2 * Real.pi / N) • siteToSpace (torusRep k)

/-- The transform `∑ₓ f(x) cos(p·x)`, `p = 2πk/N`. -/
@[expose] noncomputable def cosSum (f : TorusSite N → ℝ) (k : TorusSite N) : ℝ := ∑ x, f x * Real.cos (momentumDot (zoneMomentum k) (torusRep x))

private theorem char_eq (a : ZMod N) (x z : ℤ) (hx : (x : ZMod N) = a) :
    ZMod.stdAddChar (a * (z : ZMod N)) = Complex.exp (((2 * Real.pi / N * (x : ℝ) * (z : ℝ) : ℝ) : ℂ) * Complex.I) := by
  have h : (((x * z : ℤ)) : ZMod N) = a * z := by push_cast; rw [hx]
  rw [← h, ZMod.stdAddChar_coe]
  congr 1
  push_cast
  ring

omit [NeZero N] in
private theorem rep_cast (x : TorusSite N) (i : Fin 3) : ((torusRep x i : ℤ) : ZMod N) = x i := congrFun (torusProj_torusRep x) i

private theorem exp_zone (k x : TorusSite N) : Complex.exp ((momentumDot (zoneMomentum k) (torusRep x) : ℂ) * Complex.I) = Fourier.torusChar k x := by
  have h (i : Fin 3) := char_eq (k i) (torusRep k i) (torusRep x i) (rep_cast k i)
  simp only [rep_cast] at h
  simp only [Fourier.torusChar, h, ← Complex.exp_sum]
  congr 1
  simp only [momentumDot, zoneMomentum, siteToSpace, PiLp.smul_apply, smul_eq_mul]
  push_cast
  rw [Finset.sum_mul]

private theorem cos_zone (k x : TorusSite N) : Real.cos (momentumDot (zoneMomentum k) (torusRep x)) = (Fourier.torusChar k x).re := by
  rw [← exp_zone, Complex.exp_ofReal_mul_I_re]

theorem lapSymbol_zone (k : TorusSite N) : lapSymbol (zoneMomentum k) = lapSymbol (torusMomentum k) := by
  simp only [lapSymbol]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := char_eq (k i) (torusRep k i) 1 (rep_cast k i)
  rw [Int.cast_one, mul_one, Int.cast_one, mul_one] at h
  rw [Fourier.cos_torusMomentum, h, Complex.exp_ofReal_mul_I_re]
  simp [zoneMomentum, siteToSpace]

theorem zone_mem (k : TorusSite N) : zoneMomentum k ∈ brillouinZone := by
  intro i
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  have h1 : |(torusRep k i : ℝ)| ≤ N / 2 := by
    have h2 : (torusRep k i).natAbs ≤ N / 2 := by
      simp only [torusRep, Int.natAbs_neg]
      exact ZMod.natAbs_valMinAbs_le _
    have h3 : (((torusRep k i).natAbs : ℕ) : ℝ) ≤ N / 2 := (Nat.cast_le.2 h2).trans Nat.cast_div_le
    rwa [Nat.cast_natAbs, Int.cast_abs] at h3
  have h4 : |zoneMomentum k i| ≤ Real.pi := by
    have h5 : zoneMomentum k i = 2 * Real.pi / N * torusRep k i := by simp [zoneMomentum, siteToSpace]
    rw [h5, abs_mul, abs_of_pos (by positivity)]
    calc 2 * Real.pi / N * |(torusRep k i : ℝ)| ≤ 2 * Real.pi / N * (N / 2) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = Real.pi := by field_simp
  exact abs_le.1 h4

omit [NeZero N] in
theorem zone_zero : zoneMomentum (0 : TorusSite N) = 0 := by
  rw [zoneMomentum, GoodBounds.rep_zero]
  ext i
  simp [siteToSpace]

/-- For an even function the complex transform is the cosine sum. -/
private theorem charSum_eq {f : TorusSite N → ℝ} (hf : ∀ x, f (-x) = f x) (k : TorusSite N) : ∑ x, (f x : ℂ) * Fourier.torusChar k x = (cosSum f k : ℂ) := by
  have h1 : conj (∑ x, (f x : ℂ) * Fourier.torusChar k x) = ∑ x, (f x : ℂ) * Fourier.torusChar k x := by
    rw [map_sum, ← Equiv.sum_comp (Equiv.neg (TorusSite N))]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Equiv.neg_apply, map_mul, Complex.conj_ofReal, Fourier.conj_torusChar, neg_neg, hf]
  rw [← Complex.conj_eq_iff_re.1 h1]
  congr 1
  rw [Complex.re_sum, cosSum]
  exact Finset.sum_congr rfl fun x _ => by rw [Complex.re_ofReal_mul, cos_zone]

/-- A convolution becomes a product. -/
theorem cosSum_conv {f g : TorusSite N → ℝ} (hf : ∀ x, f (-x) = f x) (hg : ∀ x, g (-x) = g x) (k : TorusSite N) :
    cosSum (fun x => ∑ z, f (x - z) * g z) k = cosSum f k * cosSum g k := by
  have hfg (x : TorusSite N) : ∑ z, f (-x - z) * g z = ∑ z, f (x - z) * g z := by
    rw [← Equiv.sum_comp (Equiv.neg (TorusSite N))]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Equiv.neg_apply, hg, ← hf (x - z)]
    congr 2
    abel
  apply Complex.ofReal_injective
  rw [← charSum_eq hfg, Complex.ofReal_mul, ← charSum_eq hf, ← charSum_eq hg]
  calc ∑ x, ((∑ z, f (x - z) * g z : ℝ) : ℂ) * Fourier.torusChar k x = ∑ x, ∑ z, (f (x - z) : ℂ) * g z * Fourier.torusChar k x := by
        refine Finset.sum_congr rfl fun x _ => ?_
        push_cast
        rw [Finset.sum_mul]
    _ = ∑ z, ∑ x, (f (x - z) : ℂ) * g z * Fourier.torusChar k x := Finset.sum_comm
    _ = ∑ z, (∑ x, (f x : ℂ) * Fourier.torusChar k x) * ((g z : ℂ) * Fourier.torusChar k z) := by
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [← Equiv.sum_comp (Equiv.addRight z), Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Equiv.coe_addRight, add_sub_cancel_right, Fourier.torusChar_add_right]
        ring
    _ = _ := by rw [← Finset.mul_sum]

/-- The symbol of a function of the Laplacian. -/
theorem cosSum_laplace (F : ℝ → ℝ) (k : TorusSite N) : cosSum (torusLaplaceKernel N F) k = F (lapSymbol (zoneMomentum k)) := by
  have hN : ((N : ℂ)⁻¹) ^ 3 * (N : ℂ) ^ 3 = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ (Nat.cast_ne_zero.2 (NeZero.ne N)), one_pow]
  apply Complex.ofReal_injective
  rw [← charSum_eq (fun x => LowerKernel.torusLaplaceKernel_neg F x)]
  simp only [Fourier.torusLaplaceKernel_eq_sum_char]
  calc ∑ x, ((N : ℂ)⁻¹ ^ 3 * ∑ l, (F (lapSymbol (torusMomentum l)) : ℂ) * Fourier.torusChar l x) * Fourier.torusChar k x
      = (N : ℂ)⁻¹ ^ 3 * ∑ l, (F (lapSymbol (torusMomentum l)) : ℂ) * ∑ x, Fourier.torusChar x (l + k) := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun x _ => ?_
        rw [Fourier.torusChar_comm x, Fourier.torusChar_add_left]
        ring
    _ = (N : ℂ)⁻¹ ^ 3 * ((F (lapSymbol (torusMomentum (-k))) : ℂ) * (N : ℂ) ^ 3) := by
        congr 1
        rw [Finset.sum_eq_single (-k)]
        · rw [Fourier.sum_torusChar, neg_add_cancel, ite_eq_left rfl]
        · intro l _ hl
          rw [Fourier.sum_torusChar, ite_eq_right (fun h => hl (eq_neg_of_add_eq_zero_left h)), mul_zero]
        · exact fun h => absurd (Finset.mem_univ _) h
    _ = _ := by
        rw [Fourier.lapSymbol_torusMomentum_neg, lapSymbol_zone, mul_left_comm, hN, mul_one]

theorem cosSum_le {f : TorusSite N → ℝ} (hf : ∀ x, 0 ≤ f x) (k : TorusSite N) : cosSum f k ≤ ∑ x, f x :=
  Finset.sum_le_sum fun x _ => mul_le_of_le_one_right (hf x) (Real.cos_le_one _)

theorem cosSum_zero (f : TorusSite N → ℝ) : cosSum f 0 = ∑ x, f x := by
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [zone_zero]
  simp [momentumDot]

/-- The transform of a positive semidefinite convolution matrix is nonnegative. -/
theorem cosSum_nonneg {f : TorusSite N → ℝ} (h : ∀ c : TorusSite N → ℝ, 0 ≤ ∑ x, ∑ y, c x * c y * f (x - y)) (k : TorusSite N) : 0 ≤ cosSum f k := by
  have h1 := add_nonneg (h fun x => (Fourier.torusChar k x).re) (h fun x => (Fourier.torusChar k x).im)
  have h2 (x y : TorusSite N) : (Fourier.torusChar k x).re * (Fourier.torusChar k y).re + (Fourier.torusChar k x).im * (Fourier.torusChar k y).im = (Fourier.torusChar k (x - y)).re := by
    rw [sub_eq_add_neg, Fourier.torusChar_add_right, ← Fourier.conj_torusChar, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  have h3 : (∑ x, ∑ y, (Fourier.torusChar k x).re * (Fourier.torusChar k y).re * f (x - y)) + ∑ x, ∑ y, (Fourier.torusChar k x).im * (Fourier.torusChar k y).im * f (x - y) =
      ∑ _y : TorusSite N, cosSum f k := by
    rw [Finset.sum_comm, Finset.sum_comm (f := fun x y => (Fourier.torusChar k x).im * (Fourier.torusChar k y).im * f (x - y)), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.sum_add_distrib, cosSum]
    conv_rhs => rw [← Equiv.sum_comp (Equiv.subRight y)]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Equiv.subRight_apply, cos_zone, ← h2]
    ring
  rw [h3, Finset.sum_const, nsmul_eq_mul] at h1
  exact nonneg_of_mul_nonneg_right h1 (Nat.cast_pos.2 (Finset.card_pos.2 ⟨0, Finset.mem_univ _⟩))

end Torus

/-! ### The kernels of a block -/

variable {B : UpperBlock} {C₀ c₀ : ℝ}

theorem mom_eq (B : UpperBlock) (k : TorusSite B.N) : B.mom k = zoneMomentum k := rfl

/-- `D_{r,R}` is a convolution. -/
theorem D_apply (B : UpperBlock) (x y : TorusSite B.N) : B.D x y = B.D (x - y) 0 := by
  change torusWindowKernel B.N B.ε B.r _ (x - y) = torusWindowKernel B.N B.ε B.r _ (x - y - 0)
  rw [sub_zero]

theorem D_eq_laplace (hB : BlockFacts C₀ c₀ B) (x : TorusSite B.N) : B.D x 0 = torusLaplaceKernel B.N (fun X => cutMultiplier B.ε B.r X - cutMultiplier B.ε B.R X) x := by
  have hR := hB.contractive.pos.trans hB.contractive.lt
  change torusWindowKernel B.N B.ε B.r (.ofReal B.R) (x - 0) = _
  rw [sub_zero, torusWindowKernel_ofReal B.N B.ε B.r hR, LowerKernel.torusLaplaceKernel_sub, LowerKernel.torusCutKernel_eq hB.contractive.nonneg hB.contractive.le hB.contractive.pos,
    LowerKernel.torusCutKernel_eq hB.contractive.nonneg hB.contractive.le hR]

theorem D_even (hB : BlockFacts C₀ c₀ B) (x : TorusSite B.N) : B.D (-x) 0 = B.D x 0 := by
  rw [D_eq_laplace hB, D_eq_laplace hB, LowerKernel.torusLaplaceKernel_neg]

theorem cosSum_D (hB : BlockFacts C₀ c₀ B) (k : TorusSite B.N) : cosSum (fun x => B.D x 0) k = B.d * (1 - B.s (B.mom k)) := by
  rw [mass_mul_one_sub hB, mom_eq, funext (D_eq_laplace hB), cosSum_laplace]

private theorem G_translate (B : UpperBlock) (a x y : TorusSite B.N) : B.G 0 (x + a) (y + a) = B.G 0 x y := by
  have h1 : (B.law 0).map (fun φ x => φ (x + a)) = B.law 0 := by
    refine (FreeInequalities.ferroLaw_map_equiv (Equiv.addRight a) B.g (-B.lam) (torusMatrix B.N B.ε B.lam (torusCutKernel B.N B.ε B.r)) 0).trans ?_
    have e : (torusMatrix B.N B.ε B.lam (torusCutKernel B.N B.ε B.r)).submatrix (Equiv.addRight a) (Equiv.addRight a) = torusMatrix B.N B.ε B.lam (torusCutKernel B.N B.ε B.r) := by
      ext x y
      simp only [Matrix.submatrix_apply, Equiv.coe_addRight, torusMatrix, add_sub_add_right_eq_sub, add_left_inj]
    rw [e]
    rfl
  have hT : Measurable fun (φ : B.Fld) x => φ (x + a) := by fun_prop
  change cov[fun φ : B.Fld => φ (x + a), fun φ : B.Fld => φ (y + a); B.law 0] = cov[fun φ : B.Fld => φ x, fun φ : B.Fld => φ y; B.law 0]
  conv_rhs => rw [← h1]
  exact (covariance_map (measurable_pi_apply x).aestronglyMeasurable (measurable_pi_apply y).aestronglyMeasurable hT.aemeasurable).symm

theorem G_apply (B : UpperBlock) (x y : TorusSite B.N) : B.G 0 x y = B.G 0 (x - y) 0 := by
  rw [← G_translate B y (x - y) 0, sub_add_cancel, zero_add]

theorem G_even (B : UpperBlock) (x : TorusSite B.N) : B.G 0 (-x) 0 = B.G 0 x 0 := by
  rw [← G_translate B x (-x) 0, neg_add_cancel, zero_add, Transport.G_symm]

theorem y_eq (B : UpperBlock) : B.y = B.d * ∑ x, B.G 0 x 0 := by
  rw [UpperBlock.y]
  congr 1
  exact Finset.sum_congr rfl fun x _ => Transport.G_symm B 0 0 x

/-- `0 ≤ Ĝ_r(p) ≤ χ_r`. -/
theorem cosSum_G_nonneg (hB : BlockFacts C₀ c₀ B) (k : TorusSite B.N) : 0 ≤ cosSum (fun x => B.G 0 x 0) k := by
  have hP : IsProbabilityMeasure (B.law 0) := Transport.isProbabilityMeasure_law hB.contractive 0
  have hL (z : TorusSite B.N) : MemLp (fun φ : B.Fld => φ z) 2 (B.law 0) := FieldCovariance.memLp_apply hB.contractive.ferroParam.1 _ _ _ z
  refine cosSum_nonneg (fun c => ?_) k
  have h1 : ∑ x, ∑ y, c x * c y * B.G 0 (x - y) 0 = cov[fun φ : B.Fld => ∑ x, c x * φ x, fun φ : B.Fld => ∑ x, c x * φ x; B.law 0] := by
    rw [covariance_fun_sum_fun_sum (fun x => (hL x).const_mul (c x)) (fun x => (hL x).const_mul (c x))]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [covariance_const_mul_left, covariance_const_mul_right, ← G_apply, mul_assoc]
    rfl
  rw [h1, covariance_self (by fun_prop : Measurable fun φ : B.Fld => ∑ x, c x * φ x).aemeasurable]
  exact variance_nonneg _ _

/-- The matrix `D_{r,R} G_r` is a convolution. -/
theorem DG_apply (B : UpperBlock) (x : TorusSite B.N) : (B.D * B.G 0) x 0 = ∑ z, B.D (x - z) 0 * B.G 0 z 0 := by
  rw [Matrix.mul_apply]
  exact Finset.sum_congr rfl fun z _ => by rw [D_apply]

/-- `σ(p) = 1 - (1 - s(p)) d_r Ĝ_r(p)`. -/
theorem sigma_eq (hB : BlockFacts C₀ c₀ B) (k : TorusSite B.N) : B.σ k = 1 - (1 - B.s (B.mom k)) * (B.d * cosSum (fun x => B.G 0 x 0) k) := by
  have h1 : B.σ k = cosSum (fun x => (1 : B.Mat) x 0) k - cosSum (fun x => (B.D * B.G 0) x 0) k := by
    rw [cosSum, cosSum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← sub_mul]
    rfl
  have h2 : cosSum (fun x => (1 : B.Mat) x 0) k = 1 := by
    rw [cosSum, Finset.sum_eq_single 0]
    · rw [Matrix.one_apply_eq, GoodBounds.rep_zero]
      simp [momentumDot]
    · intro x _ hx
      rw [Matrix.one_apply_ne hx, zero_mul]
    · exact fun h => absurd (Finset.mem_univ _) h
  rw [h1, h2, funext (DG_apply B), cosSum_conv (f := fun x => B.D x 0) (g := fun x => B.G 0 x 0) (D_even hB) (G_even B), cosSum_D hB]
  ring

theorem s_zero (hB : BlockFacts C₀ c₀ B) : B.s 0 = B.ρ := by
  have h1 := mass_mul_one_sub hB 0
  have h2 : lapSymbol 0 = 0 := by simp [lapSymbol]
  rw [h2, (mult_zero hB).1, (mult_zero hB).2] at h1
  have h3 : B.d * (1 - B.s 0) = B.d * (1 - B.ρ) := by rw [h1]; ring
  have := mul_left_cancel₀ (mass_pos hB).ne' h3
  linarith

theorem sigma_zero (hB : BlockFacts C₀ c₀ B) : (1 - B.ρ) * B.y = 1 - B.σ 0 := by
  rw [sigma_eq hB, cosSum_zero, ← y_eq, mom_eq, zone_zero, s_zero hB]
  ring

/-- The bounds of `σ` (e.upper.sigma). -/
theorem sigma_bounds (hB : BlockFacts C₀ c₀ B) (k : TorusSite B.N) : (1 - C₀ * B.ε / B.ρ) * B.s (B.mom k) ≤ B.σ k ∧ B.σ 0 ≤ B.σ k ∧ B.σ k ≤ 1 := by
  have hρ := rho_pos hB
  have hd := mass_pos hB
  have hC : 0 ≤ C₀ := (mul_nonneg hd.le (Real.rpow_nonneg hB.contractive.pos.le _)).trans hB.mass_mul_le
  have h1 := (one_sub_bounds hB (B.mom k)).1
  have h2 := rho_le_s hB (B.mom k)
  have h3 := mul_nonneg hd.le (cosSum_G_nonneg hB k)
  have h4 : B.d * cosSum (fun x => B.G 0 x 0) k ≤ B.y := (mul_le_mul_of_nonneg_left (cosSum_le (fun x => Transport.G_nonneg hB.contractive 0 x 0) k) hd.le).trans_eq (y_eq B).symm
  have h5 : 0 ≤ C₀ * B.ε := mul_nonneg hC hB.eps_pos.le
  rw [sigma_eq hB k]
  refine ⟨?_, ?_, by linarith [mul_nonneg h1 h3]⟩
  · have h6 : (1 - B.s (B.mom k)) * (B.d * cosSum (fun x => B.G 0 x 0) k) ≤ (1 - B.s (B.mom k)) * (1 + C₀ * B.ε) := mul_le_mul_of_nonneg_left (h4.trans hB.y_le) h1
    have h7 : C₀ * B.ε ≤ C₀ * B.ε / B.ρ * B.s (B.mom k) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hρ]
      exact mul_le_mul_of_nonneg_left h2 h5
    have h8 : (1 - B.s (B.mom k)) * (C₀ * B.ε) ≤ 1 * (C₀ * B.ε) := mul_le_mul_of_nonneg_right (by linarith) h5
    linarith
  · have h6 := sigma_zero hB
    have h7 : (1 - B.s (B.mom k)) * (B.d * cosSum (fun x => B.G 0 x 0) k) ≤ (1 - B.ρ) * B.y := mul_le_mul (by linarith) h4 h3 (by linarith [rho_le_one hB])
    linarith

/-- `C ε/ρ ≤ 1/2`. -/
theorem eps_div_rho_le (hB : BlockFacts C₀ c₀ B) : C₀ * B.ε / B.ρ ≤ 1 / 2 := by
  rw [div_le_iff₀ (rho_pos hB)]
  linarith [hB.eps_le_rho]

/-- `σ ≥ s/2`. -/
theorem half_le_sigma (hB : BlockFacts C₀ c₀ B) (k : TorusSite B.N) : B.s (B.mom k) / 2 ≤ B.σ k := by
  have h1 := (sigma_bounds hB k).1
  have h2 := mul_le_mul_of_nonneg_right (eps_div_rho_le hB) ((rho_pos hB).le.trans (rho_le_s hB (B.mom k)))
  linarith

theorem half_rho_le (hB : BlockFacts C₀ c₀ B) : B.ρ / 2 ≤ B.σ 0 := by
  have h := half_le_sigma hB 0
  rwa [mom_eq, zone_zero, s_zero hB] at h

end BlockSymbol

open BlockSymbol in
/-- **Lemma 19.5(i)** (`Phi44Eps.BlockKernels.partSymbols.Stmt`). -/
theorem blockKernelsSymbols : Phi44Eps.BlockKernels.partSymbols.Stmt := by
  refine forUpperConstants_of_block fun C₀ c₀ hC₀ _ => ?_
  obtain ⟨M, hM, hlow⟩ := exists_lower
  obtain ⟨c, hc, hmin⟩ := exists_lower_min hC₀
  refine ⟨max M C₀, lt_max_of_lt_left hM, min c (1 / 4), lt_min hc (by norm_num), fun B hB => ⟨fun p hp => ⟨?_, ?_, ?_⟩, fun k => cosSum_D hB k, s_zero hB, sigma_zero hB, fun k => ⟨?_, (sigma_bounds hB k).2⟩, half_rho_le hB⟩⟩
  · have hu : 0 ≤ (B.r * ‖p‖) ^ (2 - B.α) := Real.rpow_nonneg (mul_nonneg hB.contractive.pos.le (norm_nonneg _)) _
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (div_nonneg (Real.rpow_nonneg (Fourier.lapSymbol_nonneg p) _) (mass_pos hB).le)) (hlow hB p)
    linarith [mul_le_mul_of_nonneg_right (le_max_left M C₀) hu]
  · refine le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) ?_) (hmin hB p hp)
    exact add_nonneg (rho_pos hB).le (Real.rpow_nonneg (le_min zero_le_one (mul_nonneg hB.contractive.pos.le (norm_nonneg _))) _)
  · refine (one_sub_le_exp hB hp).trans (Real.exp_le_exp.2 (neg_le_neg ?_))
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
  · refine le_trans (mul_le_mul_of_nonneg_right ?_ ((rho_pos hB).le.trans (rho_le_s hB _))) (sigma_bounds hB k).1
    have h1 : C₀ * B.ε / B.ρ ≤ max M C₀ * B.ε / B.ρ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hB.eps_pos.le) (rho_pos hB).le
    linarith

end Phi44Eps.Proofs
