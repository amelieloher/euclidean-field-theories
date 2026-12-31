module

public import Phi44Eps.Proofs.S19.Gauss.Quadratic
public import Phi44Eps.Proofs.S19.Gauss.Weights
import Phi44Eps.Proofs.S5.CumulantSigns.Proof
import Phi44Eps.Proofs.S5.FiniteSet.Periodic
import Phi44Eps.Proofs.S5.FreeInequalities.Invariant
import Phi44Eps.Proofs.S5.FreeLaws.Embed
import Phi44Eps.Proofs.S7.Flow.Signs
import Phi44Eps.Proofs.S19.BlockBounds.Weights
import Phi44Eps.Proofs.Foundations.ObservationEnergy.Window

/-!
# The quadratic polynomial `k ↦ 𝒬₂(k) v̄`

Paper `paper/phi44eps.tex`, lines 8385–8400. Its coefficients are `(d_r/2) ∑_y V₂(x,y,z,z') v̄(y)`; by (e.vol.row4) they are `O(ε r^{3+α})` in the norm with the weights `w(z)^{10} w(z')^{10}`.
-/

public section

open Finset MeasureTheory
open scoped Matrix

namespace Phi44Eps.Proofs.GaussReduction

variable {B : UpperBlock} {C c : ℝ}

/-- The coefficients of the quadratic polynomial `k ↦ (𝒬₂(k) v̄)(x)`. -/
@[expose] noncomputable def qcoef (B : UpperBlock) (v : B.Fld) (x z z' : TorusSite B.N) : ℝ := ∑ y, B.d / 2 * B.V₂ ![x, y, z, z'] * B.vbar v y

theorem Q₂_mulVec (B : UpperBlock) (v k : B.Fld) (x : TorusSite B.N) : (B.Q₂ k *ᵥ B.vbar v) x = quad (qcoef B v x) k := by
  simp only [Matrix.mulVec, dotProduct, UpperBlock.Q₂, quad, qcoef, mul_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun z' _ => sum_congr rfl fun y _ => by ring

/-! ### Symmetries -/

private theorem V₂_symm (B : UpperBlock) (x y z w : TorusSite B.N) : B.V₂ ![x, y, z, w] = B.V₂ ![y, x, z, w] := by
  have e : (![y, x, z, w] : Fin 4 → TorusSite B.N) = ![x, y, z, w] ∘ Equiv.swap (0 : Fin 4) 1 := by
    funext i
    fin_cases i <;> rfl
  rw [e]
  exact (FlowEquations.signedCumulant_comp_equiv (B.law 0) (Equiv.swap (0 : Fin 4) 1) ![x, y, z, w]).symm

private theorem diam_symm {N : ℕ} (x y z w : TorusSite N) : torusDiam ![x, y, z, w] = torusDiam ![y, x, z, w] := by
  have e : (![y, x, z, w] : Fin 4 → TorusSite N) = ![x, y, z, w] ∘ Equiv.swap (0 : Fin 4) 1 := by
    funext i
    fin_cases i <;> rfl
  rw [e]
  exact (((Equiv.swap (0 : Fin 4) 1).prodCongr (Equiv.swap (0 : Fin 4) 1)).iSup_congr fun p => rfl).symm

private theorem V₂_translate (B : UpperBlock) (a : TorusSite B.N) (x : Fin 4 → TorusSite B.N) : B.V₂ (fun i => x i + a) = B.V₂ x := by
  have h := FreeLaws.signedCumulant_map (B.law 0) (fun z : TorusSite B.N => z + a) x
  have hi : (B.law 0).map (fun φ z => φ (z + a)) = B.law 0 := freeStateInvariant.2 B.N B.ε B.g B.lam (torusCutKernel B.N B.ε B.r) 0 a
  rw [hi] at h
  exact h.symm

private theorem V₂_nonneg (H : BlockBds C c B) (x : Fin 4 → TorusSite B.N) : 0 ≤ B.V₂ x :=
  ((cumulantSigns (TorusSite B.N) B.g (Fin 4) x (by simp only [Fintype.card_fin]; decide) (by simp)).1 (-B.lam) _ H.contractive.ferroParam
    (ObsEnergy.isFerromagnetic_torusMatrix_cut ⟨H.contractive.nonneg, H.contractive.le⟩ B.lam H.contractive.pos)).2

/-! ### The rows -/

private def pinTriple (X : Type) [Zero X] : X × X × X ≃ PinnedFamily X 4 where
  toFun p := ⟨![0, p.1, p.2.1, p.2.2], fun i hi => by obtain rfl : i = 0 := Fin.ext hi; rfl⟩
  invFun y := (y.1 1, y.1 2, y.1 3)
  left_inv _ := rfl
  right_inv y := by
    apply Subtype.ext
    funext i
    fin_cases i
    · exact (y.2 0 rfl).symm
    all_goals rfl

/-- The kernel `d_r ∑_{z,z'} (1 + diam/r)^{20} V₂(x,y,z,z')`. -/
private noncomputable def rowKernel (B : UpperBlock) : B.Mat := fun x y => ∑ z, ∑ z', B.d / 2 * ((1 + torusDiam ![x, y, z, z'] / B.r) ^ 20 * B.V₂ ![x, y, z, z'])

private theorem diam_nonneg {N : ℕ} (x : Fin 4 → TorusSite N) : 0 ≤ torusDiam x := Real.iSup_nonneg fun _ => FiniteSet.torusNorm_nonneg _

private theorem norm_le_diam {N : ℕ} (x : Fin 4 → TorusSite N) (i j : Fin 4) : torusNorm (x i - x j) ≤ torusDiam x :=
  le_ciSup (f := fun p : Fin 4 × Fin 4 => torusNorm (x p.1 - x p.2)) (Set.finite_range _).bddAbove (i, j)

private theorem rowKernel_nonneg (H : BlockBds C c B) (x y : TorusSite B.N) : 0 ≤ rowKernel B x y := by
  have hd := H.d_pos
  have hr := H.contractive.pos
  refine sum_nonneg fun z _ => sum_nonneg fun z' _ => mul_nonneg (by positivity) (mul_nonneg (pow_nonneg ?_ _) (V₂_nonneg H _))
  have := diam_nonneg ![x, y, z, z']
  positivity

private theorem rowKernel_row (H : BlockBds C c B) (x : TorusSite B.N) : ∑ y, rowKernel B x y ≤ wtConst c * C * B.ε / srcUnit B ^ 2 := by
  have hd := H.d_pos
  have hr := H.contractive.pos
  set f : (Fin 4 → TorusSite B.N) → ℝ := fun x => B.d / 2 * ((1 + torusDiam x / B.r) ^ 20 * B.V₂ x) with hf
  have hft (x : Fin 4 → TorusSite B.N) (a : TorusSite B.N) : f (fun i => x i + a) = f x := by
    simp only [hf, V₂_translate, torusDiam, add_sub_add_right_eq_sub]
  have h1 : ∑ y, rowKernel B x y = ∑ p : TorusSite B.N × TorusSite B.N × TorusSite B.N, f ![0, p.1, p.2.1, p.2.2] := by
    rw [Fintype.sum_prod_type, ← Equiv.sum_comp (Equiv.addRight x)]
    refine sum_congr rfl fun y _ => ?_
    rw [Fintype.sum_prod_type, rowKernel, ← Equiv.sum_comp (Equiv.addRight x)]
    refine sum_congr rfl fun z _ => ?_
    rw [← Equiv.sum_comp (Equiv.addRight x)]
    refine sum_congr rfl fun z' _ => ?_
    rw [← hft _ x]
    refine congrArg f (funext fun i => ?_)
    fin_cases i
    · exact (zero_add x).symm
    all_goals rfl
  have h2 : ∑ p : TorusSite B.N × TorusSite B.N × TorusSite B.N, f ![0, p.1, p.2.1, p.2.2] = ∑ x : PinnedFamily (TorusSite B.N) 4, f x.1 := (pinTriple (TorusSite B.N)).sum_comp fun x => f x.1
  rw [h1, h2]
  have hW := one_le_wtConst H.c_pos
  have h3 (x : PinnedFamily (TorusSite B.N) 4) : f x.1 ≤ wtConst c * B.d * (Real.exp (c * torusDiam x.1 / B.r) * B.V₂ x.1) := by
    have h4 := weight_le_exp H.c_pos (div_nonneg (diam_nonneg x.1) hr.le) (m := 20) (by norm_num)
    rw [← mul_div_assoc] at h4
    have h5 : 0 ≤ (1 + torusDiam x.1 / B.r) ^ 20 * B.V₂ x.1 := mul_nonneg (pow_nonneg (by have := diam_nonneg x.1; positivity) _) (V₂_nonneg H _)
    calc f x.1 ≤ B.d * ((1 + torusDiam x.1 / B.r) ^ 20 * B.V₂ x.1) := mul_le_mul_of_nonneg_right (by linarith) h5
      _ ≤ B.d * (wtConst c * Real.exp (c * torusDiam x.1 / B.r) * B.V₂ x.1) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h4 (V₂_nonneg H _)) hd.le
      _ = _ := by ring
  have h6 := H.row_four
  rw [← srcUnit_sq H] at h6
  have hs := srcUnit_pos H
  calc _ ≤ ∑ x : PinnedFamily (TorusSite B.N) 4, wtConst c * B.d * (Real.exp (c * torusDiam x.1 / B.r) * B.V₂ x.1) := sum_le_sum fun x _ => h3 x
    _ = wtConst c * (B.d * srcUnit B ^ 2 * ∑ x : PinnedFamily (TorusSite B.N) 4, Real.exp (c * torusDiam x.1 / B.r) * B.V₂ x.1) / srcUnit B ^ 2 := by
        rw [← mul_sum]
        field_simp
    _ ≤ wtConst c * (C * B.ε) / srcUnit B ^ 2 := by gcongr
    _ = _ := by ring

/-- The weights at `z` and `z'` in terms of the weight at `y`. -/
private theorem w_le_diam (H : BlockBds C c B) (h : B.Fld) (x : Fin 4 → TorusSite B.N) (i j : Fin 4) : B.w h (x i) ≤ (1 + torusDiam x / B.r) * B.w h (x j) := by
  refine (BlockWeights.amp_shift (ε := B.ε) H.R_pos h (x i) (x j)).trans (mul_le_mul_of_nonneg_right ?_ (zero_le_one.trans (one_le_w H h _)))
  exact add_le_add_right (div_le_div₀ (diam_nonneg x) (norm_le_diam x i j) H.contractive.pos H.contractive.lt.le) 1

/-- **The size of the coefficients.** -/
theorem sum_qcoef_sq_le (H : BlockBds C c B) (h v : B.Fld) :
    ∑ x, (∑ z, ∑ z', |qcoef B v x z z'| * (B.w h z ^ 10 * B.w h z' ^ 10)) ^ 2 ≤ (wtConst c * C * B.ε / srcUnit B ^ 2 * (wtConst c * C)) ^ 2 * B.normSq h v := by
  have hd := H.d_pos
  have hw (x : TorusSite B.N) : 0 ≤ B.w h x := zero_le_one.trans (one_le_w H h x)
  have hC := zero_le_one.trans H.one_le_C
  have hW := zero_le_one.trans (one_le_wtConst H.c_pos)
  have hK : 0 ≤ wtConst c * C * B.ε / srcUnit B ^ 2 := by have := H.eps_pos; positivity
  have h1 (x z z' : TorusSite B.N) : |qcoef B v x z z'| * (B.w h z ^ 10 * B.w h z' ^ 10) ≤
      ∑ y, B.d / 2 * ((1 + torusDiam ![x, y, z, z'] / B.r) ^ 20 * B.V₂ ![x, y, z, z']) * (B.w h y ^ 20 * vplus B v y) := by
    rw [qcoef]
    refine (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) (by have := hw z; have := hw z'; positivity)).trans ?_
    rw [sum_mul]
    refine sum_le_sum fun y _ => ?_
    have hV := V₂_nonneg H ![x, y, z, z']
    have hD : 0 ≤ 1 + torusDiam ![x, y, z, z'] / B.r := add_nonneg zero_le_one (div_nonneg (diam_nonneg _) H.contractive.pos.le)
    have a1 : B.w h z ^ 10 ≤ ((1 + torusDiam ![x, y, z, z'] / B.r) * B.w h y) ^ 10 := pow_le_pow_left₀ (hw z) (w_le_diam H h ![x, y, z, z'] 2 1) 10
    have a2 : B.w h z' ^ 10 ≤ ((1 + torusDiam ![x, y, z, z'] / B.r) * B.w h y) ^ 10 := pow_le_pow_left₀ (hw z') (w_le_diam H h ![x, y, z, z'] 3 1) 10
    have a3 : |B.d / 2 * B.V₂ ![x, y, z, z'] * B.vbar v y| ≤ B.d / 2 * B.V₂ ![x, y, z, z'] * vplus B v y := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (abs_vbar_le H v y) (by positivity)
    have hv : 0 ≤ vplus B v y := (abs_nonneg _).trans (abs_vbar_le H v y)
    refine (mul_le_mul a3 (mul_le_mul a1 a2 (pow_nonneg (hw z') _) (pow_nonneg (mul_nonneg hD (hw y)) _)) (mul_nonneg (pow_nonneg (hw z) _) (pow_nonneg (hw z') _)) (by positivity)).trans_eq ?_
    ring
  have h2 (x : TorusSite B.N) : ∑ z, ∑ z', |qcoef B v x z z'| * (B.w h z ^ 10 * B.w h z' ^ 10) ≤ (rowKernel B *ᵥ fun y => B.w h y ^ 20 * vplus B v y) x := by
    refine (sum_le_sum fun z _ => sum_le_sum fun z' _ => h1 x z z').trans_eq ?_
    simp only [Matrix.mulVec, dotProduct, rowKernel, sum_mul]
    rw [sum_comm' (t' := univ) (s' := fun _ => univ) (by simp)]
    rw [sum_congr rfl fun z _ => sum_comm]
    rw [sum_comm]
    exact sum_congr rfl fun y _ => sum_comm
  have h3 := BlockWeights.sum_mulVec_sq_le (ε := B.ε) (M := rowKernel B) (k := 0) (K := wtConst c * C * B.ε / srcUnit B ^ 2) H.contractive.pos (0 : B.Fld)
    (fun x y => by simp only [rowKernel, V₂_symm B x y, diam_symm x y]) hK
    (fun x => by simpa only [pow_zero, one_mul, mul_one, abs_of_nonneg (rowKernel_nonneg H x _)] using rowKernel_row H x) fun y => B.w h y ^ 20 * vplus B v y
  simp only [mul_zero, pow_zero, one_mul] at h3
  calc _ ≤ ∑ x, ((rowKernel B *ᵥ fun y => B.w h y ^ 20 * vplus B v y) x) ^ 2 := sum_le_sum fun x _ => pow_le_pow_left₀ (sum_nonneg fun z _ => sum_nonneg fun z' _ => mul_nonneg (abs_nonneg _) (mul_nonneg (pow_nonneg (hw z) _) (pow_nonneg (hw z') _))) (h2 x) 2
    _ ≤ (wtConst c * C * B.ε / srcUnit B ^ 2) ^ 2 * B.normSq h (vplus B v) := by
        refine h3.trans_eq (congrArg _ (sum_congr rfl fun y _ => ?_))
        rw [mul_pow, ← pow_mul]
    _ ≤ (wtConst c * C * B.ε / srcUnit B ^ 2) ^ 2 * ((wtConst c * C) ^ 2 * B.normSq h v) := mul_le_mul_of_nonneg_left (normSq_vplus H h v) (sq_nonneg _)
    _ = _ := by ring

end Phi44Eps.Proofs.GaussReduction
