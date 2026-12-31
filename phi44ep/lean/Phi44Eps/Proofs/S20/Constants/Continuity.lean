module

public import Phi44Eps.Defs.S20.Operators
import Phi44Eps.Proofs.S8.Cutoff.Profile
import Phi44Eps.Proofs.S8.Cutoff.Symbol
import Phi44Eps.Proofs.S20.Kernels.Calculus

/-!
# The symbols are continuous in the lengths and in `X` (Lemma 20.12)

Paper `paper/phi44eps.tex`, line 9148. For fixed `ε` and `c_Ξ` the symbols of `Ψ_{t,t}`, `𝒞ᵘ_{t,t'}` and `k_t` are continuous functions of `r₀ > 0`, `t`, `t'` and `X ≥ 0` together. `block ε c r` is a block with these data; the symbols do not
depend on the coupling, the mass and the torus. The statements are for continuous functions `r`, `t`, `X` on a topological space.
-/

public section

open Set

namespace Phi44Eps.Proofs.LowerConst

/-- A block with the parameters `ε`, `c_Ξ`, `r₀`. -/
@[expose] noncomputable def block (ε c r : ℝ) : LowerBlock where
  ε := ε
  g := 1
  lam := 0
  N := 1
  r₀ := r
  cΞ := c

section

variable {Z : Type*} [TopologicalSpace Z] {ε c : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 5) {r s t X : Z → ℝ} (hr : Continuous r) (hr0 : ∀ z, 0 < r z) (ht : Continuous t)
  (hX : Continuous X) (hX0 : ∀ z, 0 ≤ X z)

variable (ε c) in
include hr ht in
private theorem cont_len : Continuous fun z => (block ε c (r z)).len (t z) := hr.mul (Real.continuous_exp.comp ht.neg)

variable (ε c) in
include hr ht hr0 in
private theorem cont_len_rpow (a : ℝ) : Continuous fun z => (block ε c (r z)).len (t z) ^ a :=
  (cont_len ε c hr ht).rpow_const fun z => Or.inl (mul_pos (hr0 z) (Real.exp_pos _)).ne'

variable (c) in
include hε hε1 hr ht hr0 in
private theorem cont_d_inv : Continuous fun z => ((block ε c (r z)).d (t z))⁻¹ := by
  have hd : Continuous fun z => (block ε c (r z)).d (t z) := (cont_len_rpow ε c hr hr0 ht (-alphaExp ε)).div_const (Real.Gamma (1 - alphaExp ε / 2))
  have hG : 0 < Real.Gamma (1 - alphaExp ε / 2) := Real.Gamma_pos_of_pos (by unfold alphaExp; linarith)
  exact hd.inv₀ fun z => (div_pos (Real.rpow_pos_of_pos (mul_pos (hr0 z) (Real.exp_pos _)) _) hG).ne'

variable (c r) in
include hX hε in
private theorem cont_symA : Continuous fun z => (block ε c (r z)).symA (X z) := by
  have h : 0 ≤ alphaExp ε / 2 := by unfold alphaExp; linarith
  exact (Real.continuous_rpow_const h).comp hX

variable (c) in
include hε hr ht hX in
private theorem cont_symF : Continuous fun z => (block ε c (r z)).symF (t z) (X z) := by
  have hb : Continuous bump := Real.smoothTransition.continuous.comp (continuous_const.sub continuous_id)
  have h0 : 0 ≤ alphaExp ε / 2 := by unfold alphaExp; linarith
  have hY : Continuous fun z => (ε ^ (-c) * (block ε c (r z)).len (t z)) ^ 2 * X z := by
    have := cont_len ε c hr ht
    fun_prop
  have h1 : Continuous fun z => Real.exp (-((ε ^ (-c) * (block ε c (r z)).len (t z)) ^ 2 * X z) ^ (alphaExp ε / 2)) :=
    Real.continuous_exp.comp ((Real.continuous_rpow_const h0).comp hY).neg
  have h2 : Continuous fun z => 1 - bump (ε ^ (-c) * ((ε ^ (-c) * (block ε c (r z)).len (t z)) ^ 2 * X z)) := continuous_const.sub (hb.comp (continuous_const.mul hY))
  have h3 : Continuous fun z => bump ((ε ^ (-c) * (block ε c (r z)).len (t z)) ^ 2 * X z / ε ^ (-c)) := hb.comp (hY.div_const _)
  exact (h1.mul h2).mul h3

variable (c)
include hε hε1 hr hr0 ht hX hX0

private theorem cont_symD : Continuous fun z => (block ε c (r z)).symD (t z) (X z) := by
  have h (z : Z) : (block ε c (r z)).symD (t z) (X z) =
      (block ε c (r z)).len (t z) ^ (-alphaExp ε) * cutoffProfile ε ((block ε c (r z)).len (t z) ^ 2 * X z) - (block ε c (r z)).symA (X z) :=
    Cutoff.cutMultiplier_eq hε.le hε1 (mul_pos (hr0 z) (Real.exp_pos _)) (hX0 z)
  have h1 : Continuous fun z => cutoffProfile ε ((block ε c (r z)).len (t z) ^ 2 * X z) :=
    (Cutoff.continuous_cutoffProfile hε.le hε1).comp (((cont_len ε c hr ht).pow 2).mul hX)
  exact (((cont_len_rpow ε c hr hr0 ht (-alphaExp ε)).mul h1).sub (cont_symA c hε r hX)).congr fun z => (h z).symm

private theorem cont_symG : Continuous fun z => (block ε c (r z)).symG (t z) (X z) := by
  have h : Continuous fun z => (block ε c (r z)).symA (X z) + (block ε c (r z)).symD (t z) (X z) := (cont_symA c hε r hX).add (cont_symD c hε hε1 hr hr0 ht hX hX0)
  exact h.inv₀ fun z => (add_pos_of_nonneg_of_pos (Real.rpow_nonneg (hX0 z) _)
    (LowerKernel.cutMultiplier_pos hε.le hε1 (mul_pos (hr0 z) (Real.exp_pos _)) (hX0 z))).ne'

theorem cont_symk : Continuous fun z => (block ε c (r z)).symk (t z) (X z) := by
  have h1 := cont_d_inv c hε hε1 hr hr0 ht
  have h2 := cont_symD c hε hε1 hr hr0 ht hX hX0
  have h3 := cont_symF c hε hr ht hX
  exact (h1.mul h2).mul h3

theorem cont_symPsi : Continuous fun z => (block ε c (r z)).symPsi (t z) (t z) (X z) := by
  have h1 := cont_d_inv c hε hε1 hr hr0 ht
  have h2 := cont_symF c hε hr ht hX
  have h3 := cont_symA c hε r hX
  have h4 := cont_symD c hε hε1 hr hr0 ht hX hX0
  have h5 := cont_symG c hε hε1 hr hr0 (t := fun _ => 0) continuous_const hX hX0
  have h6 := cont_symG c hε hε1 hr hr0 ht hX hX0
  exact ((h1.mul h2).mul (h3.add h4)).mul (h5.sub h6)

private theorem cont_symCov (hs : Continuous s) : Continuous fun z => (block ε c (r z)).symCov (s z) (t z) (X z) := by
  have h1 := cont_d_inv c hε hε1 hr hr0 ht
  have h2 := cont_symF c hε hr ht hX
  have h3 := cont_symA c hε r hX
  have h4 := cont_symD c hε hε1 hr hr0 ht hX hX0
  have h5 := cont_symD c hε hε1 hr hr0 hs hX hX0
  have h6 := cont_symD c hε hε1 hr hr0 (t := fun _ => 0) continuous_const hX hX0
  have h7 := cont_symG c hε hε1 hr hr0 (t := fun _ => 0) continuous_const hX hX0
  exact (((h1.mul h2).mul (h3.add h4)).mul (h5.sub h6)).mul h7

theorem cont_symCovU (hs : Continuous s) : Continuous fun z => (block ε c (r z)).symCovU (s z) (t z) (X z) := by
  have hm : Continuous fun z => min (s z) (t z) := hs.min ht
  have hM : Continuous fun z => max (s z) (t z) := hs.max ht
  have h1 := cont_d_inv c hε hε1 hr hr0 hm
  have h2 := cont_symF c hε hr hm hX
  have h3 := cont_symCov c hε hε1 hr hr0 hM hX hX0 hm
  exact (h1.mul h2).mul h3

end

end Phi44Eps.Proofs.LowerConst
