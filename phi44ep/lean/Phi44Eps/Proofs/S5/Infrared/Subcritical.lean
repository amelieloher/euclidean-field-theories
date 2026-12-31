module

public import Phi44Eps.Defs.S5.Volume
import Phi44Eps.Proofs.Foundations.Fourier.Torus
import Phi44Eps.Proofs.S5.Field.Monotone
import Phi44Eps.Proofs.S5.FiniteSet.Periodic
import Phi44Eps.Proofs.S5.FiniteSet.Torus
import Phi44Eps.Proofs.S5.FreeInequalities.Passage
import Phi44Eps.Proofs.S5.Infrared.GreenLimit
import Phi44Eps.Proofs.S5.Infrared.Torus
import Phi44Eps.Proofs.S5.Limits.Torus

/-!
# The infrared bound for `χ < ∞`

Paper `paper/phi44eps.tex`, line 1097. On a torus of even side `N` write `f = f' + a` with `∑f' = 0`. The constant part contributes `N⁻³ χ_N (∑f)²`, which tends to zero since the susceptibilities `χ_N` on
the tori are bounded; the other part is at most `⟨f',A_N⁻¹f'⟩ = ⟨f,A_N⁻¹f⟩`, which converges to `⟨f,A⁻¹f⟩`.

Instead of the orthogonality of the two parts the proof uses `(X+Y)² ≤ (1+δ)X² + (1+δ⁻¹)Y²` with `δ ↓ 0` after `N → ∞`.

* `integral_linear_sq`: `E[(∑ f(x)φ(p x))²]` as a quadratic form;
* `pairForm_le_of_lt_top`: `∑ f(x)G(x,y)f(y) ≤ ∑ f(x)A⁻¹(x-y)f(y)` if `χ(λ) < ∞`.
-/

public section

open Finset MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.Infrared

/-- The second moment of a linear form as a quadratic form of the two-point function. -/
theorem integral_linear_sq {X ι : Type*} {μ : Measure (X → ℝ)} (hμ : HasExpMoments μ) (s : Finset ι) (f : ι → ℝ) (p : ι → X) :
    ∫ φ, (∑ i ∈ s, f i * φ (p i)) ^ 2 ∂μ = ∑ i ∈ s, ∑ j ∈ s, f i * pairMoment μ (p i) (p j) * f j := by
  have hint (i j : ι) : Integrable (fun φ : X → ℝ => f i * (φ (p i) * φ (p j)) * f j) μ := by
    have h := FreeInequalities.integrable_prod hμ univ ![p i, p j]
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h
    exact (h.const_mul _).mul_const _
  have h1 (φ : X → ℝ) : (∑ i ∈ s, f i * φ (p i)) ^ 2 = ∑ i ∈ s, ∑ j ∈ s, f i * (φ (p i) * φ (p j)) * f j := by
    rw [pow_two, sum_mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  simp only [h1]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hint i j]
  exact sum_congr rfl fun j _ => by rw [integral_mul_const, integral_const_mul, pairMoment]

private theorem secondMoment_integrable {X : Type*} [Fintype X] {μ : Measure (X → ℝ)} (hμ : HasExpMoments μ) (c : X → ℝ) :
    Integrable (fun φ : X → ℝ => (∑ y, c y * φ y) ^ 2) μ := by
  have h1 (φ : X → ℝ) : (∑ y, c y * φ y) ^ 2 = ∑ i, ∑ j, c i * c j * ∏ k, φ (![i, j] k) := by
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [pow_two, sum_mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  simp only [h1]
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (FreeInequalities.integrable_prod hμ univ ![i, j]).const_mul _

private theorem add_sq_le_young (a b : ℝ) {δ : ℝ} (hδ : 0 < δ) : (a + b) ^ 2 ≤ (1 + δ) * a ^ 2 + (1 + δ⁻¹) * b ^ 2 := by
  have h : (1 + δ) * a ^ 2 + (1 + δ⁻¹) * b ^ 2 - (a + b) ^ 2 = δ * (a - δ⁻¹ * b) ^ 2 := by
    field_simp
    ring
  linarith [mul_nonneg hδ.le (sq_nonneg (a - δ⁻¹ * b))]

section Torus

variable {N : ℕ} [NeZero N] {ε : ℝ} {g : ℝ≥0∞} {lam : ℝ}

private theorem torusCutLawTop_top : torusCutLawTop N ε g lam ⊤ 0 = torusLaw N ε g lam 0 fun _ => 0 := by
  simp only [torusCutLawTop, torusCutKernelTop, ite_true]
  rfl

/-- The constants are in the kernel of the pseudo-inverse. -/
private theorem green_sub_const (hε : 0 ≤ ε) (a : ℝ) (F : TorusField N) :
    ∑ x, ∑ y, (F x - a) * torusGreenKernel N ε (x - y) * (F y - a) = ∑ x, ∑ y, F x * torusGreenKernel N ε (x - y) * F y := by
  have h0 : ∑ x, torusGreenKernel N ε x = 0 := by
    have hα : alphaExp ε / 2 ≠ 0 := by unfold alphaExp; positivity
    refine ((Proofs.torusFourier N).2.2.2.2.2.2.1 fun s => (s ^ (alphaExp ε / 2))⁻¹).trans ?_
    simp only [Real.zero_rpow hα, inv_zero]
  have hr (x : TorusSite N) : ∑ y, torusGreenKernel N ε (x - y) = 0 := ((Equiv.subLeft x).sum_comp (torusGreenKernel N ε)).trans h0
  have hc (y : TorusSite N) : ∑ x, torusGreenKernel N ε (x - y) = 0 := ((Equiv.subRight y).sum_comp (torusGreenKernel N ε)).trans h0
  have h1 : ∑ x, ∑ y, a * torusGreenKernel N ε (x - y) * (F y - a) = 0 := by
    rw [sum_comm]
    simp only [← sum_mul, ← mul_sum, hc, mul_zero, zero_mul, sum_const_zero]
  have h2 : ∑ x, ∑ y, F x * torusGreenKernel N ε (x - y) * a = 0 := by
    simp only [← sum_mul, ← mul_sum, hr, mul_zero, zero_mul, sum_const_zero]
  have h3 (x y : TorusSite N) : (F x - a) * torusGreenKernel N ε (x - y) * (F y - a) =
      F x * torusGreenKernel N ε (x - y) * F y - F x * torusGreenKernel N ε (x - y) * a - a * torusGreenKernel N ε (x - y) * (F y - a) := by ring
  simp only [h3, sum_sub_distrib, h1, h2, sub_zero]

/-- The bound on a torus of even side: the constant part of `f` costs `N⁻³ χ_N (∑f)²`. -/
private theorem torus_form_le (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hgb : IsFerroParam g (-lam)) (hN : Even N) (s : Finset Site) (f : Site → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∑ x ∈ s, ∑ y ∈ s, f x * pairMoment (torusCutLawTop N ε g lam ⊤ 0) (torusProj N x) (torusProj N y) * f y ≤
      (1 + δ) * ∑ x ∈ s, ∑ y ∈ s, f x * torusGreenKernel N ε (torusProj N (x - y)) * f y +
        (1 + δ⁻¹) * ((∑ x ∈ s, f x) ^ 2 * ((N : ℝ) ^ 3)⁻¹ * ∑ v, twoPoint (torusCutLawTop N ε g lam ⊤ 0) v) := by
  classical
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  set μ := torusCutLawTop N ε g lam ⊤ 0 with hμdef
  have hμ : HasExpMoments μ := hasExpMoments_ferroLaw hgb.1 _ _ _
  have hcard : (Fintype.card (TorusSite N) : ℝ) = (N : ℝ) ^ 3 := by simp [ZMod.card]
  -- the function on the torus and its mean
  set F : TorusField N := fun y => ∑ x ∈ s, if torusProj N x = y then f x else 0 with hF
  have hpair (ψ : TorusField N) : ∑ y, F y * ψ y = ∑ x ∈ s, f x * ψ (torusProj N x) := by
    simp only [hF, sum_mul, ite_mul, zero_mul]
    rw [sum_comm]
    exact sum_congr rfl fun x _ => by rw [sum_ite_eq, ite_eq_left (mem_univ _)]
  have hFs : ∑ y, F y = ∑ x ∈ s, f x := by simpa using hpair fun _ => 1
  set a : ℝ := (∑ x ∈ s, f x) * ((N : ℝ) ^ 3)⁻¹ with ha
  have hzero : ∑ y, (F y - a) = 0 := by
    rw [sum_sub_distrib, hFs, sum_const, card_univ, nsmul_eq_mul, hcard, ha]
    field_simp
    ring
  -- the part with the sum zero
  have hX : ∫ φ, (∑ y, (F y - a) * φ y) ^ 2 ∂μ ≤ ∑ x ∈ s, ∑ y ∈ s, f x * torusGreenKernel N ε (torusProj N (x - y)) * f y := by
    have h := torus_secondMoment_le hε hgb 0 hN (fun y => F y - a) hzero
    rw [← torusCutLawTop_top, green_sub_const hε.1] at h
    refine h.trans (le_of_eq ?_)
    have h1 (x : TorusSite N) : ∑ y, F x * torusGreenKernel N ε (x - y) * F y = F x * ∑ y ∈ s, torusGreenKernel N ε (x - torusProj N y) * f y := by
      have h2 := hpair fun y => torusGreenKernel N ε (x - y)
      simp only [mul_assoc, ← mul_sum]
      congr 1
      simpa only [mul_comm] using h2
    simp only [h1]
    rw [hpair fun x => ∑ y ∈ s, torusGreenKernel N ε (x - torusProj N y) * f y]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun y _ => by rw [FiniteSet.torusProj_sub, mul_assoc]
  -- the constant part
  have hY : ∫ φ, (∑ y, a * φ y) ^ 2 ∂μ = (∑ x ∈ s, f x) ^ 2 * ((N : ℝ) ^ 3)⁻¹ * ∑ v, twoPoint μ v := by
    refine (integral_linear_sq hμ univ (fun _ => a) fun y => y).trans ?_
    have h1 (x : TorusSite N) : ∑ y, a * pairMoment μ x y * a = a ^ 2 * ∑ v, twoPoint μ v := by
      rw [← (Equiv.subRight x).sum_comp (twoPoint μ), mul_sum]
      refine sum_congr rfl fun y _ => ?_
      rw [hμdef, FiniteSet.torus_pairMoment_eq]
      simp only [Equiv.subRight_apply]
      ring
    simp only [h1]
    rw [sum_const, card_univ, nsmul_eq_mul, hcard, ha]
    field_simp
  have hintX : Integrable (fun φ : TorusField N => (∑ y, (F y - a) * φ y) ^ 2) μ :=
    (secondMoment_integrable hμ fun y => F y - a)
  have hintY : Integrable (fun φ : TorusField N => (∑ y, a * φ y) ^ 2) μ := secondMoment_integrable hμ fun _ => a
  rw [← integral_linear_sq hμ s f (torusProj N), ← hY]
  calc ∫ φ, (∑ x ∈ s, f x * φ (torusProj N x)) ^ 2 ∂μ
      ≤ ∫ φ, ((1 + δ) * (∑ y, (F y - a) * φ y) ^ 2 + (1 + δ⁻¹) * (∑ y, a * φ y) ^ 2) ∂μ := by
        refine integral_mono_of_nonneg (ae_of_all _ fun φ => sq_nonneg _) ((hintX.const_mul _).add (hintY.const_mul _)) (ae_of_all _ fun φ => ?_)
        have h1 : ∑ x ∈ s, f x * φ (torusProj N x) = ∑ y, (F y - a) * φ y + ∑ y, a * φ y := by
          rw [← hpair φ, ← sum_add_distrib]
          exact sum_congr rfl fun y _ => by ring
        simp only [h1]
        exact add_sq_le_young _ _ hδ
    _ = (1 + δ) * ∫ φ, (∑ y, (F y - a) * φ y) ^ 2 ∂μ + (1 + δ⁻¹) * ∫ φ, (∑ y, a * φ y) ^ 2 ∂μ := by
        rw [integral_add (hintX.const_mul _) (hintY.const_mul _), integral_const_mul, integral_const_mul]
    _ ≤ _ := by gcongr

end Torus

variable {ε : ℝ} {g : ℝ≥0∞} {lam : ℝ}

/-- **The infrared bound for `χ(λ) < ∞`** (line 1097), for the quadratic form of the two-point function. -/
theorem pairForm_le_of_lt_top (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hgb : IsFerroParam g (-lam)) (hχ : susceptibility ε g lam 0 < ⊤) (s : Finset Site) (f : Site → ℝ) :
    ∑ x ∈ s, ∑ y ∈ s, f x * pairMoment (cutLawTop ε g lam ⊤ 0) x y * f y ≤ ∑ x ∈ s, ∑ y ∈ s, f x * greenKernel ε (x - y) * f y := by
  rw [← chiTop_top] at hχ
  let Ns : ℕ → ℕ := fun i => 2 * (i + 1)
  have instNs (i : ℕ) : NeZero (Ns i) := ⟨by positivity⟩
  have hNs : Tendsto Ns atTop atTop := tendsto_atTop_mono (fun i => by simp only [Ns, id]; omega) tendsto_id
  have hpar : ParamsConverge (ι := ℕ) atTop (fun _ => ε) (fun _ => g) (fun _ => lam) (fun _ => ⊤) ε g lam ⊤ :=
    ⟨.of_forall fun _ => ⟨hε, hgb, ENNReal.zero_lt_top⟩, ⟨hε, hgb, ENNReal.zero_lt_top⟩, tendsto_const_nhds, tendsto_const_nhds, tendsto_const_nhds, fun _ => tendsto_const_nhds,
      fun ht => by simp only [ht, ite_true]; exact tendsto_const_nhds⟩
  have hfam := Limits.limitFamily_torus hpar hNs
  -- the two-point functions converge
  have hG (x : Site) (hx : x ∈ s) (y : Site) (hy : y ∈ s) :
      Tendsto (fun i => pairMoment (torusCutLawTop (Ns i) ε g lam ⊤ 0) (torusProj (Ns i) x) (torusProj (Ns i) y)) atTop (𝓝 (pairMoment (cutLawTop ε g lam ⊤ 0) x y)) := by
    refine (hfam.tendsto_pairMoment hpar hχ x y).congr' ((Limits.eventually_cube hNs s).mono fun i hi => ?_)
    have h := Limits.spinMoment_torusFieldLaw (N := Ns i) (ε := ε) (g := g) (lam := lam) (R := ⊤) univ (x := ![x, y]) fun j _ => by
      fin_cases j
      · exact hi x hx
      · exact hi y hy
    rw [spinMoment_pair, spinMoment_pair] at h
    exact h
  -- the constant part vanishes
  have hS : Tendsto (fun i => (∑ x ∈ s, f x) ^ 2 * ((Ns i : ℝ) ^ 3)⁻¹ * ∑ v, twoPoint (torusCutLawTop (Ns i) ε g lam ⊤ 0) v) atTop (𝓝 0) := by
    have h1 : Tendsto (fun i => ((Ns i : ℝ) ^ 3)⁻¹) atTop (𝓝 0) :=
      ((tendsto_pow_atTop three_ne_zero).comp (tendsto_natCast_atTop_atTop.comp hNs)).inv_tendsto_atTop
    have h2 : Tendsto (fun i => ∑ v, twoPoint (torusCutLawTop (Ns i) ε g lam ⊤ 0) v) atTop (𝓝 (chiTop ε g lam ⊤).toReal) := by
      refine ((ENNReal.tendsto_toReal hχ.ne).comp (hfam.tendsto_susceptibility hpar hχ)).congr fun i => ?_
      rw [Function.comp_apply, Limits.lawSusceptibility_torusFieldLaw, ENNReal.toReal_sum fun _ _ => ENNReal.ofReal_ne_top]
      exact sum_congr rfl fun v _ => ENNReal.toReal_ofReal (FiniteSet.torus_pairMoment_nonneg hε hgb ENNReal.zero_lt_top 0 v)
    simpa only [mul_zero, zero_mul] using (h1.const_mul ((∑ x ∈ s, f x) ^ 2)).mul h2
  have hA : Tendsto (fun i => ∑ x ∈ s, ∑ y ∈ s, f x * torusGreenKernel (Ns i) ε (torusProj (Ns i) (x - y)) * f y) atTop
      (𝓝 (∑ x ∈ s, ∑ y ∈ s, f x * greenKernel ε (x - y) * f y)) :=
    tendsto_finsetSum _ fun x _ => tendsto_finsetSum _ fun y _ =>
      ((tendsto_torusGreenKernel hε.1 (hε.2.trans_lt (by norm_num)) (x - y) Ns hNs).const_mul _).mul_const _
  -- first `N → ∞`, then `δ ↓ 0`
  have hle (δ : ℝ) (hδ : 0 < δ) : ∑ x ∈ s, ∑ y ∈ s, f x * pairMoment (cutLawTop ε g lam ⊤ 0) x y * f y ≤
      (1 + δ) * ∑ x ∈ s, ∑ y ∈ s, f x * greenKernel ε (x - y) * f y := by
    have h1 := (hA.const_mul (1 + δ)).add (hS.const_mul (1 + δ⁻¹))
    rw [mul_zero, add_zero] at h1
    exact le_of_tendsto_of_tendsto' (tendsto_finsetSum _ fun x hx => tendsto_finsetSum _ fun y hy => ((hG x hx y hy).const_mul _).mul_const _) h1
      fun i => torus_form_le hε hgb (even_two_mul (i + 1)) s f hδ
  have hlim : Tendsto (fun δ : ℝ => (1 + δ) * ∑ x ∈ s, ∑ y ∈ s, f x * greenKernel ε (x - y) * f y) (𝓝[>] 0)
      (𝓝 ((1 + 0) * ∑ x ∈ s, ∑ y ∈ s, f x * greenKernel ε (x - y) * f y)) :=
    ((by fun_prop : Continuous fun δ : ℝ => (1 + δ) * ∑ x ∈ s, ∑ y ∈ s, f x * greenKernel ε (x - y) * f y).tendsto 0).mono_left nhdsWithin_le_nhds
  rw [add_zero, one_mul] at hlim
  exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall hle)

end Phi44Eps.Proofs.Infrared
