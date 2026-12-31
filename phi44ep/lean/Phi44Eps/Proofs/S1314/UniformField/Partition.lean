module

public import Phi44Eps.Defs.S5.Volume
public import Phi44Eps.Proofs.Foundations.FerroLaw.Probability
import Phi44Eps.Proofs.Foundations.OneSite.ByParts
import Phi44Eps.Proofs.Foundations.OneSite.SecondMoment
import Phi44Eps.Proofs.S5.Griffiths.Moments
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Two ferromagnets on the same finite set: comparison of the partition functions

Paper `paper/phi44eps.tex`, line 4637. Let `Z(J) = partitionIntegral g b J h`. For `K ≤ J` and `h ≥ 0` the first inequality of Griffiths gives `Z(K) ≤ Z(J)`, and Jensen's
inequality gives `log Z(J) - log Z(K) ≤ E_J[½⟨φ,(J-K)φ⟩]`, which is at most `½ M ∑|J-K|` if the second moments under `E_J` are at most `M`.

* `partitionIntegral_submatrix`, `partitionIntegral_split`, `partitionIntegral_mono`: as in `Foundations/Pressure/Partition.lean`, where they are private;
* `log_partitionIntegral_le`: the upper bound;
* `log_partitionIntegral_isolated`: spins without couplings contribute a constant each;
* `exists_secondMoment_bound`: the second moments are bounded by the row sums of `|J|` and the field.
-/

public noncomputable section

open Finset MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.UniformField

section General

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- The partition function as a real integral. -/
@[expose] def partitionIntegral (g : ℝ≥0∞) (b : ℝ) (J : Matrix X X ℝ) (h : X → ℝ) : ℝ := ∫ φ, Real.exp (ferroExponent J h φ) ∂ferroRef g b X

theorem partitionIntegral_submatrix (e : Y ≃ X) (g : ℝ≥0∞) (b : ℝ) (J : Matrix X X ℝ) (h : X → ℝ) :
    partitionIntegral g b (J.submatrix e e) (fun y => h (e y)) = partitionIntegral g b J h := by
  have hE (φ : X → ℝ) : ferroExponent (J.submatrix e e) (fun y => h (e y)) (fun y => φ (e y)) = ferroExponent J h φ := by
    unfold ferroExponent
    rw [← e.sum_comp fun x => ∑ y, J x y * φ x * φ y, ← e.sum_comp fun x => h x * φ x]
    congr 2
    exact sum_congr rfl fun x _ => e.sum_comp fun y => J (e x) y * φ (e x) * φ y
  have hp := measurePreserving_piCongrLeft (fun _ : X => singleSpin g b) e
  unfold partitionIntegral ferroRef
  rw [← hp.integral_comp (MeasurableEquiv.measurableEmbedding _)]
  refine integral_congr_ae (ae_of_all _ fun φ => ?_)
  simp only [← hE]
  congr 2
  exact funext fun y => (Equiv.piCongrLeft_apply_apply (fun _ => ℝ) e φ y).symm

/-- The exponent of a decoupled ferromagnet is the sum of the exponents of the parts. -/
private theorem ferroExponent_split (p : X → Prop) [DecidablePred p] {J : Matrix X X ℝ} (hJ : ∀ x y, p x → ¬p y → J x y = 0 ∧ J y x = 0) (h φ : X → ℝ) :
    ferroExponent J h φ =
      ferroExponent (J.submatrix Subtype.val Subtype.val) (fun x : {x // p x} => h x) (fun x => φ x) +
        ferroExponent (J.submatrix Subtype.val Subtype.val) (fun x : {x // ¬p x} => h x) (fun x => φ x) := by
  have split : ∀ f : X → ℝ, ∑ x, f x = ∑ x : {x // p x}, f x + ∑ x : {x // ¬p x}, f x := fun f =>
    (Fintype.sum_subtype_add_sum_subtype p f).symm
  have h1 : ∀ x : {x // p x}, ∑ y, J x y * φ x * φ y = ∑ y : {x // p x}, J x y * φ x * φ y := fun x => by
    rw [split, add_eq_left]
    exact Finset.sum_eq_zero fun y _ => by rw [(hJ x y x.2 y.2).1]; ring
  have h2 : ∀ x : {x // ¬p x}, ∑ y, J x y * φ x * φ y = ∑ y : {x // ¬p x}, J x y * φ x * φ y := fun x => by
    rw [split, add_eq_right]
    exact Finset.sum_eq_zero fun y _ => by rw [(hJ y x y.2 x.2).2]; ring
  unfold ferroExponent
  rw [split fun x => ∑ y, J x y * φ x * φ y, split fun x => h x * φ x, Finset.sum_congr rfl fun x _ => h1 x, Finset.sum_congr rfl fun x _ => h2 x]
  simp only [Matrix.submatrix_apply]
  ring

/-- Without couplings between two parts the partition function is a product. -/
theorem partitionIntegral_split (p : X → Prop) [DecidablePred p] (g : ℝ≥0∞) (b : ℝ) {J : Matrix X X ℝ}
    (hJ : ∀ x y, p x → ¬p y → J x y = 0 ∧ J y x = 0) (h : X → ℝ) :
    partitionIntegral g b J h = partitionIntegral g b (J.submatrix Subtype.val Subtype.val) (fun x : {x // p x} => h x) *
      partitionIntegral g b (J.submatrix Subtype.val Subtype.val) fun x : {x // ¬p x} => h x := by
  have hp := measurePreserving_piEquivPiSubtypeProd (fun _ : X => singleSpin g b) p
  unfold partitionIntegral ferroRef
  rw [← integral_prod_mul, ← hp.integral_comp (MeasurableEquiv.measurableEmbedding _)]
  refine integral_congr_ae (ae_of_all _ fun φ => ?_)
  simp only [ferroExponent_split p hJ, Real.exp_add]
  rfl

end General

/-- The partition function increases with the entries of the matrix off the diagonal, in a field `h ≥ 0`. -/
theorem partitionIntegral_mono {X : Type} [Fintype X] {g : ℝ≥0∞} (hg : 0 < g) (b : ℝ) {J K : Matrix X X ℝ} {h : X → ℝ} (hK : IsFerromagnetic K)
    (hh : ∀ x, 0 ≤ h x) (hle : ∀ x y, K x y ≤ J x y) : partitionIntegral g b K h ≤ partitionIntegral g b J h := by
  have hE (φ : X → ℝ) : ferroExponent J h φ = ferroExponent K h φ + ferroExponent (J - K) 0 φ := by
    simp only [ferroExponent, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib, Pi.zero_apply, zero_mul, Finset.sum_const_zero]
    ring
  have hG := griffithsInequalities_ferroLaw hg b hK hh
  have h1 : 0 ≤ ∫ φ, ferroExponent (J - K) 0 φ ∂ferroLaw g b K h := by
    have hi (x y : X) : Integrable (fun φ : X → ℝ => (J - K) x y * φ x * φ y) (ferroLaw g b K h) := by
      have := (integrable_ferroLaw hg b K h (F := fun φ => φ x * φ y) (by fun_prop) (expBounded_mul (OneSite.expBounded_apply x) (OneSite.expBounded_apply y))).const_mul ((J - K) x y)
      simpa only [mul_assoc] using this
    have he : ∫ φ, ferroExponent (J - K) 0 φ ∂ferroLaw g b K h = (∑ x, ∑ y, (J - K) x y * ∫ φ, φ x * φ y ∂ferroLaw g b K h) / 2 := by
      simp only [ferroExponent, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
      rw [integral_div, integral_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => hi x y]
      congr 1
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [integral_finsetSum _ fun y _ => hi x y]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp only [mul_assoc]
      exact integral_const_mul _ _
    rw [he]
    refine div_nonneg (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => mul_nonneg (sub_nonneg.2 (hle x y)) ?_) zero_le_two
    have := (hG 2 2 ![x, y] ![x, y]).1
    simpa [spinMoment, Fin.prod_univ_two] using this
  have hZ := integral_exp_ferroExponent_pos hg b K h
  rw [integral_ferroLaw hg, le_div_iff₀ hZ, zero_mul] at h1
  have hi := integrable_mul_exp_ferroExponent hg b K h (continuous_ferroExponent (J - K) 0) (expBounded_ferroExponent (J - K) 0)
  calc partitionIntegral g b K h ≤ partitionIntegral g b K h + ∫ φ, ferroExponent (J - K) 0 φ * Real.exp (ferroExponent K h φ) ∂ferroRef g b X := by linarith
    _ = ∫ φ, (Real.exp (ferroExponent K h φ) + ferroExponent (J - K) 0 φ * Real.exp (ferroExponent K h φ)) ∂ferroRef g b X :=
        (integral_add (integrable_exp_ferroExponent hg b K h) hi).symm
    _ ≤ partitionIntegral g b J h := by
        refine integral_mono ((integrable_exp_ferroExponent hg b K h).add hi) (integrable_exp_ferroExponent hg b J h) fun φ => ?_
        simp only [hE φ, Real.exp_add]
        nlinarith [Real.add_one_le_exp (ferroExponent (J - K) 0 φ), Real.exp_pos (ferroExponent K h φ)]

/-- The upper bound: Jensen's inequality for the law with the larger interaction. -/
theorem log_partitionIntegral_le {X : Type} [Fintype X] {g : ℝ≥0∞} (hg : 0 < g) (b : ℝ) (J K : Matrix X X ℝ) (h : X → ℝ) {M : ℝ}
    (hM : ∀ x, ∫ φ, φ x ^ 2 ∂ferroLaw g b J h ≤ M) :
    Real.log (partitionIntegral g b J h) ≤ Real.log (partitionIntegral g b K h) + M / 2 * ∑ x, ∑ y, |J x y - K x y| := by
  have hJ : 0 < partitionIntegral g b J h := integral_exp_ferroExponent_pos hg b J h
  have hK : 0 < partitionIntegral g b K h := integral_exp_ferroExponent_pos hg b K h
  have hE (φ : X → ℝ) : ferroExponent K h φ = ferroExponent J h φ - ferroExponent (J - K) 0 φ := by
    simp only [ferroExponent, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib, Pi.zero_apply, zero_mul, Finset.sum_const_zero]
    ring
  set a := ∫ φ, ferroExponent (J - K) 0 φ ∂ferroLaw g b J h with ha
  -- Jensen
  have h1 : Real.log (partitionIntegral g b J h) ≤ Real.log (partitionIntegral g b K h) + a := by
    have hi := integrable_mul_exp_ferroExponent hg b J h (continuous_ferroExponent (J - K) 0) (expBounded_ferroExponent (J - K) 0)
    have hi0 := integrable_exp_ferroExponent hg b J h
    have e1 : ∫ φ, ferroExponent (J - K) 0 φ * Real.exp (ferroExponent J h φ) ∂ferroRef g b X = a * partitionIntegral g b J h := by
      rw [ha, integral_ferroLaw hg, partitionIntegral, div_mul_cancel₀ _ (integral_exp_ferroExponent_pos hg b J h).ne']
    have h2 : Real.exp (-a) * partitionIntegral g b J h ≤ partitionIntegral g b K h := by
      calc Real.exp (-a) * partitionIntegral g b J h
          = ∫ φ, (Real.exp (-a) * (1 + a) * Real.exp (ferroExponent J h φ) -
              Real.exp (-a) * (ferroExponent (J - K) 0 φ * Real.exp (ferroExponent J h φ))) ∂ferroRef g b X := by
            rw [integral_sub (hi0.const_mul _) (hi.const_mul _), integral_const_mul, integral_const_mul, e1, partitionIntegral]
            ring
        _ ≤ partitionIntegral g b K h := by
            refine integral_mono ((hi0.const_mul _).sub (hi.const_mul _)) (integrable_exp_ferroExponent hg b K h) fun φ => ?_
            have h3 := Real.add_one_le_exp (a - ferroExponent (J - K) 0 φ)
            have e2 : Real.exp (ferroExponent K h φ) = Real.exp (-a) * Real.exp (ferroExponent J h φ) * Real.exp (a - ferroExponent (J - K) 0 φ) := by
              rw [hE φ, ← Real.exp_add, ← Real.exp_add]
              congr 1
              ring
            have h4 := mul_le_mul_of_nonneg_left h3 (mul_pos (Real.exp_pos (-a)) (Real.exp_pos (ferroExponent J h φ))).le
            simp only [e2]
            linarith only [h4]
    have h5 := Real.log_le_log (mul_pos (Real.exp_pos _) hJ) h2
    rw [Real.log_mul (Real.exp_pos _).ne' hJ.ne', Real.log_exp] at h5
    linarith
  -- the energy
  have h2 : a ≤ M / 2 * ∑ x, ∑ y, |J x y - K x y| := by
    have hs (x : X) : Integrable (fun φ : X → ℝ => φ x ^ 2) (ferroLaw g b J h) :=
      integrable_ferroLaw hg b J h (by fun_prop) (OneSite.expBounded_pow (OneSite.expBounded_apply x) 2)
    have hle (φ : X → ℝ) : ferroExponent (J - K) 0 φ ≤ ∑ x, ∑ y, |J x y - K x y| / 4 * (φ x ^ 2 + φ y ^ 2) := by
      simp only [ferroExponent, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, Finset.sum_div]
      refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
      have h1 : |φ x * φ y| ≤ (φ x ^ 2 + φ y ^ 2) / 2 :=
        abs_le.2 ⟨by linarith only [sq_nonneg (φ x + φ y), add_sq (φ x) (φ y)], by linarith only [sq_nonneg (φ x - φ y), sub_sq (φ x) (φ y)]⟩
      have h2 := mul_le_mul_of_nonneg_left h1 (abs_nonneg ((J - K) x y))
      rw [← abs_mul, ← mul_assoc] at h2
      have h3 := (le_abs_self _).trans h2
      rw [Matrix.sub_apply] at h3 ⊢
      linarith only [h3]
    have hi2 (x y : X) : Integrable (fun φ : X → ℝ => |J x y - K x y| / 4 * (φ x ^ 2 + φ y ^ 2)) (ferroLaw g b J h) := ((hs x).add (hs y)).const_mul _
    calc a ≤ ∫ φ, ∑ x, ∑ y, |J x y - K x y| / 4 * (φ x ^ 2 + φ y ^ 2) ∂ferroLaw g b J h :=
          integral_mono (integrable_ferroLaw hg b J h (continuous_ferroExponent _ _) (expBounded_ferroExponent _ _))
            (integrable_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => hi2 x y) hle
      _ = ∑ x, ∑ y, |J x y - K x y| / 4 * (∫ φ, φ x ^ 2 ∂ferroLaw g b J h + ∫ φ, φ y ^ 2 ∂ferroLaw g b J h) := by
          rw [integral_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => hi2 x y]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [integral_finsetSum _ fun y _ => hi2 x y]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [integral_const_mul, integral_add (hs x) (hs y)]
      _ ≤ ∑ x, ∑ y, |J x y - K x y| / 4 * (M + M) := by
          gcongr with x _ y _
          · exact hM x
          · exact hM y
      _ = _ := by
          simp only [← Finset.sum_mul, ← Finset.sum_div]
          ring
  linarith

/-- Spins without couplings contribute a constant each. -/
theorem log_partitionIntegral_isolated (g : ℝ≥0∞) (b a h : ℝ) :
    ∃ c : ℝ, ∀ (X : Type) [Fintype X] [DecidableEq X], Real.log (partitionIntegral g b (fun x y : X => if x = y then a else 0) fun _ => h) = Fintype.card X * c := by
  refine ⟨Real.log (∫ s, Real.exp (a * s * s / 2 + h * s) ∂singleSpin g b), fun X _ _ => ?_⟩
  rw [← Real.log_pow, ← integral_fintype_prod_eq_pow (ι := X) (μ := singleSpin g b) fun s : ℝ => Real.exp (a * s * s / 2 + h * s)]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun φ => ?_)
  simp only [ferroExponent, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_div, ← Finset.sum_add_distrib, Real.exp_sum]

/-- The second moments are bounded in terms of the row sums of the interaction and the field, uniformly in the set of sites. -/
theorem exists_secondMoment_bound {g : ℝ≥0∞} {b : ℝ} (hgb : IsFerroParam g b) {S H : ℝ} (hS : 0 ≤ S) (hH : 0 ≤ H) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (X : Type) [Fintype X] (J : Matrix X X ℝ) (h : X → ℝ), J.IsSymm → (∀ x, ∑ y, |J x y| ≤ S) → (∀ x, |h x| ≤ H) →
      ∀ x, ∫ φ, φ x ^ 2 ∂ferroLaw g b J h ≤ M := by
  by_cases ht : g = ⊤
  · subst ht
    have hb := hgb.2 rfl
    refine ⟨b, hb.le, fun X _ J h _ _ _ x => ?_⟩
    have := isProbabilityMeasure_ferroLaw hgb.1 b J h
    have h1 : ∀ᵐ s ∂singleSpin ⊤ b, s ^ 2 = b := by
      rw [singleSpin_top, ae_add_measure_iff]
      constructor <;> rw [ae_dirac_iff (measurableSet_eq_fun (by fun_prop) (by fun_prop))] <;> simp [Real.sq_sqrt hb.le]
    have h2 : ∀ᵐ φ ∂ferroRef ⊤ b X, φ x ^ 2 = b := (Measure.tendsto_eval_ae_ae (μ := fun _ : X => singleSpin ⊤ b) (i := x)).eventually h1
    have h3 : (fun φ : X → ℝ => φ x ^ 2) =ᵐ[ferroLaw ⊤ b J h] fun _ => b := by
      rw [ferroLaw, ferroMeasure_eq]
      exact ((withDensity_absolutelyContinuous _ _).smul_left _).ae_eq h2
    rw [integral_congr_ae h3]
    simp
  · have hG : 0 < g.toReal := ENNReal.toReal_pos hgb.1.ne' ht
    set N : ℝ := (1 + S + H) / g.toReal with hN
    have hN0 : 0 ≤ N := by positivity
    have hNG : g.toReal * N = 1 + S + H := mul_div_cancel₀ _ hG.ne'
    refine ⟨1 + N, by positivity, fun X _ J h hJ hr hh x => ?_⟩
    refine (secondMomentByRowSum X g b J h S H (1 + N) hgb.1 (lt_top_iff_ne_top.2 ht) hJ hr hh (by positivity) ?_ x).2
    have hs : √(1 + N) ≤ 1 + N := Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
    calc 1 + S * (1 + N) + H * √(1 + N) ≤ 1 * (1 + N) + S * (1 + N) + H * (1 + N) := by gcongr; linarith
      _ = g.toReal * N * (1 + N) := by rw [hNG]; ring
      _ ≤ g.toReal * (1 + N) ^ 2 := by nlinarith [mul_nonneg hG.le (by positivity : 0 ≤ 1 + N)]

/-- The logarithm of the partition function in the definitions. -/
theorem log_ferroPartition {X : Type*} [Fintype X] {g : ℝ≥0∞} (hg : 0 < g) (b : ℝ) (J : Matrix X X ℝ) (h : X → ℝ) :
    Real.log (ferroPartition g b J h).toReal = Real.log (partitionIntegral g b J h) := by
  rw [ferroPartition_eq_ofReal hg, ENNReal.toReal_ofReal (integral_exp_ferroExponent_pos hg b _ _).le, partitionIntegral]

end Phi44Eps.Proofs.UniformField
