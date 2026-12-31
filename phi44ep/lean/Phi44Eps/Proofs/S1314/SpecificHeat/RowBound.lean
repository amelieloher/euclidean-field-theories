module

public import Phi44Eps.Defs.S5.Volume
import Phi44Eps.Proofs.S1314.SpecificHeat.Tannery
import Phi44Eps.Proofs.S5.FieldCovariance.Covariance
import Phi44Eps.Proofs.S5.FieldCovariance.Basic
import Phi44Eps.Proofs.S5.FiniteSet.Periodic
import Phi44Eps.Proofs.S5.FreeInequalities.Invariant
import Phi44Eps.Proofs.S5.FreeInequalities.Passage
import Phi44Eps.Proofs.S5.Griffiths.Moments
import Phi44Eps.Proofs.S5.GrowingSource.Main
import Phi44Eps.Proofs.S5.Interaction.Monotone
import Phi44Eps.Proofs.S5.SourceLimit.Decay
import Phi44Eps.Proofs.S5.Sources.Finite
import Phi44Eps.Proofs.S5.Sources.Test
import Phi44Eps.Proofs.S5.ThirdCumulant.Bound
import Phi44Eps.Proofs.S5.ThirdCumulant.Formula
import Phi44Eps.Proofs.S9.Size.Observation
import Phi44Eps.Proofs.S9.Size.TorusHeat
import Phi44Eps.Proofs.S20.Kernels.Weight

/-!
# Covariances of one spin and a pair of spins in a source

Paper `paper/phi44eps.tex`, Proposition 14.5, Step 3 (lines 5362–5385): at a source the covariances on tori are at most `C e^{-c|x-y|}`, uniformly in the torus. Here this is stated for `cov_h(φ(v), φ(x)φ(y))`, for
sources with `|h(z)| ≤ a(1+|z|)`; the constant is linear in `a` (`exists_row_bound`).
-/

public section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.SpecificHeat

section Finite

variable {X : Type} [Fintype X] {g : ℝ≥0∞} {b : ℝ} {J : Matrix X X ℝ}

/-- The covariance of a spin with a pair in a source, by the third cumulant and the means. -/
theorem abs_cov_pair_le (hgb : IsFerroParam g b) (hJ : IsFerromagnetic J) (h : X → ℝ) {M : ℝ} (hM : ∀ x y, pairMoment (ferroLaw g b J 0) x y ≤ M) (v x y : X) :
    |cov[fun φ => φ v, fun φ => φ x * φ y; ferroLaw g b J h]| ≤
      2 * Real.exp (2 * M) * (pairMoment (ferroLaw g b J 0) v x + pairMoment (ferroLaw g b J 0) v y) +
        (|fieldMean (ferroLaw g b J h) x| * pairMoment (ferroLaw g b J 0) v y + |fieldMean (ferroLaw g b J h) y| * pairMoment (ferroLaw g b J 0) v x) := by
  classical
  obtain ⟨hμ, -, hT⟩ := thirdCumulantInField X g b J h hgb hJ
  obtain ⟨-, -, hC⟩ := arbitraryFieldCovariance X g b J h hgb hJ
  obtain ⟨-, hG⟩ := (correlationInequalitiesGriffiths X g).1 b J hgb hJ
  set μ := ferroLaw g b J h with hμd
  set G := pairMoment (ferroLaw g b J 0) with hGd
  have hP := hμ.1
  have h0 (z w : X) : 0 ≤ G z w := by
    rw [hGd, FreeInequalities.pairMoment_eq]
    exact (hG 2 0 ![z, w] Fin.elim0).1
  have hL1 (z : X) : MemLp (fun φ : X → ℝ => φ z) 2 μ := FieldCovariance.memLp_apply hgb.1 b J h z
  have hL2 (z w : X) : MemLp (fun φ : X → ℝ => φ z * φ w) 2 μ := by
    have h := FreeInequalities.memLp_prod hμ univ ![z, w]
    simpa only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using h
  have hs (z : X) : linearSum univ (Pi.single z (1 : ℝ)) = fun φ : X → ℝ => φ z := by
    funext φ
    simp [linearSum, Pi.single_apply]
  have h3 := hT univ (Pi.single x 1) (Pi.single y 1) (Pi.single v 1) (fun z => by rw [Pi.single_apply]; split_ifs <;> norm_num)
    (fun z => by rw [Pi.single_apply]; split_ifs <;> norm_num) fun z => by rw [Pi.single_apply]; split_ifs <;> norm_num
  rw [hs, hs, hs] at h3
  have e1 : ∑ x', ∑ y', ((Pi.single x (1 : ℝ) : X → ℝ) x' + (Pi.single y (1 : ℝ) : X → ℝ) x') * G x' y' * ((Pi.single x (1 : ℝ) : X → ℝ) y' + (Pi.single y (1 : ℝ) : X → ℝ) y') =
      G x x + G x y + (G y x + G y y) := by
    simp only [Pi.single_apply, add_mul, mul_add, sum_add_distrib, ite_mul, mul_ite, one_mul, zero_mul, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true]
    ring
  have e2 : ∑ x', ∑ y', (Pi.single v (1 : ℝ) : X → ℝ) x' * G x' y' * ((Pi.single x (1 : ℝ) : X → ℝ) y' + (Pi.single y (1 : ℝ) : X → ℝ) y') = G v x + G v y := by
    simp only [Pi.single_apply, mul_add, sum_add_distrib, ite_mul, mul_ite, one_mul, zero_mul, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true]
  rw [e1, e2] at h3
  have hexp : Real.exp ((G x x + G x y + (G y x + G y y)) / 2) ≤ Real.exp (2 * M) := Real.exp_le_exp.2 (by linarith [hM x x, hM x y, hM y x, hM y y])
  have key : cov[fun φ => φ v, fun φ => φ x * φ y; μ] = jointCumulant μ ![fun φ => φ x, fun φ => φ y, fun φ => φ v] + fieldMean μ x * fieldCov μ v y + fieldMean μ y * fieldCov μ v x := by
    rw [ThirdCumulant.jointCumulant_fin_three, covariance_eq_sub (hL1 v) (hL2 x y), fieldCov, fieldCov, covariance_eq_sub (hL1 v) (hL1 y), covariance_eq_sub (hL1 v) (hL1 x)]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, fieldMean, Pi.mul_apply]
    have c1 : ∫ φ : X → ℝ, φ v * (φ x * φ y) ∂μ = ∫ φ, φ x * φ y * φ v ∂μ := integral_congr_ae (ae_of_all _ fun φ => mul_comm _ _)
    have c2 (z : X) : ∫ φ : X → ℝ, φ v * φ z ∂μ = ∫ φ, φ z * φ v ∂μ := integral_congr_ae (ae_of_all _ fun φ => mul_comm _ _)
    rw [c1, c2, c2]
    ring
  rw [key]
  have h4 : |fieldMean μ x * fieldCov μ v y| ≤ |fieldMean μ x| * G v y := by
    rw [abs_mul, abs_of_nonneg (hC v y).1]
    exact mul_le_mul_of_nonneg_left (hC v y).2 (abs_nonneg _)
  have h5 : |fieldMean μ y * fieldCov μ v x| ≤ |fieldMean μ y| * G v x := by
    rw [abs_mul, abs_of_nonneg (hC v x).1]
    exact mul_le_mul_of_nonneg_left (hC v x).2 (abs_nonneg _)
  have h6 : |jointCumulant μ ![fun φ => φ x, fun φ => φ y, fun φ => φ v]| ≤ 2 * Real.exp (2 * M) * (G v x + G v y) :=
    h3.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp zero_le_two) (add_nonneg (h0 _ _) (h0 _ _)))
  calc _ ≤ |jointCumulant μ ![fun φ => φ x, fun φ => φ y, fun φ => φ v]| + |fieldMean μ x * fieldCov μ v y| + |fieldMean μ y * fieldCov μ v x| := abs_add_three _ _ _
    _ ≤ _ := by linarith

/-- The mean of a spin in a source. -/
theorem abs_fieldMean_le (hgb : IsFerroParam g b) (hJ : IsFerromagnetic J) (h : X → ℝ) (x : X) : |fieldMean (ferroLaw g b J h) x| ≤ ∑ z, pairMoment (ferroLaw g b J 0) x z * |h z| := by
  classical
  have h1 := (sourceInfluence.1 X g b J h 0 hgb hJ (fun φ => φ x) (Pi.single x 1) fun φ φ' => by simp [Pi.single_apply]).2.2
  have h2 : ∫ φ : X → ℝ, φ x ∂ferroLaw g b J 0 = 0 := by
    have h3 := Sources.ferroLaw_map_neg hgb.1 b J 0
    rw [neg_zero] at h3
    exact ObsSize.fieldMean_eq_zero h3 x
  rw [h2, sub_zero] at h1
  refine h1.trans (le_of_eq ?_)
  simp [Pi.single_apply]

end Finite

section Torus

variable {N : ℕ} [NeZero N]

omit [NeZero N] in
private theorem norm_nonneg' (x : TorusSite N) : 0 ≤ torusNorm x := norm_nonneg _

omit [NeZero N] in
private theorem one_add_le (x y : TorusSite N) : 1 + torusNorm x ≤ (1 + torusNorm y) * (1 + torusNorm (x - y)) := by
  have h := FiniteSet.torusNorm_add_le y (x - y)
  rw [add_sub_cancel] at h
  nlinarith [mul_nonneg (norm_nonneg' y) (norm_nonneg' (x - y))]

private theorem poly_exp_le {c : ℝ} (hc : 0 < c) {u : ℝ} (hu : 0 ≤ u) : (1 + u) * Real.exp (-(c * u)) ≤ (1 + 2 / c) * Real.exp (-(c / 2 * u)) := by
  have h1 : 1 + u ≤ (1 + 2 / c) * Real.exp (c / 2 * u) := by
    have h2 := Real.add_one_le_exp (c / 2 * u)
    have h3 : 0 < 2 / c := by positivity
    have h4 : 2 / c * (c / 2 * u) = u := by field_simp
    have h5 : 0 ≤ c / 2 * u := by positivity
    nlinarith
  calc (1 + u) * Real.exp (-(c * u)) ≤ (1 + 2 / c) * Real.exp (c / 2 * u) * Real.exp (-(c * u)) := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = _ := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring

/-- A sum of exponentials over a torus is at most that over `ℤ³`. -/
theorem sum_exp_torus_le {c : ℝ} (hc : 0 < c) (v : TorusSite N) : ∑ x, Real.exp (-(c * torusNorm (x - v))) ≤ ∑' x : Site, Real.exp (-(c * siteNorm x)) := by
  have hs : Summable fun x : Site => Real.exp (-(c * siteNorm x)) := by simpa using SourceLimit.summable_exp_mul_pow hc 0
  have hinj : Function.Injective (torusRep : TorusSite N → Site) := fun x y h => by rw [← torusProj_torusRep x, h, torusProj_torusRep]
  rw [← Equiv.sum_comp (Equiv.addRight v)]
  simp only [Equiv.coe_addRight, add_sub_cancel_right]
  rw [← tsum_fintype (L := .unconditional _)]
  exact Summable.tsum_le_tsum_of_inj torusRep hinj (fun _ _ => (Real.exp_pos _).le) (fun _ => le_rfl) (Summable.of_finite) hs

/-- **The covariances of a spin with a pair in a source on large tori**, for lengths and susceptibilities in bounded sets. -/
theorem exists_row_bound (R₁ Cchi : ℝ) : ∃ c > (0 : ℝ), ∃ K : ℝ, 0 ≤ K ∧ ∃ N₀ : ℕ, ∀ ε ∈ Set.Icc (0 : ℝ) (1 / 5), ∀ (g : ℝ≥0∞) (lam : ℝ) (R : ℝ≥0∞), IsFerroParam g (-lam) → 0 < R → R < ⊤ →
    R.toReal ≤ R₁ → chiTop ε g lam R ≤ ENNReal.ofReal Cchi → ∀ (N : ℕ) [NeZero N], N₀ ≤ N → (∀ x y, pairMoment (torusCutLawTop N ε g lam R 0) x y ≤ K * Real.exp (-(c * torusNorm (x - y)))) ∧
      ∀ a : ℝ, 0 ≤ a → ∀ h : TorusField N, (∀ z, |h z| ≤ a * (1 + torusNorm z)) →
        (∀ x, |fieldMean (torusCutLawTop N ε g lam R h) x| ≤ K * a * (1 + torusNorm x)) ∧
        ∀ v x y, |cov[fun φ => φ v, fun φ => φ x * φ y; torusCutLawTop N ε g lam R h]| ≤
          K * (1 + a) * (1 + torusNorm v) * (1 + torusNorm (y - x)) * (Real.exp (-(c * torusNorm (x - v))) + Real.exp (-(c * torusNorm (y - v)))) := by
  obtain ⟨c, hc, C, hC, N₀, H⟩ := SourceLimit.exists_pairMoment_decay R₁ Cchi
  set B := 1 + 2 / c with hB
  have hB1 : 1 ≤ B := le_add_of_nonneg_right (by positivity)
  set S := ∑' x : Site, Real.exp (-(c / 2 * siteNorm x)) with hS
  have hS0 : 0 ≤ S := tsum_nonneg fun _ => (Real.exp_pos _).le
  set K₁ := C * B * S with hK₁
  have hK₁0 : 0 ≤ K₁ := by positivity
  set K := C + K₁ + 2 * Real.exp (2 * C) * C + K₁ * (C * B) with hK
  have hCB : 0 ≤ C * B := by positivity
  have hE0 : 0 ≤ 2 * Real.exp (2 * C) * C := by positivity
  have hKK := mul_nonneg hK₁0 hCB
  refine ⟨c / 2, half_pos hc, K, by positivity, N₀, fun ε hε g lam R hg hR hRt hR₁ hχ N _ hN => ?_⟩
  have hJ := ((interactionIncreases ε hε lam).2.2 N).1 R hR
  have hdec := (H ε hε g lam R hg hR hRt hR₁ hχ).2 N hN
  have hzero : torusNorm (0 : TorusSite N) = 0 := by
    simp [torusNorm, torusRep, siteNorm, siteToSpace]
    rfl
  -- the two-point function
  have hG0 (x z : TorusSite N) : pairMoment (torusCutLawTop N ε g lam R 0) x z ≤ C * Real.exp (-(c * torusNorm (x - z))) := by
    have h1 := hdec (x - z) 0
    rw [hzero, mul_zero, Real.exp_zero, mul_one] at h1
    have h := freeStateInvariant.2 N ε g lam (torusCutKernelTop N ε R) 0 z
    have hm : Measurable fun (φ : TorusField N) y => φ (y + z) := by fun_prop
    have h' : (torusCutLawTop N ε g lam R 0).map (fun φ y => φ (y + z)) = torusCutLawTop N ε g lam R 0 := h
    have h2 : pairMoment (torusCutLawTop N ε g lam R 0) (x - z) 0 = pairMoment (torusCutLawTop N ε g lam R 0) x z := by
      conv_lhs => rw [← h']
      rw [pairMoment, pairMoment, integral_map hm.aemeasurable (by fun_prop)]
      simp only [sub_add_cancel, zero_add]
    rw [← h2]
    exact h1
  have hGn (x z : TorusSite N) : 0 ≤ pairMoment (torusCutLawTop N ε g lam R 0) x z := by
    rw [FreeInequalities.pairMoment_eq]
    exact (((correlationInequalitiesGriffiths (TorusSite N) g).1 (-lam) _ hg hJ).2 2 0 ![x, z] Fin.elim0).1
  have hexp (u : TorusSite N) : Real.exp (-(c * torusNorm u)) ≤ Real.exp (-(c / 2 * torusNorm u)) := Real.exp_le_exp.2 (by nlinarith [norm_nonneg' u, mul_nonneg hc.le (norm_nonneg' u)])
  have hsymm (x z : TorusSite N) : torusNorm (x - z) = torusNorm (z - x) := by rw [← neg_sub, ObsSize.torusNorm_neg]
  refine ⟨fun x y => (hG0 x y).trans (mul_le_mul (by linarith) (hexp _) (Real.exp_pos _).le (by positivity)), fun a ha h hh => ?_⟩
  -- the means
  have hmean (x : TorusSite N) : |fieldMean (torusCutLawTop N ε g lam R h) x| ≤ K₁ * a * (1 + torusNorm x) := by
    refine (abs_fieldMean_le hg hJ h x).trans ?_
    have h1 (z : TorusSite N) : pairMoment (torusCutLawTop N ε g lam R 0) x z * |h z| ≤ C * a * (1 + torusNorm x) * B * Real.exp (-(c / 2 * torusNorm (z - x))) := by
      calc _ ≤ C * Real.exp (-(c * torusNorm (z - x))) * (a * ((1 + torusNorm x) * (1 + torusNorm (z - x)))) := by
            refine mul_le_mul (by rw [← hsymm]; exact hG0 x z) ((hh z).trans (mul_le_mul_of_nonneg_left (one_add_le z x) ha)) (abs_nonneg _) (by positivity)
        _ = C * a * (1 + torusNorm x) * ((1 + torusNorm (z - x)) * Real.exp (-(c * torusNorm (z - x)))) := by ring
        _ ≤ C * a * (1 + torusNorm x) * (B * Real.exp (-(c / 2 * torusNorm (z - x)))) := by
            refine mul_le_mul_of_nonneg_left (poly_exp_le hc (norm_nonneg' _)) (mul_nonneg (mul_nonneg hC ha) (by linarith [norm_nonneg' x]))
        _ = _ := by ring
    refine (sum_le_sum fun z _ => h1 z).trans ?_
    rw [← mul_sum]
    have h2 : 0 ≤ C * a * (1 + torusNorm x) * B := mul_nonneg (mul_nonneg (mul_nonneg hC ha) (by linarith [norm_nonneg' x])) (by linarith)
    refine (mul_le_mul_of_nonneg_left (sum_exp_torus_le (half_pos hc) x) h2).trans (le_of_eq ?_)
    rw [hK₁]
    ring
  refine ⟨fun x => (hmean x).trans ?_, fun v x y => ?_⟩
  · have : K₁ ≤ K := by linarith
    have := norm_nonneg' x
    gcongr
  · have hM (x y : TorusSite N) : pairMoment (torusCutLawTop N ε g lam R 0) x y ≤ C :=
      (hG0 x y).trans (mul_le_of_le_one_right hC (Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hc.le (norm_nonneg' _)))))
    refine (abs_cov_pair_le hg hJ h hM v x y).trans ?_
    set Ex := Real.exp (-(c / 2 * torusNorm (x - v))) with hEx
    set Ey := Real.exp (-(c / 2 * torusNorm (y - v))) with hEy
    have hEx0 : 0 < Ex := Real.exp_pos _
    have hEy0 : 0 < Ey := Real.exp_pos _
    have hv := norm_nonneg' v
    have hyx := norm_nonneg' (y - x)
    have hW : 1 ≤ (1 + a) * (1 + torusNorm v) * (1 + torusNorm (y - x)) := by
      have h1 : 1 ≤ (1 + a) * (1 + torusNorm v) := by nlinarith [mul_nonneg ha hv]
      nlinarith [mul_nonneg (zero_le_one.trans h1) hyx]
    set W := (1 + a) * (1 + torusNorm v) * (1 + torusNorm (y - x)) with hWd
    have g1 (z : TorusSite N) : pairMoment (torusCutLawTop N ε g lam R 0) v z ≤ C * Real.exp (-(c / 2 * torusNorm (z - v))) := by
      refine (hG0 v z).trans (mul_le_mul_of_nonneg_left ?_ hC)
      rw [hsymm]
      exact hexp _
    -- a mean times a covariance
    have h2 (x y : TorusSite N) : |fieldMean (torusCutLawTop N ε g lam R h) x| * pairMoment (torusCutLawTop N ε g lam R 0) v y ≤
        K₁ * (C * B) * ((1 + a) * (1 + torusNorm v) * (1 + torusNorm (y - x))) * Real.exp (-(c / 2 * torusNorm (y - v))) := by
      have hyx := norm_nonneg' (y - x)
      have hyv := norm_nonneg' (y - v)
      have h3 : 1 + torusNorm x ≤ (1 + torusNorm v) * (1 + torusNorm (y - v)) * (1 + torusNorm (y - x)) := by
        have h4 := one_add_le x y
        have h5 := one_add_le y v
        rw [hsymm] at h4
        exact h4.trans (mul_le_mul_of_nonneg_right h5 (by linarith))
      calc _ ≤ K₁ * a * ((1 + torusNorm v) * (1 + torusNorm (y - v)) * (1 + torusNorm (y - x))) * (C * Real.exp (-(c * torusNorm (y - v)))) := by
            refine mul_le_mul ((hmean x).trans (mul_le_mul_of_nonneg_left h3 (mul_nonneg hK₁0 ha))) ?_ (hGn _ _) (by positivity)
            rw [hsymm]
            exact hG0 v y
        _ = K₁ * a * C * (1 + torusNorm v) * (1 + torusNorm (y - x)) * ((1 + torusNorm (y - v)) * Real.exp (-(c * torusNorm (y - v)))) := by ring
        _ ≤ K₁ * a * C * (1 + torusNorm v) * (1 + torusNorm (y - x)) * (B * Real.exp (-(c / 2 * torusNorm (y - v)))) := mul_le_mul_of_nonneg_left (poly_exp_le hc hyv) (by positivity)
        _ ≤ K₁ * (1 + a) * C * (1 + torusNorm v) * (1 + torusNorm (y - x)) * (B * Real.exp (-(c / 2 * torusNorm (y - v)))) := by
            have : a ≤ 1 + a := by linarith
            gcongr
        _ = _ := by ring
    have h3 := h2 x y
    have h4 := h2 y x
    rw [hsymm x y] at h4
    have h5 : 2 * Real.exp (2 * C) * (pairMoment (torusCutLawTop N ε g lam R 0) v x + pairMoment (torusCutLawTop N ε g lam R 0) v y) ≤ 2 * Real.exp (2 * C) * C * W * (Ex + Ey) := by
      have h6 : pairMoment (torusCutLawTop N ε g lam R 0) v x + pairMoment (torusCutLawTop N ε g lam R 0) v y ≤ C * (Ex + Ey) := by linarith [g1 x, g1 y]
      calc _ ≤ 2 * Real.exp (2 * C) * (C * (Ex + Ey)) := mul_le_mul_of_nonneg_left h6 (by positivity)
        _ = 2 * Real.exp (2 * C) * C * 1 * (Ex + Ey) := by ring
        _ ≤ _ := by gcongr
    calc _ ≤ 2 * Real.exp (2 * C) * C * W * (Ex + Ey) + (K₁ * (C * B) * W * Ey + K₁ * (C * B) * W * Ex) := add_le_add h5 (add_le_add h3 h4)
      _ = (2 * Real.exp (2 * C) * C + K₁ * (C * B)) * W * (Ex + Ey) := by ring
      _ ≤ K * W * (Ex + Ey) := by
          have : 2 * Real.exp (2 * C) * C + K₁ * (C * B) ≤ K := by linarith
          gcongr
      _ = _ := by rw [hWd]; ring

end Torus

end Phi44Eps.Proofs.SpecificHeat
