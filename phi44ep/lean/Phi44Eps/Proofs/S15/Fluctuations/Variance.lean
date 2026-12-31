module

public import Phi44Eps.Statements.S15.GoodStatements
import Phi44Eps.Proofs.Foundations.FerroLaw.Probability
import Phi44Eps.Proofs.S5.FiniteSet.Torus
import Phi44Eps.Proofs.S5.GrowingSource.Main
import Phi44Eps.Proofs.S5.Interaction.Monotone
import Phi44Eps.Proofs.S5.Sources.Finite
import Phi44Eps.Proofs.S8.Cutoff.ExpMoment
import Phi44Eps.Proofs.S9.Chain.Main
import Phi44Eps.Proofs.S9.ChainExists.Existence
import Phi44Eps.Proofs.S15.Fluctuations.Size
import Phi44Eps.Proofs.S15.GoodBounds.Main
import Phi44Eps.Proofs.S15.Variational.Lipschitz
import Phi44Eps.Proofs.S16.Laws.Joint

/-!
# Variance given the observation (Lemma 15.5)

Paper `paper/phi44eps.tex`, `l.vol.zerowave` (line 5629) with its proof (5640–5662).
* `near_bound`: `var(X_v | h_r) = ⟨v, G_r(h_r) v⟩`, and (e.vol.source1) with `k = 0` bounds the rows of `G_r - G_r(h_r)` by the amplitude of `h_r`, whose moments are those of Lemma 9.9.
* `far_bound`: `𝔼[X_v²] - 𝔼[var(X_v | h_r)] = 𝔼[𝔼[X_v | h_r]²]`, with `|𝔼_{r,k}[X_v]| ≤ ⟨|v|, G_r |k|⟩`. The second moment of `h_r(z)` is read off from that of the amplitude seen from `z`, so the mean of `h_r` is not needed.
* The zero wave: `⟨v₀, G_r v₀⟩ = χ_r`, and `d_r r^α ≤ C` follows from `c r^α ≤ χ_r` and `d_r χ_r ≤ 1 + C g_r`.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

namespace Phi44Eps.Proofs

namespace Fluctuations

/-! ### Finite sums -/

section Sums

variable {X : Type} [Fintype X]

/-- A symmetric matrix is bounded by its row sums. -/
private theorem abs_form_le {D : X → X → ℝ} (hD : ∀ x y, D x y = D y x) (v : X → ℝ) : |∑ x, ∑ y, v x * D x y * v y| ≤ ∑ x, v x ^ 2 * ∑ y, |D x y| := by
  have h1 (x y : X) : |v x * D x y * v y| ≤ (v x ^ 2 * |D x y| + v y ^ 2 * |D y x|) / 2 := by
    rw [hD y x, abs_mul, abs_mul, ← sq_abs (v x), ← sq_abs (v y)]
    nlinarith [mul_nonneg (abs_nonneg (D x y)) (sq_nonneg (|v x| - |v y|))]
  calc _ ≤ ∑ x, ∑ y, |v x * D x y * v y| := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ x, ∑ y, (v x ^ 2 * |D x y| + v y ^ 2 * |D y x|) / 2 := Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => h1 x y
    _ = (∑ x, ∑ y, v x ^ 2 * |D x y| + ∑ x, ∑ y, v y ^ 2 * |D y x|) / 2 := by simp only [← Finset.sum_div, Finset.sum_add_distrib]
    _ = _ := by
        rw [Finset.sum_comm (f := fun x y => v y ^ 2 * |D y x|), add_self_div_two]
        simp only [Finset.mul_sum]

/-- `(∑ w a)² ≤ (∑ w) ∑ w a²` for a double sum. -/
private theorem sq_sum_le {w : X → X → ℝ} (hw : ∀ x z, 0 ≤ w x z) (a : X → ℝ) : (∑ x, ∑ z, w x z * a z) ^ 2 ≤ (∑ x, ∑ z, w x z) * ∑ x, ∑ z, w x z * a z ^ 2 := by
  simp only [← Finset.sum_product']
  exact Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun p _ => hw _ _) (fun p _ => mul_nonneg (hw _ _) (sq_nonneg _)) fun p _ => le_of_eq (by ring)

end Sums

variable {N : ℕ} [NeZero N] {ε lam r : ℝ} {g : ℝ≥0∞}

/-! ### The laws at a given source -/

private theorem memLp_spin (hg : 0 < g) (k : TorusField N) (x : TorusSite N) : MemLp (fun φ : TorusField N => φ x) 2 (torusCutLaw N ε g lam r k) := by
  classical
  have h : MemLp (fieldPairing (Pi.single x 1 : TorusField N)) 2 (torusCutLaw N ε g lam r k) := Variational.memLp_pairing hg _ _ _ _
  have e : fieldPairing (Pi.single x 1 : TorusField N) = fun φ => φ x := by
    funext φ
    simp [fieldPairing, tsum_fintype, Pi.single_apply]
  rwa [e] at h

/-- `var(X_v) = ⟨v, G v⟩`. -/
private theorem cov_pairing (hg : 0 < g) (k v : TorusField N) :
    cov[fieldPairing v, fieldPairing v; torusCutLaw N ε g lam r k] = ∑ x, ∑ y, v x * fieldCov (torusCutLaw N ε g lam r k) x y * v y := by
  have hp : IsProbabilityMeasure (torusCutLaw N ε g lam r k) := isProbabilityMeasure_ferroLaw hg _ _ _
  have hL (x : TorusSite N) : MemLp (fun φ : TorusField N => v x * φ x) 2 (torusCutLaw N ε g lam r k) := (memLp_spin hg k x).const_mul _
  have e : fieldPairing v = fun φ => ∑ x, v x * φ x := funext fun φ => tsum_fintype _
  rw [e, covariance_fun_sum_left hL (memLp_finsetSum _ fun x _ => hL x)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [covariance_fun_sum_right hL (hL x)]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [covariance_const_mul_left, covariance_const_mul_right, fieldCov]
  ring

private theorem mean_zero (hg : 0 < g) (D : TorusSite N → ℝ) {F : TorusField N → ℝ} (hF : Measurable F) (hodd : ∀ φ, F (-φ) = -F φ) : ∫ φ, F φ ∂torusLaw N ε g lam D 0 = 0 := by
  have h1 := integral_map (μ := torusLaw N ε g lam D 0) (φ := fun φ : TorusField N => -φ) measurable_neg.aemeasurable (f := F) hF.aestronglyMeasurable
  rw [torusLaw, Sources.ferroLaw_map_neg hg, neg_zero] at h1
  simp only [hodd, integral_neg] at h1
  rw [torusLaw]
  linarith

private theorem pairMoment_eq (hr : 0 < r) (x y : TorusSite N) : pairMoment (torusCutLaw N ε g lam r 0) x y = twoPoint (torusCutLaw N ε g lam r 0) (y - x) := by
  have h1 := FiniteSet.torus_pairMoment_eq (N := N) (ε := ε) (g := g) (lam := lam) (R := .ofReal r) x y
  rwa [ObsLaws.cutLawTop_ofReal hr] at h1

/-- At zero source the covariance is the two-point function. -/
private theorem fieldCov_zero (hg : 0 < g) (hr : 0 < r) (x y : TorusSite N) : fieldCov (torusCutLaw N ε g lam r 0) x y = twoPoint (torusCutLaw N ε g lam r 0) (y - x) := by
  have hp : IsProbabilityMeasure (torusCutLaw N ε g lam r 0) := isProbabilityMeasure_ferroLaw hg _ _ _
  rw [fieldCov, covariance_eq_sub (memLp_spin hg 0 x) (memLp_spin hg 0 y), mean_zero hg _ (measurable_pi_apply x) fun _ => rfl, zero_mul, sub_zero, ← pairMoment_eq hr]
  rfl

private theorem sum_row (x : TorusSite N) (G : TorusSite N → ℝ) : ∑ y, G (y - x) = ∑ y, G y := (Equiv.subRight x).sum_comp G

/-- `|𝔼_{r,k}[X_v]| ≤ ⟨|v|, G_r |k|⟩` (Lemma 5.5(ii) in the form of `SourceInfluence.Stmt`). -/
private theorem abs_mean_le (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hgb : IsFerroParam g (-lam)) (hr : 0 < r) (k v : TorusField N) :
    |∫ φ, fieldPairing v φ ∂torusCutLaw N ε g lam r k| ≤ ∑ x, ∑ z, |v x| * twoPoint (torusCutLaw N ε g lam r 0) (z - x) * |k z| := by
  have hJ := ((interactionIncreases ε hε lam).2.2 N).1 (.ofReal r) (ENNReal.ofReal_pos.2 hr)
  have hLip (φ φ' : TorusField N) : |fieldPairing v φ - fieldPairing v φ'| ≤ ∑ x, |v x| * |φ x - φ' x| := by
    simp only [fieldPairing, tsum_fintype, ← Finset.sum_sub_distrib, ← mul_sub, ← abs_mul]
    exact Finset.abs_sum_le_sum_abs _ _
  have h1 : |∫ φ, fieldPairing v φ ∂torusCutLawTop N ε g lam (.ofReal r) k - ∫ φ, fieldPairing v φ ∂torusCutLawTop N ε g lam (.ofReal r) 0| ≤
      ∑ x, ∑ z, |v x| * pairMoment (torusCutLawTop N ε g lam (.ofReal r) 0) x z * |k z - (0 : TorusField N) z| :=
    (sourceInfluence.1 (TorusSite N) g (-lam) _ k 0 hgb hJ (fieldPairing v) (fun x => |v x|) hLip).2.2
  simp only [ObsLaws.cutLawTop_ofReal hr, pairMoment_eq hr, Pi.zero_apply, sub_zero] at h1
  rwa [mean_zero hgb.1 _ (Variational.continuous_pairing v).measurable (fun φ => by simp [fieldPairing, tsum_fintype]), sub_zero] at h1

/-- The amplitude seen from `z` bounds the value at `z`. -/
private theorem sq_le_amplitude (hr : 0 < r) (k : TorusField N) (z : TorusSite N) : k z ^ 2 ≤ r ^ (-(3 + alphaExp ε)) * (1 + torusSourceAmplitude N ε r z k) ^ 2 := by
  have h1 := abs_le_amplitudeFrom (ε := ε) (h := k) (ρ := fun y => torusNorm (y - z)) hr (fun _ => norm_nonneg _) (Set.finite_range _).bddAbove z
  have h0 : torusNorm (z - z) = 0 := by simp [torusNorm, torusRep, siteNorm_eq]
  have h2 : 0 ≤ torusSourceAmplitude N ε r z k := amplitudeFrom_nonneg hr fun _ => norm_nonneg _
  rw [h0, zero_div, add_zero, mul_one] at h1
  change |k z| ≤ torusSourceAmplitude N ε r z k * _ at h1
  have h3 : 0 < r ^ (-((3 + alphaExp ε) / 2)) := Real.rpow_pos_of_pos hr _
  have h4 : |k z| ≤ r ^ (-((3 + alphaExp ε) / 2)) * (1 + torusSourceAmplitude N ε r z k) := h1.trans (by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith [h2]) h3.le)
  have h5 := pow_le_pow_left₀ (abs_nonneg _) h4 2
  rw [sq_abs, mul_pow] at h5
  refine h5.trans_eq ?_
  rw [← Real.rpow_natCast (r ^ _), ← Real.rpow_mul hr.le]
  congr 2
  push_cast
  ring

/-! ### The two bounds -/

/-- (e.vol.near), line 5636. -/
private theorem near_bound (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hgb : IsFerroParam g (-lam)) (hr : 0 < r) {M B : ℝ} (hM : 0 ≤ M)
    (hsrc : ∀ (k : TorusField N) (x : TorusSite N), ∑ y, |fieldCov (torusCutLaw N ε g lam r 0) x y - fieldCov (torusCutLaw N ε g lam r k) x y| ≤ M * (1 + torusSourceAmplitude N ε r x k) ^ 8)
    (ham : ∀ x : TorusSite N, HasAmplitudeMoment (torusObsLaw N ε g lam r ⊤ 0) (torusSourceAmplitude N ε r x) 8 B) (v : TorusField N) :
    |meanCondCov N ε g lam r ⊤ 0 (fieldPairing v) (fieldPairing v) - ∑ x, ∑ y, v x * fieldCov (torusCutLaw N ε g lam r 0) x y * v y| ≤ M * B * ∑ x, v x ^ 2 := by
  have hb : IsChainBase (⊤ : ℝ≥0∞) (0 : TorusField N) := ⟨ENNReal.zero_lt_top, fun _ => rfl⟩
  have hμ := ObsLaws.isProbabilityMeasure_obsLaw (N := N) (ε := ε) (lam := lam) hgb.1 r ⊤ 0
  obtain ⟨Ω, _, P, φ, H, hch⟩ := observationChainExists.1 N ε g lam ⊤ 0 hε.1 hε.2 hgb hb
  have hXm : Measurable (fieldPairing v) := (Variational.continuous_pairing v).measurable
  have hX : MemLp (fieldPairing v) 2 (torusCutLawTop N ε g lam ⊤ 0) := Variational.memLp_pairing hgb.1 _ _ _ v
  have hI := (meanConditionalCovariance N ε g lam ⊤ 0 hε.1 hε.2 hgb hb Ω P φ H hch r (mem_chainLengths_top.2 hr) _ _ hXm hXm hX hX).2.1
  have hdom : Integrable (fun k => ∑ x, v x ^ 2 * (M * (1 + torusSourceAmplitude N ε r x k) ^ 8)) (torusObsLaw N ε g lam r ⊤ 0) :=
    integrable_finsetSum _ fun x _ => ((ham x).1.const_mul _).const_mul _
  have e : meanCondCov N ε g lam r ⊤ 0 (fieldPairing v) (fieldPairing v) - ∑ x, ∑ y, v x * fieldCov (torusCutLaw N ε g lam r 0) x y * v y =
      ∫ k, (cov[fieldPairing v, fieldPairing v; torusCutLaw N ε g lam r k] - ∑ x, ∑ y, v x * fieldCov (torusCutLaw N ε g lam r 0) x y * v y) ∂torusObsLaw N ε g lam r ⊤ 0 := by
    rw [integral_sub hI (integrable_const _), integral_const, probReal_univ, one_smul, meanCondCov]
  rw [e, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hdom (.of_forall fun k => ?_)).trans ?_
  · have hs (x y : TorusSite N) : fieldCov (torusCutLaw N ε g lam r 0) x y - fieldCov (torusCutLaw N ε g lam r k) x y =
        fieldCov (torusCutLaw N ε g lam r 0) y x - fieldCov (torusCutLaw N ε g lam r k) y x := by simp only [fieldCov, covariance_comm (fun φ : TorusField N => φ x)]
    have h1 : cov[fieldPairing v, fieldPairing v; torusCutLaw N ε g lam r k] - ∑ x, ∑ y, v x * fieldCov (torusCutLaw N ε g lam r 0) x y * v y =
        -∑ x, ∑ y, v x * (fieldCov (torusCutLaw N ε g lam r 0) x y - fieldCov (torusCutLaw N ε g lam r k) x y) * v y := by
      rw [cov_pairing hgb.1]
      simp only [mul_sub, sub_mul, Finset.sum_sub_distrib]
      ring
    rw [Real.norm_eq_abs, h1, abs_neg]
    exact (abs_form_le hs v).trans (Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hsrc k x) (sq_nonneg _))
  · rw [integral_finsetSum _ fun x _ => ((ham x).1.const_mul _).const_mul _, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [integral_const_mul, integral_const_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (ham x).2 hM) (sq_nonneg _)

/-- (e.vol.far), line 5638, with the susceptibility `χ` and the second moment `B` of the amplitude. -/
private theorem far_bound (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hgb : IsFerroParam g (-lam)) (hr : 0 < r) {B : ℝ}
    (ham : ∀ x : TorusSite N, HasAmplitudeMoment (torusObsLaw N ε g lam r ⊤ 0) (torusSourceAmplitude N ε r x) 2 B) (v : TorusField N) :
    0 ≤ ∫ φ, fieldPairing v φ ^ 2 ∂torusLaw N ε g lam 0 0 - meanCondCov N ε g lam r ⊤ 0 (fieldPairing v) (fieldPairing v) ∧
    ∫ φ, fieldPairing v φ ^ 2 ∂torusLaw N ε g lam 0 0 - meanCondCov N ε g lam r ⊤ 0 (fieldPairing v) (fieldPairing v) ≤
      ((∑ x, |v x|) * ∑ z, twoPoint (torusCutLaw N ε g lam r 0) z) ^ 2 * (r ^ (-(3 + alphaExp ε)) * B) := by
  have hb : IsChainBase (⊤ : ℝ≥0∞) (0 : TorusField N) := ⟨ENNReal.zero_lt_top, fun _ => rfl⟩
  obtain ⟨Ω, _, P, φ, H, hch⟩ := observationChainExists.1 N ε g lam ⊤ 0 hε.1 hε.2 hgb hb
  have hrc : r ∈ chainLengths ⊤ := mem_chainLengths_top.2 hr
  have hXm : Measurable (fieldPairing v) := (Variational.continuous_pairing v).measurable
  have hX : MemLp (fieldPairing v) 2 (torusCutLawTop N ε g lam ⊤ 0) := Variational.memLp_pairing hgb.1 _ _ _ v
  obtain ⟨-, -, hcond, hV⟩ := meanConditionalCovariance N ε g lam ⊤ 0 hε.1 hε.2 hgb hb Ω P φ H hch r hrc _ _ hXm hXm hX hX
  have hobs := chain_map_obs hε.1 hε.2 hgb hb hch hrc
  have hHm : AEMeasurable (H r) P := (hch.measurable_obs r hrc).aemeasurable
  set G : TorusSite N → ℝ := twoPoint (torusCutLaw N ε g lam r 0) with hG
  have hG0 (x : TorusSite N) : 0 ≤ G x := by
    rw [hG, ← ObsLaws.cutLawTop_ofReal hr]
    exact FiniteSet.torus_pairMoment_nonneg hε hgb (ENNReal.ofReal_pos.2 hr) 0 x
  have hw0 (x z : TorusSite N) : 0 ≤ |v x| * G (z - x) := mul_nonneg (abs_nonneg _) (hG0 _)
  have hW : ∑ x, ∑ z, |v x| * G (z - x) = (∑ x, |v x|) * ∑ z, G z := by simp only [← Finset.mul_sum, sum_row, ← Finset.sum_mul]
  have hW0 : 0 ≤ ∑ x, ∑ z, |v x| * G (z - x) := Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun z _ => hw0 x z
  -- the bound of the square of the conditional mean
  let F : TorusField N → ℝ := fun k => (∑ x, ∑ z, |v x| * G (z - x)) * ∑ x, ∑ z, |v x| * G (z - x) * (r ^ (-(3 + alphaExp ε)) * (1 + torusSourceAmplitude N ε r z k) ^ 2)
  have hFi : Integrable F (torusObsLaw N ε g lam r ⊤ 0) :=
    (integrable_finsetSum _ fun x _ => integrable_finsetSum _ fun z _ => ((ham z).1.const_mul _).const_mul _).const_mul _
  have hFle (k : TorusField N) : (∫ φ, fieldPairing v φ ∂torusCutLaw N ε g lam r k) ^ 2 ≤ F k := by
    rw [← sq_abs]
    refine (pow_le_pow_left₀ (abs_nonneg _) (abs_mean_le hε hgb hr k v) 2).trans ((sq_sum_le hw0 fun z => |k z|).trans (mul_le_mul_of_nonneg_left ?_ hW0))
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left ?_ (hw0 x z)
    rw [sq_abs]
    exact sq_le_amplitude hr k z
  have hFI : ∫ k, F k ∂torusObsLaw N ε g lam r ⊤ 0 ≤ ((∑ x, |v x|) * ∑ z, G z) ^ 2 * (r ^ (-(3 + alphaExp ε)) * B) := by
    rw [integral_const_mul, integral_finsetSum _ fun x _ => integrable_finsetSum _ fun z _ => ((ham z).1.const_mul _).const_mul _, ← hW, pow_two, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hW0
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [integral_finsetSum _ fun z _ => ((ham z).1.const_mul _).const_mul _, Finset.sum_mul]
    refine Finset.sum_le_sum fun z _ => ?_
    rw [integral_const_mul, integral_const_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (ham z).2 (Real.rpow_nonneg hr.le _)) (hw0 x z)
  have e0 : torusCutLawTop N ε g lam ⊤ 0 = torusLaw N ε g lam 0 0 := by simp only [torusCutLawTop, torusCutKernelTop, ite_true]
  have e1 : ∫ φ, fieldPairing v φ ^ 2 ∂torusLaw N ε g lam 0 0 = ∫ ω, fieldPairing v (φ ω) * fieldPairing v (φ ω) ∂P := by
    rw [← e0, ← hch.field_law, integral_map hch.measurable_field.aemeasurable (hXm.pow_const 2).aestronglyMeasurable]
    simp only [pow_two]
  rw [e1, hV, sub_sub_cancel]
  refine ⟨integral_nonneg fun ω => mul_self_nonneg _, ?_⟩
  rw [← hobs] at hFi hFI
  rw [integral_map hHm hFi.aestronglyMeasurable] at hFI
  refine (integral_mono_of_nonneg (.of_forall fun ω => mul_self_nonneg _) (hFi.comp_aemeasurable hHm) ?_).trans hFI
  filter_upwards [hcond] with ω hω
  simp only [Function.comp_apply]
  rw [hω, ← pow_two]
  exact hFle _

private theorem zeroWave_sq (x y : TorusSite N) : zeroWave N x * zeroWave N y = (Fintype.card (TorusSite N) : ℝ)⁻¹ := by
  have hN : (0 : ℝ) < (N : ℝ) ^ 3 := pow_pos (Nat.cast_pos.2 (NeZero.pos N)) 3
  have hc : (Fintype.card (TorusSite N) : ℝ) = (N : ℝ) ^ 3 := by simp [ZMod.card]
  rw [zeroWave, zeroWave, ← Real.rpow_add hN, hc]
  norm_num [Real.rpow_neg_one]

end Fluctuations

open Fluctuations

/-- **Lemma 15.5, Variance given the observation** (`Phi44Eps.VarianceGivenObservation.Stmt`, `l.vol.zerowave`, line 5629). -/
theorem varianceGivenObservation : Phi44Eps.VarianceGivenObservation.Stmt := by
  filter_upwards [goodTorusBounds] with Cw hCw K
  obtain ⟨c, C, hc, hC, hbd⟩ := hCw K
  obtain ⟨C₀, Cm, hsize⟩ := exists_size K.C
  have hK0 := K.Ck_pos 0
  set A : ℝ := K.Ck 0 * |Cm 8| with hA
  have hA0 : 0 ≤ A := by positivity
  refine ⟨A + C ^ 2 * |Cm 2| + ((1 + C ^ 2) / c * A + C), by positivity, ?_⟩
  refine (hbd.and (forStaticConstants_bounds Cw one_pos (G := fun _ => 1) (fun _ _ => one_pos) fun _ _ => 1)).mono ?_
  rintro S - ⟨⟨ε₁, hε₁, h1⟩, -, -, hS⟩
  refine ⟨min ε₁ (1 / 5), lt_min hε₁ (by norm_num), fun ε h0 hε g hg lam N _ R hG r hr => ?_⟩
  have hε5 : ε ∈ Set.Icc (0 : ℝ) (1 / 5) := ⟨h0.le, (hε.trans_le (min_le_right _ _)).le⟩
  have hr1 : 1 ≤ r := hS.trans hr.1
  have hr0 : 0 < r := by linarith
  have ham := ((hsize N ε g lam hε5.1 hε5.2 hG.ferroParam hG.criticalMass_lt (hasBallMass_of_good hε5 hG le_rfl)).2 r hr1 (hr.2.trans hG.le_side)).2
  obtain ⟨hgr, hgrC, hrow, -, -, hχ, hmass⟩ := (h1 ε h0 (hε.trans_le (min_le_left _ _)) g hg lam N R hG).1 r hr
  have hsrc := fun (k : TorusField N) (x : TorusSite N) => hG.source_first r hr k x 0
  simp only [pow_zero, one_mul] at hsrc
  intro gr V
  change 0 < gr at hgr
  change gr ≤ C at hgrC
  change |cutMass ε r * ∑ x, twoPoint (torusCutLaw N ε g lam r 0) x - 1| ≤ C * gr at hmass
  set χ : ℝ := ∑ x, twoPoint (torusCutLaw N ε g lam r 0) x with hχd
  have hp : 0 < r ^ alphaExp ε := Real.rpow_pos_of_pos hr0 _
  have hG0 (x : TorusSite N) : 0 ≤ twoPoint (torusCutLaw N ε g lam r 0) x := by
    rw [← ObsLaws.cutLawTop_ofReal hr0]
    exact FiniteSet.torus_pairMoment_nonneg hε5 hG.ferroParam (ENNReal.ofReal_pos.2 hr0) 0 x
  have hχ0 : 0 ≤ χ := Finset.sum_nonneg fun x _ => hG0 x
  have hχC : χ ≤ C * r ^ alphaExp ε := (Finset.sum_le_sum fun x _ =>
    le_mul_of_one_le_left (hG0 x) (Real.one_le_exp (div_nonneg (mul_nonneg hc.le (norm_nonneg _)) hr0.le))).trans hrow
  have hM : 0 ≤ K.Ck 0 * gr * r ^ alphaExp ε := by positivity
  have hnear (v : TorusField N) : |V v - ∑ x, ∑ y, v x * fieldCov (torusCutLaw N ε g lam r 0) x y * v y| ≤ A * gr * r ^ alphaExp ε * ∑ x, v x ^ 2 := by
    refine (near_bound hε5 hG.ferroParam hr0 hM hsrc (fun x => ham x 8 (by norm_num)) v).trans (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun x _ => sq_nonneg _))
    calc _ ≤ K.Ck 0 * gr * r ^ alphaExp ε * |Cm 8| := mul_le_mul_of_nonneg_left (le_abs_self _) hM
      _ = _ := by rw [hA]; ring
  have hQ : 0 ≤ (1 + C ^ 2) / c * A := by positivity
  have hQ2 : 0 ≤ C ^ 2 * |Cm 2| := by positivity
  refine ⟨fun v => ⟨(hnear v).trans ?_, ?_⟩, ?_⟩
  · refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hgr.le) hp.le) (Finset.sum_nonneg fun x _ => sq_nonneg _)
    linarith
  · obtain ⟨f1, f2⟩ := far_bound hε5 hG.ferroParam hr0 (fun x => ham x 2 (by norm_num)) v
    refine ⟨sub_nonneg.1 f1, f2.trans ?_⟩
    have hv : 0 ≤ ∑ x, |v x| := Finset.sum_nonneg fun x _ => abs_nonneg _
    have hq : 0 < r ^ (-(3 + alphaExp ε)) := Real.rpow_pos_of_pos hr0 _
    have hpq : (r ^ alphaExp ε) ^ 2 * r ^ (-(3 + alphaExp ε)) = r ^ (-(3 - alphaExp ε)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hr0.le, ← Real.rpow_add hr0]
      congr 1
      push_cast
      ring
    calc _ ≤ ((∑ x, |v x|) * (C * r ^ alphaExp ε)) ^ 2 * (r ^ (-(3 + alphaExp ε)) * |Cm 2|) :=
          mul_le_mul (pow_le_pow_left₀ (mul_nonneg hv hχ0) (mul_le_mul_of_nonneg_left hχC hv) 2) (mul_le_mul_of_nonneg_left (le_abs_self _) hq.le)
            ((integral_nonneg fun k => by positivity).trans (ham 0 2 (by norm_num)).2 |> mul_nonneg hq.le) (sq_nonneg _)
      _ = C ^ 2 * |Cm 2| * ((r ^ alphaExp ε) ^ 2 * r ^ (-(3 + alphaExp ε))) * (∑ x, |v x|) ^ 2 := by ring
      _ = C ^ 2 * |Cm 2| * r ^ (-(3 - alphaExp ε)) * (∑ x, |v x|) ^ 2 := by rw [hpq]
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hr0.le _)) (sq_nonneg _)
  · have hc0 : (Fintype.card (TorusSite N) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    have hz := hnear (zeroWave N)
    have e1 : ∑ x : TorusSite N, zeroWave N x ^ 2 = 1 := by
      simp only [pow_two, zeroWave_sq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact mul_inv_cancel₀ hc0
    have e2 : ∑ x, ∑ y, zeroWave N x * fieldCov (torusCutLaw N ε g lam r 0) x y * zeroWave N y = χ := by
      have h2 (x y : TorusSite N) : zeroWave N x * fieldCov (torusCutLaw N ε g lam r 0) x y * zeroWave N y =
          (Fintype.card (TorusSite N) : ℝ)⁻¹ * twoPoint (torusCutLaw N ε g lam r 0) (y - x) := by
        rw [mul_right_comm, zeroWave_sq, fieldCov_zero hg hr0]
      simp only [h2, ← Finset.mul_sum, sum_row]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hc0]
    rw [e1, e2, mul_one] at hz
    -- `d_r r^α` is bounded
    have hd0 : 0 ≤ cutMass ε r := (Cutoff.cutMass_pos hε5.1 hε5.2 hr0).le
    have hdp : cutMass ε r * r ^ alphaExp ε ≤ (1 + C ^ 2) / c := by
      rw [le_div_iff₀ hc]
      have h2 := (abs_le.1 hmass).2
      have h3 : C * gr ≤ C ^ 2 := by rw [pow_two]; exact mul_le_mul_of_nonneg_left hgrC hC.le
      have h4 := mul_le_mul_of_nonneg_left hχ hd0
      linarith
    have e3 : cutMass ε r * V (zeroWave N) - 1 = cutMass ε r * (V (zeroWave N) - χ) + (cutMass ε r * χ - 1) := by ring
    rw [e3]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg hd0]
    have h5 : cutMass ε r * |V (zeroWave N) - χ| ≤ (1 + C ^ 2) / c * A * gr :=
      calc _ ≤ cutMass ε r * (A * gr * r ^ alphaExp ε) := mul_le_mul_of_nonneg_left hz hd0
        _ = cutMass ε r * r ^ alphaExp ε * (A * gr) := by ring
        _ ≤ (1 + C ^ 2) / c * (A * gr) := mul_le_mul_of_nonneg_right hdp (mul_nonneg hA0 hgr.le)
        _ = _ := by ring
    have h6 : 0 ≤ (A + C ^ 2 * |Cm 2|) * gr := mul_nonneg (by linarith) hgr.le
    linarith

end Phi44Eps.Proofs
