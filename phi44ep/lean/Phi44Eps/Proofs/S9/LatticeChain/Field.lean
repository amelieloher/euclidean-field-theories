module

public import Phi44Eps.Proofs.S9.LatticeChain.LatticeKernel
public import Phi44Eps.Defs.S9.Chain
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Phi44Eps.Proofs.S5.FreeState.Main
import Phi44Eps.Proofs.S5.Sources.Decay
import Phi44Eps.Proofs.S5.Sources.Box
import Phi44Eps.Proofs.S9.LatticeChain.BoxInputs
import Phi44Eps.Proofs.S9.LatticeChain.Growth
import Phi44Eps.Proofs.S9.LatticeChain.Kernels
import Phi44Eps.Proofs.S9.LatticeChain.Passage
import Phi44Eps.Proofs.S9.LatticeChain.Transfer
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# The conditional law of the field in infinite volume

Paper `paper/phi44eps.tex`, line 2999. Let the field and the observations belong to the base `(∞, 0)` on `ℤ³`, at a mass `λ ≥ λ_c`. Then `h_r` has almost surely linear growth
(`ae_obs_mem`), and given all observations at the lengths `u ≥ r` the field has the law `E_{r,h_r}` (`map_obs_field`).
-/

public section

open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.LatticeChain

variable {ε lam r : ℝ} {g : ℝ≥0∞} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {φ : Ω → Field} {H : ℝ → Ω → Field}

/-! ### The noise of the chain -/

/-- The kernel of the base `(∞, 0)`. -/
private noncomputable abbrev Dtop (ε : ℝ) (u : ℝ) (x y : Site) : ℝ := windowKernel ε u ⊤ (x - y)

private theorem coarse_mem (hr : 0 < r) (u : coarseLengths r ⊤) : (u : ℝ) ∈ chainLengths ⊤ := mem_chainLengths_top.2 (hr.trans_le u.2.1)

/-- The noise is measurable. -/
private theorem measurable_noise (ch : IsLatticeChain ε g lam ⊤ 0 φ H P) {u : ℝ} (hu : 0 < u) : Measurable (obsNoise (Dtop ε) (fun _ => 0) φ H u) := by
  refine Measurable.of_eval fun x => (((measurable_pi_apply x).comp (ch.measurable_obs u (mem_chainLengths_top.2 hu))).sub_const _).sub ?_
  exact (StronglyMeasurable.tsum fun y => (((measurable_pi_apply y).comp ch.measurable_field).const_mul (Dtop ε u x y)).stronglyMeasurable).measurable

private theorem hasGaussianLaw_noise (ch : IsLatticeChain ε g lam ⊤ 0 φ H P) {u : ℝ} (hu : 0 < u) (x : Site) :
    HasGaussianLaw (fun ω => obsNoise (Dtop ε) (fun _ => 0) φ H u ω x) P :=
  ch.noise.gaussian.hasGaussianLaw_eval ((⟨u, mem_chainLengths_top.2 hu⟩ : chainLengths ⊤), x)

private theorem integral_noise_mul (ch : IsLatticeChain ε g lam ⊤ 0 φ H P) {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (x y : Site) :
    ∫ ω, obsNoise (Dtop ε) (fun _ => 0) φ H u ω x * obsNoise (Dtop ε) (fun _ => 0) φ H v ω y ∂P = cutKernel ε (max u v) (x - y) := by
  have hP := ch.isProbabilityMeasure
  have h1 := ch.noise.covariance u (mem_chainLengths_top.2 hu) v (mem_chainLengths_top.2 hv) x y
  have h2 := ch.noise.mean_zero u (mem_chainLengths_top.2 hu) x
  rw [covariance_eq_sub (hasGaussianLaw_noise ch hu x).memLp_two (hasGaussianLaw_noise ch hv y).memLp_two] at h1
  rw [windowKernel_top] at h1
  refine Eq.trans ?_ h1
  have h3 : P[fun ω => obsNoise (Dtop ε) (fun _ => 0) φ H u ω x] = 0 := h2
  rw [h3, zero_mul, sub_zero]
  rfl

private theorem lintegral_abs_noise_le (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (ch : IsLatticeChain ε g lam ⊤ 0 φ H P) (hr : 0 < r) {u : ℝ} (hu : r ≤ u) (x : Site) :
    ∫⁻ ω, ENNReal.ofReal |obsNoise (Dtop ε) (fun _ => 0) φ H u ω x| ∂P ≤ ENNReal.ofReal (1 + cutKernel ε r 0) := by
  have hP := ch.isProbabilityMeasure
  have hu0 := hr.trans_le hu
  let z : Ω → ℝ := fun ω => obsNoise (Dtop ε) (fun _ => 0) φ H u ω x
  have hi : Integrable (fun ω => z ω * z ω) P := (hasGaussianLaw_noise ch hu0 x).memLp_two.integrable_mul (hasGaussianLaw_noise ch hu0 x).memLp_two
  have h1 (ω : Ω) : |z ω| ≤ 1 + z ω * z ω := by nlinarith [abs_mul_abs_self (z ω), sq_nonneg (|z ω| - 1), abs_nonneg (z ω)]
  refine (lintegral_mono fun ω => ENNReal.ofReal_le_ofReal (h1 ω)).trans ?_
  have hi1 : Integrable (fun ω => 1 + z ω * z ω) P := (integrable_const 1).add hi
  rw [← ofReal_integral_eq_lintegral_ofReal hi1 (.of_forall fun ω => (abs_nonneg _).trans (h1 ω)), integral_add (integrable_const 1) hi, integral_const, probReal_univ, one_smul]
  refine ENNReal.ofReal_le_ofReal (add_le_add le_rfl ?_)
  have h2 := integral_noise_mul ch hu0 hu0 x x
  rw [max_self, sub_self] at h2
  exact h2.trans_le (cutKernel_le hε hr hu 0)

private theorem lintegral_noise_pow_six (ch : IsLatticeChain ε g lam ⊤ 0 φ H P) (hr : 0 < r) (x : Site) :
    ∫⁻ ω, ENNReal.ofReal |obsNoise (Dtop ε) (fun _ => 0) φ H r ω x| ^ 6 ∂P = ∫⁻ t, ENNReal.ofReal |t| ^ 6 ∂gaussianReal 0 (cutKernel ε r 0).toNNReal := by
  have hP := ch.isProbabilityMeasure
  have hmz : Measurable fun ω => obsNoise (Dtop ε) (fun _ => 0) φ H r ω x := (measurable_pi_apply x).comp (measurable_noise ch hr)
  have h1 := (hasGaussianLaw_noise ch hr x).map_eq_gaussianReal
  have h2 := ch.noise.mean_zero r (mem_chainLengths_top.2 hr) x
  have h3 := ch.noise.covariance r (mem_chainLengths_top.2 hr) r (mem_chainLengths_top.2 hr) x x
  rw [max_self, sub_self, windowKernel_top, covariance_self hmz.aemeasurable] at h3
  have h4 : P.map (fun ω => obsNoise (Dtop ε) (fun _ => 0) φ H r ω x) = gaussianReal 0 (cutKernel ε r 0).toNNReal := by
    refine h1.trans ?_
    congr 1
    exact congrArg Real.toNNReal h3
  have hf : Measurable fun t : ℝ => ENNReal.ofReal |t| ^ 6 := (ENNReal.measurable_ofReal.comp continuous_abs.measurable).pow_const 6
  rw [← h4, lintegral_map hf hmz]

private theorem lintegral_gaussian_pow_six_ne_top (v : NNReal) : ∫⁻ t, ENNReal.ofReal |t| ^ 6 ∂gaussianReal 0 v ≠ ⊤ := by
  have h1 := (memLp_id_gaussianReal' (μ := 0) (v := v) 6 (by simp)).eLpNorm_lt_top
  rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by simp) (by simp) measurable_id.aestronglyMeasurable] at h1
  refine ne_of_lt (lt_of_le_of_lt (le_of_eq (lintegral_congr fun t => ?_)) h1)
  rw [id, Real.enorm_eq_ofReal_abs, ← ENNReal.rpow_natCast]
  norm_num

/-! ### The growth of the observations -/

omit [MeasurableSpace Ω] in
private theorem fullObs_eq (ω : Ω) (t : coarseLengths r ⊤ × Site) :
    fullObs (fun (t : coarseLengths r ⊤ × Site) y => Dtop ε t.1 t.2 y) (fun t ω => obsNoise (Dtop ε) (fun _ => 0) φ H t.1 ω t.2) (φ ω) ω t = H t.1 ω t.2 := by
  simp [fullObs, obsNoise]

/-- `h_r` has almost surely linear growth (line 2999). -/
theorem ae_obs_mem (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hgb : IsFerroParam g (-lam)) (ch : IsLatticeChain ε g lam ⊤ 0 φ H P) (hr : 0 < r) :
    ∀ᵐ ω ∂P, H r ω ∈ linearSources := by
  have hJ := isInteractionKernel_free hε lam
  have hf (y : Site) : ∫⁻ ω, ENNReal.ofReal |φ ω y| ^ 6 ∂P ≤ ENNReal.ofReal (15 * twoPoint (freeState g (-lam) (interactionKernel ε lam (cutKernelTop ε ⊤)) 0) 0 ^ 3) := by
    have hm : Measurable fun φ : Field => ENNReal.ofReal |φ y| ^ 6 := (ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp (measurable_pi_apply y))).pow_const 6
    refine le_trans (le_of_eq ?_) (lintegral_pow_six_le hgb hJ y)
    rw [← lintegral_map hm ch.measurable_field, ch.field_law]
    rfl
  have h1 := ae_linearSources (cutKernel_nonneg hε hr) (summable_cutKernel hε hr) ch.measurable_field (measurable_noise ch hr) ENNReal.ofReal_ne_top
    (lintegral_gaussian_pow_six_ne_top (cutKernel ε r 0).toNNReal) hf fun x => (lintegral_noise_pow_six ch hr x).le
  filter_upwards [h1] with ω hω
  convert! hω using 1
  funext x
  simp [obsNoise, Dtop, windowKernel_top]

/-- The series `D_r φ` converge almost surely (line 2999). -/
theorem ae_summable_field (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hgb : IsFerroParam g (-lam)) (ch : IsLatticeChain ε g lam ⊤ 0 φ H P) (hr : 0 < r) :
    ∀ᵐ ω ∂P, ∀ x, Summable fun y => cutKernel ε r (x - y) * φ ω y := by
  have hJ := isInteractionKernel_free hε lam
  have hE := freeStateLimit g (-lam) _ hgb hJ
  refine ae_summable (cutKernel_nonneg hε hr) (summable_cutKernel hε hr) ch.measurable_field
    (A := ENNReal.ofReal (1 + twoPoint (freeState g (-lam) (interactionKernel ε lam (cutKernelTop ε ⊤)) 0) 0)) ENNReal.ofReal_ne_top fun y => ?_
  have hm : Measurable fun φ : Field => ENNReal.ofReal |φ y| := ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp (measurable_pi_apply y))
  refine le_trans (le_of_eq ?_) (lintegral_abs_le hE.2.1 (K := twoPoint (freeState g (-lam) (interactionKernel ε lam (cutKernelTop ε ⊤)) 0) 0) (fun y => ?_) y)
  · rw [← lintegral_map hm ch.measurable_field, ch.field_law]
    rfl
  · rw [Sources.pairMoment_freeState_eq hgb hJ, sub_self]

/-! ### The conditional law -/

private theorem convergesLocally_shift {νs : ℕ → Measure Field} {ν : Measure Field} (h : ConvergesLocally νs atTop ν) (m : ℕ) : ConvergesLocally (fun n => νs (n + m)) atTop ν :=
  fun s F hF hE => ⟨(h s F hF hE).1, (tendsto_add_atTop_nat m).eventually (h s F hF hE).2.1, (h s F hF hE).2.2.comp (tendsto_add_atTop_nat m)⟩

/-- **The conditional law of the field** (line 2999): the joint law of the observations at the lengths `u ≥ r` and the field. -/
theorem map_obs_field (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hgb : IsFerroParam g (-lam)) (hlam : criticalMass ε g ≤ lam) (ch : IsLatticeChain ε g lam ⊤ 0 φ H P) (hr : 0 < r)
    {κ : Kernel Field Field} [IsMarkovKernel κ] (hκ : ∀ k ∈ linearSources, κ k = cutLaw ε g lam r k) (r₀ : coarseLengths r ⊤) (hr₀ : (r₀ : ℝ) = r)
    (he : Measurable fun (z : coarseLengths r ⊤ × Site → ℝ) (w : Site) => z (r₀, w)) :
    P.map (fun ω => (fun t : coarseLengths r ⊤ × Site => H t.1 ω t.2, φ ω)) = P.map (fun ω (t : coarseLengths r ⊤ × Site) => H t.1 ω t.2) ⊗ₘ κ.comap _ he := by
  have hP := ch.isProbabilityMeasure
  let J := interactionKernel ε lam (cutKernelTop ε ⊤)
  let J' := interactionKernel ε lam (cutKernel ε r)
  have hJ : IsInteractionKernel J := isInteractionKernel_free hε lam
  have hJ' : IsInteractionKernel J' := isInteractionKernel_cut hε lam hr
  have hJJ : J - cutKernel ε r = J' := interactionKernel_free_sub ε lam r
  have hE := freeStateLimit g (-lam) J hgb hJ
  have hE' (k : Field) (hk : k ∈ linearSources) : FreeStateExists g (-lam) J' k := latticeLawExists_of_mem hε hgb hlam hr hk
  have hν : P.map φ = freeState g (-lam) J 0 := ch.field_law
  let T := coarseLengths r ⊤ × Site
  let d : T → Site → ℝ := fun t y => Dtop ε t.1 t.2 y
  let ζ : T → Ω → ℝ := fun t ω => obsNoise (Dtop ε) (fun _ => 0) φ H t.1 ω t.2
  let ι : Site → T := fun w => (r₀, w)
  have ht0 (t : T) : 0 < (t.1 : ℝ) := hr.trans_le t.1.2.1
  have hde (t : T) (y : Site) : d t y = cutKernel ε t.1 (t.2 - y) := by simp only [d, Dtop, windowKernel_top]
  have hm (t : T) : Measurable (ζ t) := (measurable_pi_apply t.2).comp (measurable_noise ch (ht0 t))
  have hG : IsGaussianProcess ζ P := ch.noise.gaussian.comp_right fun t : T => ((⟨t.1, coarse_mem hr t.1⟩ : chainLengths ⊤), t.2)
  have h0 (t : T) : ∫ ω, ζ t ω ∂P = 0 := ch.noise.mean_zero t.1 (coarse_mem hr t.1) t.2
  have hc (t : T) (y : Site) : ∫ ω, ζ t ω * ζ (ι y) ω ∂P = d t y := by
    refine (integral_noise_mul ch (ht0 t) (ht0 (ι y)) t.2 y).trans ?_
    rw [hde, hr₀, max_eq_left t.1.2.1]
  have hι (x y : Site) : d (ι x) y = cutKernel ε r (x - y) := by rw [hde, hr₀]
  have hi : IndepFun φ (fun ω t => ζ t ω) P := by
    have h1 : Measurable fun (f : chainLengths ⊤ → Site → ℝ) (t : T) => f ⟨t.1, coarse_mem hr t.1⟩ t.2 :=
      Measurable.of_eval fun t => (measurable_pi_apply t.2).comp (measurable_pi_apply _)
    exact ch.indep.comp measurable_id h1
  have hO (ω : Ω) : fullObs d ζ (φ ω) ω = fun t : T => H t.1 ω t.2 := funext fun t => fullObs_eq ω t
  have hd (t : T) (y : Site) : 0 ≤ d t y := (cutKernel_nonneg hε (ht0 t) _).trans_eq (hde t y).symm
  have hds (t : T) : ∑' y, ENNReal.ofReal (d t y) ≤ ∑' y, ENNReal.ofReal (cutKernel ε r y) := by
    refine le_trans (ENNReal.tsum_le_tsum fun y => ENNReal.ofReal_le_ofReal ((hde t y).trans_le (cutKernel_le hε hr t.1.2.1 _))) (le_of_eq ?_)
    exact (Equiv.subLeft t.2).tsum_eq fun y => ENNReal.ofReal (cutKernel ε r y)
  have hG0 (y : Site) : pairMoment (freeState g (-lam) J 0) y y ≤ twoPoint (freeState g (-lam) J 0) 0 := by rw [Sources.pairMoment_freeState_eq hgb hJ, sub_self]
  have hprob : IsProbabilityMeasure (freeState g (-lam) J 0) := hE.1.1
  have key := map_eq_compProd (d := d) (ι := ι) hm ch.measurable_field hi (κ := κ) fun s I L Ψ hΨ => ?_
  · simp only [hO] at key
    exact key
  · rw [hν]
    obtain ⟨m, hsm⟩ := (FreeState.tendsto_box.eventually_ge_atTop s).exists
    have hmono (n : ℕ) : s ⊆ box (n + m) := hsm.trans (Fintype.piFinset_subset _ _ fun _ => Finset.Icc_subset_Icc (by omega) (by omega))
    have hΨ' : IsTest s I |L| Ψ := ⟨hΨ.nonneg, hΨ.le_one, fun p q => (hΨ.lip p q).trans (mul_le_mul_of_nonneg_right (le_abs_self L) (by positivity))⟩
    have hB (n : ℕ) : IsProbabilityMeasure (boxLaw g (-lam) J (box (n + m)) 0) := (Sources.hasExpMoments_boxLaw hgb.1 (-lam) J _ 0).1
    have hBK (n : ℕ) : IsMarkovKernel (boxKernel g (-lam) J' (box (n + m))) := isMarkovKernel_boxKernel hgb.1 _ _ _
    refine integral_eq_of_limit (P := P) (νs := fun n => boxLaw g (-lam) J (box (n + m)) 0) (κs := fun n => boxKernel g (-lam) J' (box (n + m))) (G := linearSources)
      (K₀ := ENNReal.ofReal (1 + cutKernel ε r 0)) (K₁ := ENNReal.ofReal (1 + twoPoint (freeState g (-lam) J 0) 0)) (q := fun x z => ENNReal.ofReal (pairMoment (freeState g (-lam) J' 0) x z))
      ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top (summable_cutKernel hε hr).tsum_ofReal_ne_top (tsum_pairMoment_ne_top hε hgb hlam hr) (convergesLocally_shift hE.1.2 m) hd hds hm
      (fun t => lintegral_abs_noise_le hε ch hr t.1.2.1 t.2)
      (fun n y => lintegral_abs_le (Sources.hasExpMoments_boxLaw hgb.1 (-lam) J _ 0) (fun y => (Sources.pairMoment_boxLaw_le hgb hJ _ y y).trans (hG0 y)) y)
      (fun y => lintegral_abs_le hE.2.1 hG0 y) (fun n => influence_boxKernel hgb hJ' (hmono n)) (influence_lattice hgb hJ' hE' hκ s) cutTo_mem_linearSources ?_
      (fun C k => ?_) (abs_nonneg L) hΨ' fun n => ?_
    · -- the growth of the observations under the product measure
      have h1 : ∀ᵐ q ∂P.map (fun ω => (φ ω, fullObs d ζ (φ ω) ω)), (fun w => q.2 (ι w)) ∈ linearSources := by
        have hS : MeasurableSet {q : Field × (T → ℝ) | (fun w => q.2 (ι w)) ∈ linearSources} := ((measurable_restrictObs ι).comp measurable_snd) measurableSet_linearSources
        refine (ae_map_iff (ch.measurable_field.prodMk (measurable_obs_comp hm ch.measurable_field)).aemeasurable hS).2 ?_
        filter_upwards [ae_obs_mem hε hgb ch hr] with ω hω
        simp only [hO, ι, hr₀]
        exact hω
      rw [← map_prod_fullObs hm ch.measurable_field hi, hν] at h1
      exact ae_of_ae_map (measurable_fst.prodMk (measurable_fullObs hm)).aemeasurable h1
    · rw [hκ _ (cutTo_mem_linearSources C k)]
      exact convergesLocally_shift (hE' _ (cutTo_mem_linearSources C k)).2 m
    · have h1 := test_eq_boxLaw hgb J hG h0 hm hc hι (box (n + m)) hΨ'
      rwa [hJJ] at h1

end Phi44Eps.Proofs.LatticeChain
