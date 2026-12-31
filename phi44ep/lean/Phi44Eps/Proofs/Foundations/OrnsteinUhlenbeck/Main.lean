module

public import Phi44Eps.Statements.Foundations.FndB.Stationary
import Phi44Eps.Proofs.Foundations.OrnsteinUhlenbeck.QuadraticLaw
import Phi44Eps.Proofs.Foundations.OrnsteinUhlenbeck.SpanLimit
import Phi44Eps.Proofs.Foundations.OrnsteinUhlenbeck.Variation
import Phi44Eps.Proofs.Foundations.Reversible.Wiener.Basic
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence

/-!
# The process of Ornstein and Uhlenbeck

Proof of `OrnsteinUhlenbeck.Stmt` (background for paper `paper/phi44eps.tex`, e.upper.eta, line 8353, and lines 8403, 8452). With `S = Bᵀ B A`, the variation of constants gives, for `s ≤ t`,
`k_t = a + e^{-(t-s)S} (k_s - a) + N`,
where `N` is almost surely a limit of linear functions of the noise after the time `s`. So `N` is centred Gaussian and independent of `k_s`, whose law `e^{-U}` is Gaussian with the mean `a` and the
covariance `A⁻¹`. For finitely many times take for `s` a time before all of them: this gives the joint law. The covariance of `k_t` and `k_s` is that of `e^{-(t-s)S} k_s` and `k_s`.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Matrix Topology

namespace Phi44Eps.Proofs

namespace OrnsteinUhlenbeck

variable {X Ω : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace Ω] {P : Measure Ω}

/-- The increments of the noise after the time `s`. -/
private def incr (W : X → ℝ → Ω → ℝ) (s : ℝ) (p : X × ℝ≥0) (ω : Ω) : ℝ := W p.1 (s + p.2) ω - W p.1 s ω

/-- The forcing `√2 Bᵀ (W_u - W_s)`, for `u ≥ s`. -/
private noncomputable def forcing (B : Matrix X X ℝ) (W : X → ℝ → Ω → ℝ) (s u : ℝ) (ω : Ω) : X → ℝ :=
  √2 • (Bᵀ *ᵥ fun y => incr W s (y, (u - s).toNNReal) ω)

omit [DecidableEq X] [MeasurableSpace Ω] in
private theorem mulVec_mem_span {T : Type*} {G : T → Ω → ℝ} (M : Matrix X X ℝ) {v : Ω → X → ℝ} (hv : ∀ z, (fun ω => v ω z) ∈ Submodule.span ℝ (range G)) (x : X) :
    (fun ω => (M *ᵥ v ω) x) ∈ Submodule.span ℝ (range G) := by
  have e : (fun ω => (M *ᵥ v ω) x) = ∑ z, M x z • fun ω => v ω z := by
    funext ω
    rw [Finset.sum_apply]
    rfl
  rw [e]
  exact Submodule.sum_mem _ fun z _ => Submodule.smul_mem _ _ (hv z)

omit [DecidableEq X] [MeasurableSpace Ω] in
private theorem forcing_mem_span (B : Matrix X X ℝ) (W : X → ℝ → Ω → ℝ) (s u : ℝ) (x : X) :
    (fun ω => forcing B W s u ω x) ∈ Submodule.span ℝ (range (incr W s)) :=
  Submodule.smul_mem _ (√2) (mulVec_mem_span Bᵀ (fun z => Submodule.subset_span ⟨(z, (u - s).toNNReal), rfl⟩) x)

/-- **Variation of constants** for the solution `k`: the noise after the time `s` enters through a limit of linear functions. -/
private theorem decomposition {B A : Matrix X X ℝ} {U : (X → ℝ) → ℝ} {a : X → ℝ} (hU : ∀ k, spinGradient U k = A *ᵥ (k - a)) {W : X → ℝ → Ω → ℝ} {k : ℝ → Ω → X → ℝ}
    (hW : IsTwoSidedNoise W P) (hk : IsTwoSidedDiffusion B U W k P) {s t : ℝ} (hst : s ≤ t) (x : X) :
    ∃ N : Ω → ℝ, IsSpanLimit P (incr W s) N ∧
      ∀ᵐ ω ∂P, k t ω x = a x + (NormedSpace.exp (-(t - s) • (Bᵀ * B * A)) *ᵥ (k s ω - a)) x + N ω := by
  set S : Matrix X X ℝ := Bᵀ * B * A with hS
  let F (u : ℝ) (ω : Ω) : ℝ := (NormedSpace.exp (-(t - u) • S) *ᵥ (S *ᵥ forcing B W s u ω)) x
  have hdrift (v : X → ℝ) : diffusionDrift B U v = -(S *ᵥ (v - a)) := by
    rw [diffusionDrift, hU, Matrix.mulVec_mulVec]
  refine ⟨fun ω => forcing B W s t ω x + -1 * ∫ u in s..t, F u ω, ?_, ?_⟩
  · refine (IsSpanLimit.of_mem (forcing_mem_span B W s t x)).add (IsSpanLimit.const_mul (IsSpanLimit.integral hst (fun u => ?_) ?_) _)
    · exact mulVec_mem_span _ (fun z => mulVec_mem_span _ (fun z' => forcing_mem_span B W s u z') z) x
    · filter_upwards [ae_all_iff.2 fun y => ((hW s).brownian y).cont] with ω hω
      have h0 : Continuous fun u : ℝ => fun y => incr W s (y, (u - s).toNNReal) ω :=
        continuous_pi fun y => (hω y).comp (continuous_real_toNNReal.comp (continuous_id.sub continuous_const))
      have h1 : Continuous fun u => forcing B W s u ω := (Continuous.matrix_mulVec continuous_const h0).const_smul (√2)
      exact ((continuous_apply x).comp (Continuous.matrix_mulVec (continuous_matrix fun i j => continuous_exp_entry S t i j) (Continuous.matrix_mulVec continuous_const h1))).continuousOn
  · filter_upwards [hk] with ω hω
    obtain ⟨hc, heq⟩ := hω
    let y (r : ℝ) : X → ℝ := k r ω - a
    let g (r : ℝ) (x : X) : ℝ := y r x - y s x + ∫ u in s..r, (S *ᵥ y u) x
    have hg (r : ℝ) (hr : s ≤ r) : g r = forcing B W s r ω := by
      funext z
      have h := heq s r hr z
      simp only [hdrift, Pi.neg_apply, intervalIntegral.integral_neg] at h
      have e : forcing B W s r ω z = √2 * (Bᵀ *ᵥ fun y => W y r ω - W y s ω) z := by
        simp only [forcing, incr, Real.coe_toNNReal _ (sub_nonneg.2 hr), add_sub_cancel, Pi.smul_apply, smul_eq_mul]
      simp only [g, y, Pi.sub_apply, e]
      linarith
    have h := variation_of_constants S (y := y) (g := g) (hc.sub continuous_const) s t (fun _ _ => rfl) x
    have hi : ∫ u in s..t, (NormedSpace.exp (-(t - u) • S) *ᵥ (S *ᵥ g u)) x = ∫ u in s..t, F u ω := by
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [uIcc_of_le hst] at hu
      simp only [hg u hu.1, F]
    rw [hi, hg t hst] at h
    simp only [y, Pi.sub_apply] at h
    linarith

end OrnsteinUhlenbeck

open Phi44Eps.Proofs.OrnsteinUhlenbeck in
/-- **The process of Ornstein and Uhlenbeck**: a stationary solution for a quadratic energy is a Gaussian process with the mean `a` and the covariance `e^{-(t-s)DA} A⁻¹`. -/
public theorem ornsteinUhlenbeck : Phi44Eps.OrnsteinUhlenbeck.Stmt := by
  intro X _ _ B A a c _ hA U hP Ω _ P _ W k hW hk hlaw hind
  obtain ⟨hgauss, hmean, hcov⟩ := gibbsMeasure_quadratic hA a c hP
  have hU : ∀ k, spinGradient U k = A *ᵥ (k - a) := spinGradient_quadratic hA a c
  have hks (s : ℝ) : HasGaussianLaw (k s) P := by
    have : IsGaussian (gibbsMeasure U) := hgauss
    exact (hlaw s).hasGaussianLaw
  have hG (s : ℝ) : IsGaussianProcess (incr W s) P := Reversible.Wiener.isGaussianProcess_of_brownian (hW s).brownian (hW s).indep
  have hG0 (s : ℝ) (p : X × ℝ≥0) : ∫ ω, incr W s p ω ∂P = 0 := ((hW s).brownian p.1).integral_eval p.2
  -- the field at the time `s` is independent of functions of the later noise
  have hindep (s : ℝ) {ι : Type} [Fintype ι] {N : ι → Ω → ℝ} (hN : ∀ i, IsSpanLimit P (incr W s) (N i)) : IndepFun (k s) (fun ω i => N i ω) P := by
    choose φ hφ hφN using fun i => (hN i).exists_measurable
    let s' : Iic s := ⟨s, mem_Iic.2 le_rfl⟩
    have hev : Measurable fun f : Iic s → X → ℝ => f s' := measurable_pi_apply s'
    have h := (hind s).comp (ψ := fun g i => φ i g) hev (measurable_pi_iff.2 hφ)
    refine h.congr EventuallyEq.rfl ?_
    filter_upwards [ae_all_iff.2 hφN] with ω hω
    funext i
    exact (hω i).symm
  refine ⟨⟨fun I => ?_⟩, fun t x => ?_, fun s t hst x y => ?_⟩
  · -- the joint law: start from a time before all times of `I`
    obtain ⟨s, hs⟩ := (I.image Prod.fst).bddBelow
    have hsI (p : I) : s ≤ p.1.1 := hs (by exact_mod_cast Finset.mem_image_of_mem Prod.fst p.2)
    choose N hN hkN using fun p : I => decomposition hU hW hk (hsI p) p.1.2
    have hpair := (hindep s hN).hasGaussianLaw (hks s) (hasGaussianLaw_of_isSpanLimit (hG s) (hG0 s) hN)
    let E (p : I) : Matrix X X ℝ := NormedSpace.exp (-(p.1.1 - s) • (Bᵀ * B * A))
    let L : (X → ℝ) × (I → ℝ) →L[ℝ] I → ℝ := LinearMap.toContinuousLinearMap
      { toFun := fun q p => (E p *ᵥ q.1) p.1.2 + q.2 p
        map_add' := fun q q' => by
          funext p
          simp only [Prod.fst_add, Prod.snd_add, Matrix.mulVec_add, Pi.add_apply]
          ring
        map_smul' := fun r q => by
          funext p
          simp only [Prod.smul_fst, Prod.smul_snd, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
          ring }
    let b : I → ℝ := fun p => a p.1.2 - (E p *ᵥ a) p.1.2
    have hL := hpair.map_fun L
    have hLb : HasGaussianLaw (fun ω => L (k s ω, fun i => N i ω) + b) P := by
      refine ⟨hL.aemeasurable.add_const b, ?_⟩
      have := hL.isGaussian_map
      have e := AEMeasurable.map_map_of_aemeasurable (g := fun v : I → ℝ => v + b) (by fun_prop) hL.aemeasurable
      rw [Function.comp_def] at e
      rw [← e]
      infer_instance
    refine hLb.congr ?_
    filter_upwards [ae_all_iff.2 hkN] with ω hω
    funext p
    have e : L (k s ω, fun i => N i ω) p = (E p *ᵥ k s ω) p.1.2 + N p ω := rfl
    change _ = k p.1.1 ω p.1.2
    rw [Pi.add_apply, e, hω p, Matrix.mulVec_sub, Pi.sub_apply]
    simp only [b, E]
    ring
  · rw [← hmean x]
    exact (hlaw t).integral_comp (f := fun v : X → ℝ => v x) (measurable_pi_apply x).aestronglyMeasurable
  · obtain ⟨N, hN, hkN⟩ := decomposition hU hW hk hst x
    set E : Matrix X X ℝ := NormedSpace.exp (-(t - s) • (Bᵀ * B * A)) with hE
    have mk (z : X) : MemLp (fun ω => k s ω z) 2 P := ((hks s).eval z).memLp_two
    have mN : MemLp N 2 P := ((hasGaussianLaw_of_isSpanLimit (hG s) (hG0 s) (ι := Unit) fun _ => hN).eval ()).memLp_two
    have hNk : cov[N, fun ω => k s ω y; P] = 0 :=
      (((hindep s (ι := Unit) fun _ => hN).comp (φ := fun v : X → ℝ => v y) (ψ := fun g : Unit → ℝ => g ()) (measurable_pi_apply y) (measurable_pi_apply ())).symm).covariance_eq_zero mN (mk y)
    have hkk (z : X) : cov[fun ω => k s ω z, fun ω => k s ω y; P] = A⁻¹ z y := by
      rw [← hcov z y]
      exact (hlaw s).covariance_fun_comp (measurable_pi_apply z).aemeasurable (measurable_pi_apply y).aemeasurable
    have hsum : (fun ω => k t ω x) =ᵐ[P] fun ω => (a x - (E *ᵥ a) x) + ((∑ z, E x z * k s ω z) + N ω) := by
      filter_upwards [hkN] with ω hω
      rw [hω, Matrix.mulVec_sub, Pi.sub_apply, show ∑ z, E x z * k s ω z = (E *ᵥ k s ω) x from rfl]
      ring
    have mE (z : X) : MemLp (fun ω => E x z * k s ω z) 2 P := (mk z).const_mul _
    have mS : MemLp (fun ω => ∑ z, E x z * k s ω z) 2 P := memLp_finsetSum _ fun z _ => mE z
    have hcongr : cov[fun ω => k t ω x, fun ω => k s ω y; P] = cov[fun ω => (a x - (E *ᵥ a) x) + ((∑ z, E x z * k s ω z) + N ω), fun ω => k s ω y; P] := by
      rw [covariance, covariance, integral_congr_ae hsum]
      refine integral_congr_ae ?_
      filter_upwards [hsum] with ω hω
      rw [hω]
    have hi : Integrable (fun ω => (∑ z, E x z * k s ω z) + N ω) P := (mS.add mN).integrable one_le_two
    have hadd : cov[fun ω => (∑ z, E x z * k s ω z) + N ω, fun ω => k s ω y; P] = cov[fun ω => ∑ z, E x z * k s ω z, fun ω => k s ω y; P] + cov[N, fun ω => k s ω y; P] :=
      covariance_add_left mS mN (mk y)
    rw [hcongr, covariance_const_add_left hi, hadd, hNk, add_zero,
      covariance_fun_sum_left mE (mk y), Matrix.mul_apply]
    exact Finset.sum_congr rfl fun z _ => by rw [covariance_const_mul_left, hkk z]

end Phi44Eps.Proofs
