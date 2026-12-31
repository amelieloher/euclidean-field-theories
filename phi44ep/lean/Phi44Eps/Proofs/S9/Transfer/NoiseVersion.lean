module

public import Phi44Eps.Statements.S9.BackwardPath
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# A version of the noise of the backward path

The noise `M` of e.src.path has regular samples almost surely. There is a noise `M'` that agrees with it for all lengths and points, almost surely, such that every sample is regular and vanishes at the length `b`, every value is a random variable, and one
random variable with all moments dominates it (`exists_version`).
-/

public section

open MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.Transfer

/-- What the construction of the path uses of the version `M'` of the noise. -/
structure IsVersion {X : Type} (B : BackwardSystem X) (a b : ℝ) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (M M' : Ω → ℝ → X → ℝ) (A : Ω → ℝ) : Prop where
  ae_eq : ∀ᵐ ω ∂P, ∀ r ∈ Icc a b, ∀ x, M' ω r x = M ω r x
  tame : ∀ ω, B.IsTame a b (M' ω)
  zero : ∀ ω x, M' ω b x = 0
  measurable : ∀ r ∈ Icc a b, ∀ x, Measurable fun ω => M' ω r x
  measurable_amplitude : Measurable A
  one_le : ∀ ω, 1 ≤ A ω
  moments : ∀ p : ℕ, Integrable (fun ω => A ω ^ p) P
  bound : ∀ ω, ∀ r ∈ Icc a b, ∀ x, |M' ω r x| ≤ A ω * (1 + ‖B.pos x‖)

private theorem exists_dense {S : Set (ℝ × Space)} : ∃ s : Set (ℝ × Space), s.Countable ∧ s ⊆ S ∧ ∀ p ∈ S, ∃ d : ℕ → ℝ × Space, (∀ n, d n ∈ s) ∧ Tendsto d atTop (𝓝 p) := by
  obtain ⟨t, ht, htd⟩ := TopologicalSpace.exists_countable_dense S
  refine ⟨Subtype.val '' t, ht.image _, ?_, fun p hp => ?_⟩
  · rintro _ ⟨y, -, rfl⟩
    exact y.2
  · obtain ⟨d, hd, hlim⟩ := mem_closure_iff_seq_limit.1 (htd ⟨p, hp⟩)
    exact ⟨fun n => (d n).1, fun n => mem_image_of_mem _ (hd n), (continuous_subtype_val.tendsto _).comp hlim⟩

private theorem isTame_zero {X : Type} (B : BackwardSystem X) (a b : ℝ) : B.IsTame a b fun _ _ => 0 := by
  have h (k : ℕ) (i : Fin k → Fin 3) (z : Space) : coordDeriv i (fun _ : Space => (0 : ℝ)) z = 0 := by
    rw [coordDeriv, show (fun _ : Space => (0 : ℝ)) = 0 from rfl, iteratedFDeriv_zero]
    rfl
  refine ⟨fun _ _ => 0, fun r _ => ⟨contDiff_const, fun x => rfl⟩, fun k _ i => ?_, 0, fun r _ k _ i z => ?_⟩
  · simp only [h]
    exact continuousOn_const
  · rw [h, abs_zero, zero_mul]

theorem exists_version {X : Type} [Nonempty X] {B : BackwardSystem X} {a b : ℝ} (hab : a ≤ b) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {M : Ω → ℝ → X → ℝ} (hM : B.IsNoise a b M P) {T : Ω → ℝ≥0∞} (hT : Measurable T)
    {C : ℕ → ℝ} (hTp : ∀ p, 4 ≤ p → ∫⁻ ω, T ω ^ p ∂P ≤ ENNReal.ofReal (C p)) {D : ℝ} (hD : 0 ≤ D) (hb : ∀ᵐ ω ∂P, ∀ r ∈ Icc a b, ∀ x, ENNReal.ofReal |M ω r x| ≤ T ω * ENNReal.ofReal (D * (1 + ‖B.pos x‖))) :
    ∃ (M' : Ω → ℝ → X → ℝ) (A : Ω → ℝ), IsVersion B a b P M M' A := by
  classical
  have hbb : b ∈ Icc a b := ⟨hab, le_rfl⟩
  have hae (r : ℝ) (hr : r ∈ Icc a b) (x : X) : AEMeasurable (fun ω => M ω r x) P := (hM.gaussian.gaussian.hasGaussianLaw_eval (⟨r, hr⟩, x)).aemeasurable
  -- the value at `b`
  have hzero (x : X) : ∀ᵐ ω ∂P, M ω b x = 0 := by
    have hG := hM.gaussian.gaussian.hasGaussianLaw_eval (⟨b, hbb⟩, x)
    have hm : MemLp (fun ω => M ω b x) 2 P := hG.memLp_two
    have hv := hM.gaussian.covariance b hbb b hbb x x
    simp only [max_self, intervalIntegral.integral_same] at hv
    rw [covariance_self (hae b hbb x)] at hv
    have h1 : evariance (fun ω => M ω b x) P = 0 := by rw [← hm.ofReal_variance_eq, hv, ENNReal.ofReal_zero]
    have h2 := (evariance_eq_zero_iff (hae b hbb x)).1 h1
    rw [hM.gaussian.mean_zero b hbb x] at h2
    exact h2
  -- countable dense sets
  obtain ⟨s, hs, hsS, hsd⟩ := exists_dense (S := {p | p.1 ∈ Icc a b ∧ p.2 ∈ range B.pos})
  obtain ⟨s', hs', hsS', hsd'⟩ := exists_dense (S := {p | p.1 = b ∧ p.2 ∈ range B.pos})
  let x' : ℝ × Space → X := fun p => if h : p.2 ∈ range B.pos then h.choose else Classical.arbitrary X
  have hx' {p : ℝ × Space} (h : p.2 ∈ range B.pos) : B.pos (x' p) = p.2 := by simp only [x', h, dite_true]; exact h.choose_spec
  let mk : ℝ × Space → Ω → ℝ := fun p => if h : p.1 ∈ Icc a b then (hae p.1 h (x' p)).mk else 0
  have hmk (p : ℝ × Space) : Measurable (mk p) := by
    simp only [mk]
    split_ifs with h
    · exact (hae p.1 h (x' p)).measurable_mk
    · exact measurable_zero
  have hfin : ∀ᵐ ω ∂P, T ω < ⊤ := by
    have h1 := ae_lt_top (hT.pow_const 4) (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hTp 4 le_rfl))
    exact h1.mono fun ω h => lt_top_iff_ne_top.2 fun e => by simp [e] at h
  have h1 : ∀ᵐ ω ∂P, ∀ p ∈ s, M ω p.1 (x' p) = mk p ω := (ae_ball_iff hs).2 fun p hp => by
    have h := (hsS hp).1
    simp only [mk, h, dite_true]
    exact (hae p.1 h (x' p)).ae_eq_mk
  have h2 : ∀ᵐ ω ∂P, ∀ p ∈ s', M ω b (x' p) = 0 := (ae_ball_iff hs').2 fun p _ => hzero _
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (hM.tame.and (h1.and (h2.and (hb.and hfin))))
  have hgood {ω : Ω} (hω : ω ∉ N) : B.IsTame a b (M ω) ∧ (∀ p ∈ s, M ω p.1 (x' p) = mk p ω) ∧ (∀ p ∈ s', M ω b (x' p) = 0) ∧ (∀ r ∈ Icc a b, ∀ x, ENNReal.ofReal |M ω r x| ≤ T ω * ENNReal.ofReal (D * (1 + ‖B.pos x‖))) ∧ T ω < ⊤ := by
    by_contra h
    exact hω (hN h)
  -- limits along the dense sets
  have hlim {ω : Ω} (hω : ω ∉ N) {r : ℝ} (hr : r ∈ Icc a b) (x : X) {d : ℕ → ℝ × Space} (hd : ∀ n, (d n).1 ∈ Icc a b ∧ (d n).2 ∈ range B.pos) (hdl : Tendsto d atTop (𝓝 (r, B.pos x))) : Tendsto (fun n => M ω (d n).1 (x' (d n))) atTop (𝓝 (M ω r x)) := by
    obtain ⟨m, hm1, hm2, -⟩ := (hgood hω).1
    have hc : ContinuousOn (fun p : ℝ × Space => m p.1 p.2) (Icc a b ×ˢ univ) := by
      refine (hm2 0 (by norm_num) Fin.elim0).congr fun p _ => ?_
      simp [coordDeriv]
    have h3 := (hc (r, B.pos x) ⟨hr, mem_univ _⟩).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hdl, .of_forall fun n => ⟨(hd n).1, mem_univ _⟩⟩)
    rw [(hm1 r hr).2 x]
    refine h3.congr fun n => ?_
    rw [Function.comp_apply, (hm1 _ (hd n).1).2, hx' (hd n).2]
  have hN' : ∀ᵐ ω ∂P, ω ∉ N := measure_eq_zero_iff_ae_notMem.1 hN0
  refine ⟨fun ω r x => if ω ∈ N then 0 else M ω r x, fun ω => if ω ∈ N then 1 else 1 + D * (T ω).toReal, ?_, fun ω => ?_, fun ω x => ?_, fun r hr x => ?_, ?_, fun ω => ?_, ?_, fun ω r hr x => ?_⟩
  · filter_upwards [hN'] with ω hω r _ x
    simp only [hω, ite_false]
  · by_cases hω : ω ∈ N
    · simp only [hω, ite_true]
      exact isTame_zero B a b
    · simp only [hω, ite_false]
      exact (hgood hω).1
  · by_cases hω : ω ∈ N
    · simp only [hω, ite_true]
    · simp only [hω, ite_false]
      obtain ⟨d, hd, hdl⟩ := hsd' (b, B.pos x) ⟨rfl, mem_range_self x⟩
      have h3 := hlim hω hbb x (fun n => ⟨by rw [(hsS' (hd n)).1]; exact hbb, (hsS' (hd n)).2⟩) hdl
      refine tendsto_nhds_unique h3 (tendsto_const_nhds.congr fun n => ?_)
      rw [(hsS' (hd n)).1]
      exact ((hgood hω).2.2.1 _ (hd n)).symm
  · obtain ⟨d, hd, hdl⟩ := hsd (r, B.pos x) ⟨hr, mem_range_self x⟩
    refine measurable_of_tendsto_metrizable (f := fun n ω => if ω ∈ N then 0 else mk (d n) ω) (fun n => Measurable.ite hNm measurable_const (hmk _)) (tendsto_pi_nhds.2 fun ω => ?_)
    by_cases hω : ω ∈ N
    · simp only [hω, ite_true]
      exact tendsto_const_nhds
    · simp only [hω, ite_false]
      exact (hlim hω hr x (fun n => hsS (hd n)) hdl).congr fun n => (hgood hω).2.1 _ (hd n)
  · exact Measurable.ite hNm measurable_const ((hT.ennreal_toReal.const_mul D).const_add 1)
  · split_ifs
    · exact le_rfl
    · exact le_add_of_nonneg_right (by positivity)
  · intro p
    have hA0 (ω : Ω) : 1 ≤ 1 + D * (T ω).toReal := le_add_of_nonneg_right (by positivity)
    have hTi : Integrable (fun ω => (T ω).toReal ^ (p + 4)) P := by
      have h4 := integrable_toReal_of_lintegral_ne_top (hT.pow_const (p + 4)).aemeasurable (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hTp (p + 4) (by omega)))
      simpa only [ENNReal.toReal_pow] using h4
    refine Integrable.mono' (g := fun ω => 2 ^ (p + 4 - 1) * (1 + D ^ (p + 4) * (T ω).toReal ^ (p + 4))) (((integrable_const _).add (hTi.const_mul _)).const_mul _)
      ((Measurable.ite hNm measurable_const ((hT.ennreal_toReal.const_mul D).const_add 1)).pow_const p).aestronglyMeasurable ?_
    filter_upwards [hN'] with ω hω
    simp only [hω, ite_false]
    have h5 := hA0 ω
    rw [Real.norm_of_nonneg (by positivity)]
    refine (pow_le_pow_right₀ h5 (by omega : p ≤ p + 4)).trans ((add_pow_le zero_le_one (by positivity) (p + 4)).trans_eq ?_)
    rw [one_pow, mul_pow]
  · by_cases hω : ω ∈ N
    · simp only [hω, ite_true, abs_zero]
      positivity
    · simp only [hω, ite_false]
      have h3 := (hgood hω).2.2.2.1 r hr x
      rw [← ENNReal.ofReal_toReal (hgood hω).2.2.2.2.ne, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h3
      have h4 : 0 ≤ 1 + ‖B.pos x‖ := by positivity
      nlinarith

end Phi44Eps.Proofs.Transfer
