module

public import Phi44.Proofs.S7b.SmoothContCont.ParameterJets
import Phi44.Proofs.S7b.SmoothContCont.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Joint smoothness and derivative growth from the parameter Taylor estimates
for paper lines 1589 and 1597–1599. -/

open Filter
open scoped ContDiff Topology

namespace Phi44.Proofs.SmoothContCont

variable {X I : Type*} [Fintype X] [DecidableEq X] [Fintype I] {S : Set (I → ℝ)}

/-- Extend a function on a parameter neighbourhood by zero. Derivatives
are only read on the open neighbourhood. -/
@[expose] public noncomputable def parameterExtension (u : S → (X → ℝ) → ℝ)
    (p : (I → ℝ) × (X → ℝ)) : ℝ := by
  classical
  exact if h : p.1 ∈ S then u ⟨p.1, h⟩ p.2 else 0

omit [Fintype X] [DecidableEq X] [Fintype I] in
public theorem parameterExtension_apply (u : S → (X → ℝ) → ℝ) (s : S) (z : X → ℝ) :
    parameterExtension u (s.val, z) = u s z := by
  classical
  simp [parameterExtension, s.property]

private noncomputable def jointLinear (a : I → ℝ) (b : X → ℝ) :
    ((I → ℝ) × (X → ℝ)) →L[ℝ] ℝ :=
  (∑ i, a i • ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ _ _))) +
    ∑ x, b x • ((ContinuousLinearMap.proj x).comp (ContinuousLinearMap.snd ℝ _ _))

omit [DecidableEq X] in
private theorem jointLinear_apply (a : I → ℝ) (b : X → ℝ)
    (v : (I → ℝ) × (X → ℝ)) :
    jointLinear a b v = (∑ i, v.1 i * a i) + ∑ x, v.2 x * b x := by
  simp only [jointLinear, add_apply, sum_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, mul_comm]
  rfl

private theorem field_fderiv_apply (f : (X → ℝ) → ℝ) (z w : X → ℝ) :
    fderiv ℝ f z w = ∑ x, w x * sitePartial x f z := by
  nth_rw 1 [pi_eq_sum_univ' w]
  simp only [map_sum, map_smul, smul_eq_mul, sitePartial]

/-- A quadratic Taylor envelope gives the joint derivative, with the
field derivative taken at a fixed parameter. -/
private theorem hasFDerivAt_extension (hS : IsOpen S) {u : S → (X → ℝ) → ℝ}
    (hu : ∀ s, ContDiff ℝ ∞ (u s)) {v : I → S → (X → ℝ) → ℝ}
    (hv : ∀ i s, Continuous (v i s))
    (hR : FieldEnvelope (fun p => parameterDistance p ^ 2) (parameterResidual u v))
    (s : S) (z : X → ℝ) :
    HasFDerivAt (parameterExtension u)
      (jointLinear (fun i => v i s z) (fun x => sitePartial x (u s) z)) (s.val, z) := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  obtain ⟨C, N, hC, hbound⟩ := hR
  let K := C * (1 + (‖z‖ + 1)) ^ N
  have hK : 0 ≤ K := by dsimp [K]; positivity
  intro ε hε
  let δ := ε / (3 * ((Fintype.card I : ℝ) + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ' : (Fintype.card I : ℝ) * δ ≤ ε / 3 := by
    have hne : (3 * ((Fintype.card I : ℝ) + 1)) ≠ 0 := by positivity
    have he : δ * (3 * ((Fintype.card I : ℝ) + 1)) = ε := div_mul_cancel₀ _ hne
    nlinarith only [he, hδ]
  have hnearS : ∀ᶠ p : (I → ℝ) × (X → ℝ) in 𝓝 (s.val, z), p.1 ∈ S :=
    continuous_fst.continuousAt.eventually (hS.mem_nhds s.property)
  have hradius : ∀ᶠ p : (I → ℝ) × (X → ℝ) in 𝓝 (s.val, z), ‖p - (s.val, z)‖ < 1 := by
    simpa only [Metric.mem_ball, dist_eq_norm] using
      (show ∀ᶠ q : (I → ℝ) × (X → ℝ) in 𝓝 (s.val, z), dist q (s.val, z) < 1 from
        Metric.ball_mem_nhds _ zero_lt_one)
  have hSmall : ∀ᶠ p : (I → ℝ) × (X → ℝ) in 𝓝 (s.val, z),
      ‖p - (s.val, z)‖ < ε / (3 * (K + 1)) := by
    simpa only [Metric.mem_ball, dist_eq_norm] using
      (show ∀ᶠ q : (I → ℝ) × (X → ℝ) in 𝓝 (s.val, z),
          dist q (s.val, z) < ε / (3 * (K + 1)) from Metric.ball_mem_nhds _ (by positivity))
  have hval (i : I) : ∀ᶠ p : (I → ℝ) × (X → ℝ) in 𝓝 (s.val, z),
      ‖v i s p.2 - v i s z‖ < δ := by
    have h := ((hv i s).comp continuous_snd).continuousAt
      (x := (s.val, z))
    exact (Metric.tendsto_nhds.mp h δ hδ).mono fun p hp => by simpa [dist_eq_norm] using hp
  have hfield := (((hu s).differentiable (by simp) z).hasFDerivAt.isLittleO.def
      (show 0 < ε / 3 by positivity))
  have hfield' := (continuous_snd.continuousAt (x := (s.val, z))).eventually hfield
  filter_upwards [hnearS, hradius, hSmall, Filter.eventually_all.mpr hval, hfield']
    with p hp hr hsmall hvp hfp
  let t : S := ⟨p.1, hp⟩
  let d := ‖p - (s.val, z)‖
  have hd : 0 ≤ d := norm_nonneg _
  have hsnd : ‖p.2 - z‖ ≤ d := norm_snd_le (p - (s.val, z))
  have hfst : ‖p.1 - s.val‖ ≤ d := norm_fst_le (p - (s.val, z))
  have hz' : ‖p.2‖ ≤ ‖z‖ + 1 :=
    (norm_le_norm_sub_add p.2 z).trans (by linarith only [hsnd, hr])
  have hres : ‖parameterResidual u v (s, t) p.2‖ ≤ (ε / 3) * d := by
    have hcoef : K * d ≤ ε / 3 := by
      have hh := (lt_div_iff₀ (show 0 < 3 * (K + 1) by positivity)).mp hsmall
      nlinarith only [hh, hd]
    have hb := hbound (s, t) p.2
    have hbase : (1 + ‖p.2‖) ^ N ≤ (1 + (‖z‖ + 1)) ^ N :=
      pow_le_pow_left₀ (by positivity) (add_le_add (le_refl (1 : ℝ)) hz') N
    have hcomp : parameterDistance (s, t) ^ 2 ≤ d ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hfst 2
    calc
      _ ≤ C * parameterDistance (s, t) ^ 2 * (1 + ‖p.2‖) ^ N := hb
      _ ≤ C * d ^ 2 * (1 + (‖z‖ + 1)) ^ N :=
        mul_le_mul (mul_le_mul_of_nonneg_left hcomp hC) hbase (by positivity) (by positivity)
      _ = (K * d) * d := by dsimp only [K]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hcoef hd
  have hpar : ‖∑ i, (p.1 i - s.val i) * (v i s p.2 - v i s z)‖ ≤ (ε / 3) * d := by
    refine (norm_sum_le _ _).trans ?_
    have hterm (i : I) : ‖(p.1 i - s.val i) * (v i s p.2 - v i s z)‖ ≤ d * δ := by
      rw [norm_mul]
      exact mul_le_mul ((norm_le_pi_norm (p.1 - s.val) i).trans hfst) (hvp i).le (norm_nonneg _) hd
    refine (Finset.sum_le_sum (fun i _ => hterm i)).trans ?_
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [show (Fintype.card I : ℝ) * (d * δ) = (Fintype.card I * δ) * d by ring]
    exact mul_le_mul_of_nonneg_right hδ' hd
  have hφ : ‖u s p.2 - u s z - fderiv ℝ (u s) z (p.2 - z)‖ ≤ (ε / 3) * d :=
    hfp.trans (mul_le_mul_of_nonneg_left hsnd (by positivity))
  have he : parameterExtension u p - parameterExtension u (s.val, z) -
        jointLinear (fun i => v i s z) (fun x => sitePartial x (u s) z) (p - (s.val, z)) =
      (parameterResidual u v (s, t) p.2 +
        (∑ i, (p.1 i - s.val i) * (v i s p.2 - v i s z))) +
        (u s p.2 - u s z - fderiv ℝ (u s) z (p.2 - z)) := by
    have hp' : parameterExtension u p = u t p.2 := parameterExtension_apply u t p.2
    rw [hp', parameterExtension_apply, jointLinear_apply, field_fderiv_apply]
    simp only [parameterResidual, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, t, mul_sub,
      Finset.sum_sub_distrib]
    ring
  rw [he]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hres hpar)) hφ) |>.trans ?_
  ring_nf
  rfl

/-- A parameter jet one order higher than requested yields joint smoothness
on the open parameter set. -/
public theorem ParameterJet.contDiffOn_extension (hS : IsOpen S) {n : ℕ}
    {u : S → (X → ℝ) → ℝ} (hu : ParameterJet u (n + 1)) :
    ContDiffOn ℝ n (parameterExtension u) (S ×ˢ Set.univ) := by
  have hs := hS.prod (isOpen_univ (X := X → ℝ))
  have hder {u : S → (X → ℝ) → ℝ} {n : ℕ} (uReg : ParameterJet u (n + 1)) :
      ∃ v : I → S → (X → ℝ) → ℝ, (∀ i, ParameterJet (v i) n) ∧ ∀ s z,
        HasFDerivAt (parameterExtension u)
          (jointLinear (fun i => v i s z) (fun x => sitePartial x (u s) z)) (s.val, z) := by
    obtain ⟨v, hv, hR⟩ := uReg.2.2
    exact ⟨v, hv, hasFDerivAt_extension hS uReg.field.smooth
      (fun i s => ((hv i).field.smooth s).continuous) hR.value⟩
  induction n generalizing u with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_zero]
    obtain ⟨v, _, h⟩ := hder hu
    exact fun p hp => (h ⟨p.1, hp.1⟩ p.2).continuousAt.continuousWithinAt
  | succ n ih =>
    obtain ⟨v, hv, h⟩ := hder hu
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen hs]
    refine ⟨fun p hp => (h ⟨p.1, hp.1⟩ p.2).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    let L (p : (I → ℝ) × (X → ℝ)) :=
      jointLinear (fun i => parameterExtension (v i) p)
        (fun x => parameterExtension (fun s => sitePartial x (u s)) p)
    have hL : ContDiffOn ℝ n L (S ×ˢ Set.univ) := by
      exact (ContDiffOn.sum fun i _ => (ih (hv i)).smul contDiffOn_const).add
        (ContDiffOn.sum fun x _ => (ih (hu.lower.fieldPartial x)).smul contDiffOn_const)
    apply hL.congr
    rintro ⟨s, z⟩ hp
    let s' : S := ⟨s, hp.1⟩
    change fderiv ℝ (parameterExtension u) (s'.val, z) = L (s'.val, z)
    rw [(h s' z).fderiv]
    simp only [L, parameterExtension_apply]

/-- The locally uniform polynomial derivative bounds imply the exponential
bound required for the transfer matrix. -/
public theorem ParameterJet.extension_fderiv_bound (hS : IsOpen S)
    {u : S → (X → ℝ) → ℝ} (hu : ParameterJet u 1) :
    ∃ K a : ℝ, ∀ s : S, ∀ z, ‖fderiv ℝ (parameterExtension u) (s.val, z)‖ ≤
      K * Real.exp (a * ‖z‖) := by
  obtain ⟨v, hv, hR⟩ := hu.2.2
  obtain ⟨C, N, hC, hC'⟩ := FieldEnvelope.uniform (fun _ : S => zero_le_one)
    (fun i => (hv i).field.value)
  obtain ⟨D, M, hD, hD'⟩ := FieldEnvelope.uniform (fun _ : S => zero_le_one)
    (fun x => (hu.field.fieldPartial x).value)
  let A := C * ((N.factorial : ℝ) * Real.exp 1)
  let B := D * ((M.factorial : ℝ) * Real.exp 1)
  refine ⟨Fintype.card I * A + Fintype.card X * B, 1, fun s z => ?_⟩
  rw [(hasFDerivAt_extension hS hu.field.smooth (fun i s => ((hv i).field.smooth s).continuous)
    hR.value s z).fderiv, one_mul]
  have h₁ (i : I) : ‖v i s z‖ ≤ A * Real.exp ‖z‖ := by
    rw [show A = C * ((N.factorial : ℝ) * Real.exp 1) from rfl, mul_assoc]
    exact (by simpa only [mul_one] using hC' s z i :
      ‖v i s z‖ ≤ C * (1 + ‖z‖) ^ N).trans
      (mul_le_mul_of_nonneg_left (polynomial_exp_bound N _ (norm_nonneg _)) hC)
  have h₂ (x : X) : ‖sitePartial x (u s) z‖ ≤ B * Real.exp ‖z‖ := by
    rw [show B = D * ((M.factorial : ℝ) * Real.exp 1) from rfl, mul_assoc]
    exact (by simpa only [mul_one] using hD' s z x :
      ‖sitePartial x (u s) z‖ ≤ D * (1 + ‖z‖) ^ M).trans
      (mul_le_mul_of_nonneg_left (polynomial_exp_bound M _ (norm_nonneg _)) hD)
  apply ContinuousLinearMap.opNorm_le_bound _ (by dsimp [A, B]; positivity)
  intro w
  rw [jointLinear_apply]
  refine (norm_add_le _ _).trans (add_le_add (norm_sum_le _ _) (norm_sum_le _ _)) |>.trans ?_
  have hi (i : I) : ‖w.1 i * v i s z‖ ≤ ‖w‖ * (A * Real.exp ‖z‖) := by
    rw [norm_mul]
    exact mul_le_mul ((norm_le_pi_norm _ _).trans (norm_fst_le _)) (h₁ i) (norm_nonneg _) (norm_nonneg _)
  have hx (x : X) : ‖w.2 x * sitePartial x (u s) z‖ ≤ ‖w‖ * (B * Real.exp ‖z‖) := by
    rw [norm_mul]
    exact mul_le_mul ((norm_le_pi_norm _ _).trans (norm_snd_le _)) (h₂ x) (norm_nonneg _) (norm_nonneg _)
  refine (add_le_add (Finset.sum_le_sum fun i _ => hi i) (Finset.sum_le_sum fun x _ => hx x)).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

end Phi44.Proofs.SmoothContCont
