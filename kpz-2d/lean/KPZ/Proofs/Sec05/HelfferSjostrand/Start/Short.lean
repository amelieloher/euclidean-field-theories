module

public import KPZ.Defs.Flow
import KPZ.Proofs.Sec05.HelfferSjostrand.Start.PathJets
import KPZ.Proofs.Sec05.HelfferSjostrand.Start.Log
import KPZ.Proofs.Closed.FoundationsFlowBasic
import KPZ.Proofs.Foundations.Flow.KernelBound.Envelope
import KPZ.Proofs.Foundations.Flow.KernelBound.SmoothKernel
import KPZ.Proofs.Foundations.Weight.Lattice

/-!
# Short-time moments of the height derivatives

Bounds on the mass in (8.4) and its reciprocal control each spatial derivative of the height
in (2.2), uniformly down to time zero.
-/

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.Foundations.SmoothStart

open KernelProof

variable {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ξ : NoiseSpace l → Ω → ℝ}

/-- Spatial moments for (2.2) on short intervals from a smooth periodic height. -/
public theorem short_jet_moments (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    (hlt : l < ⊤) (hξ : IsRegularWhiteNoise l ξ P) {h : Height} (hh : IsPeriodic l h)
    (hs : ContDiff ℝ (⊤ : ℕ∞) h) (j p : ℕ) (hp : 1 ≤ p) :
    ∃ C : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 →
      ∫⁻ ω, (⨆ x, ‖iteratedFDeriv ℝ j (flow η d v ξ 0 t h ω) x‖ₑ) ^ p ∂P ≤
        ENNReal.ofReal C := by
  have hl := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
  obtain ⟨L, hL, o, hbox⟩ := exists_coordinate_box hl hlt
  let c (t : ℝ) := -(pairPotential η d v 0 * t / 2)
  let R := |pairPotential η d v 0|
  let g (x : Plane) := Real.exp (h x)
  let g' (x : Plane) := Real.exp (-h x)
  have hg : IsPeriodic l g := fun a ha x => congrArg Real.exp (hh a ha x)
  have hg' : IsPeriodic l g' := fun a ha x => congrArg (fun y => Real.exp (-y)) (hh a ha x)
  obtain ⟨Dpos, hDpos⟩ := exists_mass_box_moments (η := η) hd hv hl hlt j hL o hs.exp hg R
  obtain ⟨Dneg, hDneg⟩ := exists_mass_box_moments (η := η) hd hv hl hlt j hL o hs.neg.exp hg' R
  let D (p : ℕ) := max (Dpos p) (Dneg p)
  let E (p : ℕ) := 1 + (Fintype.card (JetIndices 2 j) : ℝ) ^ p * max 0 (D p) + max 0 (D p)
  let B := (j.factorial : ℝ) ^ 2 * ‖Primitive.plane.symm.toContinuousLinearMap‖ ^ j
  let q := (2 * j + 1) * p
  have hq : 1 ≤ q := by dsimp only [q]; exact Nat.mul_pos (by omega) hp
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  refine ⟨B ^ p * E q, fun t ht ht₁ => ?_⟩
  have hc : |c t| ≤ R := by
    dsimp only [c, R]
    rw [abs_neg, abs_div, abs_mul, abs_of_pos ht, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    nlinarith only [abs_nonneg (pairPotential η d v 0),
      mul_nonneg (abs_nonneg (pairPotential η d v 0)) (sub_nonneg.mpr ht₁)]
  obtain ⟨U, hUm, hU, hUs, hUi⟩ := hDpos P ξ hξ ht ht₁ (c t) hc
  obtain ⟨V, _, hV, _, hVi⟩ := hDneg P (fun f ω => -ξ f ω) (regularWhiteNoise_neg hξ)
    ht ht₁ (-c t) (by rwa [abs_neg])
  have hb := flowBasic η d v l hd hv hdl hlt Ω P ξ hξ 0 t ht.le
  let y (z : Fin 2 → ℝ) := Primitive.plane (z - o)
  let H (ω : Ω) : Height := flow η d v ξ 0 t h ω
  let F (z : Fin 2 → ℝ) (ω : Ω) (b : FlowStepParams) :=
    g (y z + Real.sqrt t • b.1) *
      Real.exp (ξ (pathProfile η d v l (Icc 0 t) (flowStepPath 0 t (y z) b)) ω + c t)
  have hFinv (z : Fin 2 → ℝ) (ω : Ω) (b : FlowStepParams) :
      (F z ω b)⁻¹ = g' (y z + Real.sqrt t • b.1) *
        Real.exp (-ξ (pathProfile η d v l (Icc 0 t) (flowStepPath 0 t (y z) b)) ω - c t) := by
    simp only [F, g, g', mul_inv, ← Real.exp_neg]
    congr 2
    ring
  have hFpos (z : Fin 2 → ℝ) (ω : Ω) (b : FlowStepParams) : 0 < F z ω b :=
    mul_pos (Real.exp_pos _) (Real.exp_pos _)
  have hprod (z : Fin 2 → ℝ) : ∀ᵐ ω ∂P, 0 ≤ U ω z ∧ 0 ≤ V ω z ∧ 1 ≤ U ω z * V ω z := by
    filter_upwards [hU z, hV z] with ω hu hv'
    obtain ⟨hui, hue⟩ := hu
    change Integrable (fun b => F z ω b) flowStepLaw at hui
    change U ω z = ∫ b, F z ω b ∂flowStepLaw at hue
    obtain ⟨hvi, hve⟩ := hv'
    let G (b : FlowStepParams) := g' (y z + Real.sqrt t • b.1) *
      Real.exp (-ξ (pathProfile η d v l (Icc 0 t) (flowStepPath 0 t (y z) b)) ω - c t)
    change Integrable G flowStepLaw at hvi
    change V ω z = ∫ b, G b ∂flowStepLaw at hve
    have hg : G = fun b => (F z ω b)⁻¹ := funext fun b => (hFinv z ω b).symm
    rw [hg] at hvi hve
    obtain ⟨hpos, hle⟩ := reciprocal_average (hFpos z ω) hui hvi
    rw [hue, hve]
    exact ⟨hpos.le, integral_nonneg (fun b => inv_nonneg.mpr (hFpos z ω b).le), hle⟩
  have heq (z : Fin 2 → ℝ) : ∀ᵐ ω ∂P, U ω z = Real.exp (H ω (y z)) := by
    filter_upwards [hU z, hb.2.2.2.1 (y z)] with ω hu hω
    obtain ⟨hi, he⟩ := hu
    change Integrable (F z ω) flowStepLaw at hi
    change U ω z = ∫ b, F z ω b ∂flowStepLaw at he
    have hpos : 0 < ∫ b, F z ω b ∂flowStepLaw := by
      apply (integral_pos_iff_support_of_nonneg (fun b => (hFpos z ω b).le) hi).mpr
      rw [show Function.support (F z ω) = univ from
        eq_univ_of_forall (fun b => (hFpos z ω b).ne'), measure_univ]
      exact zero_lt_one
    have hmass (b : FlowStepParams) :
        weight η d v ξ (Icc 0 t) (flowStepPath 0 t (y z) b) ω *
          Real.exp (h (y z + Real.sqrt t • b.1)) = F z ω b := by
      have hvolume : (volume (Icc (0 : ℝ) t)).toReal = t := by
        rw [Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal ht.le]
      rw [weight, hvolume]
      simp only [F, c, g, sub_eq_add_neg, mul_comm]
    rw [he, show H ω (y z) = evolve η d v ξ 0 t h ω (y z) from hω h hh]
    have hbridge := evolve_translated η hd hv hl hξ.toIsWhiteNoise 0 ht h (y z) ω
    simp only [zero_add, hmass] at hbridge
    rw [hbridge, ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun b => (hFpos z ω b).le),
      ENNReal.toReal_ofReal hpos.le, Real.exp_log hpos]
  have hae : U =ᵐ[P] fun ω z => Real.exp (H ω (y z)) :=
    ae_continuous_eq (hUs.mono fun _ h => h.continuous)
      (ae_of_all _ fun ω => Real.continuous_exp.comp ((H ω).continuous.comp
        (Primitive.plane.continuous.comp (continuous_id.sub continuous_const)))) heq
  let raw (q : (Fin 2 → ℝ) × Ω) := U q.2 q.1
  have hr : Measurable raw := hUm.comp measurable_swap
  obtain ⟨A, _, hA, hAi, hAe⟩ := exists_regional_box_envelope (P := P) le_rfl hL.le j
      (c := 1) (scale := 1) zero_lt_one zero_lt_one U V D hUs
      (fun p hp => (hUi p hp).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
      (fun p hp => (hVi p hp).trans (ENNReal.ofReal_le_ofReal (le_max_right _ _)))
      raw hr (fun _ => ae_of_all _ fun _ => rfl) (fun z _ => hprod z)
  have hdom : ∀ᵐ ω ∂P, ∀ x : Plane,
      ‖iteratedFDeriv ℝ j (H ω) x‖ ≤ B * A ω ^ (2 * j + 1) := by
    filter_upwards [hae, hUs, hAe, hb.2.2.1] with ω hω hu ha hper x
    obtain ⟨z, hz, hez⟩ := hbox x
    let T := Primitive.plane.symm.toContinuousLinearMap
    have hrep := jet_periodic (hper h hh).1 j x (torusRep l x - x)
      (WeightAux.torusRep_sub_mem l x)
    rw [add_sub_cancel] at hrep
    have hpos (z : Fin 2 → ℝ) : 0 < U ω z := by rw [hω]; exact Real.exp_pos _
    have hcomp (x : Plane) : H ω x = (Real.log ∘ U ω) (T x + o) := by
      rw [Function.comp_apply, hω, Real.log_exp]
      change H ω x = H ω (Primitive.plane ((Primitive.plane.symm x + o) - o))
      rw [add_sub_cancel_right, ContinuousLinearEquiv.apply_symm_apply]
    have hlog : ContDiff ℝ (⊤ : ℕ∞) (Real.log ∘ U ω) := by
      rw [contDiff_iff_contDiffAt]
      exact fun z => ((Real.contDiffAt_log.mpr (hpos z).ne').comp z hu.contDiffAt)
    have hnorm := norm_log_comp_jet hu hpos j z (hA ω)
      (by simpa only [inv_inv] using
        (inv_le_inv₀ (hpos z) (inv_pos.mpr (zero_lt_one.trans_le (hA ω)))).mpr (ha z hz).1)
      (fun i hi => by simpa only [one_mul] using (ha z hz).2 i hi)
    have hcoord : T (torusRep l x) + o = z := by
      rw [← hez]
      change Primitive.plane.symm (Primitive.plane (z - o)) + o = z
      rw [ContinuousLinearEquiv.symm_apply_apply, sub_add_cancel]
    let G (z : Fin 2 → ℝ) := (Real.log ∘ U ω) (z + o)
    have hG : ContDiff ℝ (⊤ : ℕ∞) G := hlog.comp (contDiff_id.add contDiff_const)
    have hform : (H ω : Plane → ℝ) = G ∘ T := funext hcomp
    rw [← hrep, hform, T.iteratedFDeriv_comp_right hG _ (by simp)]
    change ‖(iteratedFDeriv ℝ j (fun z => (Real.log ∘ U ω) (z + o))
      (T (torusRep l x))).compContinuousLinearMap (fun _ => T)‖ ≤ _
    rw [iteratedFDeriv_comp_add_right, hcoord]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    dsimp only [B, T]
    exact (mul_le_mul_of_nonneg_right hnorm (by positivity)).trans_eq (by ring)
  refine (lintegral_mono_ae (g := fun ω => ENNReal.ofReal B ^ p *
      ENNReal.ofReal (A ω) ^ q) ?_).trans ?_
  · filter_upwards [hdom] with ω hh
    have he : ENNReal.ofReal (B * A ω ^ (2 * j + 1)) ^ p =
        ENNReal.ofReal B ^ p * ENNReal.ofReal (A ω) ^ q := by
      rw [ENNReal.ofReal_mul hB, ENNReal.ofReal_pow (zero_le_one.trans (hA ω)),
        mul_pow, ← pow_mul]
    rw [← he]
    exact pow_le_pow_left' (iSup_le fun x => by
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hh x)) _
  · rw [lintegral_const_mul' _ _ (by finiteness), ENNReal.ofReal_mul (pow_nonneg hB _),
      ENNReal.ofReal_pow hB]
    apply mul_le_mul' le_rfl
    simpa only [one_pow, one_mul, inv_one] using hAi q hq

end KPZ.Foundations.SmoothStart
