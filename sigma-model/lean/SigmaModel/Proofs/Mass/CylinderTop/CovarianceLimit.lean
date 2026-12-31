module

public import SigmaModel.Proofs.Mass.CylinderTop.Top
public import SigmaModel.Proofs.Mass.CylinderTop.KernelPairing
public import SigmaModel.Proofs.Excess.Replacement.CountReplace
public import SigmaModel.Proofs.Excess.Sides.TVLimit

/-! MassCylinderCovarianceLimit, the fixed-width cylinder covariance limit (L6572–L6576). -/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology InnerProductSpace ENNReal

namespace SigmaModel.MassCylinderTop

open Bg ExcessHilbertSchmidt

noncomputable section

private theorem closingError_tendsto {n w : ℕ} {β : ℝ} (D : CountSpectrum n β w) (t : ℕ) :
    Tendsto (fun s : ℕ => D.closingError t (s + 3)) atTop (𝓝 0) := by
  have hcast : Tendsto (fun s : ℕ => ((s + 3 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 3)
  have hdouble : Tendsto (fun s : ℕ => 2 * ((s + 3 : ℕ) : ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun s => by
      have h : (0 : ℝ) ≤ ((s + 3 : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith) hcast
  have htotal : Tendsto (fun s : ℕ => ((t + (s + 3) : ℕ) : ℝ)) atTop atTop := by
    exact tendsto_atTop_mono (fun s => by
      exact_mod_cast (show s + 3 ≤ t + (s + 3) by omega)) hcast
  have h₁ := (excited_tendsto D).comp hdouble
  have h₂ := (excited_tendsto D).comp htotal
  have h := ((h₁.mul_const (1 + D.excited (2 * (t : ℝ)))).sqrt.add h₂).div_const 2
  simpa only [CountSpectrum.closingError, Function.comp_def, zero_mul, Real.sqrt_zero,
    zero_add, zero_div] using h

private theorem measurable_restrict {n t b w : ℕ} :
    Measurable (countStripRestrict (n := n) (a := t) (b := b) (w := w)) :=
  Measurable.of_eval fun _ => Measurable.of_eval fun _ => measurable_pi_apply _

private theorem strip_probability {n w : ℕ} {β : ℝ} [NeZero w] (hn : 0 < n) (t s : ℕ) :
    IsProbabilityMeasure (Measure.map (countStripRestrict (n := n) (a := t) (b := s + 3))
      (torusLaw β (t + (s + 3)) w n)) := by
  let : NeZero (t + (s + 3)) := ⟨by omega⟩
  let := isProbabilityMeasure_torusLaw hn β (t + (s + 3)) w
  exact (Measure.isProbabilityMeasure_map_iff measurable_restrict.aemeasurable).mpr inferInstance

private theorem strip_integrals_tendsto {n w : ℕ} {β : ℝ} [NeZero w]
    (hn : 3 ≤ n) (hβ : 0 < β) (hw : 3 ≤ w) (D : CountSpectrum n β w)
    (ψ : C(Row n w, ℝ)) (hψ : D.IsGroundState ψ) (t : ℕ) (ht : 1 ≤ t)
    (F : C(Fin (t + 1) → Row n w, ℝ)) :
    Tendsto (fun s : ℕ =>
      ∫ q, F (countStripRestrict (a := t) (b := s + 3) q) ∂torusLaw β (t + (s + 3)) w n)
      atTop (𝓝 (∫ q, F q ∂D.openStrip t ψ)) := by
  let : NeZero (t + 3) := ⟨by omega⟩
  let X := Fin (t + 1) → Row n w
  let μ (s : ℕ) : ProbabilityMeasure X :=
    ⟨Measure.map countStripRestrict (torusLaw β (t + (s + 3)) w n),
      strip_probability (by omega) t s⟩
  let ν : ProbabilityMeasure X := ⟨D.openStrip t ψ,
    (CountReplace.proof n hn β hβ t 3 w (by omega) hw ht (by omega) D ψ hψ).1⟩
  have hb (s : ℕ) : Bg.tv (μ s : Measure X) ν ≤ ENNReal.ofReal (D.closingError t (s + 3)) := by
    let : NeZero (t + (s + 3)) := ⟨by omega⟩
    exact (CountReplace.proof n hn β hβ t (s + 3) w (by omega) hw ht (by omega) D ψ hψ).2
  have htv : Tendsto (fun s => Bg.tv (μ s : Measure X) ν) atTop (𝓝 0) := by
    have hlim := ENNReal.tendsto_ofReal (closingError_tendsto D t)
    rw [ENNReal.ofReal_zero] at hlim
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ => bot_le) hb
  have hweak := CountSidesLimit.tv_tendsto_weak htv
  have h := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hweak
    (BoundedContinuousFunction.mkOfCompact F)
  refine h.congr' (Eventually.of_forall fun s => ?_)
  change (∫ q, F q ∂(μ s : Measure X)) = _
  exact integral_map measurable_restrict.aemeasurable F.continuous.aestronglyMeasurable

private theorem normalized_eigenpower {n w : ℕ} {β : ℝ} (D : CountSpectrum n β w)
    (v : OperatorL2 (productUnif (Fin w) n))
    (hev : D.operator v = (‖D.operator‖ : ℂ) • v) (t : ℕ) :
    (D.normalized ^ t) v = v := by
  have hv : D.normalized v = v := by
    rw [CountSpectrum.normalized, smul_apply, hev, smul_smul, inv_mul_cancel₀, one_smul]
    exact_mod_cast D.norm_pos.ne'
  induction t with
  | zero => simp
  | succ t ih => rw [pow_succ, mul_apply_eq_comp, hv, ih]

private theorem ground_orthogonal {n w : ℕ}
    [IsProbabilityMeasure (productUnif (Fin w) n)]
    (ψ F : C(Row n w, ℝ)) (v f : OperatorL2 (productUnif (Fin w) n))
    (hv : v =ᵐ[productUnif (Fin w) n] fun x => (ψ x : ℂ)) (hn : ‖v‖ = 1)
    (hf : f =ᵐ[productUnif (Fin w) n] fun q =>
      (((F q - ∫ x, F x * ψ x ^ 2 ∂productUnif (Fin w) n) * ψ q : ℝ) : ℂ)) :
    ⟪v, f⟫_ℂ = 0 := by
  let μ := productUnif (Fin w) n
  let m := ∫ x, F x * ψ x ^ 2 ∂μ
  have hn' : (∫ x, ψ x ^ 2 ∂μ) = 1 := by
    have he : ⟪v, v⟫_ℂ = ((∫ x, ψ x ^ 2 ∂μ : ℝ) : ℂ) := by
      rw [L2.inner_def, ← integral_complex_ofReal]
      apply integral_congr_ae
      filter_upwards [hv] with x hx
      rw [RCLike.inner_apply, hx]
      simp [pow_two]
    rw [inner_self_eq_norm_sq_to_K, hn] at he
    exact Complex.ofReal_inj.mp (by simpa using he.symm)
  rw [L2.inner_def]
  have he : (fun x => inner ℂ (v x) (f x)) =ᵐ[μ] fun x =>
      (((F x - m) * ψ x ^ 2 : ℝ) : ℂ) := by
    filter_upwards [hf, hv] with x hx hy
    rw [RCLike.inner_apply, hx, hy]
    rw [Complex.conj_ofReal]
    push_cast
    change ((F x : ℂ) - (m : ℂ)) * ψ x * ψ x = _
    ring
  rw [integral_congr_ae he, integral_complex_ofReal]
  have hF : Integrable (fun x => F x * ψ x ^ 2) μ :=
    (F.continuous.mul (ψ.continuous.pow 2)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hψ : Integrable (fun x => ψ x ^ 2) μ :=
    (ψ.continuous.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simp only [sub_mul, integral_sub hF (hψ.const_mul m), integral_const_mul, hn',
    mul_one, m, sub_self, Complex.ofReal_zero]

private theorem centered_endpoints {n w : ℕ} {β : ℝ} (D : CountSpectrum n β w)
    [IsProbabilityMeasure (productUnif (Fin w) n)]
    (hn : 3 ≤ n) (hβ : 0 < β) (hw : 3 ≤ w)
    (ψ F : C(Row n w, ℝ)) (hψ : D.IsGroundState ψ)
    (f : OperatorL2 (productUnif (Fin w) n))
    (hf : f =ᵐ[productUnif (Fin w) n] fun q =>
      (((F q - ∫ x, F x * ψ x ^ 2 ∂productUnif (Fin w) n) * ψ q : ℝ) : ℂ))
    (j : ℕ) :
    let m := ∫ x, F x * ψ x ^ 2 ∂productUnif (Fin w) n
    let Fc := F - ContinuousMap.const _ m
    (∫ q, Fc (q 0) ∂D.openStrip (j + 1) ψ) = 0 ∧
    (∫ q, Fc (q (Fin.last (j + 1))) ∂D.openStrip (j + 1) ψ) = 0 ∧
    (∫ q, Fc (q 0) * Fc (q (Fin.last (j + 1))) ∂D.openStrip (j + 1) ψ) =
      (⟪f, (D.normalized ^ (j + 1)) f⟫_ℂ).re := by
  dsimp only
  let μ := productUnif (Fin w) n
  let m := ∫ x, F x * ψ x ^ 2 ∂μ
  let Fc := F - ContinuousMap.const _ m
  obtain ⟨hpos, v, hv, hvn, hev⟩ := hψ
  have hfc : f =ᵐ[μ] fun x => ((ψ x * Fc x : ℝ) : ℂ) := by
    filter_upwards [hf] with x hx
    rw [hx]
    simp only [Fc, ContinuousMap.sub_apply, ContinuousMap.const_apply, m, μ, mul_comm]
  have hv' : v =ᵐ[μ] fun x => ((ψ x * (1 : C(Row n w, ℝ)) x : ℝ) : ℂ) := by
    simpa only [ContinuousMap.one_apply, mul_one] using hv
  have hz := ground_orthogonal ψ F v f hv hvn hf
  have hz' : ⟪f, v⟫_ℂ = 0 := by rw [← inner_conj_symm, hz]; simp
  have hpow := normalized_eigenpower D v hev (j + 1)
  let : NeZero w := ⟨by omega⟩
  have hp := ((RowTrace.proof n hn β hβ w hw).2 D.operator D.represents).1
  have hcoef : IsSelfAdjoint ((‖D.operator‖ : ℂ)⁻¹) := by
    simp [IsSelfAdjoint]
  have hsa : IsSelfAdjoint (D.normalized ^ (j + 1)) :=
    (hcoef.smul hp.isSelfAdjoint).pow _
  have h₁ := openStrip_endpoint_pairing D j ψ Fc 1 (fun x => (hpos x).le) f v hfc hv'
  have h₂ := openStrip_endpoint_pairing D j ψ 1 Fc (fun x => (hpos x).le) v f hv' hfc
  have h₃ := openStrip_endpoint_pairing D j ψ Fc Fc (fun x => (hpos x).le) f f hfc hfc
  rw [hpow, hz'] at h₁
  rw [← (D.normalized ^ (j + 1)).adjoint_inner_left, hsa.adjoint_eq, hpow, hz] at h₂
  exact ⟨by simpa only [ContinuousMap.one_apply, mul_one, Complex.zero_re] using h₁,
    by simpa only [ContinuousMap.one_apply, one_mul, Complex.zero_re] using h₂, h₃⟩

private theorem shifted_covariance {n w : ℕ} {β : ℝ} [NeZero w]
    (hn : 3 ≤ n) (hβ : 0 < β) (hw : 3 ≤ w)
    (D : CountSpectrum n β w) (ψ : C(Row n w, ℝ)) (hψ : D.IsGroundState ψ)
    (F : C(Row n w, ℝ)) (j : ℕ) (f : OperatorL2 (productUnif (Fin w) n))
    (hf : f =ᵐ[productUnif (Fin w) n] fun q =>
      (((F q - ∫ x, F x * ψ x ^ 2 ∂productUnif (Fin w) n) * ψ q : ℝ) : ℂ)) :
    Tendsto (fun s : ℕ =>
      covariance (fun q => F (massCylinderRow 0 q)) (fun q => F (massCylinderRow (j + 1) q))
        (torusLaw β (j + 1 + (s + 3)) w n)) atTop
      (𝓝 (⟪f, (D.normalized ^ (j + 1)) f⟫_ℂ).re) := by
  let := isProbabilityMeasure_rows (by omega : 0 < n) w
  let μ := productUnif (Fin w) n
  let m := ∫ x, F x * ψ x ^ 2 ∂μ
  let Fc := F - ContinuousMap.const _ m
  let X := Fin (j + 1 + 1) → Row n w
  let G0 : C(X, ℝ) := ⟨fun q => Fc (q 0), Fc.continuous.comp (continuous_apply _)⟩
  let G1 : C(X, ℝ) :=
    ⟨fun q => Fc (q (Fin.last (j + 1))), Fc.continuous.comp (continuous_apply _)⟩
  obtain ⟨hz0, hz1, hz2⟩ := centered_endpoints D hn hβ hw ψ F hψ f hf j
  have h₀ := strip_integrals_tendsto hn hβ hw D ψ hψ (j + 1) (by omega) G0
  have h₁ := strip_integrals_tendsto hn hβ hw D ψ hψ (j + 1) (by omega) G1
  have h₂ := strip_integrals_tendsto hn hβ hw D ψ hψ (j + 1) (by omega) (G0 * G1)
  change Tendsto _ atTop (𝓝 (∫ q, Fc (q 0) ∂D.openStrip (j + 1) ψ)) at h₀
  change Tendsto _ atTop (𝓝 (∫ q, Fc (q (Fin.last (j + 1))) ∂D.openStrip (j + 1) ψ)) at h₁
  change Tendsto _ atTop
    (𝓝 (∫ q, Fc (q 0) * Fc (q (Fin.last (j + 1))) ∂D.openStrip (j + 1) ψ)) at h₂
  rw [show (∫ q, Fc (q 0) ∂D.openStrip (j + 1) ψ) = 0 from hz0] at h₀
  rw [show (∫ q, Fc (q (Fin.last (j + 1))) ∂D.openStrip (j + 1) ψ) = 0 from hz1] at h₁
  rw [show (∫ q, Fc (q 0) * Fc (q (Fin.last (j + 1))) ∂D.openStrip (j + 1) ψ) =
    (⟪f, (D.normalized ^ (j + 1)) f⟫_ℂ).re from hz2] at h₂
  have h := h₂.sub (h₀.mul h₁)
  simp only [mul_zero, sub_zero] at h
  refine h.congr' (Eventually.of_forall fun s => ?_)
  let N := j + 1 + (s + 3)
  let : NeZero N := ⟨by dsimp [N]; omega⟩
  let ρ := torusLaw β N w n
  let : IsProbabilityMeasure ρ := isProbabilityMeasure_torusLaw (by omega) β N w
  let A (q : Config (Site N w) n) := F (massCylinderRow 0 q)
  let B (q : Config (Site N w) n) := F (massCylinderRow (j + 1) q)
  have hA : Continuous A := F.continuous.comp
    (continuous_pi fun i => continuous_apply ((0 : ZMod N), (i.val : ZMod w)))
  have hB : Continuous B := F.continuous.comp
    (continuous_pi fun i => continuous_apply (((j + 1 : ℕ) : ZMod N), (i.val : ZMod w)))
  have hAi := hA.integrable_of_hasCompactSupport (μ := ρ) (HasCompactSupport.of_compactSpace _)
  have hBi := hB.integrable_of_hasCompactSupport (μ := ρ) (HasCompactSupport.of_compactSpace _)
  have hA₂ : MemLp (fun q => A q - m) 2 ρ :=
    (hA.sub continuous_const).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hB₂ : MemLp (fun q => B q - m) 2 ρ :=
    (hB.sub continuous_const).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change _ = covariance A B ρ
  rw [← covariance_sub_const_left hAi m, ← covariance_sub_const_right hBi m,
    covariance_eq_sub hA₂ hB₂]
  rfl

end

end SigmaModel.MassCylinderTop

namespace SigmaModel

open MassCylinderTop ExcessHilbertSchmidt Bg

theorem MassCylinderCovarianceLimit.proof : MassCylinderCovarianceLimit.Stmt := by
  intro n hn β hβ w _ hw D ψ hψ F t ht f hf
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  apply (tendsto_add_atTop_iff_nat (j + 1)).mp
  have h := shifted_covariance hn hβ hw D ψ hψ F j f hf
  refine h.congr' (Eventually.of_forall fun s => ?_)
  exact congrArg (fun r : ℕ =>
    covariance (fun q => F (massCylinderRow 0 q)) (fun q => F (massCylinderRow (j + 1) q))
      (torusLaw β (r + 3) w n)) (Nat.add_comm (j + 1) s)

end SigmaModel
