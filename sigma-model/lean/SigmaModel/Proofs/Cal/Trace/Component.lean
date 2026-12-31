module

public import SigmaModel.Proofs.Cal.Trace.Product
public import SigmaModel.Proofs.Cal.Trace.Separation

/-!
# Removal of one Fischer component in CalTrace, P2:L5143–5157
-/

public section

namespace SigmaModel.CalTrace

open MeasureTheory ProbabilityTheory Compact Stiff Cal Bg
open scoped ENNReal NNReal RealInnerProductSpace

noncomputable section

variable {s : Schedule} {hs : s.Valid} {D : Chain s hs} {r : Rules} {E : Reference D true}
  {i w : Fin (s.J+1)} {l : ℕ} {P : SpinTensor s.n l →L[ℝ] SpinTensor s.n l} {c : ℝ}

theorem matched_ratio (hr : r.Valid) (hE : E.Valid r) (hsupp : CalScalarBump.StepSupport E r)
    (hP : IsSpinHarmonic P c) (x : s.LevelSite true i) (e : Sph s.n) (m : ℕ)
    (hconst : ∀ e' : Sph s.n, (fun _ => e') ∈ levelSupport D r.t true w)
    (hclose : ∀ j ∈ ({0,m} : Finset ℕ),
      ‖radialMean E P c j i w x (fun _ => e) - spinHarmonic P c (e : Amb s.n)‖ ≤ 1/2) :
    ∃ ρ : ℝ, |ρ| ≤ 3 ∧ ∀ e' : Sph s.n,
      (∫ z, matchedTensor P c m ρ (readout D i x z.q) ∂E.givenV w (fun _ => e')) = 0 := by
  let Y := spinHarmonic P c (e : Amb s.n)
  let a (j : ℕ) := inner ℝ Y (radialMean E P c j i w x (fun _ => e))
  have hY : ‖Y‖ = 1 := hP.2.2 e
  have ha (j : ℕ) (hj : j ∈ ({0,m} : Finset ℕ)) : |a j - 1| ≤ 1/2 := by
    have he : inner ℝ Y Y = 1 := by rw [real_inner_self_eq_norm_sq, hY]; norm_num
    calc
      _ = |inner ℝ Y (radialMean E P c j i w x (fun _ => e) - Y)| := by
        rw [inner_sub_right, he]
      _ ≤ _ := (abs_real_inner_le_norm _ _).trans
        (by rw [hY, one_mul]; exact hclose j hj)
  have h0 := abs_le.mp (ha 0 (by simp))
  have hm := abs_le.mp (ha m (by simp))
  have h0p : 0 < a 0 := by linarith only [h0.1]
  refine ⟨a m / a 0, ?_, fun e' => ?_⟩
  · rw [abs_div, abs_of_pos h0p, div_le_iff₀ h0p, abs_le]
    constructor <;> linarith only [h0.1, hm.1, hm.2]
  · rw [matchedTensor_integral hE, radialMean_alignment hr hE hsupp hP i w x e hconst m,
      radialMean_alignment hr hE hsupp hP i w x e hconst 0]
    change a m • _ - (a m / a 0) • (a 0 • _) = _
    rw [smul_smul, div_mul_cancel₀ _ h0p.ne', sub_self]

/-- The outer integral of the scalar conditional mean is bounded by the
cancellation estimate for the tensor conditional mean. -/
theorem mean_readout_bound (hE : E.Valid r)
    {ν : Measure (Level s true (Fin.last s.J))}
    (hν : Supported ν (levelSupport D r.t true (Fin.last s.J))) (x : s.LevelSite true i)
    (B : Tensor s.n l →L[ℝ] ℝ) {f : Level s true 0 → Tensor s.n l} (hf : Continuous f)
    {K : ℝ}
    (hsmall : fieldLpLe (E.restart w ((E.fromEnd ν).map (Run.v w))) 1
      (fun z y => alongLine E i x f w y (z.v w)) K) :
    (∫ V, |∫ z, B (f z.q) ∂E.givenV w V| ∂(E.fromEnd ν).map (Run.v w)) ≤ ‖B‖ * K := by
  let μ := (E.fromEnd ν).map (Run.v w)
  let μ' := E.restart w μ
  let y := Cal.ancestor s true i w x
  let F : Level s true w → Tensor s.n l := alongLine E i x f w y
  have hμ := CalScalarBump.end_supported hE ν hν w
  have := hμ.1
  have := hE.2.2.2.1.2.2.2.2.2.2.1 w
  have : IsProbabilityMeasure μ' := by unfold μ' Reference.restart; infer_instance
  have hmap : μ'.map (Run.v w) = μ := CalCancel.restart_map_v hE w μ hμ.2
  have hfm : Measurable F := alongLine_measurable i w x y hf
  have hm : Measurable (fun V => |B (F V)|) :=
    continuous_abs.measurable.comp (B.continuous.measurable.comp hfm)
  have he (V : Level s true w) : (∫ z, B (f z.q) ∂E.givenV w V) = B (F V) := by
    have := CalScalarBump.givenV_prob hE w V
    simpa only [F, y, alongLine, ite_true] using B.integral_comp_comm (integrable_micro hf _)
  simp_rw [he]
  change (∫ V, |B (F V)| ∂μ) ≤ ‖B‖ * K
  rw [← hmap, integral_map (CalScalarBump.measurable_v w).aemeasurable hm.aestronglyMeasurable]
  have hLp := hsmall y
  have hI := hLp.1.integrable (by norm_num)
  have hbound : ∀ z : Run s true, |B (F (z.v w))| ≤ ‖B‖ * ‖F (z.v w)‖ := by
    intro z
    exact B.le_opNorm _
  have hmaj := hI.norm.const_mul ‖B‖
  have hfi : Integrable (fun z : Run s true => |B (F (z.v w))|) μ' :=
    hmaj.mono' ((hm.comp (CalScalarBump.measurable_v w)).aestronglyMeasurable)
      (ae_of_all _ fun z => by simpa only [Real.norm_eq_abs, abs_abs] using hbound z)
  refine (integral_mono hfi hmaj hbound).trans ?_
  rw [integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have he' : (∫ z : Run s true, ‖F (z.v w)‖ ∂μ') = euclidLp μ' 1 (fun z => F (z.v w)) := by
    rw [euclidLp, ENNReal.coe_one, eLpNorm_one_eq_lintegral_enorm hI.aestronglyMeasurable,
      integral_norm_eq_lintegral_enorm hI.aestronglyMeasurable]
  exact he'.trans_le hLp.2

theorem normalized_covariance {C c₁ : ℝ} {A : ℕ} (h : MicroCovariance E r C c₁ A)
    {S T : Finset (s.LevelSite true w)} (hS : S.Nonempty) (hT : T.Nonempty)
    {f g : Level s true 0 → ℝ}
    (hf : LocalTest hs true w S none f) (hg : LocalTest hs true w T none g)
    {Kf Kg : ℝ} (hf0 : 0 < Kf) (hg0 : 0 < Kg)
    (hf4 : FourthBound r E false w none (fun q => Kf⁻¹*f q))
    (hg4 : FourthBound r E false w none (fun q => Kg⁻¹*g q))
    {V : Level s true w} (hV : V ∈ levelSupport D r.t true w) :
    |(∫ z, f z.q*g z.q ∂E.givenV w V) -
      (∫ z, f z.q ∂E.givenV w V)*(∫ z, g z.q ∂E.givenV w V)| ≤
    (Kf*Kg)*(C * (D.b w.val)^A * (1+(S.card : ℝ)+T.card)^A *
      Real.exp (-c₁*Hist.setDistance S T)) := by
  let := s.levelNeZero hs true w
  have hf' : LocalTest hs true w S none (fun q => Kf⁻¹*f q) :=
    ⟨hf.1.const_mul _, fun _ _ he => congrArg (fun v : ℝ => Kf⁻¹*v) (hf.2 _ _ he)⟩
  have hg' : LocalTest hs true w T none (fun q => Kg⁻¹*g q) :=
    ⟨hg.1.const_mul _, fun _ _ he => congrArg (fun v : ℝ => Kg⁻¹*v) (hg.2 _ _ he)⟩
  have he := h w S T hS hT _ _ hf' hg' hf4 hg4 V hV
  have heq (z : Run s true) : (Kf⁻¹*f z.q)*(Kg⁻¹*g z.q) = (Kf⁻¹*Kg⁻¹)*(f z.q*g z.q) := by ring
  simp_rw [heq, integral_const_mul] at he
  rw [show (Kf⁻¹ * (∫ z, f z.q ∂E.givenV w V)) * (Kg⁻¹ * ∫ z, g z.q ∂E.givenV w V) =
    (Kf⁻¹*Kg⁻¹) * ((∫ z, f z.q ∂E.givenV w V)*(∫ z, g z.q ∂E.givenV w V)) by ring,
    ← mul_sub, abs_mul, ← mul_inv,
    abs_of_nonneg (inv_nonneg.mpr (mul_nonneg hf0.le hg0.le)), inv_mul_eq_div,
    div_le_iff₀ (mul_pos hf0 hg0)] at he
  simpa only [mul_comm (Kf*Kg)] using he

/-- Factor the trace test from the other monomials at the coarser level. -/
theorem separated_product (hE : E.Valid r) (hsupp : CalScalarBump.StepSupport E r)
    {ν : Measure (Level s true (Fin.last s.J))}
    (hν : Supported ν (levelSupport D r.t true (Fin.last s.J))) (hiw : i ≤ w)
    (x : s.LevelSite true i) (B : Tensor s.n l →L[ℝ] ℝ)
    {f : Amb s.n → Tensor s.n l} (hf : Continuous f)
    {t : ℕ} (xs : Fin (t+1) → s.LevelSite true i) (α : Fin (t+1) → Fin s.n →₀ ℕ)
    {Kf Kg C c₁ Q M : ℝ} {A : ℕ} (hKf : 0 < Kf) (hKg : 0 < Kg)
    (hC : 0 < C) (hc : 0 < c₁) (hQ : 0 < Q) (hb : 0 ≤ D.b w.val)
    (hb' : D.b w.val ≤ Q * D.b i.val)
    (hcov : MicroCovariance E r C c₁ A)
    (hsep : ∀ j ≠ 0, D.b i.val ≤ siteDist
      (Cal.ancestor s true i w x) (Cal.ancestor s true i w (xs j)))
    (hexp : (D.b i.val)^A * Real.exp (-c₁ * D.b i.val) ≤ (D.b i.val)^(-M))
    (h4f : ∀ V ∈ levelSupport D r.t true w,
      MemLp (fun z => B (f (readout D i x z.q))) 4 (E.givenV w V) ∧
        euclidLp (E.givenV w V) 4 (fun z => B (f (readout D i x z.q))) ≤ Kf)
    (h4g : ∀ V ∈ levelSupport D r.t true w,
      MemLp (fun z => otherMonomials D i xs α z.q) 4 (E.givenV w V) ∧
        euclidLp (E.givenV w V) 4 (fun z => otherMonomials D i xs α z.q) ≤ Kg)
    {δ : ℝ}
    (hsmall : fieldLpLe (E.restart w ((E.fromEnd ν).map (Run.v w))) 1
      (fun z y => alongLine E i x (f ∘ readout D i x) w y (z.v w)) δ) :
    |∫ z, B (f (readout D i x z.q)) * otherMonomials D i xs α z.q ∂E.fromEnd ν| ≤
      Kg * (‖B‖ * δ) +
        (Kf*Kg) * (C * Q^A * (2+(t+1 : ℕ))^A) * (D.b i.val)^(-M) := by
  classical
  let T := (Finset.univ.erase (0 : Fin (t+1))).image
    (fun j => Cal.ancestor s true i w (xs j))
  let y := Cal.ancestor s true i w x
  let f₀ : Level s true 0 → ℝ := fun q => B (f (readout D i x q))
  let g₀ := otherMonomials D i xs α
  have hf₀ : Continuous f₀ := B.continuous.comp (hf.comp (continuous_readout i x))
  have hg₀ : Continuous g₀ := continuous_otherMonomials xs α
  have hmean := mean_readout_bound hE hν x B (hf.comp (continuous_readout i x)) hsmall
  have hG (V : Level s true w) (hV : V ∈ levelSupport D r.t true w) :
      |∫ z, g₀ z.q ∂E.givenV w V| ≤ Kg := by
    have := CalScalarBump.givenV_prob hE w V
    exact (GaussianFreeEnergy.abs_integral_le_euclidLp (by norm_num) (h4g V hV).1).trans
      (h4g V hV).2
  apply integrate_conditional_product hE hsupp hν hf₀ hg₀ hKg.le hG hmean
  intro V hV
  by_cases hT : T.Nonempty
  · have hS (j : Fin (t+1)) (hj : j ≠ 0) :
        Cal.ancestor s true i w (xs j) ∈ T :=
      Finset.mem_image.mpr ⟨j, by simp [hj], rfl⟩
    have hF : LocalTest hs true w {y} none f₀ :=
      localTest_readout hiw (Finset.mem_singleton_self _) (B.continuous.comp hf).measurable
    have hG' : LocalTest hs true w T none g₀ := localTest_otherMonomials xs α hiw T hS
    have h := normalized_covariance hcov (Finset.singleton_nonempty y) hT hF hG' hKf hKg
      (fourth_free hKf h4f) (fourth_free hKg h4g) hV
    have hdist : D.b i.val ≤ Hist.setDistance {y} T :=
      le_setDistance_of_pairwise (Finset.singleton_nonempty y) hT (fun a ha b hb => by
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb
        rw [Finset.mem_singleton.mp ha]
        exact hsep j (Finset.ne_of_mem_erase hj))
    have ht : T.card ≤ t+1 := Finset.card_image_le.trans
      (by exact Finset.card_erase_le.trans_eq (by simp))
    have he : Real.exp (-c₁ * Hist.setDistance {y} T) ≤ Real.exp (-c₁ * D.b i.val) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hdist (neg_nonpos.mpr hc.le))
    have hq : 0 ≤ Q * D.b i.val := hb.trans hb'
    have ht' : (T.card : ℝ) ≤ (t+1 : ℕ) := by exact_mod_cast ht
    refine h.trans ?_
    simp only [Finset.card_singleton, Nat.cast_one, show (1 : ℝ)+1 = 2 by norm_num]
    calc
      _ ≤ (Kf*Kg) * (C * (Q * D.b i.val)^A * (2+(t+1 : ℕ))^A *
          Real.exp (-c₁ * D.b i.val)) := by gcongr
      _ = (Kf*Kg) * (C * Q^A * (2+(t+1 : ℕ))^A) *
          ((D.b i.val)^A * Real.exp (-c₁ * D.b i.val)) := by rw [mul_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hexp (by positivity)
  · have hT' : Finset.univ.erase (0 : Fin (t+1)) = ∅ := by
      apply Finset.not_nonempty_iff_eq_empty.mp
      exact fun h => hT (h.image _)
    have hg1 : g₀ = 1 := by
      funext q
      simp [g₀, otherMonomials, hT']
    change |(∫ z, f₀ z.q*g₀ z.q ∂E.givenV w V) -
      (∫ z, f₀ z.q ∂E.givenV w V)*(∫ z, g₀ z.q ∂E.givenV w V)| ≤ _
    have := CalScalarBump.givenV_prob hE w V
    simp only [hg1, Pi.one_apply, mul_one, integral_const, Measure.real, measure_univ,
      ENNReal.toReal_one, one_smul, sub_self, abs_zero]
    have hBi : 0 ≤ D.b i.val := by
      by_contra! hn
      exact (not_lt_of_ge (hb.trans hb')) (mul_neg_of_pos_of_neg hQ hn)
    positivity

end
end SigmaModel.CalTrace
