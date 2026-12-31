module

public import SigmaModel.Proofs.Bg.Sphere.ModerateSpin.Weight
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# ModerateRatio

The observation integral and its logarithmic derivative at L2740–L2760.
At each point divide both integrals by the mass at that point, so the
rescaled denominator has value one there.
-/

public section

open Set MeasureTheory

namespace SigmaModel.Bg

namespace ModerateSpinProof

section Jets

variable {T O : Type*} {V W : T → Type*}
  [∀ t, NormedAddCommGroup (V t)] [∀ t, NormedSpace ℝ (V t)]
  [∀ t, NormedAddCommGroup (W t)] [∀ t, NormedSpace ℝ (W t)]
  {b : T → ℝ} {U : ∀ t, Set (V t)} {F : O → ∀ t, V t → W t}
  {M : O → ∀ t, V t → ℝ}

/-- Combine finitely many jet bounds that have a common nonnegative weight. -/
private theorem relativeBoundsUpTo (hb : ∀ t, 1 ≤ b t)
    (hm : ∀ o t v, v ∈ U t → 0 ≤ M o t v)
    (hF : ∀ r : ℕ, ∃ e : ℕ, ∀ o, ∃ C : ℝ, 0 < C ∧ ∀ t, ∀ v ∈ U t,
      ‖iteratedFDerivWithin ℝ r (F o t) (U t) v‖ ≤ C * b t ^ e * M o t v)
    (r : ℕ) :
    ∃ e : ℕ, ∀ o, ∃ C : ℝ, 1 ≤ C ∧ ∀ t, ∀ v ∈ U t, ∀ i ≤ r,
      ‖iteratedFDerivWithin ℝ i (F o t) (U t) v‖ ≤ C * b t ^ e * M o t v := by
  classical
  choose e he using hF
  refine ⟨(Finset.range (r + 1)).sup e, fun o => ?_⟩
  choose C hC hBound using fun i => he i o
  let K := 1 + ∑ i ∈ Finset.range (r + 1), C i
  have hK : 1 ≤ K := by
    simpa [K] using Finset.sum_nonneg (s := Finset.range (r + 1)) (fun i _ => (hC i).le)
  refine ⟨K, hK, fun t v hv i hir => (hBound i t v hv).trans ?_⟩
  have hi : i ∈ Finset.range (r + 1) := Finset.mem_range_succ_iff.mpr hir
  have hle : C i ≤ K := (Finset.single_le_sum (fun j _ => (hC j).le) hi).trans (by
    dsimp [K]
    linarith)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul hle (pow_le_pow_right₀ (hb t) (Finset.le_sup hi))
      (pow_nonneg (zero_le_one.trans (hb t)) _) (zero_le_one.trans hK)) (hm o t v hv)

end Jets

section Pointwise

variable {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

private theorem normScaledJet {f : E → Z} {U : Set E} {v : E} (hU : IsOpen U) (hv : v ∈ U)
    (hf : ContDiffOn ℝ ((⊤ : ENat) : WithTop ENat) f U) (a : ℝ) (i : ℕ) :
    ‖iteratedFDerivWithin ℝ i (fun y => a • f y) U v‖ =
      ‖a‖ * ‖iteratedFDerivWithin ℝ i f U v‖ := by
  change ‖iteratedFDerivWithin ℝ i (a • f) U v‖ = _
  rw [iteratedFDerivWithin_const_smul_apply
    ((hf v hv).of_le (by simp)) hU.uniqueDiffOn hv, norm_smul]

private theorem normNormalisedJet {f : E → Z} {U : Set E} {v : E}
    (hU : IsOpen U) (hv : v ∈ U) (hf : ContDiffOn ℝ ((⊤ : ENat) : WithTop ENat) f U)
    {m D : ℝ} (hm : 0 < m) {i : ℕ} (h : ‖iteratedFDerivWithin ℝ i f U v‖ ≤ D * m) :
    ‖iteratedFDerivWithin ℝ i (fun y => m⁻¹ • f y) U v‖ ≤ D := by
  rw [normScaledJet hU hv hf, Real.norm_of_nonneg (inv_nonneg.mpr hm.le), inv_mul_le_iff₀ hm]
  exact h.trans_eq (mul_comm _ _)

end Pointwise

section Quotient

variable {T O : Type*} {V W : T → Type*}
  [∀ t, NormedAddCommGroup (V t)] [∀ t, NormedSpace ℝ (V t)]
  [∀ t, NormedAddCommGroup (W t)] [∀ t, NormedSpace ℝ (W t)]
  {b : T → ℝ} {U : ∀ t, Set (V t)} {M : O → ∀ t, V t → ℝ}
  {F : O → ∀ t, V t → W t}

/-- If two smooth families have jets bounded relative to a positive denominator,
then their quotient has moderate jets. -/
theorem moderatePositiveQuotient (hb : ∀ t, 1 ≤ b t) (hU : ∀ t, IsOpen (U t))
    (hm : ∀ o t v, v ∈ U t → 0 < M o t v)
    (hM : ∀ o t, ContDiffOn ℝ ((⊤ : ENat) : WithTop ENat) (M o t) (U t))
    (hF : ∀ o t, ContDiffOn ℝ ((⊤ : ENat) : WithTop ENat) (F o t) (U t))
    (hMb : ∀ r : ℕ, ∃ e : ℕ, ∀ o, ∃ C : ℝ, 0 < C ∧ ∀ t, ∀ v ∈ U t,
      ‖iteratedFDerivWithin ℝ r (M o t) (U t) v‖ ≤ C * b t ^ e * M o t v)
    (hFb : ∀ r : ℕ, ∃ e : ℕ, ∀ o, ∃ C : ℝ, 0 < C ∧ ∀ t, ∀ v ∈ U t,
      ‖iteratedFDerivWithin ℝ r (F o t) (U t) v‖ ≤ C * b t ^ e * M o t v) :
    ModerateAmbient b U (fun o t v => (M o t v)⁻¹ • F o t v) := by
  refine ⟨fun o t => ((hM o t).inv (fun v hv => (hm o t v hv).ne')).smul (hF o t), ?_⟩
  intro r
  obtain ⟨e, he⟩ := relativeBoundsUpTo hb (fun o t v hv => (hm o t v hv).le) hMb r
  obtain ⟨d, hd⟩ := relativeBoundsUpTo hb (fun o t v hv => (hm o t v hv).le) hFb r
  let P : Set ℝ := ({0} : Set ℝ)ᶜ
  have hP : IsOpen P := isClosed_singleton.isOpen_compl
  let J := 1 + ∑ i ∈ Finset.range (r + 1), ‖iteratedFDerivWithin ℝ i (Inv.inv : ℝ → ℝ) P 1‖
  have hJ : 0 < J := by dsimp [J]; positivity
  refine ⟨e * r + d, fun o => ?_⟩
  obtain ⟨C, hC, hC'⟩ := he o
  obtain ⟨A, hA, hA'⟩ := hd o
  refine ⟨2 ^ r * (r.factorial * J) * C ^ r * A, ?_, fun t v hv => ?_⟩
  · exact mul_pos (mul_pos (mul_pos (by positivity)
      (mul_pos (by exact_mod_cast Nat.factorial_pos r) hJ))
      (pow_pos (zero_lt_one.trans_le hC) _)) (zero_lt_one.trans_le hA)
  let m := M o t v
  have hm₀ : 0 < m := hm o t v hv
  let f : V t → ℝ := fun y => m⁻¹ • M o t y
  let g : V t → W t := fun y => m⁻¹ • F o t y
  have hf : ContDiffOn ℝ ((⊤ : ENat) : WithTop ENat) f (U t) := (hM o t).const_smul _
  have hg : ContDiffOn ℝ ((⊤ : ENat) : WithTop ENat) g (U t) := (hF o t).const_smul _
  have hmap : MapsTo f (U t) P := fun y hy =>
    mul_ne_zero (inv_ne_zero hm₀.ne') (hm o t y hy).ne'
  have hf1 : f v = 1 := inv_mul_cancel₀ hm₀.ne'
  have hD : 1 ≤ C * b t ^ e := one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ (hb t))
  have hfi i (hi : i ≤ r) :
      ‖iteratedFDerivWithin ℝ i f (U t) v‖ ≤ C * b t ^ e :=
    normNormalisedJet (hU t) hv (hM o t) hm₀ (hC' t v hv i hi)
  have hgi i (hi : i ≤ r) :
      ‖iteratedFDerivWithin ℝ i g (U t) v‖ ≤ A * b t ^ d :=
    normNormalisedJet (hU t) hv (hF o t) hm₀ (hA' t v hv i hi)
  have hji i (hi : i ≤ r) : ‖iteratedFDerivWithin ℝ i (fun y => (f y)⁻¹) (U t) v‖ ≤
      (r.factorial * J) * (C * b t ^ e) ^ r := by
    refine (norm_iteratedFDerivWithin_comp_le (contDiffOn_inv ℝ) hf (by simp)
      hP.uniqueDiffOn (hU t).uniqueDiffOn hmap hv (C := J) (D := C * b t ^ e)
      (fun j hj => ?_) (fun j hj hji => (hfi j (hji.trans hi)).trans
        (le_self_pow₀ hD (Nat.ne_of_gt hj)))).trans ?_
    · rw [hf1]
      exact (Finset.single_le_sum
        (fun j _ => norm_nonneg (iteratedFDerivWithin ℝ j (Inv.inv : ℝ → ℝ) P 1))
        (Finset.mem_range_succ_iff.mpr (hj.trans hi))).trans (by dsimp [J]; linarith)
    · exact mul_le_mul (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le hi) hJ.le)
        (pow_le_pow_right₀ hD hi) (by positivity) (by positivity)
  have hEq : EqOn (fun y => (M o t y)⁻¹ • F o t y) (fun y => (f y)⁻¹ • g y) (U t) := by
    intro y _
    simp [f, g, smul_eq_mul, mul_inv_rev, ← smul_assoc, hm₀.ne']
  rw [iteratedFDerivWithin_congr hEq hv]
  refine (norm_iteratedFDerivWithin_smul_le (hf.inv hmap) hg (hU t).uniqueDiffOn hv
    (by simp)).trans ?_
  calc
    _ ≤ ∑ i ∈ Finset.range (r + 1), (r.choose i : ℝ) *
        ((r.factorial * J) * (C * b t ^ e) ^ r) * (A * b t ^ d) := by
      refine Finset.sum_le_sum fun i hi => ?_
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left (hji i (Finset.mem_range_succ_iff.mp hi)) (by positivity))
        (hgi (r - i) (Nat.sub_le _ _)) (norm_nonneg _) (by positivity)
    _ = _ := by
      rw [← Finset.sum_mul, ← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow,
        Nat.cast_ofNat, mul_pow, ← pow_mul, pow_add]
      ring

end Quotient

end ModerateSpinProof

open ModerateSpinProof in
theorem ModerateRatio.proof : ModerateRatio.Stmt := by
  intro T O V W _ _ _ _ _ _ Ω _ b U μ hb hU p S F hp hF hS
  have hp' o t v hv := (hp o t v hv).imp_right fun h =>
    And.intro h.1 h.2.2.1
  have hm o t v hv := (hp o t v hv).2.2.1
  have hms o t v hv := (hp o t v hv).2.2.2.2.2.aestronglyMeasurable (μ := μ t)
  have hmf o t v hv := (hp o t v hv).2.2.2.2.1.aestronglyMeasurable (μ := μ t)
  have hMass := weightedIntegralJets hb hU hp' hS hms
    (G := fun _ _ _ _ => (1 : ℝ)) moderateOne (fun _ _ _ _ => aestronglyMeasurable_const)
  simp only [smul_eq_mul, mul_one] at hMass
  have hNum := weightedIntegralJets hb hU hp' hS hms hF hmf
  have hScore := weightedIntegralJets hb hU hp' hS hms hS hms
  have hAvg := moderatePositiveQuotient hb hU hm hMass.1 hScore.1 hMass.2 hScore.2
  have hEq o t : EqOn (fun v => fderiv ℝ (fun y => Real.log (∫ z, p o t y z ∂μ t)) v)
      (fun v => (∫ z, p o t v z ∂μ t)⁻¹ • ∫ z, p o t v z • S o t v z ∂μ t) (U t) := by
    intro v hv
    exact ((hasFDerivAtWeightMass hb hU hp' hS hms o t v hv).log (hm o t v hv).ne').fderiv
  refine ⟨moderatePositiveQuotient hb hU hm hMass.1 hNum.1 hMass.2 hNum.2,
    ⟨fun o t => (hAvg.1 o t).congr (hEq o t), fun r => ?_⟩, hEq⟩
  obtain ⟨e, he⟩ := hAvg.2 r
  refine ⟨e, fun o => ?_⟩
  obtain ⟨C, hC, h⟩ := he o
  exact ⟨C, hC, fun t v hv => by
    rw [iteratedFDerivWithin_congr (hEq o t) hv]
    exact h t v hv⟩

end SigmaModel.Bg
