module

public import SigmaModel.Proofs.Cost.ExteriorTwo.MomentBudget
public import SigmaModel.Proofs.Cost.ExteriorTwo.ConditionalPairing
public import SigmaModel.Proofs.Cost.Budget.BoxPairingTools

/-! The measurable exterior coefficients and their restricted wedge fields (L4860). -/

public section

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace SigmaModel.CostExteriorTwo

open FormCalc

variable {R N u n : ℕ} [NeZero R] {Q : Finset (Site R R)}

noncomputable section

/-- Rotation matrices and coefficients for the separated two-label estimate. -/
structure ExteriorSource (S : CellPairs R N u Q) (n : ℕ) (β q : ℝ) where
  matrix : Fin 2 → Matrix (Fin n) (Fin n) ℝ
  skew : ∀ j, (matrix j).transpose = -matrix j
  unit : ∀ j, soNormSq (matrix j) ≤ 1
  coeff : S.Pair → Config (Site R R) n → ℝ
  coeff_meas : ∀ z, Measurable (coeff z)
  coeff_Lp : ∀ z, MemLp (coeff z) (ENNReal.ofReal q) (torusLaw β R R n)
  coeff_ext : ∀ z, DependsOn (coeff z) ((↑(S.region z) : Set (Site R R))ᶜ)

namespace ExteriorSource

variable {S : CellPairs R N u Q} {β q : ℝ}

@[expose] def wedge (F : ExteriorSource S n β q) (z : S.Pair) (η : Config (Site R R) n) :
    Idx (Site R R) n 2 → ℝ :=
  wedgeArr (supportedRotation (S.E z.val.1) (F.matrix 0) η)
    (supportedRotation (S.E z.val.2) (F.matrix 1) η)

@[expose] def field (F : ExteriorSource S n β q) (z : S.Pair) (η : Config (Site R R) n)
    (I : Idx (Site R R) n 2) : ℝ := F.coeff z η * F.wedge z η I

theorem wedge_continuous (F : ExteriorSource S n β q) (z : S.Pair) :
    Continuous (F.wedge z) := by
  apply continuous_pi
  intro I
  unfold wedge wedgeArr Bg.wedgeCoeffs
  exact ((supportedRotation_continuous _ _ _).mul
    (supportedRotation_continuous _ _ _)).sub ((supportedRotation_continuous _ _ _).mul
      (supportedRotation_continuous _ _ _))

theorem field_measurable (F : ExteriorSource S n β q) (z : S.Pair) :
    Measurable (F.field z) := by
  apply Measurable.of_eval
  intro I
  exact (F.coeff_meas z).mul ((continuous_apply I).comp (F.wedge_continuous z)).measurable

theorem field_cutoff_one (F : ExteriorSource S n β q) (z : S.Pair)
    (η : Config (Site R R) n) (I : Idx (Site R R) n 2) (h : F.field z η I ≠ 0) :
    S.χ z (labels I) = 1 := by
  apply S.χ_one z
  have hW : F.wedge z η I ≠ 0 := fun hz => h (by simp [field, hz])
  classical
  by_cases h₀ : (I 0).1 ∈ S.E z.val.1 <;> by_cases h₁ : (I 1).1 ∈ S.E z.val.2
  · exact Or.inl ⟨h₀, h₁⟩
  all_goals
    refine Or.inr ⟨?_, ?_⟩
    all_goals
      by_contra hh
      exact hW (by simp_all [wedge, wedgeArr, Bg.wedgeCoeffs, supportedRotation, labels])

/-- A microscopic source field is square integrable under the torus law. -/
theorem field_memLp (F : ExteriorSource S n β q) (hn : 0 < n) (hq : 2 ≤ q) (z : S.Pair) :
    MemLp (fun η => arr (F.field z η)) 2 (torusLaw β R R n) := by
  have : IsProbabilityMeasure (torusLaw β R R n) := isProbabilityMeasure_torusLaw hn β R R
  have ha := (F.coeff_Lp z).mono_exponent
    (show (2 : ℝ≥0∞) ≤ ENNReal.ofReal q by
      simpa using ENNReal.ofReal_le_ofReal hq)
  apply MemLp.of_eval_piLp
  intro I
  have hc : Continuous fun η => F.wedge z η I := (continuous_apply I).comp (F.wedge_continuous z)
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  have h : MemLp (fun η => F.field z η I) 2 (torusLaw β R R n) := by
    refine (ha.mul_const C).of_le ((measurable_pi_apply I).comp
      (F.field_measurable z)).aestronglyMeasurable (Filter.Eventually.of_forall fun η => ?_)
    rw [field, norm_mul, norm_mul]
    exact mul_le_mul_of_nonneg_left ((hC η (Set.mem_univ _)).trans (le_abs_self C))
      (norm_nonneg _)
  simpa [arr] using h.const_mul ((Real.sqrt (2 : ℕ).factorial)⁻¹)

/-- The pointwise fibre relation for a scalar multiple of a wedge. -/
theorem field_fibre (F : ExteriorSource S n β q) (z : S.Pair) (X : Finset (Site R R))
    (η : Config (Site R R) n) (r : Config X n) :
    arr (boxArr X (F.field z) η r) ∈ fibre ℝ r 2 := by
  have h := supportedWedge_fibre X (S.E z.val.1) (S.E z.val.2) (F.matrix 0) (F.matrix 1)
    (F.skew 0) (F.skew 1) η r
  have he : arr (boxArr X (F.field z) η r) =
      F.coeff z (glue X r η) • arr (boxArr X (F.wedge z) η r) := by
    apply PiLp.ext
    intro I
    simp [arr, boxArr, field, mul_left_comm]
  rw [he]
  exact Submodule.smul_mem _ _ h

theorem field_class_ae (F : ExteriorSource S n β q) (hn : 0 < n) (hq : 2 ≤ q) :
    ∀ᵐ η ∂torusLaw β R R n, ∀ z : S.Pair,
      IsClass (boxCls β Q (F.field z) η) (boxArr Q (F.field z) η) := by
  apply ae_all_iff.2
  intro z
  filter_upwards [CostBudget.boxArr_memLp_ae (Q := Q) hn _ (F.field_memLp hn hq z)] with η hη
  exact (Bg.FieldClass.proof ℝ Q n 2 (condLaw β Q η)).1 _ hη
    (Filter.Eventually.of_forall fun r => F.field_fibre z Q η r)

/-- The coefficient is constant throughout its own separated enlargement. -/
theorem boxArr_field (F : ExteriorSource S n β q) (z : S.Pair) (η : Config (Site R R) n) :
    boxArr (S.region z) (F.field z) η =
      fun r I => F.coeff z η * boxArr (S.region z) (F.wedge z) η r I := by
  funext r I
  have he : F.coeff z (glue (S.region z) r η) = F.coeff z η :=
    F.coeff_ext z (fun x hx => glue_of_notMem r η hx)
  simp only [boxArr, field, he]

theorem field_class_region (F : ExteriorSource S n β q) (z : S.Pair) (η : Config (Site R R) n) :
    IsClass (boxCls β (S.region z) (F.field z) η) (boxArr (S.region z) (F.field z) η) := by
  apply (Bg.FieldClass.proof ℝ (S.region z) n 2 (condLaw β (S.region z) η)).1
  · have hc : Continuous fun r => arr (boxArr (S.region z) (F.field z) η r) := by
      rw [F.boxArr_field z η]
      apply (PiLp.continuous_toLp 2 _).comp
      exact continuous_pi fun I => continuous_const.mul (continuous_const.mul
        (((continuous_apply _).comp (F.wedge_continuous z)).comp (continuous_glue _ _)))
    exact hc.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  · exact Filter.Eventually.of_forall fun r => F.field_fibre z _ η r

/-- The coefficient pulls out of the conditional class on its own enlargement. -/
theorem field_cls_region (F : ExteriorSource S n β q) (z : S.Pair)
    (η : Config (Site R R) n) :
    boxCls β (S.region z) (F.field z) η =
      F.coeff z η • boxCls β (S.region z) (F.wedge z) η := by
  have hw := boxClass (β := β) (S.region z) η (F.wedge z)
    (fun I => (continuous_apply I).comp (F.wedge_continuous z))
    (supportedWedge_fibre _ _ _ _ _ (F.skew 0) (F.skew 1) η)
  change cls (condLaw β (S.region z) η) (boxArr (S.region z) (F.field z) η) = _
  rw [F.boxArr_field z η]
  exact cls_of_class (cls_smul_of_class hw (F.coeff z η))

end ExteriorSource

/-- The fibrewise dual estimate for each exterior coefficient. -/
theorem ExteriorSource.local_dual (hTwo : TwoRotations.Stmt) (hn : 0 < n)
    {L l : ℕ} (hL : 2 ≤ L) {S : CellPairs R N (L ^ l) Q} {β q : ℝ}
    (hβ : 0 < β) (F : ExteriorSource S n β q) (z : S.Pair)
    (η : Config (Site R R) n) (U : Config (Site R R) n → Idx (Site R R) n 2 → ℝ)
    (hUχ : ∀ q I, S.χ z (labels I) = 0 → U q I = 0)
    (hUf : ∀ r, arr (boxArr (S.region z) U η r) ∈ fibre ℝ r 2) :
    let v := (L : ℝ) ^ l / Real.sqrt β
    let P := boxCls β (S.region z) U η
    hodgeEnergy (fun _ => v) P ≠ ⊤ →
    ENNReal.ofReal (‖⟪boxCls β (S.region z) (F.field z) η, P⟫_ℝ‖ ^ 2) ≤
      ENNReal.ofReal (F.coeff z η ^ 2 * pairBudget S β F.matrix z η ^ 2) *
        hodgeEnergy (fun _ => v) P := by
  classical
  intro v P hP
  by_cases hmem : MemLp (fun r => arr (boxArr (S.region z) U η r)) 2
      (condLaw β (S.region z) η)
  · have hPc : IsClass P (boxArr (S.region z) U η) :=
      (Bg.FieldClass.proof ℝ (S.region z) n 2 _).1 _ hmem (.of_forall hUf)
    have hcross : ∀ᵐ r ∂condLaw β (S.region z) η, ∀ I : Idx (S.region z) n 2,
        ((I 0).1.val ∈ S.parts z 0 ↔ (I 1).1.val ∈ S.parts z 0) →
        (P : Config (S.region z) n → Arr ℝ (S.region z) n 2) r I = 0 := by
      filter_upwards [hPc] with r hr I hI
      have hpart (x : S.region z) (hx : x.val ∉ S.parts z 0) : x.val ∈ S.parts z 1 := by
        obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp x.property
        fin_cases j
        · exact False.elim (hx hj)
        · exact hj
      have hz : S.χ z (Subtype.val ∘ labels I) = 0 := by
        by_cases h₀ : (I 0).1.val ∈ S.parts z 0
        · exact S.χ_same_part z _ 0 h₀ (hI.mp h₀)
        · exact S.χ_same_part z _ 1 (hpart _ h₀) (hpart _ (fun h => h₀ (hI.mpr h)))
      have hU0 := hUχ (glue (S.region z) r η)
        (fun k => ((I k).1.val, (I k).2)) hz
      change P.val r I = 0
      rw [show P.val r = arr (boxArr (S.region z) U η r) from hr]
      simp [arr, boxArr, hU0]
    have hT := conditional_tensor_bound hTwo hn β (S.parts z) (fun j => S.E (S.index z j))
      (fun j => S.E_subset_Y _) (S.parts_disjoint z) (S.parts_no_bond z) F.matrix F.skew η
      v (L : ℝ) (by dsimp [v]; positivity)
      (by exact_mod_cast (show 1 ≤ L by omega)) l P hP hcross
    change ENNReal.ofReal (‖⟪boxCls β (S.region z) (F.wedge z) η, P⟫_ℝ‖ ^ 2) ≤ _ at hT
    have hbd := tensorBudget_le_pairBudget hn hL S hβ F.matrix F.skew F.unit z η
    have hbd₀ := tensorBudget_nonneg
      (boxCls β (S.parts z 0) (supportedField (S.E (S.index z 0)) (F.matrix 0)) η)
      (boxCls β (S.parts z 1) (supportedField (S.E (S.index z 1)) (F.matrix 1)) η)
      v (L : ℝ) (by exact_mod_cast (show 1 ≤ L by omega)) l
    rw [F.field_cls_region z η]
    have hh : ⟪F.coeff z η • boxCls β (S.region z) (F.wedge z) η, P⟫_ℝ =
        F.coeff z η * ⟪boxCls β (S.region z) (F.wedge z) η, P⟫_ℝ :=
      real_inner_smul_left (boxCls β (S.region z) (F.wedge z) η) P (F.coeff z η)
    rw [hh, Real.norm_eq_abs, abs_mul, mul_pow, sq_abs,
      ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_mul (sq_nonneg _), mul_assoc]
    exact mul_le_mul_right (hT.trans (mul_le_mul_left
      (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hbd₀ hbd 2)) _)) _
  · have hzero : P = 0 := by
      change cls (condLaw β (S.region z) η) (boxArr (S.region z) U η) = 0
      rw [cls, dite_eq_right hmem]
    simp [hzero]


end

end SigmaModel.CostExteriorTwo
