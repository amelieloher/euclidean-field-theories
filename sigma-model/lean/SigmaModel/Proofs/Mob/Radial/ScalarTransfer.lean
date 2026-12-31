module

public import SigmaModel.Proofs.Mob.Radial.Energy
public import SigmaModel.Proofs.Mob.Radial.SiteDerivative
public import SigmaModel.Proofs.Spin.Grouped.Readout

/-!
# Local scalar fields pulled to a period
L5222–L5231. The site derivative vanishes outside the projected input
window and is bounded by the sum of the site bounds inside it.
-/

public section

namespace SigmaModel.MobRadialBounds

open MeasureTheory Bg SpinGrouped
open scoped ENNReal NNReal

/-- The pulled test is C¹ near the spin product. -/
theorem scalar_read_cOne {G : Type} [AddCommGroup G] [Fintype G]
    {n : ℕ} {S : Finset Lattice} (T : Periods G)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : (S → Amb n) → E) (hF : SpinCOne F) :
    SpinCOne (F ∘ readMap T) := by
  obtain ⟨U,hU,hF,hq⟩ := hF
  exact ⟨(readMap T) ⁻¹' U, hU.preimage (readMap T).continuous,
    hF.comp (readMap T).contDiff.contDiffOn (fun _ h => h),
    fun q => hq (spinRestrict T S q)⟩

/-- A local site derivative bound transfers to the period, including a wrapped window. -/
theorem scalar_read_derivative {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {n : ℕ} {S : Finset Lattice} (T : Periods G)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : (S → Amb n) → E) (hF : SpinCOne F)
    (B : ℝ) (hB : 0 ≤ B) (hd : ∀ q : Config S n, ∀ y,
      spinSiteDeriv F q y ≤ ENNReal.ofReal B) (q : Config G n) (y : G) :
    spinSiteDeriv (F ∘ readMap T) q y ≤
      ENNReal.ofReal (if y ∈ S.image T.proj then S.card * B else 0) := by
  classical
  refine iSup_le fun v => iSup_le fun hv => iSup_le fun ht => ENNReal.ofReal_le_ofReal ?_
  let q' := spinRestrict T S q
  let u : S → Amb n := readMap T (Pi.single y v)
  have he : readMap T (ambientConfig q) = ambientConfig q' := rfl
  have hder := cOne_diff hF q'
  rw [fderiv_comp _ (he.symm ▸ hder) (readMap T).differentiableAt,
    ContinuousLinearMap.fderiv, ContinuousLinearMap.comp_apply, he]
  change ‖fderiv ℝ F (ambientConfig q') u‖ ≤ _
  have hu (z : S) : u z = if T.proj z.1 = y then v else 0 := by
    simp [u, readMap_apply, Pi.single_apply]
  have htan (z : S) : inner ℝ (q' z : Amb n) (u z) = 0 := by
    rw [hu]
    split_ifs with hz
    · simpa [q', spinRestrict, hz] using ht
    · simp
  by_cases hy : y ∈ S.image T.proj
  · rw [ite_eq_left hy]
    refine (fderiv_le_site_sum F q' u htan (fun _ => B) (hd q') (fun _ => hB)).trans ?_
    calc
      _ ≤ ∑ _z : S, B := by
        apply Finset.sum_le_sum
        intro z _
        rw [hu]
        split_ifs
        · exact mul_le_of_le_one_right hB hv
        · simp [hB]
      _ = _ := by simp [mul_comm]
  · rw [ite_eq_right hy]
    have hu₀ : u = 0 := by
      funext z
      rw [hu, ite_eq_right (fun h => hy (Finset.mem_image.mpr ⟨z.1,z.2,h⟩))]
      rfl
    simp [hu₀]

/-- Subtracting a measurable output test does not change the input derivative. -/
theorem defect_cOne {G V : Type} [Fintype G] {n : ℕ}
    (F : (G → Amb n) → ℝ) (h : SpinCOne F) (Q : V → ℝ) (v : V) :
    SpinCOne (fun q => F q - Q v) := by
  obtain ⟨U,hU,hF,hq⟩ := h
  exact ⟨U,hU,hF.sub contDiff_const.contDiffOn,hq⟩

/-- The input derivative is jointly continuous even for a merely measurable output test. -/
theorem defect_derivative {G V : Type} [Fintype G] [TopologicalSpace V] {n : ℕ}
    (F : (G → Amb n) → ℝ) (h : SpinCOne F) (Q : V → ℝ) :
    Continuous (fun q : Config G n × V =>
      fderiv ℝ (fun v => F v - Q q.2) (ambientConfig q.1)) := by
  have he (q : Config G n × V) : fderiv ℝ (fun v => F v - Q q.2) (ambientConfig q.1) =
      fderiv ℝ F (ambientConfig q.1) := by
    rw [fderiv_fun_sub (cOne_diff h q.1) (differentiableAt_const _), fderiv_const_apply, sub_zero]
  simp_rw [he]
  exact (cOne_fderiv_continuous h).comp continuous_fst

/-- Assemble the data consumed by the average energy estimate. -/
theorem scalar_step_data {G V : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    [MeasurableSpace V] {n : ℕ} {S : Finset Lattice} (T : Periods G)
    (P : Finset G) (hP : S.image T.proj ⊆ P)
    (μ : Measure (Config G n × V)) [IsProbabilityMeasure μ]
    (π : V → Measure (Config G n)) (p : ℝ≥0) (hp : 1 ≤ p)
    (F : (S → Amb n) → ℝ) (hF : SpinCOne F) (Q : V → ℝ)
    (hQ : StronglyMeasurable Q) {M M' a b e : ℝ}
    (hM : 0 ≤ M) (hM' : 0 ≤ M') (hb : 0 ≤ b)
    (hF₀ : ∀ q : Config S n, |F (ambientConfig q)| ≤ M)
    (hQ₀ : ∀ v, |Q v| ≤ M)
    (hF₁ : ∀ q : Config S n, ∀ y, spinSiteDeriv F q y ≤ ENNReal.ofReal M')
    (hb' : S.card * M' ≤ b)
    (U : Config G n × V → G → Amb n) (err : Config G n × V → ℝ)
    (hU : StronglyMeasurable U) (he : SpinLpLe μ p err e)
    (hw : ∀ v, SpinWeakDivergence (π v) (fun q => U (q,v))
      (fun q => F (ambientConfig (spinRestrict T S q)) - Q v - err (q,v)))
    (hUa : ∀ q y, ‖U q y‖ ≤ if y ∈ P then a else 0) :
    ∃ H : ScalarStepData μ π p P a b e,
      H.D = fun q v => F (readMap T q) - Q v := by
  let f := F ∘ readMap T
  have hf := scalar_read_cOne T F hF
  have hfm := SpinPredictionBounds.continuous_config hf
  have hnorm : SpinLpLe μ p (fun q : Config G n × V => f (ambientConfig q.1) - Q q.2)
      (M+M) := by
    apply lp_bound (hfm.stronglyMeasurable.comp_measurable measurable_fst |>.sub
      (hQ.comp_measurable measurable_snd)) (by positivity) hp
    intro q
    refine (norm_sub_le _ _).trans ?_
    simp only [Real.norm_eq_abs]
    exact add_le_add (hF₀ (spinRestrict T S q.1)) (hQ₀ q.2)
  refine ⟨{ D := fun q v => f q - Q v
            U := U
            err := err
            smooth := defect_cOne f hf Q
            memLp := memLp_iff.mpr (hnorm.2.trans_lt ENNReal.ofReal_lt_top)
            field := hU
            weak := hw
            error := he
            fieldBound := hUa
            derivBound := ?_ }, rfl⟩
  intro q y
  have hder : fderiv ℝ (fun v => f v - Q q.2) (ambientConfig q.1) =
      fderiv ℝ f (ambientConfig q.1) := by
    rw [fderiv_fun_sub (cOne_diff hf q.1) (differentiableAt_const _),
      fderiv_const_apply, sub_zero]
  have heq : spinSiteDeriv (fun v => f v - Q q.2) q.1 y = spinSiteDeriv f q.1 y := by
    simp only [spinSiteDeriv, hder]
  rw [heq]
  have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (scalar_read_derivative T F hF M' hM' hF₁ q.1 y)
  rw [ENNReal.toReal_ofReal (by split_ifs <;> positivity)] at hle
  refine hle.trans ?_
  split_ifs with hy hP'
  · exact hb'
  · exact False.elim (hP' (hP hy))
  · exact hb
  · exact le_rfl

end SigmaModel.MobRadialBounds
