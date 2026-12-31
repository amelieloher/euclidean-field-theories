module

public import SigmaModel.Proofs.FieldLimit.MeshCovariance.Scalar
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-! # Centered scalar stopped observations (L8205–L8234). -/

public section

open MeasureTheory
open scoped NNReal ENNReal

namespace SigmaModel.FieldMeshCovarianceProof

noncomputable section

open Bg FieldReverse

variable {n R : ℕ} [NeZero R] {β : ℝ}
local notation "State" => Config (Site R R) n
local notation "Ambient" => Site R R → Amb n
local notation "π" => torusLaw β R R n
local notation "Smooth" => ContDiff ℝ (⊤ : ℕ∞)

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {q : ℝ≥0 → Ω → Config (Site R R) n}

/-- Microscopic time of a nonnegative rescaled time. -/
abbrev clock (θ t : ℝ) : ℝ≥0 := (θ * t).toNNReal

/-- One scalar coordinate of the stopped observation. -/
def stopped (q : ℝ≥0 → Ω → State) (θ τ : ℝ) (F : ℝ × Ambient → ℝ)
    (t : ℝ) (o : Ω) : ℝ := F (min t τ, ambient (q (clock θ (min t τ)) o))

/-- Centered scalar increment on an interval. -/
def centered (q : ℝ≥0 → Ω → State) (P : Measure Ω) (θ τ : ℝ)
    (F : ℝ × Ambient → ℝ) (a b : ℝ) (o : Ω) : ℝ :=
  let Y := stopped q θ τ F b - stopped q θ τ F a
  Y o - condExp (past q (clock θ a)) P Y o

private theorem stopped_memLp (hq : IsLangevin β R P q)
    (F : ℝ × Ambient → ℝ) (hF : Smooth F) (θ τ u : ℝ) (p : ℝ≥0∞) :
    MemLp (stopped q θ τ F u) p P := by
  let g := smoothTest (fun v => F (min u τ, v))
    (hF.comp (contDiff_const.prodMk contDiff_id))
  exact MemLp.of_bound (g.continuous.measurable.comp (hq.measurable _)).aestronglyMeasurable
    ‖g‖ (.of_forall fun _ => g.norm_coe_le_norm _)

theorem centered_memLp (hq : IsLangevin β R P q)
    (F : ℝ × Ambient → ℝ) (hF : Smooth F) (θ τ a b : ℝ) :
    MemLp (centered q P θ τ F a b) 4 P := by
  have h := (stopped_memLp hq F hF θ τ b 4).sub (stopped_memLp hq F hF θ τ a 4)
  exact h.sub (h.condExp (by norm_num))

omit [NeZero R] [IsProbabilityMeasure P] in
theorem centered_inactive (F : ℝ × Ambient → ℝ) {θ τ a b : ℝ}
    (hab : a ≤ b) (hτ : τ ≤ a) :
    centered q P θ τ F a b = 0 := by
  have hs : stopped q θ τ F b = stopped q θ τ F a := by
    funext o
    unfold stopped
    rw [min_eq_right hτ, min_eq_right (hτ.trans hab)]
  unfold centered
  rw [hs, sub_self]
  simp
  rfl

variable [IsProbabilityMeasure (torusLaw β R R n)]
variable (D : TransitionData n R β)

private theorem clock_add {θ a u : ℝ} (hθ : 0 ≤ θ) (ha : 0 ≤ a) (hau : a ≤ u) :
    clock θ a + clock θ (u - a) = clock θ u := by
  rw [← Real.toNNReal_add (mul_nonneg hθ ha) (mul_nonneg hθ (sub_nonneg.mpr hau))]
  congr 1
  ring

theorem centered_active (hq : IsLangevin β R P q) (F : ℝ × Ambient → ℝ)
    (hF : Smooth F) {θ τ a b : ℝ} (hθ : 0 ≤ θ) (ha : 0 ≤ a)
    (hab : a ≤ b) (hat : a ≤ τ) :
    let g := smoothTest (fun v => F (min b τ, v))
      (hF.comp (contDiff_const.prodMk contDiff_id))
    let s := clock θ a
    let h := clock θ (min b τ - a)
    centered q P θ τ F a b =ᵐ[P] fun o => g (q (s + h) o) - D.Q h g (q s o) := by
  intro g s h
  have he : s + h = clock θ (min b τ) := clock_add hθ ha (le_min hab hat)
  let Y := stopped q θ τ F b
  let Z := stopped q θ τ F a
  have hY := (stopped_memLp hq F hF θ τ b 4).integrable (by norm_num)
  have hZ := (stopped_memLp hq F hF θ τ a 4).integrable (by norm_num)
  have hZm : @Measurable Ω ℝ (past q s) _ Z := by
    let z := smoothTest (fun v => F (a, v))
      (hF.comp (contDiff_const.prodMk contDiff_id))
    change @Measurable Ω ℝ (past q s) _ (stopped q θ τ F a)
    rw [show stopped q θ τ F a = fun o => z (q s o) by
      funext o
      simp only [stopped, min_eq_left hat]
      rfl]
    exact z.continuous.measurable.comp (measurable_past q le_rfl)
  have hCE := condExp_sub hY hZ (past q s)
  have hCZ := condExp_of_stronglyMeasurable (past_le hq s) hZm.stronglyMeasurable hZ
  have hCY := conditional_smoothTest D hq g s h
  have hYeq : Y = fun o => g (q (s + h) o) := by
    rw [he]
    rfl
  rw [← hYeq] at hCY
  filter_upwards [hCE, hCY] with o ho hy
  change Y o - Z o - condExp (past q s) P (Y - Z) o =
    g (q (s + h) o) - D.Q h g (q s o)
  rw [ho, Pi.sub_apply, hCZ, hy, ← congrFun hYeq o]
  ring

include D in
/-- Even-moment and conditional square bounds for a scalar stopped increment. -/
theorem stopped_estimates (hq : IsLangevin β R P q) (F : ℝ × Ambient → ℝ)
    (hF : Smooth F) (θ T : ℝ) (hθ : 0 ≤ θ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ τ ∈ Set.Icc 0 T,
      ∀ a b : ℝ, a ∈ Set.Icc 0 T → b ∈ Set.Icc 0 T → a ≤ b → θ * (b - a) ≤ 1 →
      (∫ o, centered q P θ τ F a b o ^ 4 ∂P) ≤ C * (θ * (b - a)) ^ 2 ∧
      (∀ᵐ o ∂P, |condExp (past q (clock θ a)) P
        (fun o => centered q P θ τ F a b o ^ 2) o| ≤ 3 * C * (θ * (b - a))) ∧
      (b ≤ τ → ∀ᵐ o ∂P, |condExp (past q (clock θ a)) P
        (fun o => centered q P θ τ F a b o ^ 2) o -
        2 * (θ * (b - a)) * rotationEnergy (fun v => F (b, v))
          (ambient (q (clock θ a) o))| ≤ C * (θ * (b - a)) ^ 2) := by
  obtain ⟨C, hC, hest⟩ := scalar_estimates D hq F hF T
  refine ⟨C, hC, fun τ hτ a b ha hb hab hstep => ?_⟩
  by_cases ht : τ < a
  · have he := centered_inactive (q := q) (P := P) F (θ := θ) hab ht.le
    have hzero : (fun o => centered q P θ τ F a b o ^ 2) = 0 := by
      funext o; simp [he]
    rw [hzero, condExp_zero]
    refine ⟨?_, ?_, fun h => by linarith⟩
    · simpa [he] using (show 0 ≤ C * (θ * (b - a)) ^ 2 by positivity)
    · exact .of_forall fun _ => by simp only [Pi.zero_apply, abs_zero]; positivity
  have hat : a ≤ τ := le_of_not_gt ht
  let u := min b τ
  have hu : u ∈ Set.Icc 0 T := ⟨le_min hb.1 hτ.1, (min_le_left _ _).trans hb.2⟩
  let s := clock θ a
  let h := clock θ (u - a)
  have hnon : 0 ≤ θ * (u - a) := mul_nonneg hθ (sub_nonneg.mpr (le_min hab hat))
  have hh : (h : ℝ) = θ * (u - a) := Real.coe_toNNReal _ hnon
  have hle : (h : ℝ) ≤ θ * (b - a) := by
    rw [hh]
    gcongr
    exact min_le_left _ _
  have hsmall : h ≤ 1 := by exact_mod_cast hle.trans hstep
  let g := smoothTest (fun v => F (u, v)) (hF.comp (contDiff_const.prodMk contDiff_id))
  let X := fun o => g (q (s + h) o) - D.Q h g (q s o)
  have he : centered q P θ τ F a b =ᵐ[P] X :=
    centered_active D hq F hF hθ ha.1 hab hat
  obtain ⟨hE, htmp⟩ := hest u hu
  obtain ⟨-, hfour, hvar⟩ := htmp s h hsmall
  have hepow (j : ℕ) : (fun o => centered q P θ τ F a b o ^ j) =ᵐ[P] fun o => X o ^ j :=
    he.mono fun o ho => congrArg (fun z : ℝ => z ^ j) ho
  have hce := condExp_congr_ae (m := past q s) (hepow 2)
  refine ⟨?_, ?_, ?_⟩
  · rw [integral_congr_ae (hepow 4)]
    exact hfour.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h.2 hle 2) hC)
  · filter_upwards [hvar, hce] with o hv hc
    change |condExp (past q s) P (fun o => centered q P θ τ F a b o ^ 2) o| ≤ _
    rw [hc]
    have henergy := hE (q s o)
    have ha := abs_sub_le (condExp (past q s) P (fun o => X o ^ 2) o)
      (2 * (h : ℝ) * rotationEnergy (fun v => F (u, v)) (ambient (q s o))) 0
    rw [sub_zero, sub_zero] at ha
    have hb : |2 * (h : ℝ) * rotationEnergy (fun v => F (u, v)) (ambient (q s o))| ≤
        2 * (h : ℝ) * C := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * (h : ℝ))]
      gcongr
    have hs : (h : ℝ) ^ 2 ≤ (h : ℝ) := by
      nlinarith [mul_nonneg h.2 (sub_nonneg.mpr (show (h : ℝ) ≤ 1 by exact_mod_cast hsmall))]
    have hle' := mul_le_mul_of_nonneg_left hle hC
    have hs' := mul_le_mul_of_nonneg_left hs hC
    refine ha.trans ((add_le_add hv hb).trans ?_)
    nlinarith
  · intro hbt
    have hu' : u = b := min_eq_left hbt
    have hh' : (h : ℝ) = θ * (b - a) := by rw [hh, hu']
    filter_upwards [hvar, hce] with o hv hc
    change |condExp (past q s) P (fun o => centered q P θ τ F a b o ^ 2) o - _| ≤ _
    rw [hc]
    change |condExp (past q s) P (fun o => X o ^ 2) o -
      2 * (h : ℝ) * rotationEnergy (fun v => F (u, v)) (ambient (q s o))| ≤
      C * (h : ℝ) ^ 2 at hv
    rwa [hh', hu'] at hv

end

end SigmaModel.FieldMeshCovarianceProof
