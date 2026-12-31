module

public import SigmaModel.Statements.Field.Assembly
public import SigmaModel.Statements.Field.SpinPaths
public import SigmaModel.Statements.FieldLimit.PathRates

/-! # p.field.rate and t.field (L8243–L8314)

The finite-grid and Fourier coupling inputs apply to measurable paths on the
original probability spaces. The anchor and path constructions provide the
versions required by the two rate statements.
-/

@[expose] public section

open MeasureTheory
open scoped ContDiff NNReal

namespace SigmaModel

private theorem field_profile_norm_le {x : E2} {A : ℝ} (hA : 0 < A)
    (h : ∀ i, |x i| ≤ A) : ‖x‖ ≤ 2 * A := by
  have hsq (i : Fin 2) : x i ^ 2 ≤ A ^ 2 := by
    have hh := h i
    calc
      x i ^ 2 = |x i| ^ 2 := (sq_abs _).symm
      _ ≤ A ^ 2 := by gcongr
  have hn := EuclideanSpace.norm_sq_eq x
  simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] at hn
  have hs : ‖x‖ ^ 2 ≤ (2 * A) ^ 2 := by
    nlinarith [hsq 0, hsq 1, sq_nonneg A]
  exact (sq_le_sq₀ (norm_nonneg x) (by positivity)).1 hs

private theorem field_profile_support {k : ℕ} {A K : ℝ} {f : Fin k → E2 → ℝ}
    (hf : IsFieldProfiles A K f) (hA : 0 < A) :
    (∀ i, HasCompactSupport (f i)) ∧ ∀ i x, 2 * A < ‖x‖ → f i x = 0 := by
  have h : ∀ i x, f i x ≠ 0 → ‖x‖ ≤ 2 * A :=
    fun i x hx => field_profile_norm_le hA (hf.2.2.2.1 i x hx)
  exact ⟨fun i => HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : E2) (2 * A))
      (fun x hx => mem_closedBall_zero_iff.2 (h i x hx)),
    fun i x hx => by by_contra hn; exact (not_lt_of_ge (h i x hn)) hx⟩

/-- p.field.rate/profiles (L8251–L8257, L8266–L8278), assemble the fixed profile
rate from the coupling of continuous versions and the supporting constructions. -/
theorem fieldProfileRate_of (grid : FieldProfilePathCoupling.Stmt)
    (coupling : FieldCoupling.Stmt) (inc : FieldIncrements.Stmt)
    (moments : FieldLimitMoments.Stmt) (anchorNonzero : FieldAnchorNonzero.Stmt)
    (spin : FieldSpinPaths.Stmt) (limit : FieldProfilePaths.Stmt) :
    FieldProfileRate.Stmt := by
  intro n hn a ha
  obtain ⟨β₀, hβ₀, rate⟩ := grid coupling inc moments n hn a ha
  refine ⟨β₀, hβ₀, ?_⟩
  intro h hh T hT A hA
  obtain ⟨C, M, _, hM, H⟩ := rate h hh T A hT hA
  refine ⟨C, M, hM, ?_⟩
  intro β R _ r B hr Ω _ P _ q hq Ω' _ P' _ E W hW k K f hk hK hf hs hd
  let hfam : IsFieldProfiles A K f := ⟨hk, hK, hf, hs, hd⟩
  obtain ⟨hc, hrad⟩ := field_profile_support hfam hA
  have hi (i : Fin k) : Integrable (f i) :=
    (hf i).continuous.integrable_of_hasCompactSupport (hc i)
  have hp (i : Fin k) : MemLp (f i) 2 volume :=
    (hf i).continuous.memLp_of_hasCompactSupport (hc i)
  obtain ⟨X, hXm, hX⟩ := (spin n R β r B h hh T Ω P q hq).2 k f hi
  obtain ⟨Y, hYm, hY⟩ := limit n hn h hh T hT Ω' P' E W hW k f hp
    ⟨2 * A, by positivity, hrad⟩
  obtain ⟨_, hDir, hNe⟩ := anchorNonzero n hn h hh β R r B hr.2.1 hr.2.2.2.2.2 Ω P q hq
  have hPair := (hDir.prodMk hXm).aemeasurable (μ := P)
  refine ⟨hNe, X, Y, hX, ?_, hPair, hYm, ?_⟩
  · intro t i
    filter_upwards [hY t] with o ho
    exact ho i
  · exact H β R r B hr Ω P q hq Ω' P' E W hW k K f hfam X Y hX hY hPair hYm

/-- p.field.rate/sobolev (L8243–L8249, L8280–L8306), assemble the fixed cutoff
rate from the Fourier coupling and the supporting constructions. -/
theorem fieldSobolevRate_of (fourier : FieldSobolevPathCoupling.Stmt)
    (profiles : FieldProfileRate.Stmt) (modes : FieldFourierCutoff.Stmt)
    (bound : FieldSpinSobolevBound.Stmt) (inc : FieldIncrements.Stmt)
    (vals : FieldIncrementValues.Stmt) (anchorNonzero : FieldAnchorNonzero.Stmt)
    (spin : FieldSpinPaths.Stmt) (limit : FieldCutoffPaths.Stmt) :
    FieldSobolevRate.Stmt := by
  intro n hn a ha
  obtain ⟨β₀, hβ₀, rate⟩ := fourier profiles modes bound inc vals spin limit n hn a ha
  refine ⟨β₀, hβ₀, ?_⟩
  intro h hh T hT ε hε χ hχ hχc
  obtain ⟨C, M, _, hM, H⟩ := rate h hh T hT ε hε χ hχ hχc
  refine ⟨C, M, hM, ?_⟩
  intro β R _ r B hr Ω _ P _ q hq Ω' _ P' _ E W hW
  obtain ⟨X, hXm, hX⟩ := (spin n R β r B h hh T Ω P q hq).1 ε hε.le χ hχ hχc
  obtain ⟨_, _, hLimit⟩ := limit n hn h hh T ε hT hε χ hχ hχc
  obtain ⟨Y, hY, hYm, _⟩ := hLimit Ω' P' E W hW
  obtain ⟨_, hDir, hNe⟩ := anchorNonzero n hn h hh β R r B hr.2.1 hr.2.2.2.2.2 Ω P q hq
  have hPair := (hDir.prodMk hXm).aemeasurable (μ := P)
  exact ⟨hNe, X, Y, hX, hY, hPair, hYm, H β R r B hr Ω P q hq Ω' P' E W hW X Y hX hY
    hPair hYm⟩

/-- p.field.rate (L8243–L8306), assemble both rates with a common initial threshold. -/
theorem fieldLimitRates (grid : FieldProfilePathCoupling.Stmt)
    (fourier : FieldSobolevPathCoupling.Stmt) (coupling : FieldCoupling.Stmt)
    (modes : FieldFourierCutoff.Stmt) (bound : FieldSpinSobolevBound.Stmt)
    (inc : FieldIncrements.Stmt) (vals : FieldIncrementValues.Stmt)
    (moments : FieldLimitMoments.Stmt) (anchorNonzero : FieldAnchorNonzero.Stmt)
    (spin : FieldSpinPaths.Stmt) (limitProfiles : FieldProfilePaths.Stmt)
    (limitCutoff : FieldCutoffPaths.Stmt) :
    ∀ n : ℕ, 3 ≤ n → FieldRates n := by
  have profiles := fieldProfileRate_of grid coupling inc moments anchorNonzero spin limitProfiles
  exact fieldRates_of_parts
    (fieldSobolevRate_of fourier profiles modes bound inc vals anchorNonzero spin limitCutoff)
    profiles

/-- t.field (L515–L525, L8308–L8314), existing Field assembly with the rate
inputs from Section 19. -/
theorem assembleFieldLimit (grid : FieldProfilePathCoupling.Stmt)
    (fourier : FieldSobolevPathCoupling.Stmt) (coupling : FieldCoupling.Stmt)
    (modes : FieldFourierCutoff.Stmt) (bound : FieldSpinSobolevBound.Stmt)
    (inc : FieldIncrements.Stmt) (vals : FieldIncrementValues.Stmt)
    (moments : FieldLimitMoments.Stmt) (anchorNonzero : FieldAnchorNonzero.Stmt)
    (spin : FieldSpinPaths.Stmt) (limitProfiles : FieldProfilePaths.Stmt)
    (limitCutoff : FieldCutoffPaths.Stmt)
    (process : Bg.TorusProcessExists.Stmt) (noise : Bg.Isonormal.Stmt)
    (separable : Bg.HNegSeparable.Stmt) (past : Bg.PlaneHeatPast.Stmt)
    (unique : FieldCutoffVersionUnique.Stmt) : TheoremG.Stmt := by
  have profiles := fieldProfileRate_of grid coupling inc moments anchorNonzero spin limitProfiles
  have sobolev :=
    fieldSobolevRate_of fourier profiles modes bound inc vals anchorNonzero spin limitCutoff
  exact assembleTheoremG process noise separable past limitCutoff unique sobolev profiles

end SigmaModel
