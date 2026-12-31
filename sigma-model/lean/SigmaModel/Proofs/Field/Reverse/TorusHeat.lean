module

public import SigmaModel.Statements.Field.Reverse
public import SigmaModel.Statements.Bg.Process.Gibbs
import all SigmaModel.Proofs.Bg.Process.Torus.Existence
import SigmaModel.Proofs.Model.Closable.ModelClosable
import SigmaModel.Proofs.Model.Heat.Semigroup

/-!
# Torus transition operators for `FieldReverse`

The stationary laws and the signed generator for L8087–L8091 use the microscopic
semigroup of L213–L226. The identification on smooth tests is reused from
`SigmaModel/Proofs/Bg/Process/Torus/Existence.lean` in this repository.
-/

public section

open MeasureTheory
open scoped NNReal InnerProductSpace

namespace SigmaModel.FieldReverse

open Bg

noncomputable section

variable {R n : ℕ} [NeZero R] {β : ℝ}

local notation "State" => Config (Site R R) n
local notation "π" => torusLaw β R R n

/-- The continuous real semigroup together with its smooth-test derivative on L². -/
theorem exists_torus_transition (hn : 3 ≤ n) (hR : 3 ≤ R) (hβ : 0 < β)
    [IsProbabilityMeasure (torusLaw β R R n)] :
    ∃ (V : (Site R R → Amb n) → ℝ) (Q : ℝ≥0 → C(State, ℝ) →L[ℝ] C(State, ℝ)),
      ContDiff ℝ (⊤ : ℕ∞) V ∧ IsProcessFeller Q ∧
      (∀ (t : ℝ≥0) f, heat π t (continuousToL2 π f) = continuousToL2 π (Q t f)) ∧
      (∀ (F : (Site R R → Amb n) → ℝ) (hF : ContDiff ℝ (⊤ : ℕ∞) F)
        (b : C(State, ℝ)), (∀ x, b x = spinDiffusionGen V F (ambientConfig x)) →
        HasProcessGenerator (fun t => (heat π t).restrictScalars ℝ)
          (continuousToL2 π (onSpins F hF.continuous)) (continuousToL2 π b)) := by
  have hn0 : 0 < n := by omega
  have hcl := (ModelClosable.proof.1 n hn β hβ).1 R R hR hR
  obtain ⟨hC0, hcontractive⟩ := TorusProcessExists.closedHeat_semigroup π hcl
  let V := TorusProcessExists.torusAmbientEnergy β R n
  have hV := TorusProcessExists.torusAmbientEnergy_smooth β R n
  have hπ := TorusProcessExists.torusLaw_eq_gibbs β R n
  have hgen (F : (Site R R → Amb n) → ℝ) (hF : ContDiff ℝ (⊤ : ℕ∞) F)
      (b : C(State, ℝ)) (hb : ∀ x, b x = spinDiffusionGen V F (ambientConfig x)) :=
    TorusProcessExists.processGenerator_of_closedGraph hn0 hV hF π hπ hcl b hb
  obtain ⟨Q, hQ, -, hagree⟩ :=
    SpinGibbsHeat.proof n hn0 V hV π hπ _ hC0 hcontractive hgen
  exact ⟨V, Q, hV, hQ, hagree, hgen⟩

/-- The real test embedded in the continuous complex tests of the path law. -/
@[expose] def complexTest {X : Type*} [TopologicalSpace X] (f : C(X, ℝ)) : C(X, ℂ) :=
  ⟨fun x => (f x : ℂ), Complex.continuous_ofReal.comp f.continuous⟩

omit [NeZero R] in
private theorem processComplex_real (A : C(State, ℝ) →L[ℝ] C(State, ℝ)) (f : C(State, ℝ)) :
    processComplex A (complexTest f) = complexTest (A f) := by
  have hre : (⟨fun x => (complexTest f x).re,
      Complex.continuous_re.comp (complexTest f).continuous⟩ : C(State, ℝ)) = f := by
    ext x
    simp [complexTest]
  have him : (⟨fun x => (complexTest f x).im,
      Complex.continuous_im.comp (complexTest f).continuous⟩ : C(State, ℝ)) = 0 := by
    ext x
    simp [complexTest]
  ext x
  change (A _ x : ℂ) + Complex.I * (A _ x : ℂ) = (A f x : ℂ)
  rw [hre, him]
  simp

/-- Integration of a real test as a continuous functional of its complex L² version. -/
theorem continuousToL2_coe [IsFiniteMeasure (torusLaw β R R n)] (f : C(State, ℝ)) :
    continuousToL2 π f =ᵐ[π] fun x => (f x : ℂ) :=
  TorusProcessExists.continuousToL2_ae π f

private theorem inner_continuousToL2 [IsFiniteMeasure (torusLaw β R R n)] (f g : C(State, ℝ)) :
    inner ℂ (continuousToL2 π f) (continuousToL2 π g) =
      ∫ x, ((f x * g x : ℝ) : ℂ) ∂π := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [continuousToL2_coe (β := β) f, continuousToL2_coe (β := β) g] with x hf hg
  rw [hf, hg]
  simp [RCLike.inner_apply, mul_comm]

variable [IsFiniteMeasure (torusLaw β R R n)]
variable {Q : ℝ≥0 → C(Config (Site R R) n, ℝ) →L[ℝ] C(Config (Site R R) n, ℝ)}

private theorem transition_integral (hn : 3 ≤ n) (hR : 3 ≤ R) (hβ : 0 < β)
    (hQ : ∀ (t : ℝ≥0) f, heat π t (continuousToL2 π f) = continuousToL2 π (Q t f))
    (s : ℝ≥0) (f : C(State, ℝ)) : ∫ x, Q s f x ∂π = ∫ x, f x ∂π := by
  have hcl := (ModelClosable.proof.1 n hn β hβ).1 R R hR hR
  obtain ⟨-, -, -, hs, -, h1⟩ := ModelHeatSemigroup.proof π hcl
  have he : inner ℂ (continuousToL2 π 1) (continuousToL2 π (Q s f)) =
      inner ℂ (continuousToL2 π 1) (continuousToL2 π f) := by
    let one := continuousToL2 π (1 : C(State, ℝ))
    have hunder : one =ᵐ[π] fun _ => (1 : ℂ) := by
      simpa only [ContinuousMap.one_apply, Complex.ofReal_one] using
        continuousToL2_coe (β := β) (1 : C(State, ℝ))
    have hh := hQ s f
    have hadj := ContinuousLinearMap.adjoint_inner_right (heat π s) one (continuousToL2 π f)
    rw [(hs s).2.1.adjoint_eq, h1 s one hunder, hh] at hadj
    exact hadj
  rw [inner_continuousToL2, inner_continuousToL2] at he
  have hr (g : C(State, ℝ)) : (∫ x, ((1 : C(State, ℝ)) x * g x : ℝ) ∂π) =
      (∫ x, (((1 : C(State, ℝ)) x * g x : ℝ) : ℂ) ∂π).re := by
    have hc : Continuous (fun x => (((1 : C(State, ℝ)) x * g x : ℝ) : ℂ)) := by fun_prop
    have hi := hc.integrable_of_hasCompactSupport (μ := π) (HasCompactSupport.of_compactSpace _)
    simpa using Complex.reCLM.integral_comp_comm hi
  simpa only [ContinuousMap.one_apply, one_mul] using
    (hr (Q s f)).trans ((congrArg Complex.re he).trans (hr f).symm)

/-- Backwards iteration of real tests with their successive time gaps. -/
@[expose] def realIter (Q : ℝ≥0 → C(State, ℝ) →L[ℝ] C(State, ℝ)) :
    List (ℝ≥0 × C(State, ℝ)) → C(State, ℝ)
  | [] => 1
  | (s, f) :: l => f * Q s (realIter Q l)

/-- Evaluation of a list of real tests along a path with successive time gaps. -/
@[expose] def realPath (x : ℝ≥0 → State) (s : ℝ≥0) : List (ℝ≥0 × C(State, ℝ)) → ℝ
  | [] => 1
  | (d, f) :: l => f (x s) * realPath x (s + d) l

omit [NeZero R] in
private theorem processIter_real (Q : ℝ≥0 → C(State, ℝ) →L[ℝ] C(State, ℝ)) :
    ∀ l : List (ℝ≥0 × C(State, ℝ)),
      processIter Q (l.map fun p => (p.1, complexTest p.2)) = complexTest (realIter Q l)
  | [] => by ext x; simp [processIter, realIter, complexTest]
  | (s, f) :: l => by
    simp only [List.map_cons, processIter, realIter, processIter_real Q l, processComplex_real]
    ext x
    simp [complexTest]

omit [NeZero R] in
private theorem pathProd_real (x : ℝ≥0 → State) :
    ∀ (l : List (ℝ≥0 × C(State, ℝ))) (s : ℝ≥0),
      pathProd x s (l.map fun p => (p.1, complexTest p.2)) = (realPath x s l : ℂ)
  | [], _ => by simp [pathProd, realPath]
  | (d, f) :: l, s => by
    simp only [List.map_cons, pathProd, realPath, Complex.ofReal_mul]
    rw [pathProd_real x l (s + d)]
    rfl

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {q : ℝ≥0 → Ω → Config (Site R R) n}

omit [IsFiniteMeasure (torusLaw β R R n)] [IsProbabilityMeasure P] in
private theorem realPath_measurable (hq : IsLangevin β R P q) :
    ∀ (l : List (ℝ≥0 × C(State, ℝ))) (s : ℝ≥0),
      Measurable (fun o => realPath (fun t => q t o) s l)
  | [], _ => measurable_const
  | (d, f) :: l, s => (f.continuous.measurable.comp (hq.measurable s)).mul
    (realPath_measurable hq l (s + d))

omit [NeZero R] in
private theorem realPath_bounded :
    ∀ l : List (ℝ≥0 × C(State, ℝ)), ∃ M : ℝ, ∀ x s, ‖realPath x s l‖ ≤ M
  | [] => ⟨1, fun _ _ => by simp [realPath]⟩
  | (d, f) :: l => by
    obtain ⟨M, hM⟩ := realPath_bounded l
    refine ⟨‖f‖ * M, fun x s => ?_⟩
    rw [realPath, norm_mul]
    exact mul_le_mul (f.norm_coe_le_norm _) (hM x _) (norm_nonneg _) (norm_nonneg _)

/-- Real finite-dimensional laws at any starting time. -/
theorem real_window_law (hn : 3 ≤ n) (hR : 3 ≤ R) (hβ : 0 < β)
    (hq : IsLangevin β R P q)
    (hQ : ∀ (t : ℝ≥0) f, heat π t (continuousToL2 π f) = continuousToL2 π (Q t f))
    (s : ℝ≥0) (l : List (ℝ≥0 × C(State, ℝ))) :
    ∫ o, realPath (fun t => q t o) s l ∂P = ∫ x, realIter Q l x ∂π := by
  let l' := (s, (1 : C(State, ℝ))) :: l
  have he := hq.law (l'.map fun p => (p.1, complexTest p.2))
  have hcomplex := TorusProcessExists.heat_eq_processComplex π Q hQ
  have hit := TorusProcessExists.iterHeat_eq π Q hcomplex
    (l'.map fun p => (p.1, complexTest p.2))
  rw [hit, processIter_real Q l'] at he
  have hiter : realIter Q l' = Q s (realIter Q l) := by simp [l', realIter]
  rw [hiter] at he
  have ha := ContinuousMap.coeFn_toLp (E := ℂ) (p := 2) (𝕜 := ℂ) π
    (complexTest (Q s (realIter Q l)))
  have hr := integral_congr_ae ha
  rw [hr] at he
  have hi {α : Type} [MeasurableSpace α] {ν : Measure α} [IsFiniteMeasure ν]
      {f : α → ℝ} (hf : Measurable f) {M : ℝ} (hb : ∀ x, ‖f x‖ ≤ M) :
      (∫ x, (f x : ℂ) ∂ν).re = ∫ x, f x ∂ν := by
    have hf' : Integrable (fun x => (f x : ℂ)) ν :=
      Integrable.of_bound (Complex.measurable_ofReal.comp hf).aestronglyMeasurable M
        (.of_forall fun x => by simpa using hb x)
    simpa using (Complex.reCLM.integral_comp_comm hf').symm
  obtain ⟨M, hM⟩ := realPath_bounded l
  have hh := congrArg Complex.re he
  change (∫ o, (pathProd (fun t => q t o) 0 (l'.map fun p => (p.1, complexTest p.2))) ∂P).re =
    (∫ x, (Q s (realIter Q l) x : ℂ) ∂π).re at hh
  simp only [pathProd_real, l', realPath, ContinuousMap.one_apply, zero_add, one_mul] at hh
  rw [hi (realPath_measurable hq l s) (fun o => hM _ _),
    hi (Q s (realIter Q l)).continuous.measurable (Q s (realIter Q l)).norm_coe_le_norm] at hh
  exact hh.trans (transition_integral hn hR hβ hQ s _)

end

end SigmaModel.FieldReverse
