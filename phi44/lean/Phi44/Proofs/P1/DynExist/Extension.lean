module

public import Phi44.Proofs.P1.DynExist.Bridge
public import Phi44.Statements.Foundations.P1b.Walk
public import Phi44.Defs.P1b.Dynamics

/-!
# Periodic extension of torus solutions and the comparison of two tori

The periodic extension `ext L φ` of a torus path to `ℤ⁴` (constant for `t ≤ 0`), the equation it satisfies, and the pathwise
comparison of two tori driven by the same noise (e.iterate, line 4459), obtained from `WalkBounds.Stmt` (first clause).
-/

@[expose] public section

open MeasureTheory Filter
open scoped Matrix

namespace Phi44.Proofs.DynExist

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The periodic extension to `ℤ⁴` of a path on the torus of side `L`, constant for `t ≤ 0`. -/
noncomputable def ext (L : ℕ) (φ : ℝ → Ω → TorusField L) (t : ℝ) (ω : Ω) : Field :=
  fun x => φ (max t 0) ω (toTorusSite L x)

omit [MeasurableSpace Ω] in
theorem ext_apply_of_nonneg {L : ℕ} (φ : ℝ → Ω → TorusField L) {t : ℝ} (ht : 0 ≤ t) (ω : Ω) (x : Site) :
    ext L φ t ω x = φ t ω (toTorusSite L x) := by
  simp [ext, max_eq_left ht]

omit [MeasurableSpace Ω] in
theorem ext_zero {L : ℕ} (φ : ℝ → Ω → TorusField L) (ω : Ω) (x : Site) :
    ext L φ 0 ω x = φ 0 ω (toTorusSite L x) :=
  ext_apply_of_nonneg φ le_rfl ω x

omit [MeasurableSpace Ω] in
theorem drift_ext (L : ℕ) [NeZero L] (m g : ℝ) (φ : ℝ → Ω → TorusField L) {s : ℝ} (hs : 0 ≤ s) (ω : Ω) (x : Site) :
    langevinDrift m g (ext L φ s ω) x = torusLangevinDrift L m g (φ s ω) (toTorusSite L x) := by
  have : ext L φ s ω = fun y => φ s ω (toTorusSite L y) := funext fun y => ext_apply_of_nonneg φ hs ω y
  unfold langevinDrift torusLangevinDrift
  rw [this, latticeLaplacian_periodic]

omit [MeasurableSpace Ω] in
theorem continuous_ext {L : ℕ} (φ : ℝ → Ω → TorusField L) {ω : Ω}
    (hc : ∀ x : TorusSite L, ContinuousOn (fun t => φ t ω x) (Set.Ici 0)) (x : Site) :
    Continuous fun t => ext L φ t ω x :=
  (hc _).comp_continuous (continuous_id.max continuous_const) (fun t => le_max_right t 0)

/-- The part of the path not explained by the drift: `φ(t,x) − φ(0,x) − ∫₀ᵗ drift`. -/
noncomputable def defect (L : ℕ) (m g : ℝ) (φ : ℝ → Ω → TorusField L) (t : ℝ) (ω : Ω) (x : Site) : ℝ :=
  ext L φ t ω x - ext L φ 0 ω x - ∫ s in (0 : ℝ)..t, langevinDrift m g (ext L φ s ω) x

omit [MeasurableSpace Ω] in
theorem continuous_defect {L : ℕ} (m g : ℝ) (φ : ℝ → Ω → TorusField L) {ω : Ω}
    (hc : ∀ x : TorusSite L, ContinuousOn (fun t => φ t ω x) (Set.Ici 0)) (x : Site) :
    Continuous fun t => defect L m g φ t ω x := by
  have hy := continuous_ext φ hc
  have hd : Continuous fun s => langevinDrift m g (ext L φ s ω) x := by
    unfold langevinDrift latticeLaplacian
    fun_prop
  unfold defect
  have := intervalIntegral.continuous_primitive (μ := (volume : Measure ℝ)) (fun a b => hd.intervalIntegrable a b) 0
  exact ((hy x).sub continuous_const).sub this

/-- Equation of the torus solution at the site `x` of the box, in terms of the noise of `ℤ⁴`. -/
theorem defect_ae {L : ℕ} [NeZero L] {m g : ℝ} {μ : Measure (TorusField L)} {P : Measure Ω}
    {ξ : (ℝ × Site → ℝ) → Ω → ℝ} {φ : ℝ → Ω → TorusField L}
    (h : IsTorusLangevinSolution L m g μ (restrictNoise L ξ) φ P) {t : ℝ} (ht : 0 ≤ t) {x : Site}
    (hx : InTorusBox L x) :
    ∀ᵐ ω ∂P, defect L m g φ t ω x = √2 * ξ (timeSiteIndicator t x) ω := by
  filter_upwards [h.integral_eq t ht (toTorusSite L x)] with ω hω
  unfold defect
  rw [ext_apply_of_nonneg φ ht, ext_zero]
  have hint : (∫ s in (0 : ℝ)..t, langevinDrift m g (ext L φ s ω) x) =
      ∫ s in (0 : ℝ)..t, torusLangevinDrift L m g (φ s ω) (toTorusSite L x) := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [Set.uIcc_of_le ht] at hs
    exact drift_ext L m g φ hs.1 ω x
  rw [hint]
  have hn : restrictNoise L ξ (torusTimeSiteIndicator t (toTorusSite L x)) ω =
      ξ (timeSiteIndicator t x) ω := by rw [restrictNoise_apply_indicator L ξ hx t]
  rw [hn] at hω
  linarith

theorem eqOn_of_rational {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ q : ℚ, 0 ≤ (q : ℝ) → f q = g q) : ∀ t : ℝ, 0 ≤ t → f t = g t := by
  intro t ht
  have hcl : t ∈ closure {s : ℝ | ∃ q : ℚ, 0 ≤ (q : ℝ) ∧ s = q} := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show t < t + ε by linarith)
    exact ⟨q, ⟨q, by linarith, rfl⟩, by rw [Real.dist_eq, abs_lt]; constructor <;> linarith⟩
  have hclosed : IsClosed {s : ℝ | f s = g s} := isClosed_eq hf hg
  have : closure {s : ℝ | ∃ q : ℚ, 0 ≤ (q : ℝ) ∧ s = q} ⊆ {s : ℝ | f s = g s} :=
    closure_minimal (fun s ⟨q, hq, hs⟩ => hs ▸ h q hq) hclosed
  exact this hcl

/-- Two tori driven by the same noise: the defects agree on the smaller box at all times. -/
theorem defect_eq_ae {L L' : ℕ} [NeZero L] [NeZero L'] (hLL' : L ≤ L') {m m' g : ℝ}
    {μ : Measure (TorusField L)} {μ' : Measure (TorusField L')} {P : Measure Ω}
    {ξ : (ℝ × Site → ℝ) → Ω → ℝ} {φ : ℝ → Ω → TorusField L} {φ' : ℝ → Ω → TorusField L'}
    (h : IsTorusLangevinSolution L m g μ (restrictNoise L ξ) φ P)
    (h' : IsTorusLangevinSolution L' m' g μ' (restrictNoise L' ξ) φ' P) :
    ∀ᵐ ω ∂P, ∀ x ∈ torusBox L, ∀ t : ℝ, 0 ≤ t → defect L m g φ t ω x = defect L' m' g φ' t ω x := by
  have hq : ∀ᵐ ω ∂P, ∀ (q : ℚ) (x : Site), 0 ≤ (q : ℝ) → x ∈ torusBox L →
      defect L m g φ q ω x = defect L' m' g φ' q ω x := by
    rw [ae_all_iff]; intro q
    rw [ae_all_iff]; intro x
    by_cases hq : 0 ≤ (q : ℝ)
    · by_cases hx : x ∈ torusBox L
      · have hx' : x ∈ torusBox L' := torusBox_mono hLL' hx
        filter_upwards [defect_ae h hq (mem_torusBox.mp hx), defect_ae h' hq (mem_torusBox.mp hx')] with ω h1 h2
        exact fun _ _ => h1.trans h2.symm
      · exact Filter.Eventually.of_forall fun ω hq' hx' => absurd hx' hx
    · exact Filter.Eventually.of_forall fun ω hq' => absurd hq' hq
  filter_upwards [hq, h.continuous, h'.continuous] with ω hω hc hc' x hx t ht
  exact eqOn_of_rational (continuous_defect m g φ hc x) (continuous_defect m' g φ' hc' x)
    (fun q hq0 => hω q x hq0 hx) t ht

/-- **(e.iterate) for two tori** (line 4459): the periodic extensions of two torus solutions with the same noise, the first on
the smaller box, satisfy the pathwise bound of `WalkBounds.Stmt`. -/
theorem walk_pair (hwalk : WalkBounds.Stmt) {L L' : ℕ} [NeZero L] [NeZero L'] (hLL' : L ≤ L') {m m' g : ℝ}
    (hg : 0 ≤ g) {μ : Measure (TorusField L)} {μ' : Measure (TorusField L')} {P : Measure Ω}
    {ξ : (ℝ × Site → ℝ) → Ω → ℝ} {φ : ℝ → Ω → TorusField L} {φ' : ℝ → Ω → TorusField L'}
    (h : IsTorusLangevinSolution L m g μ (restrictNoise L ξ) φ P)
    (h' : IsTorusLangevinSolution L' m' g μ' (restrictNoise L' ξ) φ' P) :
    ∀ᵐ ω ∂P, ∀ t : ℝ, 0 ≤ t → ∀ x ∈ torusBox L,
      |ext L φ t ω x - ext L' φ' t ω x| ≤ Real.exp (|m| * t) * ∑ y ∈ torusBox L,
        (∑' k : ℕ, if siteDistOne x y ≤ k then (8 * t) ^ k / (k.factorial : ℝ) else 0) *
          (|ext L φ 0 ω y - ext L' φ' 0 ω y| + ∫ t' in (0 : ℝ)..t,
            comparisonSource (torusBox L) m m' (ext L φ · ω) (ext L' φ' · ω) t' y) := by
  filter_upwards [defect_eq_ae hLL' h h', h.continuous, h'.continuous] with ω hω hc hc'
  refine hwalk.1 m m' g hg (torusBox L) (ext L φ · ω) (ext L' φ' · ω) (continuous_ext φ hc)
    (continuous_ext φ' hc') ?_
  intro x hx t ht
  have := hω x hx t ht
  unfold defect at this
  have h1 : ∀ s : ℝ, ext L φ s ω = (ext L φ · ω) s := fun _ => rfl
  simpa using this

end Phi44.Proofs.DynExist
