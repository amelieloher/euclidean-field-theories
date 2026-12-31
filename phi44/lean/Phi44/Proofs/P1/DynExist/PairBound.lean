module

public import Phi44.Proofs.P1.DynExist.PairEstimate
import Mathlib.Probability.HasLaw

/-!
# The second moment of the pathwise bound

`𝔼 Rpath² ≤ (e^{2|λ|T} ∑ w) ∑_y w_y (2 𝔼|ψ_M(y) − ψ_{M'}(y)|² + 2T² (2(λ_M − λ_{M'})² C + 64 C bdry_y))`.
-/

@[expose] public section

open MeasureTheory Filter ProbabilityTheory
open scoped ENNReal Topology

namespace Phi44.Proofs.DynExist

variable {Ω : Type*} [MeasurableSpace Ω] {L : ℕ → ℕ} [∀ M, NeZero (L M)]

/-- A sequence of stationary torus solutions driven by restrictions of one noise, with second moments bounded by `C`. -/
structure TorusSys (P : Measure Ω) (ξ : (ℝ × Site → ℝ) → Ω → ℝ) (lam : ℕ → ℝ) (g : ℝ)
    (φT : (M : ℕ) → ℝ → Ω → TorusField (L M)) (C : ℝ) : Prop where
  sol : ∀ M, IsTorusLangevinSolution (L M) (lam M) g (torusGibbs (L M) (lam M) g) (restrictNoise (L M) ξ)
    (φT M) P
  law : ∀ M t, 0 ≤ t → HasLaw (φT M t) (torusGibbs (L M) (lam M) g) P
  C_nonneg : 0 ≤ C
  moment : ∀ M (z : TorusSite (L M)), ∫⁻ φ, ENNReal.ofReal (φ z ^ 2) ∂torusGibbs (L M) (lam M) g ≤ ENNReal.ofReal C
  mono : ∀ M M', M ≤ M' → L M ≤ L M'

variable {P : Measure Ω} {ξ : (ℝ × Site → ℝ) → Ω → ℝ} {lam : ℕ → ℝ} {g : ℝ}
  {φT : (M : ℕ) → ℝ → Ω → TorusField (L M)} {C : ℝ}

theorem TorusSys.aemeasurable_ext (h : TorusSys P ξ lam g φT C) (M : ℕ) {s : ℝ} (hs : 0 ≤ s) (z : Site) :
    AEMeasurable (fun ω => ext (L M) (φT M) s ω z) P := by
  have : (fun ω => ext (L M) (φT M) s ω z) = fun ω => φT M s ω (toTorusSite (L M) z) :=
    funext fun ω => ext_apply_of_nonneg _ hs ω z
  rw [this]
  exact (measurable_pi_apply _).comp_aemeasurable (h.law M s hs).aemeasurable

theorem TorusSys.moment_ext (h : TorusSys P ξ lam g φT C) (M : ℕ) {s : ℝ} (hs : 0 ≤ s) (z : Site) :
    ∫⁻ ω, ENNReal.ofReal (ext (L M) (φT M) s ω z ^ 2) ∂P ≤ ENNReal.ofReal C := by
  have : (fun ω => ENNReal.ofReal (ext (L M) (φT M) s ω z ^ 2)) =
      fun ω => (fun φ : TorusField (L M) => ENNReal.ofReal (φ (toTorusSite (L M) z) ^ 2)) (φT M s ω) :=
    funext fun ω => by rw [ext_apply_of_nonneg _ hs ω z]
  rw [this, ← lintegral_map' (f := fun φ : TorusField (L M) => ENNReal.ofReal (φ (toTorusSite (L M) z) ^ 2))
    (by rw [(h.law M s hs).map_eq]; exact (by fun_prop : Measurable _).aemeasurable)
    (h.law M s hs).aemeasurable, (h.law M s hs).map_eq]
  exact h.moment M _

omit [MeasurableSpace Ω] [∀ M, NeZero (L M)] in
/-- The source at the time `s`, as `srcFn` of the extended fields. -/
theorem comparisonSource_eq_srcFn (M M' : ℕ) (φT : (M : ℕ) → ℝ → Ω → TorusField (L M)) (lam : ℕ → ℝ) {s : ℝ}
    (y : Site) (ω : Ω) :
    comparisonSource (torusBox (L M)) (lam M) (lam M') (ext (L M) (φT M) · ω) (ext (L M') (φT M') · ω) s y =
      srcFn (torusBox (L M)) (lam M - lam M') (fun z ω => ext (L M) (φT M) s ω z)
        (fun z ω => ext (L M') (φT M') s ω z) y ω := by
  rw [comparisonSource_eq]
  rfl

theorem TorusSys.lintegral_source (h : TorusSys P ξ lam g φT C) (M M' : ℕ) {s : ℝ} (hs : 0 ≤ s) (y : Site) :
    ∫⁻ ω, ENNReal.ofReal (comparisonSource (torusBox (L M)) (lam M) (lam M')
        (ext (L M) (φT M) · ω) (ext (L M') (φT M') · ω) s y ^ 2) ∂P ≤
      ENNReal.ofReal (2 * (lam M - lam M') ^ 2 * C + 64 * C * bdry (torusBox (L M)) y) := by
  simp_rw [comparisonSource_eq_srcFn M M' φT lam y]
  exact lintegral_srcFn_sq_le _ _ (fun z => h.aemeasurable_ext M hs z) (fun z => h.aemeasurable_ext M' hs z)
    h.C_nonneg (fun z => h.moment_ext M hs z) (fun z => h.moment_ext M' hs z) y

theorem TorusSys.aemeasurable_source (h : TorusSys P ξ lam g φT C) (M M' : ℕ) {s : ℝ} (hs : 0 ≤ s) (y : Site) :
    AEMeasurable (fun ω => comparisonSource (torusBox (L M)) (lam M) (lam M')
        (ext (L M) (φT M) · ω) (ext (L M') (φT M') · ω) s y) P := by
  simp_rw [comparisonSource_eq_srcFn M M' φT lam y]
  exact aemeasurable_srcFn _ _ (fun z => h.aemeasurable_ext M hs z) (fun z => h.aemeasurable_ext M' hs z) y

theorem TorusSys.continuous_source (h : TorusSys P ξ lam g φT C) (M M' : ℕ) (y : Site) :
    ∀ᵐ ω ∂P, Continuous fun s => comparisonSource (torusBox (L M)) (lam M) (lam M')
        (ext (L M) (φT M) · ω) (ext (L M') (φT M') · ω) s y := by
  filter_upwards [(h.sol M).continuous, (h.sol M').continuous] with ω hc hc'
  exact continuous_comparisonSource _ _ _ (continuous_ext _ hc) (continuous_ext _ hc') y

theorem TorusSys.aemeasurable_Rpath (h : TorusSys P ξ lam g φT C) (M M' : ℕ) (x : Site) {T : ℝ} (hT : 0 ≤ T) :
    AEMeasurable (Rpath φT lam M M' x T) P := by
  unfold Rpath
  refine AEMeasurable.const_mul (Finset.aemeasurable_fun_sum _ fun y _ => AEMeasurable.const_mul ?_ _) _
  refine (((h.aemeasurable_ext M le_rfl y).sub (h.aemeasurable_ext M' le_rfl y)).norm).add ?_
  refine aemeasurable_intervalIntegral hT ?_ fun s hs => h.aemeasurable_source M M' hs.1 y
  filter_upwards [h.continuous_source M M' y] with ω hω using hω.continuousOn

theorem TorusSys.lintegral_Rpath_sq_le (h : TorusSys P ξ lam g φT C) (M M' : ℕ) (x : Site) {T : ℝ} (hT : 0 ≤ T) :
    ∫⁻ ω, ENNReal.ofReal (Rpath φT lam M M' x T ω ^ 2) ∂P ≤
      ENNReal.ofReal (Real.exp (|lam M| * T) ^ 2 * ∑ y ∈ torusBox (L M), expTail T (siteDistOne x y)) *
        ∑ y ∈ torusBox (L M), ENNReal.ofReal (expTail T (siteDistOne x y)) *
          (2 * ∫⁻ ω, ENNReal.ofReal ((ext (L M) (φT M) 0 ω y - ext (L M') (φT M') 0 ω y) ^ 2) ∂P +
            2 * (ENNReal.ofReal (T ^ 2) *
              ENNReal.ofReal (2 * (lam M - lam M') ^ 2 * C + 64 * C * bdry (torusBox (L M)) y))) := by
  have hb := fun y => lintegral_sq_intervalIntegral_le (P := P) hT
    (q := fun s ω => comparisonSource (torusBox (L M)) (lam M) (lam M') (ext (L M) (φT M) · ω)
      (ext (L M') (φT M') · ω) s y)
    (by filter_upwards [h.continuous_source M M' y] with ω hω using hω.continuousOn)
    (fun s hs => h.aemeasurable_source M M' hs.1 y)
    (B := ENNReal.ofReal (2 * (lam M - lam M') ^ 2 * C + 64 * C * bdry (torusBox (L M)) y))
    (fun s hs => h.lintegral_source M M' hs.1 y)
  have := lintegral_weighted_sq_le (P := P) (torusBox (L M)) (w := fun y => expTail T (siteDistOne x y))
    (fun y => expTail_nonneg hT _) (c := Real.exp (|lam M| * T))
    (a := fun y ω => |ext (L M) (φT M) 0 ω y - ext (L M') (φT M') 0 ω y|)
    (b := fun y ω => ∫ t' in (0 : ℝ)..T, comparisonSource (torusBox (L M)) (lam M) (lam M')
      (ext (L M) (φT M) · ω) (ext (L M') (φT M') · ω) t' y)
    (fun y => ((h.aemeasurable_ext M le_rfl y).sub (h.aemeasurable_ext M' le_rfl y)).norm)
    (fun y => aemeasurable_intervalIntegral hT
      (by filter_upwards [h.continuous_source M M' y] with ω hω using hω.continuousOn)
      (fun s hs => h.aemeasurable_source M M' hs.1 y))
    (Ea := fun y => ∫⁻ ω, ENNReal.ofReal ((ext (L M) (φT M) 0 ω y - ext (L M') (φT M') 0 ω y) ^ 2) ∂P)
    (Eb := fun y => ENNReal.ofReal (T ^ 2) *
      ENNReal.ofReal (2 * (lam M - lam M') ^ 2 * C + 64 * C * bdry (torusBox (L M)) y))
    (fun y => by simp only [sq_abs]; exact le_rfl) (fun y => hb y)
  exact this

end Phi44.Proofs.DynExist
