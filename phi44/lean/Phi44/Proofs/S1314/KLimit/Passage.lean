module

public import Phi44.Proofs.S1314.KLimit.Process
public import Phi44.Proofs.S1314.KLimit.Comparison
public import Phi44.Statements.S1314.DynLimit
import Phi44.Proofs.S1314.KLimit.Derivative

/-!
# Limit of the torus correlation identity

Apply the deterministic walk comparison to the coupled dynamics, then
differentiate the limit of their time-integrated identities (line 4539).
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace Phi44.Proofs.KLimit

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {L : ℕ → ℕ} [∀ M, NeZero (L M)] {m : ℕ → ℝ} {g : ℝ}
    {φ : ℝ → Ω → Field} {u : ∀ M, ℝ → Ω → TorusField (L M)}

omit [IsProbabilityMeasure P] [∀ M, NeZero (L M)] in
private theorem convergence_of_coupled_correlations
    (hmφ : ∀ t, 0 ≤ t → ∀ x, AEMeasurable (fun ω => φ t ω x) P)
    (hmu : ∀ M t, 0 ≤ t → ∀ x, AEMeasurable (fun ω => u M t ω x) P)
    (hφ : ∀ T, 0 ≤ T → ∃ A : ℝ≥0∞, A < ⊤ ∧ ∀ t ∈ Icc 0 T, ∀ x,
      eLpNorm (fun ω => φ t ω x) 2 P ≤ A)
    {B : ℝ≥0∞} (hB : B < ⊤)
    (hu : ∀ M t, 0 ≤ t → ∀ x, eLpNorm (fun ω => u M t ω x) 2 P ≤ B)
    (hconv : ∀ T, 0 ≤ T → ∀ x : Site,
      Tendsto (fun M => ⨆ t ∈ Icc 0 T, ∫⁻ ω,
        ‖u M t ω (toTorusSite (L M) x) - φ t ω x‖ₑ ^ 2 ∂P) atTop (𝓝 0)) :
    ∀ t, 0 ≤ t → ∀ x : Site,
      Tendsto (fun M => torusDynCorrelation (u M) P t (toTorusSite (L M) x)) atTop (𝓝 (dynCorrelation φ P t x)) := by
  intro t ht x
  obtain ⟨A, hA, hφA⟩ := hφ t ht
  let V (x : Site) (s : ℝ) (M : ℕ) :=
    eLpNorm ((fun ω => u M s ω (toTorusSite (L M) x)) - (fun ω => φ s ω x)) 2 P
  have hV {s : ℝ} (hs : s ∈ Icc 0 t) (x : Site) : Tendsto (V x s) atTop (𝓝 0) := by
    have hh := (hconv t ht x).ennrpow_const (1 / (2 : ℝ))
    rw [ENNReal.zero_rpow_of_pos (by norm_num)] at hh
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh (fun _ => bot_le) fun M => ?_
    unfold V
    rw [eLpNorm_two_eq ((hmu M s hs.1 _).sub (hmφ s hs.1 x))]
    exact ENNReal.rpow_le_rpow (le_iSup₂ (f := fun r _ => ∫⁻ ω,
      ‖u M r ω (toTorusSite (L M) x) - φ r ω x‖ₑ ^ 2 ∂P) s hs) (by norm_num)
  have he := (ENNReal.Tendsto.mul_const (b := B) (hV (left_mem_Icc.mpr ht) 0) (Or.inr hB.ne)).add
    (ENNReal.Tendsto.const_mul (a := A) (hV (right_mem_Icc.mpr ht) x) (Or.inr hA.ne))
  rw [zero_mul, mul_zero, add_zero] at he
  rw [EMetric.tendsto_nhds]
  intro ε hε
  filter_upwards [he.eventually (eventually_lt_nhds hε)] with M hM
  have hpφ (s : ℝ) (hs : s ∈ Icc 0 t) (y : Site) : MemLp (fun ω => φ s ω y) 2 P :=
    (hφA s hs y).trans_lt hA
  have hpu (s : ℝ) (hs : 0 ≤ s) (y : TorusSite (L M)) : MemLp (fun ω => u M s ω y) 2 P :=
    (hu M s hs y).trans_lt hB
  have h0 : toTorusSite (L M) (0 : Site) = 0 := by ext i; simp [toTorusSite]
  refine (edist_correlation_le (hpu 0 le_rfl 0) (hpu t ht _) (hpφ 0 ⟨le_rfl, ht⟩ 0)
    (hpφ t ⟨ht, le_rfl⟩ x)).trans_lt ?_
  refine lt_of_le_of_lt ?_ hM
  unfold V
  rw [h0]
  gcongr
  · exact hu M t ht _
  · exact hφA 0 ⟨le_rfl, ht⟩ 0

/-- On the common space of the coupled dynamics, the limiting correlation derivative
is the expected first variation and the torus kernels converge uniformly on compact time intervals. -/
public theorem coupled_kernel_limit
    (hKernel : KernelTorus.Stmt) (hCompare : TorusLatticeWalkComparison.Stmt)
    (hSeries : LatticeWalkSeriesDomain.Stmt) (hStationary : TorusLangevinStationaryReversible.Stmt)
    (hg : 0 < g) (hL : Tendsto L atTop atTop) (hm : Tendsto m atTop (𝓝 (criticalMass g)))
    {ξ : (ℝ × Site → ℝ) → Ω → ℝ} (hφ : IsCriticalLangevin g ξ φ P)
    (hφm : ∀ t, 0 ≤ t → AEMeasurable (φ t) P)
    (hsol : ∀ M, IsTorusLangevinSolution (L M) (m M) g (torusGibbs (L M) (m M) g)
      (restrictNoise (L M) ξ) (u M) P)
    (hB : ∃ B : ℝ≥0∞, B < ⊤ ∧ ∀ M z,
      ∫⁻ ψ, ENNReal.ofReal (ψ z ^ 2) ∂torusGibbs (L M) (m M) g ≤ B)
    (hA : ∀ T, 0 ≤ T → ∃ A : ℝ≥0∞, A < ⊤ ∧ ∀ x,
      ∫⁻ ω, ⨆ s ∈ Icc 0 T, ENNReal.ofReal (φ s ω x ^ 2) ∂P ≤ A)
    (hconv : ∀ T, 0 ≤ T → ∀ x : Site, Tendsto (fun M => ⨆ t ∈ Icc 0 T, ∫⁻ ω,
      ‖u M t ω (toTorusSite (L M) x) - φ t ω x‖ₑ ^ 2 ∂P) atTop (𝓝 0)) :
    (∀ t, 0 ≤ t → ∀ x : Site,
      Integrable (fun ω => φ 0 ω 0 * φ t ω x) P ∧
      HasDerivWithinAt (fun s => dynCorrelation φ P s x) (-dynKernel φ P t x) (Ici 0) t ∧
      dynKernel φ P t x = ∫ ω, spinVariation (criticalMass g) g φ t ω x ∂P) ∧
    ∀ T, 0 ≤ T → ∀ x : Site,
      TendstoUniformlyOn (fun M t => torusDynKernel (u M) P t (toTorusSite (L M) x))
        (fun t => dynKernel φ P t x) atTop (Icc 0 T) := by
  let massC := criticalMass g
  let U M := potential (m M) g (u M)
  let V := potential massC g φ
  let v := spinVariation massC g φ
  have hK M := hKernel (L M) (m M) g hg Ω P (restrictNoise (L M) ξ) (u M) (hsol M)
  choose w hw using fun M => (hK M).1
  have hst (M : ℕ) (s : ℝ) (hs : 0 ≤ s) : HasLaw (u M s) (torusGibbs (L M) (m M) g) P :=
    (hStationary (L M) (m M) g hg Ω P (restrictNoise (L M) ξ) (u M) (hsol M)).1 s hs
  have hum (M : ℕ) (s : ℝ) (hs : 0 ≤ s) (z : TorusSite (L M)) :
      AEMeasurable (fun ω => u M s ω z) P :=
    (measurable_pi_apply z).comp_aemeasurable (hst M s hs).aemeasurable
  have hφm' (s : ℝ) (hs : 0 ≤ s) (z : Site) : AEMeasurable (fun ω => φ s ω z) P :=
    (measurable_pi_apply z).comp_aemeasurable (hφm s hs)
  obtain ⟨B, hB, hB'⟩ := hB
  have huB (M : ℕ) (s : ℝ) (hs : 0 ≤ s) (z : TorusSite (L M)) :
      eLpNorm (fun ω => u M s ω z) 2 P ≤ B ^ (1 / (2 : ℝ)) := by
    apply eLpNorm_two_le_of_lintegral_sq_le (hum M s hs z)
    have hmeas : Measurable (fun ψ : TorusField (L M) => ENNReal.ofReal (ψ z ^ 2)) := by fun_prop
    exact ((hst M s hs).lintegral_comp hmeas.aemeasurable).le.trans (hB' M z)
  have hφA (T : ℝ) (hT : 0 ≤ T) : ∃ A : ℝ≥0∞, A < ⊤ ∧ ∀ t ∈ Icc 0 T, ∀ z,
      eLpNorm (fun ω => φ t ω z) 2 P ≤ A := by
    obtain ⟨A, hA₁, hA₂⟩ := hA T hT
    refine ⟨A ^ (1 / (2 : ℝ)), ENNReal.rpow_lt_top_of_nonneg (by norm_num) hA₁.ne, fun t ht z => ?_⟩
    exact eLpNorm_two_le_of_lintegral_sq_le (hφm' t ht.1 z)
      ((lintegral_mono fun ω => le_iSup₂ t ht).trans (hA₂ z))
  have hBr : B ^ (1 / (2 : ℝ)) < ⊤ := ENNReal.rpow_lt_top_of_nonneg (by norm_num) hB.ne
  have hcorr := convergence_of_coupled_correlations hφm' hum hφA hBr huB hconv
  have hVu : ∀ᵐ ω ∂P, IsLatticeWalkSolution (fun s => V s ω) (fun s => v s ω) ∧
      ∀ T, weightedPathSize (fun s => v s ω) T < ⊤ := spinVariation_solution hg.le hφ.continuous
  have hVi (s : ℝ) (hs : 0 ≤ s) (z : Site) : Integrable (fun ω => v s ω z) P :=
    spinVariation_integrable hSeries hg.le hφ.continuous hφm' hs z
  have hUw (M : ℕ) : ∀ᵐ ω ∂P, (∀ z, ContinuousOn (fun s => U M s ω z) (Ici 0)) ∧
      (∀ s, 0 ≤ s → ∀ z, m M ≤ U M s ω z) ∧ IsTorusWalkSolution (L M) (fun s => U M s ω) (fun s => w M s ω) := by
    filter_upwards [(hsol M).continuous, (hw M).1] with ω hω hsolw
    refine ⟨potential_continuousOn hω, fun s _ z => potential_lower hg.le (u M) s ω z, ?_⟩
    change IsTorusWalkSolution (L M) (fun s => potential (m M) g (u M) s ω) (fun s => w M s ω)
    unfold potential
    exact hsolw
  have hwi (M : ℕ) (s : ℝ) (hs : 0 ≤ s) (z : TorusSite (L M)) :
      Integrable (fun ω => w M s ω z) P := ((hw M).2 s hs z).1
  have hVar (T : ℝ) (hT : 0 ≤ T) (x : Site) :
      TendstoUniformlyOn (fun M t => ∫ ω, w M t ω (toTorusSite (L M) x) ∂P)
        (fun t => ∫ ω, v t ω x ∂P) atTop (Icc 0 T) := by
    obtain ⟨D, hD⟩ := hm.norm.bddAbove_range
    have hmass (M : ℕ) : |m M| + |massC| ≤ D + |massC| := add_le_add (hD ⟨M, rfl⟩) le_rfl
    obtain ⟨A, hA₁, hA₂⟩ := hφA T hT
    let E (M : ℕ) (z : Site) := (⨆ t ∈ Icc 0 T, ∫⁻ ω,
      ‖u M t ω (toTorusSite (L M) z) - φ t ω z‖ₑ ^ 2 ∂P) ^ (1 / (2 : ℝ))
    let b (M : ℕ) (z : Site) :=
      ENNReal.ofReal |m M - massC| + ENNReal.ofReal (3 * g) * (E M z * (B ^ (1 / (2 : ℝ)) + A))
    refine tendstoUniformlyOn_variation (V := V) hCompare hSeries hL hmass hUw ?_ ?_ ?_ hwi hVi hT b ?_ ?_ x
    · filter_upwards [hφ.continuous, hVu] with ω hω hu
      exact ⟨potential_continuousOn hω, fun s _ z => potential_lower hg.le φ s ω z, hu.1, fun s _ => hu.2 s⟩
    · exact fun M s hs z => potential_aemeasurable (hum M s hs z)
    · exact fun s hs z => potential_aemeasurable (hφm' s hs z)
    · intro M s hs z
      refine (lintegral_potential_sub_le hg.le (hum M s hs.1 _) (hφm' s hs.1 z)).trans ?_
      unfold b
      gcongr
      · rw [eLpNorm_two_eq ((hum M s hs.1 _).sub (hφm' s hs.1 z))]
        exact ENNReal.rpow_le_rpow (le_iSup₂ (f := fun r _ => ∫⁻ ω,
          ‖u M r ω (toTorusSite (L M) z) - φ r ω z‖ₑ ^ 2 ∂P) s hs) (by norm_num)
      · exact huB M s hs.1 _
      · exact hA₂ s hs z
    · intro z
      have hE := (hconv T hT z).ennrpow_const (1 / (2 : ℝ))
      rw [ENNReal.zero_rpow_of_pos (by norm_num)] at hE
      have hδ := ENNReal.tendsto_ofReal ((hm.sub_const massC).abs)
      rw [sub_self, abs_zero, ENNReal.ofReal_zero] at hδ
      have hab := ENNReal.Tendsto.mul_const (b := B ^ (1 / (2 : ℝ)) + A) hE
        (Or.inr (ENNReal.add_ne_top.mpr ⟨hBr.ne, hA₁.ne⟩))
      rw [zero_mul] at hab
      have hc := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (3 * g)) hab (Or.inr ENNReal.ofReal_ne_top)
      rw [mul_zero] at hc
      simpa only [add_zero] using hδ.add hc
  have hderiv (t : ℝ) (ht : 0 ≤ t) (x : Site) :
      HasDerivWithinAt (fun s => dynCorrelation φ P s x) (-(∫ ω, v t ω x ∂P)) (Ici 0) t := by
    refine hasDerivWithinAt_of_kernel_limit (fun s hs => hcorr s hs x)
      (fun T hT => uniformContinuous_neg.comp_tendstoUniformlyOn (hVar T hT x))
      (fun M => (continuousOn_expected_torusVariation (hUw M) (hwi M) _).neg) ?_ ht
    intro M s hs
    change HasDerivWithinAt (fun r => torusDynCorrelation (u M) P r (toTorusSite (L M) x))
      (-(∫ ω, w M s ω (toTorusSite (L M) x) ∂P)) (Ici 0) s
    rw [← ((hw M).2 s hs (toTorusSite (L M) x)).2]
    exact ((hK M).2.1 s hs (toTorusSite (L M) x)).2
  have hval (t : ℝ) (ht : 0 ≤ t) (x : Site) :
      dynKernel φ P t x = ∫ ω, v t ω x ∂P := by
    rw [dynKernel, (hderiv t ht x).derivWithin (uniqueDiffOn_Ici _ _ ht), neg_neg]
  refine ⟨fun t ht x => ⟨?_, ?_, hval t ht x⟩, fun T hT x => ?_⟩
  · obtain ⟨A, hA₁, hA₂⟩ := hφA t ht
    have hp (s : ℝ) (hs : s ∈ Icc 0 t) (z : Site) : MemLp (fun ω => φ s ω z) 2 P :=
      (hA₂ s hs z).trans_lt hA₁
    exact (hp 0 ⟨le_rfl, ht⟩ 0).integrable_mul (hp t ⟨ht, le_rfl⟩ x)
  · rw [hval t ht x]
    exact hderiv t ht x
  · refine ((hVar T hT x).congr (Filter.Eventually.of_forall fun M t ht =>
      ((hw M).2 t ht.1 (toTorusSite (L M) x)).2.symm)).congr_right ?_
    exact fun t ht => (hval t ht.1 x).symm

end Phi44.Proofs.KLimit
