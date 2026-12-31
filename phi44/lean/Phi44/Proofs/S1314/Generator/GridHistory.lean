module

public import Phi44.Proofs.S1314.Generator.NoisePast
public import Mathlib.Probability.Process.Filtration
import Phi44.Proofs.P1.DynExist.NoiseInc

/-! Measurable histories and continuous representatives at the points of countably many time grids. -/

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal

namespace Phi44.Proofs.Generator

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {m g : ℝ} {μ : Measure Field} {η : (ℝ × Site → ℝ) → Ω → ℝ} {φ : ℝ → Ω → Field}

private abbrev TimeIndex := (ℕ × ℕ) ⊕ (ℕ × ℕ × ℕ)

private noncomputable def indexTime (τ : ℕ → ℕ → ℝ≥0) : TimeIndex → ℝ≥0 :=
  Sum.elim (fun a => τ a.1 a.2) (fun a => min (denseSeq ℝ≥0 a.2.2) (τ a.1 a.2.1))

/-- The continuous version of integrated white noise obtained by subtracting the drift. -/
@[expose] public noncomputable def integratedLatticeNoise (m g : ℝ) (φ : ℝ → Ω → Field) (s : ℝ) (ω : Ω) (x : Site) :=
  (φ s ω x - φ 0 ω x - ∫ r in (0 : ℝ)..s, langevinDrift m g (φ r ω) x) / Real.sqrt 2

private theorem driver_eq_ae (hφ : IsLangevinSolution m g μ η φ P) (s : ℝ≥0) (x : Site) :
    (fun ω => integratedLatticeNoise m g φ s ω x) =ᵐ[P] η (timeSiteIndicator s x) := by
  filter_upwards [hφ.integral_eq s s.2 x] with ω hω
  unfold integratedLatticeNoise
  rw [hω]
  apply (div_eq_iff (Real.sqrt_ne_zero'.2 (by norm_num))).2
  ring

private theorem measurable_history_law (hφ : IsLangevinSolution m g μ η φ P) (s : ℝ≥0) (x : Site) :
    AEMeasurable (η (timeSiteIndicator s x)) P :=
  (hφ.noise.hasLaw _ (DynExist.memLp_timeSiteIndicator s x)).aemeasurable

/-- At the points of any countable system of increasing grids, one can use continuous
versions of the spins and of the integrated noise which are measurable for a filtration
containing the initial field. The next increment is independent of the current
sigma-algebra. -/
public theorem langevin_grid_history [IsProbabilityMeasure P] (hwalk : WalkBounds.Stmt) (hg : 0 ≤ g)
    (hφ : IsLangevinSolution m g μ η φ P) (τ : ℕ → ℕ → ℝ≥0) (hτ : ∀ q, Monotone (τ q)) :
    ∃ (ℱ : ℕ → Filtration ℕ mΩ) (X W : ℝ → Ω → Field) (X₀ : Ω → Field),
      (∀ᵐ ω ∂P, ∀ s, X s ω = φ s ω ∧ W s ω = integratedLatticeNoise m g φ s ω) ∧
      X₀ =ᵐ[P] φ 0 ∧
      (∀ q k, Measurable[ℱ q k] X₀) ∧
      (∀ q k, Measurable[ℱ q k] (X (τ q k))) ∧
      (∀ q k, Measurable[ℱ q k] (W (τ q k))) ∧
      (∀ q k, Indep (ℱ q k) (MeasurableSpace.comap
        (fun ω x => W (τ q (k + 1)) ω x - W (τ q k) ω x) inferInstance) P) ∧
      ∀ q k, (fun ω => W (τ q k) ω) =ᵐ[P] fun ω x => η (timeSiteIndicator (τ q k) x) ω := by
  classical
  let ξ₀ (s : ℝ≥0) (x : Site) := (measurable_history_law hφ s x).mk
  have hξ₀ (s : ℝ≥0) (x : Site) : Measurable (ξ₀ s x) :=
    (measurable_history_law hφ s x).measurable_mk
  let Z₀ := hφ.initial_law.aemeasurable.mk
  have hZ₀ : Measurable Z₀ := hφ.initial_law.aemeasurable.measurable_mk
  choose f hf he using fun (q k : ℕ) (x : Site) => langevin_spin_from_past hwalk hg hφ (τ q k) x
  let τ' := indexTime τ
  let Good (ω : Ω) : Prop :=
    φ 0 ω = Z₀ ω ∧
    (∀ i : TimeIndex, ∀ x : Site,
      η (timeSiteIndicator (τ' i) x) ω = ξ₀ (τ' i) x ω ∧
        integratedLatticeNoise m g φ (τ' i) ω x = ξ₀ (τ' i) x ω) ∧
    ∀ q k x, φ (τ q k) ω x = f q k x (φ 0 ω, pastNoise η (τ q k) ω)
  have hGood : ∀ᵐ ω ∂P, Good ω := by
    refine hφ.initial_law.aemeasurable.ae_eq_mk.and (Eventually.and ?_ ?_)
    · exact ae_all_iff.2 fun i => ae_all_iff.2 fun x =>
        ((measurable_history_law hφ (τ' i) x).ae_eq_mk).and
          ((driver_eq_ae hφ (τ' i) x).trans (measurable_history_law hφ (τ' i) x).ae_eq_mk)
    · exact ae_all_iff.2 fun q => ae_all_iff.2 fun k => ae_all_iff.2 (he q k)
  let A := (toMeasurable P {ω | ¬Good ω})ᶜ
  have hA : MeasurableSet A := (measurableSet_toMeasurable _ _).compl
  have hAa : ∀ᵐ ω ∂P, ω ∈ A := by
    rwa [ae_iff, show {ω | ω ∉ A} = toMeasurable P {ω | ¬Good ω} by simp [A],
      measure_toMeasurable, ← ae_iff]
  have hAG {ω : Ω} (h : ω ∈ A) : Good ω := by
    by_contra hb
    exact h (subset_toMeasurable _ _ hb)
  let I (s : ℝ≥0) := {i : TimeIndex × Site // τ' i.1 ≤ s}
  let H (s : ℝ≥0) (ω : Ω) : Field × (I s → ℝ) × Bool :=
    (Z₀ ω, fun i => ξ₀ (τ' i.val.1) i.val.2 ω, if ω ∈ A then true else false)
  have hHm (s : ℝ≥0) : Measurable (H s) :=
    hZ₀.prodMk ((measurable_pi_iff.mpr fun i => hξ₀ _ _).prodMk
      (Measurable.ite hA measurable_const measurable_const))
  let ℱ : ℕ → Filtration ℕ mΩ := fun q =>
    ⟨fun k => (inferInstance : MeasurableSpace (Field × (I (τ q k) → ℝ) × Bool)).comap (H (τ q k)),
      fun k l hkl => by
        let R (p : Field × (I (τ q l) → ℝ) × Bool) : Field × (I (τ q k) → ℝ) × Bool :=
          (p.1, fun i => p.2.1 ⟨i.val, i.property.trans (hτ q hkl)⟩, p.2.2)
        have hR : Measurable R := measurable_fst.prodMk
          ((measurable_pi_iff.mpr fun i => (measurable_pi_apply
            (⟨i.val, i.property.trans (hτ q hkl)⟩ : I (τ q l))).comp
              (measurable_fst.comp measurable_snd)).prodMk
            (measurable_snd.comp measurable_snd))
        change MeasurableSpace.comap (R ∘ H (τ q l)) inferInstance ≤
          MeasurableSpace.comap (H (τ q l)) inferInstance
        rw [← MeasurableSpace.comap_comp]
        exact MeasurableSpace.comap_mono hR.comap_le,
      fun k => (hHm (τ q k)).comap_le⟩
  let X (s : ℝ) (ω : Ω) := if ω ∈ A then φ s ω else 0
  let W (s : ℝ) (ω : Ω) := if ω ∈ A then integratedLatticeNoise m g φ s ω else 0
  have hAe : ∀ᵐ ω ∂P, ∀ s, X s ω = φ s ω ∧ W s ω = integratedLatticeNoise m g φ s ω := by
    filter_upwards [hAa] with ω hω
    exact fun s => ⟨ite_eq_left hω, ite_eq_left hω⟩
  have hcoord (q k : ℕ) : (fun ω => W (τ q k) ω) =ᵐ[P]
      fun ω x => η (timeSiteIndicator (τ q k) x) ω := by
    filter_upwards [hAa] with ω hω
    funext x
    have H₀ := (hAG hω).2.1 (Sum.inl (q, k)) x
    rw [show W (τ q k) ω = integratedLatticeNoise m g φ (τ q k) ω from ite_eq_left hω]
    simpa only [τ', indexTime, Sum.elim_inl] using H₀.2.trans H₀.1.symm
  refine ⟨ℱ, X, W, Z₀, hAe, hφ.initial_law.aemeasurable.ae_eq_mk.symm,
    fun q k => measurable_fst.comp (comap_measurable (H (τ q k))), ?_, ?_, ?_, hcoord⟩
  · intro q k
    let V (p : Field × (I (τ q k) → ℝ) × Bool) (n : ℕ) (x : Site) :=
      p.2.1 ⟨(Sum.inr (q, k, n), x), min_le_right _ _⟩
    have hV : Measurable V := measurable_pi_iff.mpr fun n => measurable_pi_iff.mpr fun x =>
      (measurable_pi_apply (⟨(Sum.inr (q, k, n), x), min_le_right _ _⟩ : I (τ q k))).comp
        (measurable_fst.comp measurable_snd)
    let _ : MeasurableSpace Ω := ℱ q k
    apply Measurable.of_eval
    intro x
    let F (p : Field × (I (τ q k) → ℝ) × Bool) :=
      if p.2.2 = true then f q k x (p.1, V p) else 0
    have hF : Measurable F := Measurable.ite
      ((measurable_snd.comp measurable_snd) (measurableSet_singleton true))
      ((hf q k x).comp (measurable_fst.prodMk hV)) measurable_const
    have hEq : (fun ω => X (τ q k) ω x) = F ∘ H (τ q k) := by
      funext ω
      by_cases hw : ω ∈ A
      · have hv : V (H (τ q k) ω) = pastNoise η (τ q k) ω := by
          funext n y
          exact ((hAG hw).2.1 (Sum.inr (q, k, n)) y).1.symm
        have h := (hAG hw).2.2 q k x
        rw [(hAG hw).1, ← hv] at h
        simpa only [X, F, Function.comp_apply, H, hw, ↓reduceIte] using h
      · simp only [X, F, Function.comp_apply, H, hw, ↓reduceIte, Bool.false_eq_true, Pi.zero_apply]
    rw [hEq]
    exact hF.comp (comap_measurable (H (τ q k)))
  · intro q k
    let _ : MeasurableSpace Ω := ℱ q k
    apply Measurable.of_eval
    intro x
    let i : I (τ q k) := ⟨(Sum.inl (q, k), x), le_rfl⟩
    let F (p : Field × (I (τ q k) → ℝ) × Bool) := if p.2.2 = true then p.2.1 i else 0
    have hF : Measurable F := Measurable.ite
      ((measurable_snd.comp measurable_snd) (measurableSet_singleton true))
      ((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)) measurable_const
    have hEq : (fun ω => W (τ q k) ω x) = F ∘ H (τ q k) := by
      funext ω
      by_cases hw : ω ∈ A
      · simpa only [W, F, Function.comp_apply, H, hw, ↓reduceIte, i, τ', indexTime, Sum.elim_inl] using
          (hAG hw).2.1 (Sum.inl (q, k)) x |>.2
      · simp only [W, F, Function.comp_apply, H, hw, ↓reduceIte, Bool.false_eq_true, Pi.zero_apply]
    rw [hEq]
    exact hF.comp (comap_measurable (H (τ q k)))
  · intro q k
    let s := τ q k
    let t := τ q (k + 1)
    let Δ (ω : Ω) (x : Site) := η (timeSiteIndicator t x) ω - η (timeSiteIndicator s x) ω
    have hI := future_increments_indep hφ (hτ q (Nat.le_succ k))
      (fun i : I s => τ' i.val.1) (fun i => i.property) (fun i => i.val.2)
    let liftFlag (p : Field × (I s → ℝ)) : Field × (I s → ℝ) × Bool := (p.1, p.2, true)
    have hF : Measurable liftFlag :=
      measurable_fst.prodMk (measurable_snd.prodMk measurable_const)
    have hL : (fun ω => liftFlag (φ 0 ω, fun (i : I s) => η (timeSiteIndicator
        (τ' i.val.1) i.val.2) ω)) =ᵐ[P] H s := by
      filter_upwards [hAa] with ω hω
      have hh := hAG hω
      have hx : (fun (i : I s) => η (timeSiteIndicator (τ' i.val.1) i.val.2) ω) =
          fun i => ξ₀ (τ' i.val.1) i.val.2 ω := funext fun i => (hh.2.1 i.val.1 i.val.2).1
      simp only [liftFlag, H, hω, ↓reduceIte, hh.1, hx]
    have hΔ : Δ =ᵐ[P] fun ω x => W t ω x - W s ω x := by
      filter_upwards [hcoord q k, hcoord q (k + 1)] with ω h1 h2
      simp only [Δ, t, s, h1, h2]
    exact (hI.comp hF measurable_id).congr hL hΔ

end Phi44.Proofs.Generator
