module

public import SigmaModel.Statements.Field.SpinPaths
public import SigmaModel.Proofs.Bg.Laws.Wasserstein.HNegSeparable
public import Mathlib.MeasureTheory.Function.Floor

/-!
# `FieldSpinPaths` (L487–L494, L522, L8246–L8257)



-/

public section

open MeasureTheory
open scoped ENNReal NNReal SchwartzMap

namespace SigmaModel

private theorem measurable_rescaledSite (R : ℕ) (r : ℝ) : Measurable (rescaledSite R r) := by
  have hf : ∀ i : Fin 2, Measurable fun x : E2 => ((⌊r * x i⌋ : ℤ) : ZMod R) := fun i =>
    (measurable_of_countable fun k : ℤ => (k : ZMod R)).comp
      (Int.measurable_floor.comp (by fun_prop))
  exact (hf 0).prodMk (hf 1)

private theorem measurable_spinAt {n R : ℕ} [NeZero R] (r : ℝ) (x : Config (Site R R) n) :
    Measurable fun y : E2 => (x (rescaledSite R r y) : Amb n) :=
  measurable_subtype_coe.comp ((measurable_of_countable x).comp (measurable_rescaledSite R r))

/-- The average of a configuration against an integrable profile is continuous in the
configuration. -/
private theorem continuous_spinAverage {n R : ℕ} [NeZero R] (r c : ℝ)
    {g : E2 → ℝ} (hg : Integrable g) : Continuous fun x : Config (Site R R) n =>
      ∫ y, g y • (c • (x (rescaledSite R r y) : Amb n)) := by
  refine continuous_of_dominated (bound := fun y => |g y| * |c|) ?_ ?_ (hg.abs.mul_const _) ?_
  · intro x
    exact hg.1.smul ((measurable_spinAt r x).const_smul c).aestronglyMeasurable
  · intro x
    refine ae_of_all _ fun y => ?_
    simp [norm_smul]
  · refine ae_of_all _ fun y => ?_
    fun_prop

private theorem integrable_spin {n R : ℕ} [NeZero R] (r c : ℝ) {g : E2 → ℝ} (hg : Integrable g)
    (x : Config (Site R R) n) :
    Integrable fun y => g y • (c • (x (rescaledSite R r y) : Amb n)) := by
  refine (hg.abs.mul_const |c|).mono
    (hg.1.smul ((measurable_spinAt r x).const_smul c).aestronglyMeasurable)
    (ae_of_all _ fun y => ?_)
  simp [norm_smul]

/-- An `L²` function is an element of `H^{-ε}`. -/
private theorem exists_hneg_of_memLp {n : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    {φ : E2 → EuclideanSpace ℂ (Fin n)}
    (hφ : MemLp φ 2 volume) :
    ∃ u : HNeg n ε, ∀ g : 𝓢(E2, ℂ), u.toDistr g = ∫ x, g x • φ x := by
  have h0 : TemperedDistribution.MemSobolev 0 2
      (hφ.toLp φ : 𝓢'(E2, EuclideanSpace ℂ (Fin n))) :=
    TemperedDistribution.memSobolev_zero_iff.mpr ⟨hφ.toLp φ, rfl⟩
  have h1 := h0.mono (s' := -ε) (by linarith)
  refine ⟨h1.toBesselPotentialSpace, fun g => ?_⟩
  rw [TemperedDistribution.MemSobolev.toBesselPotentialSpace_toDistr,
    Lp.toTemperedDistribution_apply]
  refine integral_congr_ae ?_
  filter_upwards [hφ.coeFn_toLp] with x hx
  rw [hx]

/-- A continuous observable of the current and initial spins defines a measurable path. -/
private theorem measurable_configuration_path {n R : ℕ} [NeZero R]
    {Ω : Type} [MeasurableSpace Ω] {β T : ℝ} {P : Measure Ω}
    {q : ℝ≥0 → Ω → Config (Site R R) n} (hq : IsLangevin β R P q)
    {τ : Set.Icc (0 : ℝ) T → ℝ≥0} (hτ : Continuous τ)
    {Y : Type} [TopologicalSpace Y] [SecondCountableTopology Y] [RegularSpace Y]
    (Φ : Config (Site R R) n × Config (Site R R) n → Y) (hΦ : Continuous Φ) :
    ∃ X : Ω → C(Set.Icc (0 : ℝ) T, Y),
      Measurable X ∧ ∀ o t, X o t = Φ (q (τ t) o, q 0 o) := by
  borelize Y
  refine ⟨fun o => ⟨fun t => Φ (q (τ t) o, q 0 o),
    hΦ.comp (((hq.continuous o).comp hτ).prodMk continuous_const)⟩, ?_, fun _ _ => rfl⟩
  rw [ContinuousMap.measurable_iff_eval]
  intro t
  exact hΦ.measurable.comp ((hq.measurable _).prodMk (hq.measurable _))

private theorem memLp_cutoff_site {n R : ℕ} (r : ℝ) {χ : E2 → ℝ}
    (hχ : Continuous χ) (hχc : HasCompactSupport χ) (s : Site R R) (i : Fin n) :
    MemLp (fun y : E2 => (if rescaledSite R r y = s then (χ y : ℂ) else 0) •
      (EuclideanSpace.single i (1 : ℂ) : EuclideanSpace ℂ (Fin n))) 2 volume := by
  have hm : Measurable fun y : E2 => (if rescaledSite R r y = s then (χ y : ℂ) else 0) :=
    Measurable.ite ((measurable_rescaledSite R r) (measurableSet_singleton s))
      (Complex.measurable_ofReal.comp hχ.measurable) measurable_const
  refine (hχ.memLp_of_hasCompactSupport (p := 2) hχc).mono
    (hm.smul_const _).aestronglyMeasurable (ae_of_all _ fun y => ?_)
  by_cases hy : rescaledSite R r y = s <;> simp [hy, norm_smul]

theorem FieldSpinPaths.proof : FieldSpinPaths.Stmt := by
  intro n R _ β r B h hh T Ω _ P q hq
  have hhc : HasCompactSupport h :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E2) 1) fun x hx => by
      rw [mem_closedBall_zero_iff]
      by_contra hn
      exact hx (hh.support x (not_le.mp hn))
  have hhi : Integrable h := hh.smooth.continuous.integrable_of_hasCompactSupport hhc
  set c : ℝ := √(β / mobilityScale n β B) with hc
  let A : Config (Site R R) n → Amb n := fun x =>
    ∫ y, h y • (c • (x (rescaledSite R r y) : Amb n))
  have hA : Continuous A := continuous_spinAverage r c hhi
  have hanch : ∀ o, anchor β r B h (fun t => q t o) = A (q 0 o) := by
    intro o
    simp [A, anchor, rescaledField, hc]
  let τ : Set.Icc (0 : ℝ) T → ℝ≥0 := fun t => ((t : ℝ) * r ^ 2 / β).toNNReal
  have hτ : Continuous τ := by fun_prop
  have hfield (o : Ω) (t : Set.Icc (0 : ℝ) T) (y : E2) :
      anchoredField β r B h (fun t => q t o) (t : ℝ) y =
        c • (q (τ t) o (rescaledSite R r y) : Amb n) - A (q 0 o) := by
    rw [anchoredField, hanch]
    rfl
  constructor
  · intro ε hε χ hχ hχc
    have := Bg.HNegSeparable.proof n ε
    have hχ2 := memLp_cutoff_site (n := n) (R := R) r hχ.continuous hχc
    choose e he using fun s i => exists_hneg_of_memLp hε (hχ2 s i)
    let Φ : Config (Site R R) n × Config (Site R R) n → HNeg n ε := fun z =>
      ∑ s, ∑ i, (((c • (z.1 s : Amb n) - A z.2) i : ℝ) : ℂ) • e s i
    have hΦ : Continuous Φ := by
      refine continuous_finsetSum _ fun s _ => continuous_finsetSum _ fun i _ => ?_
      refine Continuous.smul (Complex.continuous_ofReal.comp ?_) continuous_const
      have : Continuous fun z : Config (Site R R) n × Config (Site R R) n =>
          c • (z.1 s : Amb n) - A z.2 := by fun_prop
      fun_prop
    obtain ⟨X, hXm, hX⟩ := measurable_configuration_path hq hτ Φ hΦ
    refine ⟨X, hXm, fun o t g => ?_⟩
    rw [hX]
    have hint : ∀ s i, Integrable fun y : E2 => g y •
        ((if rescaledSite R r y = s then (χ y : ℂ) else 0) •
          (EuclideanSpace.single i (1 : ℂ) : EuclideanSpace ℂ (Fin n))) := fun s i =>
      memLp_one_iff_integrable.mp ((MemLp.smul (r := 1) (g.memLp 2 volume) (hχ2 s i)).ae_eq
        (ae_of_all _ fun y => Pi.smul_apply' _ _ _))
    have hsum : (Φ (q (τ t) o, q 0 o)).toDistr g =
        ∑ s, ∑ i,
          (((c • (q (τ t) o s : Amb n) - A (q 0 o)) i : ℝ) : ℂ) • (e s i).toDistr g := by
      let ev : HNeg n ε →+ EuclideanSpace ℂ (Fin n) :=
        { toFun := fun u => u.toDistr g, map_zero' := rfl, map_add' := fun _ _ => rfl }
      change ev _ = _
      simp only [Φ, map_sum]
      rfl
    rw [hsum]
    simp only [he, ← integral_smul]
    let F : Site R R → Fin n → E2 → EuclideanSpace ℂ (Fin n) := fun s i y =>
      (((c • (q (τ t) o s : Amb n) - A (q 0 o)) i : ℝ) : ℂ) • g y •
        ((if rescaledSite R r y = s then (χ y : ℂ) else 0) •
          (EuclideanSpace.single i (1 : ℂ) : EuclideanSpace ℂ (Fin n)))
    have hF : ∀ s i, Integrable (F s i) := fun s i =>
      ((hint s i).smul (((c • (q (τ t) o s : Amb n) - A (q 0 o)) i : ℝ) : ℂ)).congr
        (ae_of_all _ fun y => Pi.smul_apply _ _ _)
    have hin : ∑ s, ∑ i, ∫ y, F s i y = ∫ y, ∑ s, ∑ i, F s i y := by
      rw [integral_finsetSum _ fun s _ => integrable_finsetSum _ fun i _ => hF s i]
      exact Finset.sum_congr rfl fun s _ => (integral_finsetSum _ fun i _ => hF s i).symm
    change ∑ s, ∑ i, ∫ y, F s i y = _
    rw [hin]
    simp only [F]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    beta_reduce
    rw [Finset.sum_eq_single (rescaledSite R r y)]
    · rw [hfield]
      ext j
      simp only [ite_true, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, toC, smul_eq_mul,
        PiLp.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ]
      ring
    · intro s _ hs
      simp [Ne.symm hs]
    · simp
  · intro k f hf
    let Φ : Config (Site R R) n × Config (Site R R) n → EuclideanSpace ℝ (Fin k × Fin n) :=
      fun z =>
        WithLp.toLp 2 fun j => (∫ y, f j.1 y • (c • (z.1 (rescaledSite R r y) : Amb n))) j.2 -
          (∫ y, f j.1 y) * A z.2 j.2
    have hΦ : Continuous Φ := by
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_)
      have h1 := continuous_spinAverage (n := n) (R := R) r c (hf j.1)
      have hp : Continuous fun v : Amb n => v j.2 := by fun_prop
      exact (hp.comp (h1.comp continuous_fst)).sub
        (continuous_const.mul (hp.comp (hA.comp continuous_snd)))
    obtain ⟨X, hXm, hX⟩ := measurable_configuration_path hq hτ Φ hΦ
    refine ⟨X, hXm, fun o t i j => ?_⟩
    have e1 : (∫ x, f i x • anchoredField β r B h (fun t => q t o) (t : ℝ) x) =
        (∫ y, f i y • (c • (q (τ t) o (rescaledSite R r y) : Amb n))) -
          (∫ y, f i y) • A (q 0 o) := by
      have i1 := integrable_spin (n := n) (R := R) r c (hf i) (q (τ t) o)
      have i2 : Integrable fun y => f i y • A (q 0 o) := (hf i).smul_const (A (q 0 o))
      have i3 : ∫ y, f i y • A (q 0 o) = (∫ y, f i y) • A (q 0 o) :=
        integral_smul_const (f i) (A (q 0 o))
      calc (∫ x, f i x • anchoredField β r B h (fun t => q t o) (t : ℝ) x)
          = ∫ y, (f i y • (c • (q (τ t) o (rescaledSite R r y) : Amb n)) - f i y • A (q 0 o)) := by
            refine integral_congr_ae (ae_of_all _ fun y => ?_)
            beta_reduce
            rw [hfield, smul_sub]
        _ = _ := by rw [integral_sub i1 i2, i3]
    rw [hX, e1]
    rfl

end SigmaModel
