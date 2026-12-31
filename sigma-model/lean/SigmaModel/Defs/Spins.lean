module

public import Mathlib.Data.ZMod.ValMinAbs
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Spins, sites and the Gibbs laws (paper, Section "Setting", L196–L244)

* `Amb n = ℝ^n`, `Sph n` its unit sphere, `sphUnif n` the uniform probability measure `ω_d`, `d = n - 1`.
* `Site t w = ℤ/t × ℤ/w`. Since `ZMod 0 = ℤ`, the plane `ℤ²` is `Site 0 0` and every definition below
  that does not sum over all sites serves the tori and the plane alike.
* A bond is a pair `(x, μ)`: it joins `x` to `x + step μ`. For periods at least three each bond of the
  torus is counted once, as in (e.law), L203. Sides one and two would give loops or double bonds; the
  statements exclude them, as the paper does (L200).
* `torusLaw`, `partitionFn`: the law `μ_{t,w}` and `Z_β(t,w)` for product probability measure.
* `condLaw β Q η`: the conditional law of the spins in `Q` given the spins `η` off `Q`, as an explicit
  density (L240). It uses only the bonds that meet `Q`, so it is defined on the plane too.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel

/-- The ambient space `ℝ^n` of one spin. -/
abbrev Amb (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)

/-- The spin space `𝕊^d ⊂ ℝ^n`, `d = n - 1` (L199). -/
abbrev Sph (n : ℕ) : Type := Metric.sphere (0 : Amb n) 1

/-- A measure divided by its total mass. The statements use it only for finite nonzero measures. -/
noncomputable def normalize {α : Type*} [MeasurableSpace α] (ν : Measure α) : Measure α :=
  (ν Set.univ)⁻¹ • ν

/-- Uniform probability measure `ω_d` on the sphere (L208). -/
noncomputable def sphUnif (n : ℕ) : Measure (Sph n) :=
  normalize (volume : Measure (Amb n)).toSphere

/-- Spin configurations on a set of sites. -/
abbrev Config (ι : Type*) (n : ℕ) : Type _ := ι → Sph n

/-- Sites of the torus of periods `t, w`; the plane `ℤ²` for `t = w = 0` (L200–L201). -/
abbrev Site (t w : ℕ) : Type := ZMod t × ZMod w

/-- The two unit steps `e₁, e₂`. -/
def step (t w : ℕ) : Fin 2 → Site t w := ![(1, 0), (0, 1)]

/-- Graph distance (L209) on a torus with both periods at least three, or on `ℤ²`. -/
def siteDist {t w : ℕ} (x y : Site t w) : ℕ :=
  (x.1 - y.1).valMinAbs.natAbs + (x.2 - y.2).valMinAbs.natAbs

/-- Energy of the bond from `x` in direction `i`, times `β` (L206). -/
noncomputable def bondEnergy {n t w : ℕ} (β : ℝ) (q : Config (Site t w) n) (x : Site t w)
    (i : Fin 2) : ℝ :=
  β / 2 * ‖((q x : Sph n) : Amb n) - (q (x + step t w i) : Sph n)‖ ^ 2

/-- Base points of the bonds in direction `i` which meet the set `Q`. -/
def bondsMeeting {t w : ℕ} (Q : Finset (Site t w)) (i : Fin 2) : Finset (Site t w) :=
  Q ∪ Q.image fun x => x - step t w i

/-- `β` times the energy of all bonds which meet `Q`, each counted once. For `Q` the whole torus it is
`𝒱` of (e.law), L206. -/
noncomputable def energyOn {n t w : ℕ} (β : ℝ) (Q : Finset (Site t w)) (q : Config (Site t w) n) : ℝ :=
  ∑ i : Fin 2, ∑ x ∈ bondsMeeting Q i, bondEnergy β q x i

/-- The total energy `𝒱` on a torus. -/
noncomputable def torusEnergy {n t w : ℕ} [NeZero t] [NeZero w] (β : ℝ) (q : Config (Site t w) n) : ℝ :=
  energyOn β Finset.univ q

/-- Product probability measure on the spins of a finite set of sites. -/
noncomputable def productUnif (ι : Type*) [Fintype ι] (n : ℕ) : Measure (Config ι n) :=
  Measure.pi fun _ => sphUnif n

/-- The law on the torus of periods `t, w`; `μ_R = torusLaw β R R n` is (e.law), L203–L207. -/
noncomputable def torusLaw (β : ℝ) (t w : ℕ) [NeZero t] [NeZero w] (n : ℕ) :
    Measure (Config (Site t w) n) :=
  normalize ((productUnif (Site t w) n).withDensity fun q => ENNReal.ofReal (Real.exp (-torusEnergy β q)))

/-- The partition function `Z_β(t,w)`. For periods at least three it is the trace `tr (K_w^row)^t` of
(e.transfer), L280. -/
noncomputable def partitionFn (β : ℝ) (t w : ℕ) [NeZero t] [NeZero w] (n : ℕ) : ℝ :=
  ∫ q, Real.exp (-torusEnergy β q) ∂productUnif (Site t w) n

/-- The configuration equal to `q` on `Q` and to `η` off `Q`. -/
def glue {t w n : ℕ} (Q : Finset (Site t w)) (q : Config Q n) (η : Config (Site t w) n) :
    Config (Site t w) n :=
  fun x => if h : x ∈ Q then q ⟨x, h⟩ else η x

/-- The conditional law of the spins in `Q` given the exterior spins `η` (L239–L241), as an explicit
density against product probability measure. The values of `η` on `Q` are not used. -/
noncomputable def condLaw {t w n : ℕ} (β : ℝ) (Q : Finset (Site t w)) (η : Config (Site t w) n) :
    Measure (Config Q n) :=
  normalize ((productUnif Q n).withDensity fun q =>
    ENNReal.ofReal (Real.exp (-energyOn β Q (glue Q q η))))

/-- The square of side `ℓ` with lower left corner `a`. -/
def square {t w : ℕ} (a : Site t w) (ℓ : ℕ) : Finset (Site t w) :=
  (Finset.range ℓ ×ˢ Finset.range ℓ).image fun k => a + ((k.1 : ZMod t), (k.2 : ZMod w))

/-- Action of an orthogonal map on one spin. -/
def rotSpin {n : ℕ} (g : Amb n ≃ₗᵢ[ℝ] Amb n) (v : Sph n) : Sph n :=
  ⟨g v, by simp⟩

/-- Simultaneous rotation of all spins. -/
def rotConfig {ι : Type*} {n : ℕ} (g : Amb n ≃ₗᵢ[ℝ] Amb n) (q : Config ι n) : Config ι n :=
  fun x => rotSpin g (q x)

theorem glue_of_mem {t w n : ℕ} {Q : Finset (Site t w)} (q : Config Q n) (η : Config (Site t w) n)
    {x : Site t w} (h : x ∈ Q) : glue Q q η x = q ⟨x, h⟩ := by
  simp [glue, h]

theorem glue_of_notMem {t w n : ℕ} {Q : Finset (Site t w)} (q : Config Q n) (η : Config (Site t w) n)
    {x : Site t w} (h : x ∉ Q) : glue Q q η x = η x := by
  simp [glue, h]

/-- On the whole torus the bonds meeting `Q` are all bonds, each once. -/
theorem bondsMeeting_univ {t w : ℕ} [NeZero t] [NeZero w] (i : Fin 2) :
    bondsMeeting (Finset.univ : Finset (Site t w)) i = Finset.univ := by
  simp [bondsMeeting]

theorem sphere_measure_ne_zero {n : ℕ} (hn : 0 < n) :
    (volume : Measure (Amb n)).toSphere Set.univ ≠ 0 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have : Nontrivial (Amb n) := inferInstance
  intro h
  exact Measure.toSphere_ne_zero (volume : Measure (Amb n)) (Measure.measure_univ_eq_zero.mp h)

theorem isProbabilityMeasure_normalize {α : Type*} [MeasurableSpace α] {ν : Measure α}
    (h0 : ν Set.univ ≠ 0) (h1 : ν Set.univ ≠ ∞) : IsProbabilityMeasure (normalize ν) :=
  ⟨by simp [normalize, ENNReal.inv_mul_cancel h0 h1]⟩

/-- `ω_d` is a probability measure. -/
theorem isProbabilityMeasure_sphUnif {n : ℕ} (hn : 0 < n) : IsProbabilityMeasure (sphUnif n) :=
  isProbabilityMeasure_normalize (sphere_measure_ne_zero hn) (measure_ne_top _ _)

/-- `normalize ν` has mass at most one. -/
instance isFiniteMeasure_normalize {α : Type*} [MeasurableSpace α] (ν : Measure α) :
    IsFiniteMeasure (normalize ν) :=
  ⟨lt_of_le_of_lt (by simp [normalize]) ENNReal.one_lt_top⟩

instance {β : ℝ} {t w n : ℕ} [NeZero t] [NeZero w] : IsFiniteMeasure (torusLaw β t w n) := by
  unfold torusLaw; infer_instance

instance {β : ℝ} {t w n : ℕ} (Q : Finset (Site t w)) (η : Config (Site t w) n) :
    IsFiniteMeasure (condLaw β Q η) := by
  unfold condLaw; infer_instance

theorem continuous_energyOn {n t w : ℕ} (β : ℝ) (Q : Finset (Site t w)) :
    Continuous (energyOn β Q : Config (Site t w) n → ℝ) := by
  unfold energyOn bondEnergy
  fun_prop

/-- A continuous density against product probability measure gives a probability law after
normalisation. -/
theorem isProbabilityMeasure_gibbs {ι : Type*} [Fintype ι] {n : ℕ} (hn : 0 < n) {E : Config ι n → ℝ}
    (hE : Continuous E) :
    IsProbabilityMeasure (normalize ((productUnif ι n).withDensity fun q => ENNReal.ofReal (Real.exp (E q)))) := by
  have := isProbabilityMeasure_sphUnif hn
  have : IsProbabilityMeasure (productUnif ι n) := by unfold productUnif; infer_instance
  have hm : Measurable fun q => ENNReal.ofReal (Real.exp (E q)) := by fun_prop
  refine isProbabilityMeasure_normalize ?_ ?_
  · rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, ne_eq, lintegral_eq_zero_iff hm]
    intro h
    have h0 : ∀ᵐ q ∂productUnif ι n, False := by
      filter_upwards [h] with q hq
      exact absurd hq (by simp [Real.exp_pos])
    exact IsProbabilityMeasure.ne_zero (productUnif ι n) (by simpa using h0)
  · obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hE.continuousOn
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    refine ne_top_of_le_ne_top (b := ENNReal.ofReal (Real.exp C)) ENNReal.ofReal_ne_top ?_
    calc ∫⁻ q, ENNReal.ofReal (Real.exp (E q)) ∂productUnif ι n
        ≤ ∫⁻ _, ENNReal.ofReal (Real.exp C) ∂productUnif ι n := by
          refine lintegral_mono fun q => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
          exact (le_abs_self _).trans (by simpa using hC q (Set.mem_univ q))
      _ = ENNReal.ofReal (Real.exp C) := by simp

/-- The torus laws are probability measures. -/
theorem isProbabilityMeasure_torusLaw {n : ℕ} (hn : 0 < n) (β : ℝ) (t w : ℕ) [NeZero t] [NeZero w] :
    IsProbabilityMeasure (torusLaw β t w n) :=
  isProbabilityMeasure_gibbs hn (continuous_energyOn β Finset.univ).neg

theorem continuous_glue {n t w : ℕ} (Q : Finset (Site t w)) (η : Config (Site t w) n) :
    Continuous fun q : Config Q n => glue Q q η := by
  refine continuous_pi fun x => ?_
  by_cases h : x ∈ Q
  · simpa [glue, h] using continuous_apply (⟨x, h⟩ : Q)
  · simpa [glue, h] using continuous_const

/-- The conditional laws are probability measures. -/
theorem isProbabilityMeasure_condLaw {n : ℕ} (hn : 0 < n) {t w : ℕ} (β : ℝ) (Q : Finset (Site t w))
    (η : Config (Site t w) n) : IsProbabilityMeasure (condLaw β Q η) :=
  isProbabilityMeasure_gibbs hn ((continuous_energyOn β Q).comp (continuous_glue Q η)).neg

end SigmaModel
