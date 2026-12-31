module

public import Phi44.Proofs.P1.DynExist.Limit
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Properties of the limit of the tori

Continuity of the paths, the initial value, and the equation at a fixed time.
-/

@[expose] public section

open MeasureTheory Filter ProbabilityTheory
open scoped ENNReal Topology

namespace Phi44.Proofs.DynExist

theorem continuousOn_of_uniform {F : ℕ → ℝ → ℝ} {Y : ℝ → ℝ} (hF : ∀ j, ContinuousOn (F j) (Set.Ici 0))
    (hu : ∀ T : ℕ, TendstoUniformlyOn F Y atTop (Set.Icc (0 : ℝ) T)) : ContinuousOn Y (Set.Ici 0) := by
  intro t ht
  obtain ⟨T, hT⟩ := exists_nat_gt t
  have h1 : ContinuousOn Y (Set.Icc 0 T) :=
    (hu T).continuousOn (Filter.Eventually.of_forall fun j => (hF j).mono Set.Icc_subset_Ici_self).frequently
  exact (h1 t ⟨ht, hT.le⟩).mono_of_mem_nhdsWithin (mem_nhdsWithin.mpr ⟨Set.Iio T, isOpen_Iio, hT, fun s hs => ⟨hs.2, hs.1.le⟩⟩)

/-- The sites that the drift at `x` reads. -/
def driftNbhd (x : Site) : Finset Site :=
  insert x ((Finset.univ.image fun k : Fin 4 => x + unitVec k) ∪ (Finset.univ.image fun k : Fin 4 => x - unitVec k))

theorem abs_langevinDrift_le (m g K : ℝ) (a : Field) (x : Site) (h : ∀ y ∈ driftNbhd x, |a y| ≤ K) :
    |langevinDrift m g a x| ≤ 16 * K + |m| * K + |g| * K ^ 3 := by
  have hx : |a x| ≤ K := h x (by simp [driftNbhd])
  have hp : ∀ k, |a (x + unitVec k)| ≤ K := fun k => h _ (by simp [driftNbhd])
  have hm : ∀ k, |a (x - unitVec k)| ≤ K := fun k => h _ (by simp [driftNbhd])
  unfold langevinDrift latticeLaplacian
  have h1 : |∑ k, (a (x + unitVec k) + a (x - unitVec k) - 2 * a x)| ≤ 16 * K := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ k : Fin 4, |a (x + unitVec k) + a (x - unitVec k) - 2 * a x| ≤ ∑ _k : Fin 4, 4 * K := by
          refine Finset.sum_le_sum fun k _ => ?_
          have h1 := abs_le.mp (hp k)
          have h2 := abs_le.mp (hm k)
          have h3 := abs_le.mp hx
          rw [abs_le]
          constructor <;> linarith
      _ = 16 * K := by simp; ring
  have h2 : |m * a x| ≤ |m| * K := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)
  have h3 : |g * a x ^ 3| ≤ |g| * K ^ 3 := by
    rw [abs_mul, abs_pow]; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hx 3) (abs_nonneg _)
  calc |∑ k, (a (x + unitVec k) + a (x - unitVec k) - 2 * a x) - m * a x - g * a x ^ 3|
      ≤ |∑ k, (a (x + unitVec k) + a (x - unitVec k) - 2 * a x)| + |m * a x| + |g * a x ^ 3| := by
        refine (abs_sub _ _).trans ?_
        gcongr
        exact abs_sub _ _
    _ ≤ _ := by linarith

theorem tendsto_langevinDrift {ι : Type*} {l : Filter ι} {m : ι → ℝ} {c g : ℝ} {a : ι → Field} {b : Field}
    (hm : Tendsto m l (𝓝 c)) (ha : ∀ y, Tendsto (fun i => a i y) l (𝓝 (b y))) (x : Site) :
    Tendsto (fun i => langevinDrift (m i) g (a i) x) l (𝓝 (langevinDrift c g b x)) := by
  unfold langevinDrift latticeLaplacian
  refine Tendsto.sub (Tendsto.sub ?_ (hm.mul (ha x))) (((ha x).pow 3).const_mul g)
  exact tendsto_finsetSum _ fun k _ => (((ha _).add (ha _)).sub ((ha x).const_mul 2))

theorem continuousOn_langevinDrift {F : ℝ → Field} (hF : ∀ y, ContinuousOn (fun s => F s y) (Set.Ici 0)) (m g : ℝ)
    (x : Site) : ContinuousOn (fun s => langevinDrift m g (F s) x) (Set.Ici 0) := by
  unfold langevinDrift latticeLaplacian
  fun_prop

theorem exists_bound_nbhd {Y : ℝ → Field} (hY : ∀ y, ContinuousOn (fun s => Y s y) (Set.Ici 0)) {t : ℝ} (x : Site) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ y ∈ driftNbhd x, ∀ s ∈ Set.Icc (0 : ℝ) t, |Y s y| ≤ K := by
  have hbd : ∀ y, ∃ C, ∀ s ∈ Set.Icc (0 : ℝ) t, |Y s y| ≤ C := fun y => by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((hY y).mono (fun s hs => (hs.1 : (0 : ℝ) ≤ s) |> fun h => (Set.mem_Ici.mpr h) ))
    exact ⟨C, fun s hs => by simpa using hC s hs⟩
  choose C hC using hbd
  refine ⟨∑ y ∈ driftNbhd x, |C y|, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun y hy s hs => ?_⟩
  exact (hC y s hs).trans ((le_abs_self _).trans
    (Finset.single_le_sum (f := fun y => |C y|) (fun _ _ => abs_nonneg _) hy))

/-- Convergence of the drift integrals, from locally uniform convergence of the fields. -/
theorem tendsto_driftIntegral {F : ℕ → ℝ → Field} {Y : ℝ → Field} {m : ℕ → ℝ} {c g : ℝ}
    (hm : Tendsto m atTop (𝓝 c))
    (hF : ∀ j y, ContinuousOn (fun s => F j s y) (Set.Ici 0)) (hY : ∀ y, ContinuousOn (fun s => Y s y) (Set.Ici 0))
    (hu : ∀ (y : Site) (T : ℕ), TendstoUniformlyOn (fun j s => F j s y) (fun s => Y s y) atTop (Set.Icc (0 : ℝ) T))
    {t : ℝ} (ht : 0 ≤ t) (x : Site) :
    Tendsto (fun j => ∫ s in (0 : ℝ)..t, langevinDrift (m j) g (F j s) x) atTop
      (𝓝 (∫ s in (0 : ℝ)..t, langevinDrift c g (Y s) x)) := by
  obtain ⟨T, hT⟩ := exists_nat_gt t
  obtain ⟨K0, hK0, hK0y⟩ := exists_bound_nbhd (t := t) hY x
  have hm1 : ∀ᶠ j in atTop, |m j| ≤ |c| + 1 := by
    filter_upwards [hm.eventually (Metric.ball_mem_nhds c one_pos)] with j hj
    rw [Real.dist_eq] at hj
    have := abs_sub_abs_le_abs_sub (m j) c
    linarith
  have hev : ∀ᶠ j in atTop, ∀ y ∈ driftNbhd x, ∀ s ∈ Set.Icc (0 : ℝ) t, |F j s y| ≤ K0 + 1 := by
    have : ∀ y ∈ driftNbhd x, ∀ᶠ j in atTop, ∀ s ∈ Set.Icc (0 : ℝ) t, |F j s y| ≤ K0 + 1 := by
      intro y hy
      have hu' := (Metric.tendstoUniformlyOn_iff.mp (hu y T)) 1 one_pos
      filter_upwards [hu'] with j hj s hs
      have h1 := hj s ⟨hs.1, hs.2.trans hT.le⟩
      rw [Real.dist_eq] at h1
      have h2 := hK0y y hy s hs
      have h3 := abs_sub_abs_le_abs_sub (F j s y) (Y s y)
      rw [abs_sub_comm] at h1
      linarith
    exact (Filter.eventually_all_finset _).mpr this
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun _ => 16 * (K0 + 1) + (|c| + 1) * (K0 + 1) + |g| * (K0 + 1) ^ 3) ?_ ?_ intervalIntegrable_const ?_
  · refine Filter.Eventually.of_forall fun j => ?_
    have hc := continuousOn_langevinDrift (hF j) (m j) g x
    rw [Set.uIoc_of_le ht]
    exact (hc.mono (fun s hs => Set.mem_Ici.mpr hs.1.le)).aestronglyMeasurable measurableSet_Ioc
  · filter_upwards [hev, hm1] with j hj hmj
    refine Filter.Eventually.of_forall fun s hs => ?_
    rw [Set.uIoc_of_le ht] at hs
    rw [Real.norm_eq_abs]
    refine (abs_langevinDrift_le _ _ (K0 + 1) _ _ fun y hy => hj y hy s ⟨hs.1.le, hs.2⟩).trans ?_
    have hK1 : 0 ≤ K0 + 1 := by linarith
    have := mul_le_mul_of_nonneg_right hmj hK1
    linarith
  · refine Filter.Eventually.of_forall fun s hs => ?_
    rw [Set.uIoc_of_le ht] at hs
    refine tendsto_langevinDrift hm (fun y => ?_) x
    exact (hu y T).tendsto_at ⟨hs.1.le, hs.2.trans hT.le⟩

section Equation

variable {Ω : Type*} [MeasurableSpace Ω] {L : ℕ → ℕ} [∀ M, NeZero (L M)]
  {P : Measure Ω} {ξ : (ℝ × Site → ℝ) → Ω → ℝ} {lam : ℕ → ℝ} {g : ℝ}
  {φT : (M : ℕ) → ℝ → Ω → TorusField (L M)} {C : ℝ}

/-- The pointwise limit of the periodic extensions along `m`. -/
noncomputable def limY (φT : (M : ℕ) → ℝ → Ω → TorusField (L M)) (m : ℕ → ℕ) (t : ℝ) (ω : Ω) : Field :=
  fun x => limUnder atTop fun j => ext (L (m j)) (φT (m j)) t ω x

/-- Almost surely, along `m`, the extensions converge locally uniformly. -/
def UniformAlong (P : Measure Ω) (φT : (M : ℕ) → ℝ → Ω → TorusField (L M)) (m : ℕ → ℕ) : Prop :=
  ∀ᵐ ω ∂P, ∀ x (T : ℕ), TendstoUniformlyOn (fun j t => ext (L (m j)) (φT (m j)) t ω x)
    (fun t => limY φT m t ω x) atTop (Set.Icc (0 : ℝ) T)

theorem UniformAlong.continuousOn (h : TorusSys P ξ lam g φT C) {m : ℕ → ℕ} (hu : UniformAlong P φT m) :
    ∀ᵐ ω ∂P, ∀ x, ContinuousOn (fun t => limY φT m t ω x) (Set.Ici 0) := by
  filter_upwards [hu, ae_all_iff.mpr fun j => (h.sol (m j)).continuous] with ω hω hc x
  exact continuousOn_of_uniform (fun j => (continuous_ext _ (hc j) x).continuousOn) (hω x)

theorem UniformAlong.equation (h : TorusSys P ξ lam g φT C) {m : ℕ → ℕ} (hm : StrictMono m) (hu : UniformAlong P φT m)
    {c : ℝ} (hlam : Tendsto lam atTop (𝓝 c)) (hL : Tendsto L atTop atTop) {t : ℝ} (ht : 0 ≤ t) (x : Site) :
    ∀ᵐ ω ∂P, limY φT m t ω x = limY φT m 0 ω x + (∫ s in (0 : ℝ)..t, langevinDrift c g (limY φT m s ω) x) +
      √2 * ξ (timeSiteIndicator t x) ω := by
  have hdef : ∀ᵐ ω ∂P, ∀ j, x ∈ torusBox (L (m j)) →
      defect (L (m j)) (lam (m j)) g (φT (m j)) t ω x = √2 * ξ (timeSiteIndicator t x) ω := by
    rw [ae_all_iff]; intro j
    by_cases hx : x ∈ torusBox (L (m j))
    · filter_upwards [defect_ae (h.sol (m j)) ht (mem_torusBox.mp hx)] with ω hω _ using hω
    · exact Filter.Eventually.of_forall fun ω hx' => absurd hx' hx
  filter_upwards [hdef, hu, hu.continuousOn h, ae_all_iff.mpr fun j => (h.sol (m j)).continuous] with
    ω hω1 hω2 hω3 hω4
  have hmL : Tendsto (fun j => L (m j)) atTop atTop := hL.comp hm.tendsto_atTop
  have hmem : ∀ᶠ j in atTop, x ∈ torusBox (L (m j)) := by
    filter_upwards [hmL.eventually_ge_atTop (2 * (siteDistOne x 0 + 1))] with j hj
    exact eventually_mem_torusBox _ hj
  have hlamm : Tendsto (fun j => lam (m j)) atTop (𝓝 c) := hlam.comp hm.tendsto_atTop
  have hfield : ∀ (s : ℝ), 0 ≤ s → ∀ y, Tendsto (fun j => ext (L (m j)) (φT (m j)) s ω y) atTop
      (𝓝 (limY φT m s ω y)) := by
    intro s hs y
    obtain ⟨T, hT⟩ := exists_nat_gt s
    exact (hω2 y T).tendsto_at ⟨hs, hT.le⟩
  have hint := tendsto_driftIntegral (F := fun j s => ext (L (m j)) (φT (m j)) s ω) (Y := fun s => limY φT m s ω)
    (m := fun j => lam (m j)) (g := g) hlamm
    (fun j y => (continuous_ext _ (hω4 j) y).continuousOn) (fun y => hω3 y)
    (fun y T => hω2 y T) ht x
  have hlim : Tendsto (fun j => defect (L (m j)) (lam (m j)) g (φT (m j)) t ω x) atTop
      (𝓝 (limY φT m t ω x - limY φT m 0 ω x - ∫ s in (0 : ℝ)..t, langevinDrift c g (limY φT m s ω) x)) :=
    ((hfield t ht x).sub (hfield 0 le_rfl x)).sub hint
  have hconst : Tendsto (fun j => defect (L (m j)) (lam (m j)) g (φT (m j)) t ω x) atTop
      (𝓝 (√2 * ξ (timeSiteIndicator t x) ω)) :=
    tendsto_const_nhds.congr' (by filter_upwards [hmem] with j hj using (hω1 j hj).symm)
  have := tendsto_nhds_unique hlim hconst
  linarith

theorem UniformAlong.initial (h : TorusSys P ξ lam g φT C) {m : ℕ → ℕ} (hm : StrictMono m)
    (hu : UniformAlong P φT m) {φ₀ : Ω → Field} (hmeas : ∀ y, AEMeasurable (fun ω => φ₀ ω y) P)
    (hφ0 : InitialConverges P φ₀ φT) : ∀ᵐ ω ∂P, limY φT m 0 ω = φ₀ ω := by
  have hy : ∀ y : Site, ∀ᵐ ω ∂P, limY φT m 0 ω y = φ₀ ω y := by
    intro y
    have hconv : ∀ᵐ ω ∂P, Tendsto (fun j => ext (L (m j)) (φT (m j)) 0 ω y) atTop (𝓝 (limY φT m 0 ω y)) := by
      filter_upwards [hu] with ω hω
      exact (hω y 0).tendsto_at ⟨le_rfl, by simp⟩
    have hY0 : AEMeasurable (fun ω => limY φT m 0 ω y) P :=
      aemeasurable_of_tendsto_metrizable_ae (atTop : Filter ℕ)
        (fun j => h.aemeasurable_ext (m j) le_rfl y) hconv
    have hfm : ∀ j, AEMeasurable (fun ω => ENNReal.ofReal
        ((φ₀ ω y - ext (L (m j)) (φT (m j)) 0 ω y) ^ 2)) P := fun j =>
      ENNReal.measurable_ofReal.comp_aemeasurable
        (((hmeas y).sub (h.aemeasurable_ext (m j) le_rfl y)).pow_const 2)
    have hfat := lintegral_liminf_le' (u := (atTop : Filter ℕ)) hfm
    have hae : ∀ᵐ ω ∂P, Filter.liminf (fun j => ENNReal.ofReal
        ((φ₀ ω y - ext (L (m j)) (φT (m j)) 0 ω y) ^ 2)) atTop =
        ENNReal.ofReal ((φ₀ ω y - limY φT m 0 ω y) ^ 2) := by
      filter_upwards [hconv] with ω hω
      have hc : Continuous fun z : ℝ => ENNReal.ofReal ((φ₀ ω y - z) ^ 2) :=
        ENNReal.continuous_ofReal.comp ((continuous_const.sub continuous_id).pow 2)
      exact ((hc.tendsto _).comp hω).liminf_eq
    rw [lintegral_congr_ae hae] at hfat
    have hlim : Tendsto (fun j => ∫⁻ ω, ENNReal.ofReal
        ((φ₀ ω y - ext (L (m j)) (φT (m j)) 0 ω y) ^ 2) ∂P) atTop (𝓝 0) := (hφ0 y).comp hm.tendsto_atTop
    rw [hlim.liminf_eq] at hfat
    have hz : ∫⁻ ω, ENNReal.ofReal ((φ₀ ω y - limY φT m 0 ω y) ^ 2) ∂P = 0 := le_antisymm hfat bot_le
    have hgm : AEMeasurable (fun ω => ENNReal.ofReal ((φ₀ ω y - limY φT m 0 ω y) ^ 2)) P :=
      ENNReal.measurable_ofReal.comp_aemeasurable (((hmeas y).sub hY0).pow_const 2)
    have hz' := (lintegral_eq_zero_iff' hgm).mp hz
    filter_upwards [hz'] with ω hω
    have h0 : ENNReal.ofReal ((φ₀ ω y - limY φT m 0 ω y) ^ 2) = 0 := hω
    rw [ENNReal.ofReal_eq_zero] at h0
    have : φ₀ ω y - limY φT m 0 ω y = 0 := by nlinarith [sq_nonneg (φ₀ ω y - limY φT m 0 ω y)]
    linarith
  filter_upwards [ae_all_iff.mpr hy] with ω hω
  exact funext hω

end Equation

end Phi44.Proofs.DynExist
