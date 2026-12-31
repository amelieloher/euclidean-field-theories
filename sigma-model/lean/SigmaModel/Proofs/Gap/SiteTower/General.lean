module

public import SigmaModel.Defs.Gap.Vertex
public import SigmaModel.Proofs.Gap.ResamplePair.ConditionalVariance

/-!
# General facts for GapSiteTower and GapBaseVariance, P2:L6143–6153

A Markov kernel `K` with `K ∘ₘ μ = μ` keeps square integrability in almost every fibre, the
fibre variance is integrable, and if `K` represents conditioning on an observation then the
mean conditional variance is the mean fibre variance. Also the oscillation of a vertex energy
on a set of sites and the normalised image of a density which factors through the map.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel.GapSiteTower

variable {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y] {μ : Measure Ω}

/-- The mean of the fibre means of a stationary kernel is the mean. -/
theorem integral_integral_stationary (K : Kernel Ω Ω) (hK : K ∘ₘ μ = μ) {g : Ω → ℝ}
    (hg : Integrable g μ) :
    Integrable (fun y => ∫ w, g w ∂K y) μ ∧ (∫ y, ∫ w, g w ∂K y ∂μ) = ∫ w, g w ∂μ := by
  have he : (K ∘ₖ Kernel.const Unit μ) () = μ := hK
  have hg' : Integrable g ((K ∘ₖ Kernel.const Unit μ) ()) := he.symm ▸ hg
  refine ⟨hg'.integral_comp, ?_⟩
  exact (Kernel.integral_comp (a := ()) (κ := Kernel.const Unit μ) (η := K) hg').symm.trans
    (by rw [he])

/-- A square-integrable function is square integrable in almost every fibre. -/
theorem ae_memLp_two_stationary (K : Kernel Ω Ω) (hK : K ∘ₘ μ = μ) {f : Ω → ℝ}
    (hf : Measurable f) (h₂ : MemLp f 2 μ) : ∀ᵐ y ∂μ, MemLp f 2 (K y) := by
  have hi : Integrable (fun y => f y ^ 2) (K ∘ₘ μ) := hK.symm ▸ h₂.integrable_sq
  exact (Measure.ae_integrable_of_integrable_comp hi).mono fun _ h =>
    (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr h

/-- The fibre variance of a stationary Markov kernel is integrable. -/
theorem integrable_variance_stationary (K : Kernel Ω Ω) [IsMarkovKernel K] (hK : K ∘ₘ μ = μ)
    {f : Ω → ℝ} (hf : Measurable f) (h₂ : MemLp f 2 μ) :
    Integrable (fun y => variance f (K y)) μ := by
  have hsq := (integral_integral_stationary K hK h₂.integrable_sq).1
  have hrow := ae_memLp_two_stationary K hK hf h₂
  have h1 : StronglyMeasurable fun y => ∫ w, f w ∂K y := hf.stronglyMeasurable.integral_kernel
  have h2 : StronglyMeasurable fun y => ∫ w, f w ^ 2 ∂K y :=
    (hf.pow_const 2).stronglyMeasurable.integral_kernel
  refine hsq.mono' ?_ (hrow.mono fun y hy => ?_)
  · refine (h2.sub (h1.pow 2)).aestronglyMeasurable.congr (hrow.mono fun y hy => ?_)
    exact (variance_eq_sub hy).symm
  · rw [Real.norm_of_nonneg (variance_nonneg _ _)]
    exact variance_le_expectation_sq hf.aestronglyMeasurable

/-- If a stationary kernel depends only on an observation and is carried by its fibres, the
mean conditional variance given the observation is the mean fibre variance. -/
theorem integral_condVar_eq_integral_variance [IsProbabilityMeasure μ] {read : Ω → Y}
    (hr : Measurable read) (K : Kernel Ω Ω) [IsMarkovKernel K] (hK : K ∘ₘ μ = μ)
    (Kread : Kernel Y Ω) (he : ∀ x, K x = Kread (read x))
    (hs : ∀ᵐ x ∂μ, ∀ᵐ y ∂K x, read y = read x)
    {f : Ω → ℝ} (hf : Measurable f) (h₂ : MemLp f 2 μ) :
    (∫ x, condVar (MeasurableSpace.comap read inferInstance) f μ x ∂μ) =
      ∫ x, variance f (K x) ∂μ := by
  have hrow := ae_memLp_two_stationary K hK hf h₂
  have hmean := GapResamplePair.condExp_eq_kernel hr K hK Kread he hs hf
    (h₂.integrable one_le_two)
  have hsq := GapResamplePair.condExp_eq_kernel hr K hK Kread he hs (hf.pow_const 2)
    h₂.integrable_sq
  refine integral_congr_ae ?_
  filter_upwards [condVar_ae_eq_condExp_sq_sub_sq_condExp hr.comap_le h₂, hmean, hsq, hrow]
    with x hv hm hq hx
  rw [variance_eq_sub hx, hv]
  simp only [Pi.sub_apply, Pi.pow_apply] at *
  rw [hm, hq]
  rfl

/-- The normalised image of a density which factors through the map. -/
theorem map_normalize_withDensity_comp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (ρ : Measure α) {r : α → β} (hr : Measurable r) {g : β → ℝ≥0∞} (hg : Measurable g) :
    (normalize (ρ.withDensity (g ∘ r))).map r = normalize ((ρ.map r).withDensity g) := by
  have h : (ρ.withDensity (g ∘ r)).map r = (ρ.map r).withDensity g := by
    ext s hs
    rw [Measure.map_apply hr hs, withDensity_apply _ (hr hs), withDensity_apply _ hs,
      setLIntegral_map hs hg hr]
    rfl
  rw [normalize, normalize, Measure.map_smul, h, ← h,
    Measure.map_apply hr MeasurableSet.univ, Set.preimage_univ]
  exact hr.aemeasurable

/-- Changing the values on `S` changes the energy by at most `C` for each site of `S`. -/
theorem energy_sub_probPatch_le {X : Type*} [MeasurableSpace X] {v : Gap.VertexLaw X} {C : ℝ}
    (h : ∀ q x u, |v.energy (Function.update q x u) - v.energy q| ≤ C) (S : v.Sites)
    (x y : v.Array) : |v.energy (probPatch S x y) - v.energy y| ≤ C * S.card := by
  induction S using Finset.induction_on with
  | empty =>
    have : probPatch (∅ : v.Sites) x y = y := by
      funext i
      simp [probPatch]
    simp [this]
  | insert i S hi ih =>
    have he : probPatch (insert i S) x y = Function.update (probPatch S x y) i (x i) := by
      funext k
      by_cases hk : k = i
      · subst hk
        simp [probPatch]
      · simp [probPatch, hk]
    rw [he, Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
    have h1 := h (probPatch S x y) i (x i)
    have h2 := abs_sub_le (v.energy (Function.update (probPatch S x y) i (x i)))
      (v.energy (probPatch S x y)) (v.energy y)
    linarith

end SigmaModel.GapSiteTower
