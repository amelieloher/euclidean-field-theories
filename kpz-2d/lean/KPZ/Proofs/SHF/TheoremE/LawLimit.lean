module

public import KPZ.Defs.SHF.Flows
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Convergence in law from tightness and fdd convergence of separating coordinates

Source: `paper-shf/sections/07-polymer.tex:62-64` (Step 4 of the proof of Theorem E(a)): "the class
`𝒜` … determines the law, so every limit point of the laws of `(𝐏^v_T, K)` is the law of
`(𝐏_T, K^{Z₀})`."

We use a direct Stone–Weierstrass argument instead of Prokhorov's theorem and the uniqueness of
the limit points. Let `E` be a Hausdorff space and `Γ_i : E → ℝ` continuous functions that
separate the points of `E`. If `X_k` and `Y` are tight (with a common compact `K` for each
`ε`) and every finite vector `(Γ_{i_j}(X_k))_j` converges in law to `(Γ_{i_j}(Y))_j`, then
`X_k → Y` in law (`tendstoInDistribution_of_separating`).

Proof. Let `f` be bounded continuous, `B = ‖f‖`, and `K` compact with `P[X_k ∉ K] ≤ ε'` and
`P[Y ∉ K] ≤ ε'`. The functions `φ(Γ_{i_1}, …, Γ_{i_n})` (`φ` continuous) form a subalgebra of
`C(E, ℝ)` that separates points, so by Stone–Weierstrass one of them, `g`, is within `η` of `f`
on `K`. Clamping `φ` to `[-B, B]` gives a bounded continuous `ψ` with `|f - ψ(Γ)| ≤ η` on `K` and
`≤ 2B` everywhere; then `|E f(X_k) - E ψ(Γ(X_k))| ≤ η + 2B ε'`, the same for `Y`, and
`E ψ(Γ(X_k)) → E ψ(Γ(Y))` by the fdd convergence.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal BoundedContinuousFunction

namespace KPZ.SHF.TheoremEProof

/-- The functions of finitely many coordinates `Γ_i`. -/
def cylAlg {E I : Type*} [TopologicalSpace E] (Γ : I → E → ℝ) :
    Subalgebra ℝ C(E, ℝ) where
  carrier := {g | ∃ (n : ℕ) (i : Fin n → I) (φ : (Fin n → ℝ) → ℝ), Continuous φ ∧
    ∀ x, g x = φ fun j => Γ (i j) x}
  mul_mem' := by
    rintro g g' ⟨n, i, φ, hφ, hg⟩ ⟨n', i', φ', hφ', hg'⟩
    refine ⟨n + n', Fin.append i i',
      fun z => φ (fun j => z (Fin.castAdd n' j)) * φ' (fun j => z (Fin.natAdd n j)),
      (hφ.comp (continuous_pi fun j => continuous_apply _)).mul
        (hφ'.comp (continuous_pi fun j => continuous_apply _)), fun x => ?_⟩
    simp only [ContinuousMap.mul_apply, hg, hg', Fin.append_left, Fin.append_right]
  add_mem' := by
    rintro g g' ⟨n, i, φ, hφ, hg⟩ ⟨n', i', φ', hφ', hg'⟩
    refine ⟨n + n', Fin.append i i',
      fun z => φ (fun j => z (Fin.castAdd n' j)) + φ' (fun j => z (Fin.natAdd n j)),
      (hφ.comp (continuous_pi fun j => continuous_apply _)).add
        (hφ'.comp (continuous_pi fun j => continuous_apply _)), fun x => ?_⟩
    simp only [ContinuousMap.add_apply, hg, hg', Fin.append_left, Fin.append_right]
  algebraMap_mem' r := ⟨0, Fin.elim0, fun _ => r, continuous_const, fun _ => rfl⟩

theorem separatesPoints_cylAlg {E I : Type*} [TopologicalSpace E] (Γ : I → E → ℝ)
    (hΓ : ∀ i, Continuous (Γ i)) (hsep : ∀ x y, x ≠ y → ∃ i, Γ i x ≠ Γ i y) :
    (cylAlg Γ).SeparatesPoints := by
  intro x y hxy
  obtain ⟨i, hi⟩ := hsep x y hxy
  exact ⟨Γ i, ⟨⟨Γ i, hΓ i⟩, ⟨1, fun _ => i, fun z => z 0, continuous_apply 0, fun _ => rfl⟩,
    rfl⟩, hi⟩

/-- Clamping to `[-B, B]` moves a point no farther from a point of `[-B, B]`. -/
theorem abs_clamp_sub_le {B s t : ℝ} (hs : |s| ≤ B) : |max (min t B) (-B) - s| ≤ |t - s| := by
  have hs' := abs_le.1 hs
  have hss : max (min s B) (-B) = s := by rw [min_eq_left hs'.2, max_eq_left hs'.1]
  calc |max (min t B) (-B) - s| = |max (min t B) (-B) - max (min s B) (-B)| := by rw [hss]
    _ ≤ |min t B - min s B| := abs_max_sub_max_le_abs _ _ _
    _ ≤ |t - s| := by simpa using abs_min_sub_min_le_max t B s B

theorem abs_clamp_le {B : ℝ} (hB : 0 ≤ B) (t : ℝ) : |max (min t B) (-B)| ≤ B :=
  abs_le.2 ⟨le_max_right _ _, max_le (min_le_right _ _) (by linarith)⟩

/-- `|∫ f - ∫ g| ≤ η + B μ(Kᶜ)` if `|f - g| ≤ η` on `K` and `≤ B` everywhere. -/
theorem abs_integral_sub_le {E : Type*} [MeasurableSpace E] (μ : Measure E)
    [IsProbabilityMeasure μ] {f g : E → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) {K : Set E}
    (hKm : MeasurableSet K) {η B : ℝ} (hη : 0 ≤ η) (hK : ∀ x ∈ K, |f x - g x| ≤ η)
    (hall : ∀ x, |f x - g x| ≤ B) :
    |∫ x, f x ∂μ - ∫ x, g x ∂μ| ≤ η + B * μ.real Kᶜ := by
  rw [← integral_sub hf hg]
  have hb : Integrable (fun x => η + Kᶜ.indicator (fun _ => B) x) μ :=
    (integrable_const η).add ((integrable_const B).indicator hKm.compl)
  calc |∫ x, (f x - g x) ∂μ| ≤ ∫ x, |f x - g x| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ x, (η + Kᶜ.indicator (fun _ => B) x) ∂μ := by
        refine integral_mono (hf.sub hg).abs hb fun x => ?_
        by_cases hx : x ∈ K
        · have : x ∉ Kᶜ := fun h => h hx
          simp only [indicator_of_notMem this, add_zero]
          exact hK x hx
        · rw [indicator_of_mem (mem_compl hx)]
          linarith [hall x]
    _ = η + B * μ.real Kᶜ := by
        rw [integral_add (integrable_const η) ((integrable_const B).indicator hKm.compl),
          integral_const, integral_indicator_const _ hKm.compl]
        simp [smul_eq_mul, mul_comm]

/-- **Convergence in law from tightness and the fdd convergence of separating coordinates.** -/
public theorem tendstoInDistribution_of_separating {E I : Type*} [TopologicalSpace E] [T2Space E]
    [MeasurableSpace E] [BorelSpace E] (Γ : I → E → ℝ) (hΓ : ∀ i, Continuous (Γ i))
    (hsep : ∀ x y, x ≠ y → ∃ i, Γ i x ≠ Γ i y)
    {Ωk : ℕ → Type*} [∀ k, MeasurableSpace (Ωk k)] {Pk : ∀ k, Measure (Ωk k)}
    [∀ k, IsProbabilityMeasure (Pk k)] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (X : ∀ k, Ωk k → E) (Y : Ω → E)
    (hX : ∀ k, AEMeasurable (X k) (Pk k)) (hY : AEMeasurable Y P)
    (hfdd : FddTendsto Pk (fun k i ω => Γ i (X k ω)) P (fun i ω => Γ i (Y ω)))
    (htight : ∀ ε : ℝ, 0 < ε → ∃ K : Set E, IsCompact K ∧
      (∀ k, Pk k (X k ⁻¹' Kᶜ) ≤ ENNReal.ofReal ε) ∧ P (Y ⁻¹' Kᶜ) ≤ ENNReal.ofReal ε) :
    TendstoInDistribution X atTop Y Pk P := by
  refine (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ hX hY).2 fun f => ?_
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  set B := ‖f‖ with hBdef
  have hB : 0 ≤ B := norm_nonneg f
  have hfB : ∀ x, |f x| ≤ B := fun x => by
    rw [← Real.norm_eq_abs]
    exact f.norm_coe_le_norm x
  set ε' := ε / (12 * (B + 1)) with hε'def
  have hε' : 0 < ε' := by positivity
  obtain ⟨K, hK, hKk, hKY⟩ := htight ε' hε'
  have hη : 0 < ε / 6 := by positivity
  obtain ⟨g, hgA, hg⟩ := ContinuousMap.exists_mem_subalgebra_near_continuous_of_isCompact_of_separatesPoints
    (separatesPoints_cylAlg Γ hΓ hsep) f.toContinuousMap hK hη
  obtain ⟨n, i, φ, hφ, hgφ⟩ := hgA
  -- the clamped test function
  set ψ : (Fin n → ℝ) →ᵇ ℝ := BoundedContinuousFunction.mkOfBound
    ⟨fun z => max (min (φ z) B) (-B), ((hφ.min continuous_const).max continuous_const)⟩ (2 * B)
    (fun z w => by
      simp only [ContinuousMap.coe_mk, Real.dist_eq]
      calc |max (min (φ z) B) (-B) - max (min (φ w) B) (-B)|
          ≤ |max (min (φ z) B) (-B)| + |max (min (φ w) B) (-B)| := abs_sub _ _
        _ ≤ B + B := add_le_add (abs_clamp_le hB _) (abs_clamp_le hB _)
        _ = 2 * B := by ring) with hψdef
  set G : E → Fin n → ℝ := fun x j => Γ (i j) x with hGdef
  have hGc : Continuous G := continuous_pi fun j => hΓ (i j)
  -- the pointwise bounds
  have hon : ∀ x ∈ K, |f x - ψ (G x)| ≤ ε / 6 := by
    intro x hx
    have h1 := hg x hx
    rw [Real.norm_eq_abs, hgφ x] at h1
    rw [abs_sub_comm]
    exact (abs_clamp_sub_le (hfB x)).trans h1.le
  have hall : ∀ x, |f x - ψ (G x)| ≤ 2 * B := by
    intro x
    calc |f x - ψ (G x)| ≤ |f x| + |ψ (G x)| := abs_sub _ _
      _ ≤ B + B := add_le_add (hfB x) (abs_clamp_le hB _)
      _ = 2 * B := by ring
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  have hfi : ∀ (μ : Measure E) [IsProbabilityMeasure μ], Integrable (fun x => f x) μ :=
    fun μ _ => f.integrable μ
  have hψi : ∀ (μ : Measure E) [IsProbabilityMeasure μ], Integrable (fun x => ψ (G x)) μ :=
    fun μ _ => (ψ.compContinuous ⟨G, hGc⟩).integrable μ
  have h2B : 2 * B * ε' ≤ ε / 6 := by
    rw [hε'def, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  -- the estimate for a probability measure on `E` that is `ε'`-concentrated on `K`
  have hest : ∀ (μ : Measure E) [IsProbabilityMeasure μ], μ Kᶜ ≤ ENNReal.ofReal ε' →
      |∫ x, f x ∂μ - ∫ x, ψ (G x) ∂μ| ≤ ε / 3 := by
    intro μ _ hμK
    refine (abs_integral_sub_le μ (hfi μ) (hψi μ) hKm hη.le hon hall).trans ?_
    have : μ.real Kᶜ ≤ ε' := ENNReal.toReal_le_of_le_ofReal hε'.le hμK
    have : 2 * B * μ.real Kᶜ ≤ 2 * B * ε' := mul_le_mul_of_nonneg_left this (by positivity)
    linarith
  -- the middle term
  have hV := hfdd n i
  have hmid := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    hV.forall_aemeasurable hV.aemeasurable_limit).1 hV ψ
  obtain ⟨k₀, hk₀⟩ := Metric.tendsto_atTop.1 hmid (ε / 3) (by positivity)
  refine ⟨k₀, fun k hk => ?_⟩
  have e3 := hk₀ k hk
  rw [Real.dist_eq] at e3 ⊢
  have hmapk : ∀ (h : E → ℝ), Continuous h → ∫ ω, h (X k ω) ∂Pk k = ∫ x, h x ∂(Pk k).map (X k) :=
    fun h hh => (integral_map (hX k) hh.aestronglyMeasurable).symm
  have hmapY : ∀ (h : E → ℝ), Continuous h → ∫ ω, h (Y ω) ∂P = ∫ x, h x ∂P.map Y :=
    fun h hh => (integral_map hY hh.aestronglyMeasurable).symm
  have hcψ : Continuous fun x => ψ (G x) := ψ.continuous.comp hGc
  have e1 := hest ((Pk k).map (X k)) (by
    rw [Measure.map_apply_of_aemeasurable (hX k) hKm.compl]
    exact hKk k)
  have e2 := hest (P.map Y) (by
    rw [Measure.map_apply_of_aemeasurable hY hKm.compl]
    exact hKY)
  rw [← hmapk _ f.continuous, ← hmapk _ hcψ] at e1
  rw [← hmapY _ f.continuous, ← hmapY _ hcψ] at e2
  have e1' : |∫ ω, f (X k ω) ∂Pk k - ∫ ω, ψ (fun j => Γ (i j) (X k ω)) ∂Pk k| ≤ ε / 3 := e1
  have e2' : |∫ ω, f (Y ω) ∂P - ∫ ω, ψ (fun j => Γ (i j) (Y ω)) ∂P| ≤ ε / 3 := e2
  have := abs_sub_lt_iff.1 e3
  have := abs_le.1 e1'
  have := abs_le.1 e2'
  rw [abs_lt]
  constructor <;> linarith

end KPZ.SHF.TheoremEProof
