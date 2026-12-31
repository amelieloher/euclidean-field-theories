module

public import SigmaModel.Proofs.Entropy.Moments.Compactness
public import SigmaModel.Proofs.Entropy.Moments.Determinate
public import SigmaModel.Proofs.Entropy.Moments.WeakMoments
public import SigmaModel.Proofs.Entropy.Moments.WeakTransport

/-! # EntropyMomentTransport, P2:L5424.
Uniform finite moment tests follow by sequential compactness and moment determination. -/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace SigmaModel

open EntropyMoments

theorem EntropyMomentTransport.proof : EntropyMomentTransport.Stmt := by
  intro D _ M c C hc p hp ε hε
  classical
  by_contra hgoal
  let E := EuclideanSpace ℝ D
  let τ (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)
  have hτ (j : ℕ) : 0 < τ j := by dsimp [τ]; positivity
  have hex (j : ℕ) : ∃ μ ν : ProbabilityMeasure E,
      (∀ k : ℕ, Integrable (fun x => ‖x‖ ^ k) μ.toMeasure ∧
        Integrable (fun x => ‖x‖ ^ k) ν.toMeasure ∧
        (∫ x, ‖x‖ ^ k ∂μ.toMeasure) + (∫ x, ‖x‖ ^ k ∂ν.toMeasure) ≤ M k) ∧
      (∀ i : D, Integrable (fun x => Real.exp (c * |x i|)) ν.toMeasure ∧
        (∫ x, Real.exp (c * |x i|) ∂ν.toMeasure) ≤ C) ∧
      (∀ a : D → ℕ, (∑ i, a i) ≤ j →
        |(∫ x, ∏ i, x i ^ a i ∂μ.toMeasure) -
          (∫ x, ∏ i, x i ^ a i ∂ν.toMeasure)| ≤ τ j) ∧
      ¬ ∃ π : Measure (E × E), Bg.IsCoupling μ.toMeasure ν.toMeasure π ∧
        (∫⁻ z, edist z.1 z.2 ^ p ∂π) ≤ ε := by
    by_contra h
    apply hgoal
    refine ⟨j, τ j, hτ j, ?_⟩
    intro μ ν hμ hν hM he hm
    by_contra hπ
    exact h ⟨⟨μ, hμ⟩, ⟨ν, hν⟩, hM, he, hm, hπ⟩
  choose μ ν hM he hm hbad using hex
  have hμM (k j : ℕ) : Integrable (fun x => ‖x‖ ^ k) (μ j).toMeasure ∧
      (∫ x, ‖x‖ ^ k ∂(μ j).toMeasure) ≤ M k :=
    ⟨(hM j k).1, (le_add_of_nonneg_right (integral_nonneg fun _ => by positivity)).trans
      (hM j k).2.2⟩
  have hνM (k j : ℕ) : Integrable (fun x => ‖x‖ ^ k) (ν j).toMeasure ∧
      (∫ x, ‖x‖ ^ k ∂(ν j).toMeasure) ≤ M k :=
    ⟨(hM j k).2.1, (le_add_of_nonneg_left (integral_nonneg fun _ => by positivity)).trans
      (hM j k).2.2⟩
  obtain ⟨μ₀, a, ha, ham⟩ := subseq_of_first_moment μ
    (fun j => by simpa only [pow_one] using hμM 1 j)
  obtain ⟨ν₀, b, hb, hbn⟩ := subseq_of_first_moment (ν ∘ a)
    (fun j => by simpa only [pow_one, Function.comp_apply] using hνM 1 (a j))
  let idx := a ∘ b
  have hidx := ha.comp hb
  have hμlim : Tendsto (μ ∘ idx) atTop (𝓝 μ₀) := ham.comp hb.tendsto_atTop
  have hνlim : Tendsto (ν ∘ idx) atTop (𝓝 ν₀) := hbn
  obtain ⟨hμi, hμmom, _⟩ := EntropyWeakMoments.proof D (μ ∘ idx) μ₀ hμlim
    (fun k => ⟨M k, fun j => hμM k (idx j)⟩)
  obtain ⟨hνi, hνmom, hνexp⟩ := EntropyWeakMoments.proof D (ν ∘ idx) ν₀ hνlim
    (fun k => ⟨M k, fun j => hνM k (idx j)⟩)
  have hlimEq : μ₀ = ν₀ := by
    apply ProbabilityMeasure.toMeasure_injective
    apply EntropyMomentDeterminate.proof D μ₀.toMeasure ν₀.toMeasure
    · exact fun k => ⟨hμi k, hνi k⟩
    · intro i
      exact ⟨c, hc, (hνexp i c C hc fun j => he (idx j) i).1⟩
    · intro q
      have hd := (hμmom q).sub (hνmom q)
      have hτlim : Tendsto (τ ∘ idx) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.comp hidx.tendsto_atTop
      have hlarge : ∀ᶠ j in atTop, (∑ i, q i) ≤ idx j :=
        hidx.tendsto_atTop.eventually (eventually_ge_atTop _)
      have hbound := hlarge.mono fun j hj => hm (idx j) q hj
      have hh := le_of_tendsto_of_tendsto hd.abs hτlim hbound
      exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hh (abs_nonneg _)))
  rw [← hlimEq] at hνlim
  obtain ⟨k, hk⟩ := exists_nat_ge p
  have hcost := weak_transport hμlim hνlim hp hk (C := M (2 * k))
    (fun j => ⟨(hμM _ (idx j)).1, (hνM _ (idx j)).1,
      (hμM _ (idx j)).2, (hνM _ (idx j)).2⟩) hε
  obtain ⟨j, π, hπ, hcπ⟩ := hcost.exists
  exact hbad (idx j) ⟨π, hπ, hcπ⟩


end SigmaModel
