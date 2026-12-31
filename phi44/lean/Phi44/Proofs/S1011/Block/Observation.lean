module

public import Phi44.Proofs.S1011.Block.Chain
public import Phi44.Proofs.S1011.Block.TorusBlock
public import Phi44.Proofs.S1011.Block.SpinComparison
public import Phi44.Defs.S9.FiniteVolume

/-! # The spin and level cumulants on a tuned torus

The nested block maps, independent-noise identities and boundary estimate
give the finite-volume comparison of lines 3775–3779.
-/

noncomputable section

open MeasureTheory Matrix
open scoped Matrix ENNReal

namespace Phi44.Proofs

open BlockCells

private theorem spin_cast_gibbs {L R : ℕ} [NeZero L] [NeZero R] (h : L = R) (mass g : ℝ) :
    (torusGibbs L mass g).map (fun φ => φ ∘ (siteCast h).symm) = torusGibbs R mass g := by
  subst R
  change (torusGibbs L mass g).map id = _
  rw [Measure.map_id]

private theorem cast_smoothing {L R : ℕ} [NeZero L] [NeZero R] (h : L = R) (φ : TorusField L) :
    (smoothing L *ᵥ φ) ∘ (siteCast h).symm = smoothing R *ᵥ (φ ∘ (siteCast h).symm) := by
  subst R
  rfl

private theorem cast_reduce {L R : ℕ} (h : L = R) (x : Site) :
    (siteCast h).symm (blockReduce R x) = blockReduce L x := by
  subst R
  rfl

private theorem cum4_map {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} {f : Ω → Ξ} {U : Ξ → ℝ} (hf : Measurable f) (hU : Measurable U) :
    cum4 (μ.map f) U = cum4 μ (fun x => U (f x)) := by
  rw [cum4, cum4, integral_map hf.aemeasurable (hU.pow_const 4).aestronglyMeasurable,
    integral_map hf.aemeasurable (hU.pow_const 2).aestronglyMeasurable]

private theorem blockAverage_measurable (b m : ℕ) : Measurable (blockAverage b m) := by
  unfold blockAverage
  exact measurable_const.mul (Finset.measurable_sum _ fun i _ => measurable_pi_apply i)

private theorem row_measurable {s N : ℕ} [NeZero s] [NeZero N] :
    Measurable (fun φ : TorusField (s * N) => (blockAvg s N *ᵥ φ) 0) := by
  simp only [mulVec, dotProduct]
  exact Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).const_mul _

private theorem row_smooth_measurable {s N : ℕ} [NeZero s] [NeZero N] :
    Measurable (fun φ : TorusField (s * N) => (blockAvg s N *ᵥ (smoothing (s * N) *ᵥ φ)) 0) := by
  rw [show (fun φ : TorusField (s * N) => (blockAvg s N *ᵥ (smoothing (s * N) *ᵥ φ)) 0) =
      fun φ => ((blockAvg s N * smoothing (s * N)) *ᵥ φ) 0 from
    funext fun _ => congrFun (mulVec_mulVec _ _ _) 0]
  simp only [mulVec, dotProduct]
  exact Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).const_mul _

/-- At each finite depth the cumulant of the level observation differs from the
periodized spin-block cumulant by a constant times the reciprocal block side. -/
public theorem block_observation_comparison (hChain : LevelLawChain.Stmt)
    (hIR : InfraredBound.Stmt) {B : ℝ} (hB : 0 < B) :
    ∃ C > (0 : ℝ), ∀ (b Q M : ℕ) [NeZero b] [NeZero Q], Odd b → Even Q →
      ∀ (mass g : ℝ), 0 < g → SubGaussianMoments b Q M (B / Real.sqrt 6) mass g M →
      ∀ (m : ℕ), m ≤ M →
      |cum4 (levelLaw b Q M mass g m) (fun φ => φ 0) -
        cum4 (torusLaw (levelSide Q b M 0) (spinLaw b Q M mass g)) (blockAverage b m)| ≤
        C / (b : ℝ) ^ m := by
  obtain ⟨C, hC, hcomp⟩ := block_spin_cum4_comparison hIR hB
  refine ⟨C, hC, ?_⟩
  intro b Q M _ _ ho hQ mass g hg hS3 m hm
  let L := levelSide Q b M 0
  let N := levelSide Q b M m
  let s := b ^ m
  let e := siteCast (covariance_levelSide_split b Q M m hm)
  let μ := spinLaw b Q M mass g
  let η := torusGibbs (s * N) mass g
  let V (φ : TorusField L) : TorusField (s * N) := φ ∘ e.symm
  let S (φ : TorusField (s * N)) := (blockAvg s N *ᵥ φ) 0
  let U (φ : TorusField (s * N)) := (blockAvg s N *ᵥ (smoothing (s * N) *ᵥ φ)) 0
  have hc := hChain b Q M mass g hg
  let : IsProbabilityMeasure μ := hc.1.isProbabilityMeasure
  have hV : Measurable V := Measurable.of_eval fun i => measurable_pi_apply (e.symm i)
  have hmap : μ.map V = η := spin_cast_gibbs (covariance_levelSide_split b Q M m hm) mass g
  let : IsProbabilityMeasure η := hmap ▸ (inferInstance : IsProbabilityMeasure (μ.map V))
  have hsqrt : (Real.sqrt 6) ≠ 0 := by positivity
  have hB' : B / Real.sqrt 6 * Real.sqrt 6 = B := div_mul_cancel₀ _ hsqrt
  obtain ⟨hl, hp⟩ := hS3 6 (by norm_num)
  rw [hB'] at hl hp
  have hlevel6 (j : ℕ) (hj : j ≤ M) (i : TorusSite (levelSide Q b M j)) :
      MemLp (fun φ => φ i) 6 (levelLaw b Q M mass g j) ∧
        eLpNorm (fun φ => φ i) 6 (levelLaw b Q M mass g j) ≤ ENNReal.ofReal B :=
    block_memLp_six_of_enorm (measurable_pi_apply i) B (hl j hj i)
  have hspin6 (i : TorusSite L) :
      MemLp (fun φ => φ i) 6 μ ∧ eLpNorm (fun φ => φ i) 6 μ ≤ ENNReal.ofReal B :=
    block_memLp_six_of_enorm (measurable_pi_apply i) B (hp i)
  have heta6 (i : TorusSite (s * N)) :
      MemLp (fun φ => φ i) 6 η ∧ eLpNorm (fun φ => φ i) 6 η ≤ ENNReal.ofReal B := by
    rw [← hmap]
    refine ⟨(memLp_map_measure_iff (measurable_pi_apply i).aestronglyMeasurable hV.aemeasurable).2
      (hspin6 (e.symm i)).1, ?_⟩
    rw [eLpNorm_map_measure (measurable_pi_apply i).aestronglyMeasurable hV.aemeasurable]
    exact (hspin6 (e.symm i)).2
  have hUeq (φ : TorusField L) : U (V φ) =
      (covariance_blockProduct b Q M m hm *ᵥ (smoothing L *ᵥ φ)) 0 := by
    rw [covariance_blockProduct_eq b Q M ho m hm, Matrix.submatrix_mulVec_equiv]
    change (blockAvg s N *ᵥ (smoothing (s * N) *ᵥ V φ)) 0 =
      (blockAvg s N *ᵥ ((smoothing L *ᵥ φ) ∘ e.symm)) 0
    rw [cast_smoothing]
  have hUInt : (∫ φ, U φ ^ 6 ∂η) ≤ B ^ 6 := by
    rw [← hmap, integral_map hV.aemeasurable (row_smooth_measurable.pow_const 6).aestronglyMeasurable]
    change (∫ φ, U (V φ) ^ 6 ∂μ) ≤ _
    simp_rw [hUeq]
    have h := blockChain_sixth_le hChain hg (fun j hj i => (hlevel6 j hj i).1)
      (fun i => (hspin6 i).1) m hm (ContinuousLinearMap.proj 0)
    simp only [ContinuousLinearMap.proj_apply] at h
    exact h.trans (block_sixth_bound_of_eLpNorm (hlevel6 m hm 0).1 hB.le (hlevel6 m hm 0).2)
  have hUc4 : cum4 (levelLaw b Q M mass g m) (fun φ => φ 0) = cum4 η U := by
    have h4 (j : ℕ) (hj : j ≤ M) (i : TorusSite (levelSide Q b M j)) :
        MemLp (fun φ => φ i) 4 (levelLaw b Q M mass g j) := by
      let : IsProbabilityMeasure (levelLaw b Q M mass g j) := (hc.2.1.1 j hj).isProbabilityMeasure
      exact (hlevel6 j hj i).1.mono_exponent (by norm_num)
    have hS4 (i : TorusSite L) : MemLp (fun φ => φ i) 4 μ :=
      (hspin6 i).1.mono_exponent (by norm_num)
    have h := blockChain_cum4 hChain hg h4 hS4 m hm (ContinuousLinearMap.proj 0)
    rw [← hmap, cum4_map hV row_smooth_measurable]
    change _ = cum4 μ (fun φ => U (V φ))
    simp_rw [hUeq]
    exact h
  have hSc4 : cum4 (torusLaw L μ) (blockAverage b m) = cum4 η S := by
    have hmP : Measurable (periodize L) := Measurable.of_eval fun i => measurable_pi_apply (blockReduce L i)
    rw [torusLaw, cum4_map hmP (blockAverage_measurable b m), ← hmap, cum4_map hV row_measurable]
    congr 1
    funext φ
    rw [blockRow_zero_sum]
    simp only [blockAverage, s, Nat.cast_pow]
    congr 1
    apply Finset.sum_congr rfl
    intro z _
    change φ (blockReduce L z) = φ (e.symm (blockReduce (s * N) z))
    rw [cast_reduce]
  have hN : 1 < N := by
    obtain ⟨q, hq⟩ := hQ
    have hQpos := NeZero.pos Q
    have hle : Q ≤ N := Nat.le_mul_of_pos_right _ (pow_pos (NeZero.pos b) _)
    omega
  have hEven : Even (s * N) := (hQ.mul_right (b ^ (M - m))).mul_left _
  have hprob : IsProbabilityMeasure η := inferInstance
  rw [hUc4, hSc4]
  simpa only [s, Nat.cast_pow] using hcomp s N ho.pow hN hEven g mass hg hprob heta6 hUInt

end Phi44.Proofs
