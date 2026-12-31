module

public import SigmaModel.Proofs.Euclid.Heat.NoiseLaw
public import SigmaModel.Proofs.Euclid.Flow.Regularity
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Polynomial path bounds and time continuity, P2:L2570, L2616.
-/

public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace SigmaModel.EuclidHeatTools

open EuclidFlowTools

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}

structure FlowBounds {N : EuclidNoise ι d} (X : EuclidFlow N) (T : ℝ) where
  m : N.Ω → ℝ
  nonneg : ∀ ξ, 0 ≤ m ξ
  moments : letI := N.space
    ∀ k : ℕ, Integrable (fun ξ => (1+m ξ)^k) N.law
  A : ℝ
  k : ℕ
  A_one : 1 ≤ A
  noise_bound : ∀ ξ z t, t ∈ Icc 0 T →
    1+‖z+N.path ξ t‖ ≤ A * ((1+‖z‖)*(1+m ξ))^k
  flow_bound : ∀ ξ z t, t ∈ Icc 0 T →
    1+‖X ξ z t‖ ≤ A * ((1+‖z‖)*(1+m ξ))^k

private theorem one_add_pow_moment {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m : Ω → ℝ} (hm0 : ∀ ξ, 0 ≤ m ξ)
    (hmp : ∀ p : ℝ≥0, MemLp m p μ) (k : ℕ) :
    Integrable (fun ξ => (1+m ξ)^k) μ := by
  have hm : MemLp m (k : ℝ≥0∞) μ := by
    simpa only [ENNReal.coe_natCast] using hmp (k : ℝ≥0)
  have h1 : MemLp (fun _ : Ω => (1 : ℝ)) (k : ℝ≥0∞) μ := memLp_const 1
  have h := h1.add hm
  have he ξ : ‖1+m ξ‖ = 1+m ξ := Real.norm_of_nonneg (by positivity [hm0 ξ])
  simpa only [Pi.add_apply, he] using h.integrable_norm_pow'

theorem flow_bounds {γ b : ℝ} {W : EuclidCoords ι d → ℝ}
    {N : EuclidNoise ι d} {X : EuclidFlow N}
    (hb : 0 < b) (hN : N.IsBrownian b) (hW : EuclidPotential W γ)
    (hX : X.IsSolution N W) {T : ℝ} (hT : 0 ≤ T) : Nonempty (FlowBounds X T) := by
  let _ := N.space
  have _ := hN.1
  obtain ⟨S,hrep,hSs,hSj⟩ := flowPath_representation hN hW hX hT
  obtain ⟨C,k,hC,hCb⟩ := hSj 0
  simp only [norm_iteratedFDeriv_zero] at hCb
  obtain ⟨m,hm,hmp,hmb⟩ := EuclidNoiseMoments.proof d b N hb hN T hT
  have hm0 ξ : 0 ≤ m ξ := (norm_nonneg _).trans (hmb ξ 0 ⟨le_rfl,hT⟩)
  have hmoment : ∀ k : ℕ, Integrable (fun ξ => (1+m ξ)^k) N.law :=
    one_add_pow_moment hm0 hmp
  refine ⟨⟨m,hm0,hmoment,1+C,k+1,le_add_of_nonneg_right hC,?_,?_⟩⟩
  · intro ξ z t ht
    have h1 : 1+‖z+N.path ξ t‖ ≤ (1+‖z‖)*(1+m ξ) := by
      have h := (norm_add_le z (N.path ξ t)).trans (add_le_add_right (hmb ξ t ht) ‖z‖)
      nlinarith [mul_nonneg (norm_nonneg z) (hm0 ξ)]
    have h2 : 1 ≤ (1+‖z‖)*(1+m ξ) :=
      one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (norm_nonneg z))
        (le_add_of_nonneg_right (hm0 ξ))
    have h3 := pow_le_pow_right₀ h2 (show 1 ≤ k+1 by omega)
    rw [pow_one] at h3
    exact h1.trans (h3.trans (le_mul_of_one_le_left (by positivity) (by linarith)))
  · intro ξ z t ht
    let τ : Set.Icc (0 : ℝ) T := ⟨t,ht⟩
    have hval : ‖X ξ z t‖ ≤ ‖S (constPathCLM z + noisePath hN ξ)‖ := by
      rw [show X ξ z t = S (constPathCLM z + noisePath hN ξ) τ by
        rw [← hrep ξ z, flowPath_apply]]
      exact ContinuousMap.norm_coe_le_norm _ _
    have hn : ‖noisePath (T := T) hN ξ‖ ≤ m ξ :=
      (ContinuousMap.norm_le _ (hm0 ξ)).mpr fun u => by
        rw [noisePath_apply]
        exact hmb ξ u u.2
    have hc : ‖(constPathCLM z : C(Set.Icc (0 : ℝ) T, EuclidCoords ι d))‖ ≤ ‖z‖ :=
      (ContinuousMap.norm_le _ (norm_nonneg z)).mpr fun u => by rw [constPathCLM_apply]
    let B := (1+‖z‖)*(1+m ξ)
    have hB : 1 ≤ B := one_le_mul_of_one_le_of_one_le
      (le_add_of_nonneg_right (norm_nonneg z)) (le_add_of_nonneg_right (hm0 ξ))
    have hbase : 1+‖constPathCLM z + noisePath (T := T) hN ξ‖ ≤ B := by
      dsimp [B]
      nlinarith [norm_add_le (constPathCLM z) (noisePath (T := T) hN ξ),
        mul_nonneg (norm_nonneg z) (hm0 ξ)]
    calc
      _ ≤ 1+C*B^k := add_le_add_right (hval.trans ((hCb _).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbase _) hC))) _
      _ ≤ (1+C)*B^(k+1) := by
        rw [add_mul, one_mul]
        gcongr
        · exact one_le_pow₀ hB
        · exact Nat.le_succ _

theorem initial_value {b : ℝ} {N : EuclidNoise ι d}
    {W : EuclidCoords ι d → ℝ} {X : EuclidFlow N}
    (hN : N.IsBrownian b) (hX : X.IsSolution N W) (ξ : N.Ω) (z : EuclidCoords ι d) :
    X ξ z 0 = z := by
  rw [(hX.2 ξ z).2 0 le_rfl, (hN.2.2.1 ξ).2]
  simp

omit [DecidableEq ι] in
private theorem test_path_bound {N : EuclidNoise ι d} {X : EuclidFlow N} {T : ℝ}
    (B : FlowBounds X T) {f : EuclidCoords ι d → ℝ}
    (hf : Bg.HasPolynomialJets f) (z : EuclidCoords ι d) :
    letI := N.space
    ∃ M : N.Ω → ℝ, Integrable M N.law ∧ ∀ ξ t, t ∈ Icc 0 T →
      ‖f (X ξ z t)‖ ≤ M ξ ∧ ‖f (z+N.path ξ t)‖ ≤ M ξ := by
  let _ := N.space
  obtain ⟨C,k,hC,hf0⟩ := hf.2 0
  simp only [norm_iteratedFDeriv_zero] at hf0
  let q := B.k*k
  let A := C*B.A^k*(1+‖z‖)^q
  refine ⟨fun ξ => A*(1+B.m ξ)^q, (B.moments q).const_mul _, fun ξ t ht => ?_⟩
  have he : C*(B.A*((1+‖z‖)*(1+B.m ξ))^B.k)^k = A*(1+B.m ξ)^q := by
    dsimp [A,q]
    rw [mul_pow, ← pow_mul, mul_pow]
    ring
  change ‖f (X ξ z t)‖ ≤ A*(1+B.m ξ)^q ∧ ‖f (z+N.path ξ t)‖ ≤ A*(1+B.m ξ)^q
  rw [← he]
  exact ⟨(hf0 _).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (B.flow_bound ξ z t ht) _) hC),
    (hf0 _).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (B.noise_bound ξ z t ht) _) hC)⟩

theorem heat_test_integrable_pair {γ b : ℝ} {W f : EuclidCoords ι d → ℝ}
    {N : EuclidNoise ι d} {X : EuclidFlow N}
    (hb : 0 < b) (hN : N.IsBrownian b) (hW : EuclidPotential W γ)
    (hX : X.IsSolution N W) (hf : Bg.HasPolynomialJets f)
    (z : EuclidCoords ι d) (t : ℝ) (ht : 0 ≤ t) :
    letI := N.space
    Integrable (fun ξ => f (X ξ z t)) N.law ∧
      Integrable (fun ξ => f (z+N.path ξ t)) N.law := by
  let _ := N.space
  obtain ⟨B⟩ := flow_bounds hb hN hW hX ht
  obtain ⟨M,hM,hm⟩ := test_path_bound B hf z
  exact ⟨hM.mono' (hf.1.continuous.measurable.comp (hX.1.comp
    (measurable_id.prodMk (measurable_const.prodMk measurable_const)))).aestronglyMeasurable
    (ae_of_all _ fun ξ => (hm ξ t ⟨ht,le_rfl⟩).1),
    hM.mono' (hf.1.continuous.measurable.comp
      (measurable_const.add (noise_eval_measurable hN t))).aestronglyMeasurable
      (ae_of_all _ fun ξ => (hm ξ t ⟨ht,le_rfl⟩).2)⟩

/-- The scalar heat operator is continuous in time on the nonnegative half-line. -/
theorem heat_continuous_time {γ b : ℝ} {W f : EuclidCoords ι d → ℝ}
    {N : EuclidNoise ι d} {X : EuclidFlow N}
    (hb : 0 < b) (hN : N.IsBrownian b) (hW : EuclidPotential W γ)
    (hX : X.IsSolution N W) (hf : Bg.HasPolynomialJets f)
    (z : EuclidCoords ι d) : ContinuousOn (fun t => euclidHeat N X f t z) (Ici 0) := by
  let _ := N.space
  intro t ht
  obtain ⟨B⟩ := flow_bounds hb hN hW hX (T := t+1) (by linarith [show 0 ≤ t from ht])
  obtain ⟨M,hM,hm⟩ := test_path_bound B hf z
  change Tendsto (fun u => ∫ ξ, f (X ξ z u) ∂N.law) (𝓝[Ici 0] t)
    (𝓝 (∫ ξ, f (X ξ z t) ∂N.law))
  have he : ∀ᶠ u in 𝓝[Ici 0] t, u ∈ Icc 0 (t+1) := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (Iio_mem_nhds (show t<t+1 by linarith))] with u hu h'
    exact ⟨hu,h'.le⟩
  apply tendsto_integral_filter_of_dominated_convergence M
  · exact Eventually.of_forall fun u => (hf.1.continuous.measurable.comp (hX.1.comp
      (measurable_id.prodMk (measurable_const.prodMk measurable_const)))).aestronglyMeasurable
  · exact he.mono fun u hu => ae_of_all _ fun ξ => (hm ξ u hu).1
  · exact hM
  · exact ae_of_all _ fun ξ =>
      (hf.1.continuous.comp (hX.2 ξ z).1).continuousAt.continuousWithinAt

theorem heat_state_moment {γ b : ℝ} {W : EuclidCoords ι d → ℝ}
    {N : EuclidNoise ι d} {X : EuclidFlow N}
    (hb : 0 < b) (hN : N.IsBrownian b) (hW : EuclidPotential W γ)
    (hX : X.IsSolution N W) (z : EuclidCoords ι d) (t : ℝ) (ht : 0 ≤ t) (k : ℕ) :
    letI := N.space
    Integrable (fun ξ => (1+‖X ξ z t‖)^k) N.law := by
  let _ := N.space
  obtain ⟨B⟩ := flow_bounds hb hN hW hX ht
  let q := B.k*k
  let A := B.A^k*(1+‖z‖)^q
  have hm : Measurable (fun ξ => X ξ z t) :=
    hX.1.comp (measurable_id.prodMk (measurable_const.prodMk measurable_const))
  apply ((B.moments q).const_mul A).mono'
  · exact ((measurable_const.add hm.norm).pow_const k).aestronglyMeasurable
  · apply ae_of_all
    intro ξ
    rw [Real.norm_of_nonneg (by positivity)]
    refine (pow_le_pow_left₀ (by positivity) (B.flow_bound ξ z t ⟨ht,le_rfl⟩) _).trans_eq ?_
    dsimp [q,A]
    rw [mul_pow, ← pow_mul, mul_pow]
    ring

end SigmaModel.EuclidHeatTools
