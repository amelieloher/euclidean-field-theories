module

public import SigmaModel.Proofs.Euclid.VectorHeat.Equation
public import SigmaModel.Proofs.Euclid.Heat.Invariant
public import SigmaModel.Proofs.Euclid.Weighted.Energy
public import SigmaModel.Proofs.Euclid.Propagator.Bound
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# EuclidResponseRepresentation
P2:L2581–2586, L2616–2624.
Subtract the finite-time smooth response from the given weak solution. Its
source decays exponentially, so the weak inverse estimate gives convergence
in measure. The same integrals converge pointwise to the infinite-time response.
-/

public section

open MeasureTheory Finset Filter
open scoped ENNReal NNReal Topology

namespace SigmaModel

noncomputable section

namespace EuclidVectorHeatTools

variable {ι : Type} [Fintype ι] [DecidableEq ι] [PseudoMetricSpace ι] {d j : ℕ}
variable {W : EuclidCoords ι d → ℝ} {γ a M b : ℝ} {B : ι → ι → ℝ}

/-- Bound the ordinary Euclidean norm by a common coordinate majorant. -/
theorem euclidean_norm_bound {I : Type*} [Fintype I] (v : I → ℝ) {D : ℝ}
    (hD : 0 ≤ D) (hv : ∀ i, ‖v i‖ ≤ D) :
    ‖(WithLp.toLp 2 v : EuclideanSpace ℝ I)‖ ≤ Real.sqrt (Fintype.card I) * D := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (by positivity)]
  calc
    _ ≤ ∑ _i : I, D ^ 2 := sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hv i) 2
    _ = _ := by simp

private theorem inverse_component_bound
    (hw : EuclidWeightedEnergy.Stmt) (hj : 0 < j)
    (hb : 0 < b) (hW : EuclidPotential W γ) (hB : EuclidRange W B a M)
    {f u : EuclidCoords ι d → EuclidTensor ι d j} {du : _}
    (hu : EuclidSolves b W f u du) (hf : Measurable f)
    {D : ℝ} (hD : 0 ≤ D) {Q : EuclidCoords ι d → ℝ}
    (hQ : ∀ z, 0 ≤ Q z) (hQi : MemLp Q 2 (euclidLaw b W))
    (hbound : ∀ z A, ‖f z A‖ ≤ D * Q z) (A : EuclidIndex ι d j) :
    euclidLp (euclidLaw b W) 2 (fun z => u z A) ≤
      2 / (j * γ) * (Real.sqrt (Fintype.card (EuclidIndex ι d j)) * D) *
        euclidLp (euclidLaw b W) 2 Q := by
  let μ := euclidLaw b W
  let L := fun v : EuclidTensor ι d j => (WithLp.toLp 2 v : EuclideanSpace ℝ (EuclidIndex ι d j))
  let E := Real.sqrt (Fintype.card (EuclidIndex ι d j)) * D
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hq : MemLp (fun z => E * Q z) 2 μ := hQi.const_mul E
  have hlf : AEStronglyMeasurable (fun z => L (f z)) μ :=
    ((PiLp.continuous_toLp 2 _).measurable.comp hf).aestronglyMeasurable
  have hfb (z : EuclidCoords ι d) : ‖L (f z)‖ ≤ E * Q z := by
    have h := euclidean_norm_bound (f z) (mul_nonneg hD (hQ z)) (hbound z)
    simpa only [E, mul_assoc] using h
  have hlfp := hq.mono' hlf (ae_of_all _ hfb)
  have hw0 : ∀ (k : Fin j) (x y : ι), |(0 : ℝ) - 0| ≤ euclidRate γ a M * dist x y := by
    intro k x y
    rw [sub_self, abs_zero]
    exact mul_nonneg (le_min hB.1.le (Real.sqrt_nonneg _)) dist_nonneg
  have hwe := hw d j γ a M b W B hj hb hW hB f u du hu 2 (fun _ _ => 0) le_rfl hw0
  have hwe' : MemLp (fun z => L (u z)) 2 μ ∧
      euclidLp μ 2 (fun z => L (u z)) ≤ 2 / (j * γ) * euclidLp μ 2 (fun z => L (f z)) := by
    simpa only [sum_const_zero, Real.exp_zero, one_mul, ENNReal.coe_ofNat] using
      hwe (by simpa only [sum_const_zero, Real.exp_zero, one_mul, ENNReal.coe_ofNat] using hlfp)
  have h1 : euclidLp μ 2 (fun z => u z A) ≤ euclidLp μ 2 (fun z => L (u z)) := by
    unfold euclidLp
    apply ENNReal.toReal_mono hwe'.1.eLpNorm_ne_top
    exact eLpNorm_mono_ae (hu.1.1 A).aestronglyMeasurable
      (ae_of_all _ fun z => PiLp.norm_apply_le (L (u z)) A)
  have h2 : euclidLp μ 2 (fun z => L (f z)) ≤ E * euclidLp μ 2 Q := by
    have h := ENNReal.toReal_mono hq.eLpNorm_ne_top
      (eLpNorm_mono_ae_real (p := 2) hlf (ae_of_all _ hfb))
    change _ ≤ _ at h
    unfold euclidLp
    refine h.trans_eq ?_
    change (eLpNorm (E • Q) 2 μ).toReal = _
    rw [eLpNorm_const_smul, ENNReal.toReal_mul]
    simp [Real.norm_of_nonneg hE]
  calc
    _ ≤ _ := h1
    _ ≤ _ := hwe'.2
    _ ≤ 2 / (j * γ) * (E * euclidLp μ 2 Q) :=
      mul_le_mul_of_nonneg_left h2
        (div_nonneg (by norm_num) (mul_nonneg (Nat.cast_nonneg _) hW.1.le))
    _ = _ := by dsimp [E]; ring

private theorem time_integral_limit {g : ℝ → ℝ} (hg : IntegrableOn g (Set.Ioi 0)) :
    Tendsto (fun n : ℕ => ∫ t in Set.Ioc 0 (n : ℝ), g t) atTop
      (𝓝 (∫ t in Set.Ioi 0, g t)) := by
  have hset : (⋃ n : ℕ, Set.Ioc (0 : ℝ) (n : ℝ)) = Set.Ioi 0 := by
    ext t
    simp only [Set.mem_iUnion, Set.mem_Ioc, Set.mem_Ioi]
    exact ⟨fun ⟨n, hn, _⟩ => hn, fun ht => by
      obtain ⟨n, hn⟩ := exists_nat_gt t
      exact ⟨n, ht, hn.le⟩⟩
  rw [← hset] at hg ⊢
  exact tendsto_setIntegral_of_monotone (fun _ => measurableSet_Ioc)
    (fun i j hij t ht => ⟨ht.1, ht.2.trans (by exact_mod_cast hij)⟩) hg

end EuclidVectorHeatTools

open EuclidVectorHeatTools

private theorem response_representation
    (hi : EuclidFlowInvariant.Stmt) (heq : EuclidVectorHeatEquation.Stmt)
    (hw : EuclidWeightedEnergy.Stmt) : EuclidResponseRepresentation.Stmt := by
  intro ι _ _ _ d γ a M b W B N X hb hN hW hB hX
  let _ := N.space
  intro G hG f hf u du hu
  obtain ⟨C, k, hC, hdec, hint⟩ := vector_heat_decay hi EuclidPropagatorBound.proof
    hb hN hW hB hX hf G hG
  refine ⟨fun z c t ht => (hdec z c t ht).1, hint, ?_⟩
  let T := euclidVectorHeat N X G f
  let μ := euclidLaw b W
  have : IsProbabilityMeasure μ := (EuclidNormalize.proof d γ b W hb hW).2.2.1
  let V (n : ℕ) z (A : EuclidIndex ι d 1) := ∫ t in Set.Ioc 0 (n : ℝ), T t z (A 0)
  let Q := fun z : EuclidCoords ι d => growth z ^ k
  have hQ : MemLp Q 2 μ := EuclidGibbs.polynomial_memLp hb hW (growth_jets k) 2
  have hfin (n : ℕ) := finite_response heq hb hN hW hX hf G hG n (Nat.cast_nonneg _)
  have hsub (n : ℕ) : EuclidSolves b W (fun z A => T n z (A 0))
      (fun z A => u z A - V n z A)
      (fun z A c => du z A c - Bg.coordDeriv c (fun t => V n t A) z) := by
    have h := sub_solves hb hW hu (hfin n)
    convert h using 1
    funext z A
    ring
  have hreg := (heq d γ b W f N X hb hN hW hX hf G hG).1
  rw [ae_all_iff]
  intro A
  let D := 2 / γ * (Real.sqrt (Fintype.card (EuclidIndex ι d 1)) * C) * euclidLp μ 2 Q
  have hnorm (n : ℕ) : euclidLp μ 2 (fun z => u z A - V n z A) ≤
      D * Real.exp (-γ * n / 2) := by
    have h := inverse_component_bound hw (j := 1) (by norm_num) hb hW hB (hsub n)
      (Measurable.of_eval fun A => (hreg n (Nat.cast_nonneg _) (A 0)).1.continuous.measurable)
      (mul_nonneg hC (Real.exp_nonneg _))
      (fun z => pow_nonneg (zero_le_one.trans (growth_one_le z)) k)
      hQ (fun z A => (hdec z (A 0) n (Nat.cast_nonneg _)).2) A
    convert h using 1
    simp only [Nat.cast_one, one_mul, D]
    ring
  have hnorm0 : Tendsto (fun n : ℕ => euclidLp μ 2 (fun z => u z A - V n z A))
      atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds _
      (fun _ => ENNReal.toReal_nonneg) hnorm
    have he : Tendsto (fun n : ℕ => -γ * (n : ℝ) / 2) atTop atBot := by
      have h := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop
        (show 0 < γ / 2 by linarith [hW.1])
      convert tendsto_neg_atTop_atBot.comp h using 1
      funext n
      simp only [Function.comp_apply]
      ring
    simpa using (Real.tendsto_exp_atBot.comp he).const_mul D
  have hLp : Tendsto (fun n : ℕ => eLpNorm ((fun z => V n z A) - fun z => u z A) 2 μ)
      atTop (𝓝 0) := by
    have h := ENNReal.tendsto_ofReal hnorm0
    simp only [ENNReal.ofReal_zero] at h
    convert h using 1
    funext n
    unfold euclidLp
    simp only [ENNReal.coe_ofNat]
    have hfinite : eLpNorm (fun z => u z A - V n z A) (2 : ℝ≥0∞) μ ≠ ⊤ :=
      ((hsub n).1.1 A).eLpNorm_ne_top
    rw [ENNReal.ofReal_toReal hfinite]
    rw [show ((fun z => V n z A) - fun z => u z A) =
      -(fun z => u z A - V n z A) by funext z; simp [Pi.sub_apply],
      eLpNorm_neg]
  have hmeas : TendstoInMeasure μ (fun n z => V n z A) atTop (fun z => u z A) :=
    tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) hLp
  have hpoint : TendstoInMeasure μ (fun n z => V n z A) atTop
      (fun z => euclidResponseIntegral N X G f z (A 0)) := by
    apply tendstoInMeasure_of_tendsto_ae
    · intro n
      exact ((hfin n).1.1 A).aestronglyMeasurable
    · exact ae_of_all _ fun z => time_integral_limit (hint z (A 0))
  exact tendstoInMeasure_ae_unique hmeas hpoint

theorem EuclidResponseRepresentation.proof : EuclidResponseRepresentation.Stmt :=
  response_representation EuclidFlowInvariant.proof EuclidVectorHeatEquation.proof
    EuclidWeightedEnergy.proof

end
end SigmaModel
