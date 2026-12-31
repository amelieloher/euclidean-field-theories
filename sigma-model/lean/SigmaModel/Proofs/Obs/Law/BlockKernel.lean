module

public import SigmaModel.Statements.Obs.Law
import SigmaModel.Proofs.Bg.Gauss.Param.ParamSmooth
import SigmaModel.Proofs.Bg.Gauss.Cutoff.FlatCutoff
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# BlockKernel

At L764–L773 the selector is flat near zero and the two output laws form a
probability mixture. The compact-parameter integral argument follows
`SigmaModel/Proofs/Model/Level/LevelDensitySmooth.lean` in this repository.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace SigmaModel
namespace ObsLaw

private theorem continuous_parameterJet {E D Ω : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup D] [NormedSpace ℝ D]
    [TopologicalSpace Ω] {F : E × D → ℝ} (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    {g : Ω → D} (hg : Continuous g) (j : ℕ) :
    Continuous fun p : E × Ω => iteratedFDeriv ℝ j (fun x => F (x, g p.2)) p.1 := by
  let A := ContinuousLinearMap.inl ℝ E D
  have he (x : E) (z : Ω) :
      iteratedFDeriv ℝ j (fun y => F (y, g z)) x =
        ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : Fin j => A)
          (iteratedFDeriv ℝ j F (x, g z)) := by
    let G := fun p : E × D => F (p + (0, g z))
    have hG : ContDiff ℝ (⊤ : ℕ∞) G := hF.comp (contDiff_id.add contDiff_const)
    have heq : (fun y => F (y, g z)) = G ∘ A := by ext y; simp [G, A]
    rw [heq, A.iteratedFDeriv_comp_right hG x (by simp)]
    change ContinuousMultilinearMap.compContinuousLinearMap
      (iteratedFDeriv ℝ j (fun p => F (p + (0, g z))) (A x)) (fun _ => A) = _
    rw [iteratedFDeriv_comp_add_right]
    simp [A, ContinuousMultilinearMap.compContinuousLinearMapL]
  simp_rw [he]
  exact (ContinuousLinearMap.continuous _).comp
    ((hF.continuous_iteratedFDeriv (by simp)).comp
      (continuous_fst.prodMk (hg.comp continuous_snd)))

private theorem smooth_compact_integral {E D Ω : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {F : E × D → ℝ}
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) {g : Ω → D} (hg : Continuous g) :
    ContDiff ℝ (⊤ : ℕ∞) fun x => ∫ z, F (x, g z) ∂μ := by
  classical
  refine contDiff_iff_forall_nat_le.mpr fun r _ => contDiff_iff_contDiffAt.mpr fun x => ?_
  let H (y : E) (z : Ω) := F (y, g z)
  have hc (j : ℕ) : Continuous fun p : E × Ω => iteratedFDeriv ℝ j (H · p.2) p.1 :=
    continuous_parameterJet hF hg j
  have hcompact : IsCompact (Metric.closedBall x 1 ×ˢ (univ : Set Ω)) :=
    (isCompact_closedBall x 1).prod isCompact_univ
  choose C hC using fun j : ℕ => hcompact.exists_bound_of_continuousOn (hc j).continuousOn
  let B : ℝ := ∑ j ∈ Finset.range (r + 1), max (C j) 0
  have hb (y : E) (hy : y ∈ Metric.ball x 1) (z : Ω) (j : ℕ) (hj : j ≤ r) :
      ‖iteratedFDeriv ℝ j (H · z) y‖ ≤ B :=
    (hC j (y, z) ⟨Metric.ball_subset_closedBall hy, mem_univ z⟩).trans
      ((le_max_left _ _).trans (Finset.single_le_sum
        (fun i _ => le_max_right (C i) 0) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))))
  have hs (z : Ω) : ContDiffOn ℝ r (H · z) (Metric.ball x 1) :=
    ((hF.of_le (by simp : (r : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).comp
      (contDiff_id.prodMk contDiff_const)).contDiffOn
  have hm := Bg.IteratedFDerivMeasurable.proof μ r (Metric.ball x 1) H Metric.isOpen_ball
    (fun y _ => (hF.continuous.comp (continuous_const.prodMk hg)).aestronglyMeasurable)
    (Eventually.of_forall hs)
  have h := Bg.ParametricIntegralJet.proof μ r (Metric.ball x 1) H (fun _ => B)
    Metric.isOpen_ball (integrable_const B) hm
    (Eventually.of_forall fun z => ⟨hs z, fun y hy j hj => hb y hy z j hj⟩)
  exact h.1.contDiffAt (Metric.ball_mem_nhds x zero_lt_one)

private noncomputable def noiseWeight {n : ℕ} (b : ℝ) (v u : Amb n) : ℝ :=
  Real.exp (-b * ‖v - u‖ ^ 2 / 2)

private noncomputable def noiseMass {n : ℕ} (b : ℝ) (u : Amb n) : ℝ :=
  ∫ v : Sph n, noiseWeight b v u ∂sphUnif n

private noncomputable def noise {n : ℕ} (b : ℝ) (v u : Amb n) : ℝ :=
  noiseWeight b v u / noiseMass b u

private theorem noiseWeight_smooth {n : ℕ} (b : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : Amb n × Amb n => noiseWeight b p.1 p.2) := by
  have h := (contDiff_norm_sq ℝ (E := Amb n) (n := (⊤ : ℕ∞))).comp
    (contDiff_fst.sub contDiff_snd)
  exact ((contDiff_const.mul h).div_const 2).exp

private theorem noiseMass_pos {n : ℕ} (hn : 0 < n) (b : ℝ) (u : Amb n) :
    0 < noiseMass b u := by
  let := isProbabilityMeasure_sphUnif hn
  have hp : Continuous (fun v : Sph n => ((v : Amb n), u)) :=
    continuous_subtype_val.prodMk continuous_const
  have hc := (noiseWeight_smooth (n := n) b).continuous.comp hp
  have hi := hc.integrable_of_hasCompactSupport (μ := sphUnif n)
    (HasCompactSupport.of_compactSpace _)
  unfold noiseMass
  have hnonneg (v : Sph n) : 0 ≤ noiseWeight b v u := (Real.exp_pos _).le
  apply (integral_pos_iff_support_of_nonneg hnonneg hi).mpr
  have hs : Function.support (fun v : Sph n => noiseWeight b v u) = univ :=
    eq_univ_of_forall fun _ => (Real.exp_pos _).ne'
  simp [hs]

private theorem noise_smooth {n : ℕ} (hn : 0 < n) (b : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : Amb n × Amb n => noise b p.1 p.2) := by
  let := isProbabilityMeasure_sphUnif hn
  have hswap : ContDiff ℝ (⊤ : ℕ∞) (fun p : Amb n × Amb n => (p.2, p.1)) :=
    contDiff_snd.prodMk contDiff_fst
  have hflip := (noiseWeight_smooth (n := n) b).comp hswap
  have hm := smooth_compact_integral (sphUnif n) hflip continuous_subtype_val
  change ContDiff ℝ (⊤ : ℕ∞) (noiseMass (n := n) b) at hm
  have hsnd : ContDiff ℝ (⊤ : ℕ∞) (Prod.snd : Amb n × Amb n → Amb n) := contDiff_snd
  have hpos (p : Amb n × Amb n) : noiseMass b p.2 ≠ 0 := (noiseMass_pos hn b p.2).ne'
  exact (noiseWeight_smooth (n := n) b).div (hm.comp hsnd) hpos

private theorem noise_integrable {n : ℕ} (hn : 0 < n) (b : ℝ) (u : Amb n) :
    Integrable (fun v : Sph n => noise b v u) (sphUnif n) := by
  let := isProbabilityMeasure_sphUnif hn
  have hp : Continuous (fun v : Sph n => ((v : Amb n), u)) :=
    continuous_subtype_val.prodMk continuous_const
  exact ((noise_smooth hn b).continuous.comp hp).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private theorem noise_integral {n : ℕ} (hn : 0 < n) (b : ℝ) (u : Amb n) :
    ∫ v : Sph n, noise b v u ∂sphUnif n = 1 := by
  simp only [noise, integral_div]
  exact div_self (noiseMass_pos hn b u).ne'

private theorem noise_pos {n : ℕ} (hn : 0 < n) (b : ℝ) (v u : Amb n) :
    0 < noise b v u :=
  div_pos (Real.exp_pos _) (noiseMass_pos hn b u)

private def onBlock {n : ℕ} (g : StepGrid) (s : g.block → Amb n) (k : Lattice) : Amb n :=
  if hk : k ∈ g.block then s ⟨k, hk⟩ else 0

private theorem mean_smooth {n : ℕ} (g : StepGrid) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : (g.block → Amb n) × Amb n => g.mean (onBlock g p.1)) := by
  unfold StepGrid.mean
  refine ContDiff.sum fun k hk => ?_
  simp only [onBlock, dite_eq_left hk]
  exact (contDiff_const_smul (g.weight k)).comp
    ((contDiff_apply ℝ (Amb n) (⟨k, hk⟩ : g.block)).comp contDiff_fst)

private noncomputable def sampled {n : ℕ} (g : StepGrid) (b : ℝ)
    (s : Lattice → Amb n) (v : Amb n) : ℝ :=
  ∑ k ∈ g.block, g.weight k * noise b v (s k)

private theorem sampled_smooth {n : ℕ} (hn : 0 < n) (g : StepGrid) (b : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞)
      (fun p : (g.block → Amb n) × Amb n => sampled g b (onBlock g p.1) p.2) := by
  unfold sampled
  refine ContDiff.sum fun k hk => ?_
  simp only [onBlock, dite_eq_left hk]
  have hread : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : (g.block → Amb n) × Amb n => (p.2, p.1 ⟨k, hk⟩)) :=
    contDiff_snd.prodMk ((contDiff_apply ℝ (Amb n) (⟨k, hk⟩ : g.block)).comp contDiff_fst)
  have hs := (noise_smooth hn b).comp hread
  exact contDiff_const.mul hs

private theorem blockKernel_smooth {n : ℕ} (hn : 0 < n) (g : StepGrid) (b : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞)
      (fun p : (g.block → Amb n) × Amb n => g.blockKernel b (onBlock g p.1) p.2) := by
  let m (p : (g.block → Amb n) × Amb n) := g.mean (onBlock g p.1)
  have hm : ContDiff ℝ (⊤ : ℕ∞) m := mean_smooth g
  have hs := sampled_smooth hn g b
  change ContDiff ℝ (⊤ : ℕ∞) (fun p : (g.block → Amb n) × Amb n =>
    selector ‖m p‖ * noise b p.2 (‖m p‖⁻¹ • m p) +
      (1 - selector ‖m p‖) * sampled g b (onBlock g p.1) p.2)
  refine contDiff_iff_contDiffAt.mpr fun p => ?_
  by_cases hp : m p = 0
  · apply hs.contDiffAt.congr_of_eventuallyEq
    have he : ∀ᶠ q in 𝓝 p, ‖m q‖ < 1 / 2 :=
      hm.continuous.norm.continuousAt.eventually_lt continuousAt_const (by simp [hp])
    filter_upwards [he] with q hq
    simp [Bg.SelectorFlatDeriv.proof.2.2.1 _ hq.le]
  · have hnorm := hm.contDiffAt.norm ℝ hp
    have hsel := Bg.SelectorFlatDeriv.proof.1.contDiffAt.comp p hnorm
    have hdir := (hnorm.inv (norm_ne_zero_iff.mpr hp)).smul hm.contDiffAt
    have hv : ContDiffAt ℝ (⊤ : ℕ∞) (Prod.snd : (g.block → Amb n) × Amb n → Amb n) p :=
      contDiff_snd.contDiffAt
    have hnoise := (noise_smooth hn b).contDiffAt.comp p (hv.prodMk hdir)
    exact (hsel.mul hnoise).add ((contDiffAt_const.sub hsel).mul hs.contDiffAt)

private theorem weight_nonneg {g : StepGrid} {A : ℕ → ℝ} (hg : g.IsRegular A)
    (k : Lattice) : 0 ≤ g.weight k := by
  unfold StepGrid.weight StepGrid.rawWeight
  refine div_nonneg ?_ hg.mass_pos.le
  split
  · exact mul_nonneg (hg.bump.nonneg _) (hg.bump.nonneg _)
  · exact le_rfl

private theorem weight_sum {g : StepGrid} {A : ℕ → ℝ} (hg : g.IsRegular A) :
    ∑ k ∈ g.block, g.weight k = 1 := by
  simp only [StepGrid.weight, ← Finset.sum_div, div_self hg.mass_pos.ne']

private theorem sampled_pos {n : ℕ} (hn : 0 < n) {g : StepGrid} {A : ℕ → ℝ}
    (hg : g.IsRegular A) (b : ℝ) (s : Lattice → Amb n) (v : Amb n) :
    0 < sampled g b s v := by
  have hex : ∃ k ∈ g.block, 0 < g.weight k := by
    by_contra! h
    have hz : ∑ k ∈ g.block, g.weight k = 0 :=
      Finset.sum_eq_zero fun k hk => (h k hk).antisymm (weight_nonneg hg k)
    rw [weight_sum hg] at hz
    exact one_ne_zero hz
  obtain ⟨k, hk, hw⟩ := hex
  exact Finset.sum_pos' (fun i _ => mul_nonneg (weight_nonneg hg i) (noise_pos hn b _ _).le)
    ⟨k, hk, mul_pos hw (noise_pos hn b _ _)⟩

private theorem blockKernel_pos {n : ℕ} (hn : 0 < n) {g : StepGrid} {A : ℕ → ℝ}
    (hg : g.IsRegular A) (b : ℝ) (s : Lattice → Amb n) (v : Amb n) :
    0 < g.blockKernel b s v := by
  let w := selector ‖g.mean s‖
  change 0 < w * noise b v (‖g.mean s‖⁻¹ • g.mean s) + (1 - w) * sampled g b s v
  have hw : 0 ≤ w ∧ w ≤ 1 := Bg.SelectorFlatDeriv.proof.2.1 _
  have hs := sampled_pos hn hg b s v
  rcases hw.1.eq_or_lt with hz | hz
  · simpa only [← hz, zero_mul, sub_zero, one_mul, zero_add] using hs
  · exact add_pos_of_pos_of_nonneg (mul_pos hz (noise_pos hn b _ _))
      (mul_nonneg (sub_nonneg.mpr hw.2) hs.le)

private theorem sampled_integral {n : ℕ} (hn : 0 < n) {g : StepGrid} {A : ℕ → ℝ}
    (hg : g.IsRegular A) (b : ℝ) (s : Lattice → Amb n) :
    ∫ v : Sph n, sampled g b s v ∂sphUnif n = 1 := by
  unfold sampled
  rw [integral_finsetSum g.block
    (fun k _ => (noise_integrable hn b (s k)).const_mul (g.weight k))]
  simp only [integral_const_mul, noise_integral hn b, mul_one, weight_sum hg]

private theorem blockKernel_integral {n : ℕ} (hn : 0 < n) {g : StepGrid} {A : ℕ → ℝ}
    (hg : g.IsRegular A) (b : ℝ) (s : Lattice → Amb n) :
    ∫ v : Sph n, g.blockKernel b s v ∂sphUnif n = 1 := by
  let w := selector ‖g.mean s‖
  let u := ‖g.mean s‖⁻¹ • g.mean s
  change (∫ v : Sph n, w * noise b v u + (1 - w) * sampled g b s v ∂sphUnif n) = 1
  have hi := noise_integrable hn b u
  have hj : Integrable (fun v : Sph n => sampled g b s v) (sphUnif n) := by
    unfold sampled
    exact integrable_finsetSum g.block
      (fun k _ => (noise_integrable hn b (s k)).const_mul (g.weight k))
  rw [integral_add (hi.const_mul w) (hj.const_mul (1 - w))]
  simp only [integral_const_mul, noise_integral hn b, sampled_integral hn hg b s, mul_one]
  ring

end ObsLaw

theorem BlockKernel.proof : BlockKernel.Stmt := by
  intro n g A b hn hg _
  have hn₀ : 0 < n := by omega
  refine ⟨ObsLaw.blockKernel_smooth hn₀ g b, fun s => ⟨?_, ?_⟩⟩
  · intro v
    exact ObsLaw.blockKernel_pos hn₀ hg b (fun k => (s k : Amb n)) v
  · exact ObsLaw.blockKernel_integral hn₀ hg b (fun k => (s k : Amb n))

end SigmaModel
