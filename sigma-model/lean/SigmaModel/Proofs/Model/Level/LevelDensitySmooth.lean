module

public import SigmaModel.Statements.Model.LevelSmooth
import SigmaModel.Proofs.Bg.Gauss.Param.ParamSmooth
import SigmaModel.Proofs.Bg.Gauss.Cutoff.FlatCutoff
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Smooth positive level densities

`LevelDensitySmooth` formalizes the smooth, positive density at L773 for the iterated
observations of L327–L337 and L762–L772. Compactness gives local domination of the
parameter jets for the output integrals.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace SigmaModel

private theorem integral_pos_on_compact {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {f : Ω → ℝ} (hf : Continuous f) (hpos : ∀ z, 0 < f z) : 0 < ∫ z, f z ∂μ := by
  have hi := hf.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace f)
  rw [integral_pos_iff_support_of_nonneg (fun z => (hpos z).le) hi]
  have hs : Function.support f = univ := Set.eq_univ_of_forall fun z => (hpos z).ne'
  simp [hs]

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

private noncomputable def noiseNumerator {n : ℕ} (b : ℝ) (p : Amb n × Amb n) : ℝ :=
  Real.exp (-b * ‖p.1 - p.2‖ ^ 2 / 2)

private theorem noiseNumerator_smooth {n : ℕ} (b : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (noiseNumerator (n := n) b) := by
  have h := (contDiff_norm_sq ℝ (E := Amb n) (n := (⊤ : ℕ∞))).comp
    (contDiff_fst.sub contDiff_snd)
  exact ((contDiff_const.mul h).div_const 2).exp

private noncomputable def noiseNormalizer {n : ℕ} (b : ℝ) (u : Amb n) : ℝ :=
  ∫ v : Sph n, noiseNumerator b (u, (v : Amb n)) ∂sphUnif n

private theorem noiseNormalizer_pos {n : ℕ} (hn : 0 < n) (b : ℝ) (u : Amb n) :
    0 < noiseNormalizer b u := by
  let := isProbabilityMeasure_sphUnif hn
  exact integral_pos_on_compact (sphUnif n)
    ((noiseNumerator_smooth b).continuous.comp (continuous_const.prodMk continuous_subtype_val))
    (fun _ => Real.exp_pos _)

private noncomputable def ambientNoise {n : ℕ} (b : ℝ) (p : Amb n × Amb n) : ℝ :=
  noiseNumerator b p / noiseNormalizer b p.2

private theorem ambientNoise_smooth {n : ℕ} (hn : 0 < n) (b : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (ambientNoise (n := n) b) := by
  let := isProbabilityMeasure_sphUnif hn
  have h : ContDiff ℝ (⊤ : ℕ∞) (noiseNormalizer (n := n) b) :=
    smooth_compact_integral (sphUnif n) (noiseNumerator_smooth b) continuous_subtype_val
  exact (noiseNumerator_smooth b).div (h.comp contDiff_snd) fun p =>
    (noiseNormalizer_pos hn b p.2).ne'

private theorem ambientNoise_pos {n : ℕ} (hn : 0 < n) (b : ℝ) (p : Amb n × Amb n) :
    0 < ambientNoise b p :=
  div_pos (Real.exp_pos _) (noiseNormalizer_pos hn b p.2)

private theorem ambientNoise_eq {n : ℕ} (b : ℝ) (u : Amb n) (v : Sph n) :
    ambientNoise b ((v : Amb n), u) = outputDensity b u v := by
  simp only [ambientNoise, noiseNormalizer, noiseNumerator, outputDensity, norm_sub_rev u]

private theorem weights_nonneg_sum_one {φ : ℝ → ℝ} (hφ : IsBump φ) {L : ℕ} (hL : 8 ≤ L) :
    (∀ k, 0 ≤ obsWeight φ L k) ∧ ∑ k, obsWeight φ L k = 1 := by
  let m : Fin L := ⟨(L - 1) / 2, by omega⟩
  have hlo : L - 2 ≤ 2 * m.val := by dsimp [m]; omega
  have hhi : 2 * m.val + 1 ≤ L := by dsimp [m]; omega
  have hlo' : (L : ℝ) ≤ 2 * (m.val : ℝ) + 2 := by
    exact_mod_cast (show L ≤ 2 * m.val + 2 by omega)
  have hhi' : 2 * (m.val : ℝ) + 1 ≤ L := by exact_mod_cast hhi
  have hL' : (8 : ℝ) ≤ L := by exact_mod_cast hL
  have hm : |((m.val : ℝ) - ((L : ℝ) - 1) / 2) / L| ≤ 0.1 := by
    rw [abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)),
      ← neg_div, div_le_iff₀ (by linarith)]
    linarith
  have hw (k : Fin L × Fin L) : 0 ≤ rawWeight φ L k :=
    mul_nonneg (hφ.nonneg _) (hφ.nonneg _)
  have hsum : 0 < ∑ k, rawWeight φ L k :=
    Finset.sum_pos' (fun k _ => hw k)
      ⟨(m, m), Finset.mem_univ _, mul_pos (hφ.pos _ hm) (hφ.pos _ hm)⟩
  exact ⟨fun k => div_nonneg (hw k) hsum.le, by
    simp only [obsWeight, ← Finset.sum_div, div_self hsum.ne']⟩

private noncomputable def ambientMean {n L : ℕ} (φ : ℝ → ℝ)
    (q : Fin L × Fin L → Amb n) : Amb n :=
  ∑ k, obsWeight φ L k • q k

private noncomputable def sampledDensity {n L : ℕ} (φ : ℝ → ℝ) (b : ℝ)
    (p : Amb n × (Fin L × Fin L → Amb n)) : ℝ :=
  ∑ k, obsWeight φ L k * ambientNoise b (p.1, p.2 k)

private noncomputable def ambientBlock {n L : ℕ} (φ : ℝ → ℝ) (b : ℝ)
    (p : Amb n × (Fin L × Fin L → Amb n)) : ℝ :=
  let m := ambientMean φ p.2
  selector ‖m‖ * ambientNoise b (p.1, ‖m‖⁻¹ • m) +
    (1 - selector ‖m‖) * sampledDensity φ b p

private theorem ambientMean_smooth {n L : ℕ} (φ : ℝ → ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (ambientMean (n := n) (L := L) φ) := by
  unfold ambientMean
  exact ContDiff.sum fun k _ =>
    (contDiff_const_smul (obsWeight φ L k)).comp (contDiff_apply ℝ (Amb n) k)

private theorem sampledDensity_smooth {n L : ℕ} (hn : 0 < n) (φ : ℝ → ℝ) (b : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (sampledDensity (n := n) (L := L) φ b) := by
  unfold sampledDensity
  refine ContDiff.sum fun k _ => contDiff_const.mul ((ambientNoise_smooth hn b).comp ?_)
  exact contDiff_fst.prodMk ((contDiff_apply ℝ (Amb n) k).comp contDiff_snd)

private theorem ambientBlock_smooth {n L : ℕ} (hn : 0 < n) (φ : ℝ → ℝ) (b : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (ambientBlock (n := n) (L := L) φ b) := by
  let m (p : Amb n × (Fin L × Fin L → Amb n)) := ambientMean φ p.2
  have hm : ContDiff ℝ (⊤ : ℕ∞) m := (ambientMean_smooth φ).comp contDiff_snd
  have hs := sampledDensity_smooth (n := n) (L := L) hn φ b
  refine contDiff_iff_contDiffAt.mpr fun p => ?_
  by_cases hp : m p = 0
  · apply hs.contDiffAt.congr_of_eventuallyEq
    have he : ∀ᶠ q in 𝓝 p, ‖m q‖ < 1 / 2 :=
      hm.continuous.norm.continuousAt.eventually_lt continuousAt_const (by simp [hp])
    filter_upwards [he] with q hq
    simp [ambientBlock, ← show m q = ambientMean φ q.2 from rfl,
      Bg.SelectorFlatDeriv.proof.2.2.1 _ hq.le]
  · have hnorm := hm.contDiffAt.norm ℝ hp
    have hsel := Bg.SelectorFlatDeriv.proof.1.contDiffAt.comp p hnorm
    have hdir := (hnorm.inv (norm_ne_zero_iff.mpr hp)).smul hm.contDiffAt
    have hnoise := (ambientNoise_smooth hn b).contDiffAt.comp p
      (contDiff_fst.contDiffAt.prodMk hdir)
    exact (hsel.mul hnoise).add ((contDiffAt_const.sub hsel).mul hs.contDiffAt)

private theorem sampledDensity_pos {n L : ℕ} (hn : 0 < n) {φ : ℝ → ℝ}
    (hφ : IsBump φ) (hL : 8 ≤ L) (b : ℝ) (p : Amb n × (Fin L × Fin L → Amb n)) :
    0 < sampledDensity φ b p := by
  obtain ⟨hw, hsum⟩ := weights_nonneg_sum_one hφ hL
  obtain ⟨k, hk⟩ : ∃ k, 0 < obsWeight φ L k := by
    by_contra! h
    have hzero (k : Fin L × Fin L) : obsWeight φ L k = 0 := (h k).antisymm (hw k)
    simp [hzero] at hsum
  exact Finset.sum_pos' (fun i _ => mul_nonneg (hw i) (ambientNoise_pos hn b _).le)
    ⟨k, Finset.mem_univ _, mul_pos hk (ambientNoise_pos hn b _)⟩

private theorem ambientBlock_pos {n L : ℕ} (hn : 0 < n) {φ : ℝ → ℝ}
    (hφ : IsBump φ) (hL : 8 ≤ L) (b : ℝ) (p : Amb n × (Fin L × Fin L → Amb n)) :
    0 < ambientBlock φ b p := by
  let s := selector ‖ambientMean φ p.2‖
  have hs : 0 ≤ s ∧ s ≤ 1 := Bg.SelectorFlatDeriv.proof.2.1 _
  have hp := sampledDensity_pos hn hφ hL b p
  by_cases h : s = 0
  · simpa [ambientBlock, show selector ‖ambientMean φ p.2‖ = 0 from h] using hp
  · apply add_pos_of_pos_of_nonneg
    · exact mul_pos (lt_of_le_of_ne hs.1 (Ne.symm h)) (ambientNoise_pos hn b _)
    · exact mul_nonneg (sub_nonneg.mpr hs.2) hp.le

private theorem ambientBlock_eq {n L : ℕ} (φ : ℝ → ℝ) (b : ℝ)
    (q : Fin L × Fin L → Sph n) (v : Sph n) :
    ambientBlock φ b ((v : Amb n), fun k => (q k : Amb n)) = blockDensity φ b q v := by
  simp only [ambientBlock, ambientMean, blockMean, sampledDensity, blockDensity, ambientNoise_eq]

private theorem obsStep_extension {n L M : ℕ} [NeZero L] [NeZero M] (hn : 0 < n)
    {φ : ℝ → ℝ} (hφ : IsBump φ) (hL : 8 ≤ L) (b : ℝ)
    {f : Config (Site (L * M) (L * M)) n → ℝ}
    {F : (Site (L * M) (L * M) → Amb n) → ℝ} (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    (hf : ∀ q, 0 < F (fun x => (q x : Amb n)) ∧ F (fun x => (q x : Amb n)) = f q) :
    ∃ G : (Site M M → Amb n) → ℝ, ContDiff ℝ (⊤ : ℕ∞) G ∧
      ∀ V : Config (Site M M) n, 0 < G (fun x => (V x : Amb n)) ∧
        G (fun x => (V x : Amb n)) = obsStep φ L M b f V := by
  let K (p : (Site M M → Amb n) × (Site (L * M) (L * M) → Amb n)) :=
    F p.2 * ∏ Y, ambientBlock φ b (p.1 Y, fun k => p.2 (blockSite Y k))
  have hK : ContDiff ℝ (⊤ : ℕ∞) K := by
    dsimp only [K]
    refine (hF.comp contDiff_snd).mul (contDiff_prod fun Y _ => ?_)
    apply (ambientBlock_smooth (L := L) hn φ b).comp
    exact ((contDiff_apply ℝ (Amb n) Y).comp contDiff_fst).prodMk
      (contDiff_pi.mpr fun k => (contDiff_apply ℝ (Amb n) (blockSite Y k)).comp contDiff_snd)
  let embed (q : Config (Site (L * M) (L * M)) n) := fun x => (q x : Amb n)
  have he : Continuous embed :=
    continuous_pi fun x => continuous_subtype_val.comp (continuous_apply x)
  let μ := productUnif (Site (L * M) (L * M)) n
  let := isProbabilityMeasure_sphUnif hn
  have : IsProbabilityMeasure μ := by
    dsimp only [μ, productUnif]
    infer_instance
  refine ⟨fun v => ∫ q, K (v, embed q) ∂μ, smooth_compact_integral μ hK he, fun V => ⟨?_, ?_⟩⟩
  · exact integral_pos_on_compact μ
      (hK.continuous.comp (continuous_const.prodMk he)) fun q =>
        mul_pos (hf q).1 (Finset.prod_pos fun _ _ => ambientBlock_pos hn hφ hL b _)
  · exact integral_congr_ae (Eventually.of_forall fun q => by
      simp only [K, embed, ambientBlock_eq, (hf q).2])

private theorem obsIter_extension {n L w : ℕ} [NeZero L] [NeZero w] (hn : 0 < n)
    {φ : ℝ → ℝ} (hφ : IsBump φ) (hL : 8 ≤ L) (j : ℕ) (b : ℕ → ℝ)
    (f : Config (Site (obsSide L w j) (obsSide L w j)) n → ℝ)
    (F : (Site (obsSide L w j) (obsSide L w j) → Amb n) → ℝ)
    (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    (hf : ∀ q, 0 < F (fun x => (q x : Amb n)) ∧ F (fun x => (q x : Amb n)) = f q) :
    ∃ G : (Site w w → Amb n) → ℝ, ContDiff ℝ (⊤ : ℕ∞) G ∧
      ∀ V : Config (Site w w) n, 0 < G (fun x => (V x : Amb n)) ∧
        G (fun x => (V x : Amb n)) = obsIter φ L w j b f V := by
  induction j generalizing b with
  | zero => exact ⟨F, hF, hf⟩
  | succ j ih =>
    have hs := obsStep_extension (M := obsSide L w j) hn hφ hL (b 0) hF hf
    obtain ⟨G, hG, hg⟩ := hs
    exact ih (fun i => b (i + 1)) _ G hG hg

private noncomputable def ambientGibbs {n t w : ℕ} [NeZero t] [NeZero w] (β : ℝ)
    (q : Site t w → Amb n) : ℝ :=
  Real.exp (-(∑ i : Fin 2, ∑ x ∈ bondsMeeting Finset.univ i,
    β / 2 * ‖q x - q (x + step t w i)‖ ^ 2))

private theorem ambientGibbs_smooth {n t w : ℕ} [NeZero t] [NeZero w] (β : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (ambientGibbs (n := n) (t := t) (w := w) β) := by
  unfold ambientGibbs
  apply ContDiff.exp
  apply ContDiff.neg
  refine ContDiff.sum fun i _ => ContDiff.sum fun x _ => contDiff_const.mul ?_
  exact (contDiff_norm_sq ℝ).comp
    ((contDiff_apply ℝ (Amb n) x).sub (contDiff_apply ℝ (Amb n) (x + step t w i)))

theorem LevelDensitySmooth.proof : LevelDensitySmooth.Stmt := by
  intro n hn φ hφ L _ hL β _ w _ _ j b _
  exact obsIter_extension (by omega) hφ hL j b (fun q => Real.exp (-torusEnergy β q))
    (ambientGibbs β) (ambientGibbs_smooth β) (fun _ => ⟨Real.exp_pos _, rfl⟩)

end SigmaModel
