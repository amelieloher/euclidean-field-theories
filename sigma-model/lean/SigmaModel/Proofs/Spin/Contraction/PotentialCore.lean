module

public import SigmaModel.Proofs.Spin.Contraction.ChartReadout
public import SigmaModel.Proofs.Spin.Contraction.ChartAction
public import SigmaModel.Proofs.Spin.Contraction.ChartObservation

/-!
# Smooth core of the realized chart prediction

L3297–L3302 and L3343. After clipping, the readout and the potential
factor through the ambient outputs and the bounded tangent vectors.
-/

public section

namespace SigmaModel.SpinContraction

open scoped RealInnerProductSpace Matrix
open Set

noncomputable section

/-- Read spins from the ambient pole and already clipped tangent vectors. -/
def graphFromClip {X : Type} {n : ℕ} (g : ℝ) (e : Amb n) (u : X → Amb n) (x : X) :
    Amb n :=
  √(1 - ‖g • u x‖ ^ 2) • e + g • u x

private theorem graphFromClip_smooth {V : Type*} {X : Type} [Fintype X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ} {B : Set V}
    (hB : IsOpen B) {e : V → Amb n} {u : V → X → Amb n} (g : ℝ)
    (he : ContDiffOn ℝ 1 e B) (hu : ContDiffOn ℝ 1 u B)
    (hr : ∀ p ∈ B, ∀ x, ‖g • u p x‖ < 1) :
    ContDiffOn ℝ 1 (fun p => graphFromClip g (e p) (u p)) B := by
  rw [contDiffOn_pi]
  intro x
  have hux : ContDiffOn ℝ 1 (fun p => g • u p x) B := by
    exact (contDiffOn_const (c := g)).smul ((contDiff_apply ℝ _ x).comp_contDiffOn hu)
  have hh : ContDiffOn ℝ 1 (fun p => 1 - ‖g • u p x‖ ^ 2) B :=
    contDiffOn_const.sub (hux.norm_sq ℝ)
  have hs : ContDiffOn ℝ 1 (fun p => √(1 - ‖g • u p x‖ ^ 2)) B := by
    intro p hp
    have h := hr p hp x
    exact ((hh.contDiffAt (hB.mem_nhds hp)).sqrt
      (show 1 - ‖g • u p x‖ ^ 2 ≠ 0 by nlinarith [norm_nonneg (g • u p x)])).contDiffWithinAt
  exact (hs.smul he).add hux

variable {L r n : ℕ} [NeZero L]

/-- Ambient output spins paired with a clipped vector at each input site. -/
abbrev ChartCoreData (L r n : ℕ) [NeZero L] :=
  ((spinAux L r).Grp 1 → Amb n) × ((spinAux L r).Grp 0 → Amb n)

/-- The spin readout of the compact chart data. -/
def coreInput (D : SpinAuxiliary L r n) (p : ChartCoreData L r n) :
    (spinAux L r).Grp 0 → Amb n :=
  graphFromClip (spinNoise D.b) (p.1 0) p.2

private def coreOutputCoords (D : SpinAuxiliary L r n) (p : ChartCoreData L r n)
    (y : (spinAux L r).Grp 1) : Amb n :=
  (spinNoise D.b)⁻¹ • Bg.spinProj (p.1 0) (p.1 y)

/-- The potential of L3300 read from ambient output spins and clipped coordinates. -/
def potentialCore (D : SpinAuxiliary L r n) (g : StepGrid)
    (U : ((spinAux L r).Grp 0 → Amb n) → ℝ) (p : ChartCoreData L r n) : ℝ :=
  let X := spinAux L r
  let ζ := fun i : X.Grp 0 × Fin n => p.2 i.1 i.2
  let H := spinCovCoords n (D.ops.gram (X.per 0).step D.c₀)
  let Qw := fun x : X.Grp 0 × Fin n => ∑ y, D.ops.avg y x.1 * coreOutputCoords D p y x.2
  let area := (∑ x, Real.log (1 - spinNoise D.b ^ 2 * ‖p.2 x‖ ^ 2)) / 2
  U (coreInput D p) + (-Real.log (ambientTransition X g D.b (coreInput D p, p.1))) +
    area - spinChartQuadratic H Qw ζ

/-- The open set where the area and the graph height are smooth. -/
def coreGraphDomain (D : SpinAuxiliary L r n) : Set (ChartCoreData L r n) :=
  {p | ∀ x, ‖spinNoise D.b • p.2 x‖ < 1}

theorem coreInput_eq_graph (D : SpinAuxiliary L r n) (p : ChartCoreData L r n) :
    coreInput D p = fun x => √(1 - ‖spinNoise D.b • p.2 x‖ ^ 2) • p.1 0 +
      spinNoise D.b • p.2 x := by
  unfold coreInput graphFromClip
  rfl

theorem coreGraphDomain_open (D : SpinAuxiliary L r n) : IsOpen (coreGraphDomain D) := by
  have he : coreGraphDomain D =
      ⋂ x : (spinAux L r).Grp 0, {p : ChartCoreData L r n | ‖spinNoise D.b • p.2 x‖ < 1} := by
    ext p
    simp [coreGraphDomain]
  rw [he]
  exact isOpen_iInter_of_finite fun x =>
    isOpen_lt ((show Continuous (fun p : ChartCoreData L r n => spinNoise D.b • p.2 x) from
      ((continuous_apply x).comp continuous_snd).const_smul (spinNoise D.b)).norm)
      continuous_const

theorem coreInput_smooth (D : SpinAuxiliary L r n) :
    ContDiffOn ℝ 1 (coreInput D) (coreGraphDomain D) :=
  graphFromClip_smooth (coreGraphDomain_open D) (spinNoise D.b)
    ((contDiff_apply ℝ _ 0).comp contDiff_fst).contDiffOn contDiff_snd.contDiffOn
    (fun _ hp => hp)

theorem corePotential_agrees (D : SpinAuxiliary L r n) (g : StepGrid)
    (U : ((spinAux L r).Grp 0 → Amb n) → ℝ)
    (hU : ∀ q, U (Bg.ambientConfig q) = D.action q)
    (V : Config ((spinAux L r).Grp 1) n) (z : (spinAux L r).Grp 0 × Fin n → ℝ)
    (hσ : 0 < D.σ) (hg : |spinNoise D.b| * (2 * D.σ ^ 20) < 1) :
    potentialCore D g U (Bg.ambientConfig V, ambientClipped D.σ ((V 0 : Amb n), z)) =
      D.potential g V z := by
  let p : ChartCoreData L r n :=
    (Bg.ambientConfig V, ambientClipped D.σ ((V 0 : Amb n), z))
  have hq : coreInput D p =
      Bg.ambientConfig (spinChartReadAmbient (V 0) (spinNoise D.b) D.σ z) :=
    by
      have h := ambientChartReadout_agrees (V 0) hσ hg z
      unfold ambientChartReadout at h
      exact h
  change potentialCore D g U p = D.potential g V z
  unfold potentialCore
  dsimp only
  rw [hq, hU]
  have hobs : ambientTransition (spinAux L r) g D.b
      (Bg.ambientConfig (spinChartReadAmbient (V 0) (spinNoise D.b) D.σ z), p.1) =
      (spinAux L r).locTransition (fun _ => g) (fun _ => D.b) 0
        (spinChartReadAmbient (V 0) (spinNoise D.b) D.σ z) V :=
    ambientTransition_eq (spinAux L r) g D.b _ V
  rw [hobs]
  unfold SpinAuxiliary.potential spinChartPotentialAmbient coreOutputCoords SpinAuxiliary.coords
  simp only [p, SpinAuxiliary.pole, ambientClipped, spinChartClip, spinChartProject, radialClip]
  rfl

/-- Both logarithms in the potential are smooth on this ambient domain. -/
def potentialCoreDomain (D : SpinAuxiliary L r n) (g : StepGrid) :
    Set (ChartCoreData L r n) :=
  coreGraphDomain D ∩
    {p | 0 < ambientTransition (spinAux L r) g D.b (coreInput D p, p.1)}

theorem potentialCoreDomain_subset_graph (D : SpinAuxiliary L r n) (g : StepGrid) :
    potentialCoreDomain D g ⊆ coreGraphDomain D := Set.inter_subset_left

theorem potentialCoreDomain_open (D : SpinAuxiliary L r n) (g : StepGrid)
    {A : ℕ → ℝ} (hn : 2 ≤ n) (hreg : g.IsRegular A) (hb : 0 < D.b) :
    IsOpen (potentialCoreDomain D g) := by
  have hobs : ContinuousOn
      (fun p => ambientTransition (spinAux L r) g D.b (coreInput D p, p.1))
      (coreGraphDomain D) :=
    (ambientTransition_contDiff _ g hn hreg hb).continuous.comp_continuousOn
      ((coreInput_smooth D).continuousOn.prodMk continuous_fst.continuousOn)
  exact hobs.isOpen_inter_preimage (coreGraphDomain_open D) (isOpen_lt' 0)

private theorem coreOutputCoords_smooth (D : SpinAuxiliary L r n) (y : (spinAux L r).Grp 1) :
    ContDiff ℝ 1 (fun p : ChartCoreData L r n => coreOutputCoords D p y) := by
  have he : ContDiff ℝ 1 (fun p : ChartCoreData L r n => p.1 0) :=
    (contDiff_apply ℝ _ 0).comp contDiff_fst
  have hv : ContDiff ℝ 1 (fun p : ChartCoreData L r n => p.1 y) :=
    (contDiff_apply ℝ _ y).comp contDiff_fst
  unfold coreOutputCoords Bg.spinProj
  exact (contDiff_const (c := (spinNoise D.b)⁻¹)).smul
    (hv.sub ((he.inner ℝ hv).smul he))

theorem potentialCore_smooth (D : SpinAuxiliary L r n) (g : StepGrid)
    {A : ℕ → ℝ} (hn : 2 ≤ n) (hreg : g.IsRegular A) (hb : 0 < D.b)
    {U : ((spinAux L r).Grp 0 → Amb n) → ℝ} (hU : ContDiff ℝ 1 U) :
    ContDiffOn ℝ 1 (potentialCore D g U) (potentialCoreDomain D g) := by
  let W := potentialCoreDomain D g
  have hW := potentialCoreDomain_open D g hn hreg hb
  have hq : ContDiffOn ℝ 1 (coreInput D) W :=
    (coreInput_smooth D).mono Set.inter_subset_left
  have ht : ContDiffOn ℝ 1
      (fun p => ambientTransition (spinAux L r) g D.b (coreInput D p, p.1)) W :=
    (ambientTransition_contDiff _ g hn hreg hb).comp_contDiffOn
      (hq.prodMk contDiff_fst.contDiffOn)
  have hlog : ContDiffOn ℝ 1
      (fun p => Real.log (ambientTransition (spinAux L r) g D.b (coreInput D p, p.1))) W := by
    intro p hp
    exact ((ht.contDiffAt (hW.mem_nhds hp)).log hp.2.ne').contDiffWithinAt
  have hζ (x : (spinAux L r).Grp 0 × Fin n) :
      ContDiff ℝ 1 (fun p : ChartCoreData L r n => p.2 x.1 x.2) :=
    (EuclideanSpace.proj x.2).contDiff.comp ((contDiff_apply ℝ _ x.1).comp contDiff_snd)
  have hquadratic (H : Matrix ((spinAux L r).Grp 0 × Fin n)
      ((spinAux L r).Grp 0 × Fin n) ℝ) :
      ContDiff ℝ 1 (fun p : ChartCoreData L r n => spinChartQuadratic H
        (fun x => ∑ y, D.ops.avg y x.1 * coreOutputCoords D p y x.2)
        (fun x => p.2 x.1 x.2)) := by
    unfold spinChartQuadratic
    refine ((contDiff_sum_finite _ fun i _ => contDiff_sum_finite _ fun j _ =>
      ((hζ i).mul contDiff_const).mul (hζ j)).div_const _).sub ?_
    refine contDiff_sum_finite _ fun i _ => (hζ i).mul ?_
    exact contDiff_sum_finite _ fun y _ => contDiff_const.mul
      ((EuclideanSpace.proj (𝕜 := ℝ) i.2).contDiff.comp (coreOutputCoords_smooth D y))
  have harea (x : (spinAux L r).Grp 0) :
      ContDiffOn ℝ 1 (fun p : ChartCoreData L r n =>
        Real.log (1 - spinNoise D.b ^ 2 * ‖p.2 x‖ ^ 2)) W := by
    have hd : ContDiff ℝ 1 (fun p : ChartCoreData L r n => 1 - spinNoise D.b ^ 2 * ‖p.2 x‖ ^ 2) :=
      contDiff_const.sub
        (contDiff_const.mul (((contDiff_apply ℝ (Amb n) x).comp contDiff_snd).norm_sq ℝ))
    intro p hp
    have h := hp.1 x
    rw [norm_smul] at h
    have hnz : 1 - spinNoise D.b ^ 2 * ‖p.2 x‖ ^ 2 ≠ 0 := by
      rw [← sq_abs (spinNoise D.b), ← mul_pow, ← Real.norm_eq_abs]
      exact (show 0 < 1 - (‖spinNoise D.b‖ * ‖p.2 x‖) ^ 2 by
        nlinarith [mul_nonneg (norm_nonneg (spinNoise D.b)) (norm_nonneg (p.2 x))]).ne'
    exact (hd.contDiffAt.log hnz).contDiffWithinAt
  unfold potentialCore
  dsimp only
  refine (((hU.comp_contDiffOn hq).add hlog.neg).add ?_).sub (hquadratic _).contDiffOn
  exact (ContDiffOn.sum (s := Finset.univ) fun x _ => harea x).div_const 2

/-- Compact data attained by the clipped chart, including a moving output pole. -/
def potentialCoreCompact (D : SpinAuxiliary L r n) : Set (ChartCoreData L r n) :=
  {p | (∀ y, ‖p.1 y‖ = 1) ∧
    ∀ x, ‖p.2 x‖ ≤ 2 * D.σ ^ 20 ∧ inner ℝ (p.1 0) (p.2 x) = 0}

theorem potentialCoreCompact_isCompact (D : SpinAuxiliary L r n) :
    IsCompact (potentialCoreCompact D) := by
  have he : potentialCoreCompact D =
      (⋂ y : (spinAux L r).Grp 1, {p : ChartCoreData L r n | ‖p.1 y‖ = 1}) ∩
        ⋂ x : (spinAux L r).Grp 0, ({p : ChartCoreData L r n | ‖p.2 x‖ ≤ 2 * D.σ ^ 20} ∩
          {p : ChartCoreData L r n | inner ℝ (p.1 0) (p.2 x) = 0}) := by
    ext p
    simp [potentialCoreCompact]
  have hc : IsClosed (potentialCoreCompact D) := by
    rw [he]
    have h₁ (y : (spinAux L r).Grp 1) :
        Continuous (fun p : ChartCoreData L r n => p.1 y) :=
      (continuous_apply y).comp continuous_fst
    have h₂ (x : (spinAux L r).Grp 0) :
        Continuous (fun p : ChartCoreData L r n => p.2 x) :=
      (continuous_apply x).comp continuous_snd
    refine (isClosed_iInter fun y => isClosed_eq (h₁ y).norm continuous_const).inter ?_
    exact isClosed_iInter fun x => (isClosed_le (h₂ x).norm continuous_const).inter
      (isClosed_eq ((h₁ 0).inner (h₂ x)) continuous_const)
  let R := max 1 (2 * D.σ ^ 20)
  refine (isCompact_closedBall (0 : ChartCoreData L r n) R).of_isClosed_subset hc ?_
  intro p hp
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff]
  have hR : 0 ≤ R := zero_le_one.trans (le_max_left _ _)
  refine ⟨(pi_norm_le_iff_of_nonneg hR).2 (fun y => (hp.1 y).le.trans (le_max_left _ _)),
    (pi_norm_le_iff_of_nonneg hR).2 (fun x => (hp.2 x).1.trans (le_max_right _ _))⟩

private theorem graph_mem_sphere {n : ℕ} (e v : Amb n) (g : ℝ) (he : ‖e‖ = 1)
    (hv : inner ℝ e v = 0) (hr : |g| * ‖v‖ < 1) :
    √(1 - ‖g • v‖ ^ 2) • e + g • v ∈ Metric.sphere 0 1 := by
  let p : Sph n := ⟨e, mem_sphere_zero_iff_norm.mpr he⟩
  let u : Bg.SpinTangent p := ⟨v, Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hv⟩
  have hu : ‖g • u‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs]
    exact hr.le
  rw [mem_sphere_zero_iff_norm]
  exact tangent_graph_norm p (g • u) hu

theorem potentialCoreCompact_input {D : SpinAuxiliary L r n} {p : ChartCoreData L r n}
    (hg : |spinNoise D.b| * (2 * D.σ ^ 20) < 1) (hp : p ∈ potentialCoreCompact D) :
    ∀ x, coreInput D p x ∈ Metric.sphere 0 1 := by
  intro x
  unfold coreInput graphFromClip
  exact graph_mem_sphere (p.1 0) (p.2 x) (spinNoise D.b) (hp.1 0) (hp.2 x).2
    ((mul_le_mul_of_nonneg_left (hp.2 x).1 (abs_nonneg _)).trans_lt hg)

theorem potentialCoreCompact_subset_domain (D : SpinAuxiliary L r n) (g : StepGrid)
    {A : ℕ → ℝ} (hn : 2 ≤ n) (hreg : g.IsRegular A) (hb : 0 < D.b)
    (hg : |spinNoise D.b| * (2 * D.σ ^ 20) < 1) :
    potentialCoreCompact D ⊆ potentialCoreDomain D g := by
  intro p hp
  refine ⟨fun x => ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (hp.2 x).1 (abs_nonneg _)).trans_lt hg
  · let q : Config ((spinAux L r).Grp 0) n :=
      fun x => ⟨coreInput D p x, potentialCoreCompact_input hg hp x⟩
    let V : Config ((spinAux L r).Grp 1) n :=
      fun y => ⟨p.1 y, by rw [Metric.mem_sphere, dist_zero_right, hp.1 y]⟩
    exact ambientTransition_pos _ g hn hreg hb q V

theorem clipped_core_mem (D : SpinAuxiliary L r n) (hσ : 0 < D.σ)
    (V : Config ((spinAux L r).Grp 1) n) (z : (spinAux L r).Grp 0 × Fin n → ℝ) :
    (Bg.ambientConfig V, ambientClipped D.σ ((V 0 : Amb n), z)) ∈
      potentialCoreCompact D := by
  refine ⟨fun y => by simp [Bg.ambientConfig], fun x => ⟨ambientClipped_norm_le hσ _ _, ?_⟩⟩
  have hh := Submodule.mem_orthogonal_singleton_iff_inner_right.mp
    (spinChartClip D.σ (spinChartProject (V 0) z x)).property
  simp only [ambientClipped, radialClip, spinChartClip, spinChartProject] at hh ⊢
  exact hh

/-- Mean of the conditional Gaussian expressed on ambient output fields. -/
def ambientMean (D : SpinAuxiliary L r n) (V : (spinAux L r).Grp 1 → Amb n) :
    (spinAux L r).Grp 0 × Fin n → ℝ :=
  fun x => ∑ y, D.ops.pred x.1 y * coreOutputCoords D (V, 0) y x.2

theorem ambientMean_eq (D : SpinAuxiliary L r n) (V : Config ((spinAux L r).Grp 1) n) :
    ambientMean D (Bg.ambientConfig V) = D.mean V := by
  unfold ambientMean SpinAuxiliary.mean coreOutputCoords SpinAuxiliary.coords SpinAuxiliary.pole
  rfl

theorem ambientMean_smooth (D : SpinAuxiliary L r n) : ContDiff ℝ 1 (ambientMean D) := by
  refine contDiff_pi.mpr fun x => contDiff_sum_finite _ fun y _ => contDiff_const.mul ?_
  exact (EuclideanSpace.proj (𝕜 := ℝ) x.2).contDiff.comp
    ((coreOutputCoords_smooth D y).comp (contDiff_id.prodMk contDiff_const))

end

end SigmaModel.SpinContraction
