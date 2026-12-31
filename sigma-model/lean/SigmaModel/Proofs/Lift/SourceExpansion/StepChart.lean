module

public import SigmaModel.Proofs.Lift.SourceExpansion.ModelCoordinates
public import SigmaModel.Proofs.Lift.SourceExpansion.CoefficientBounds
import SigmaModel.Proofs.Tools.CommonChart.Jets
import SigmaModel.Proofs.Lift.OffsetNear.Scales

/-!
# Step chart and its jets for LiftSourceExpansion (L4028–L4035)
-/

public section

open ContinuousLinearMap Filter Classical
open scoped Topology RealInnerProductSpace

namespace SigmaModel.LiftSource

open Bg Tools LiftFlatScore

noncomputable section

variable {n L : ℕ} [NeZero L] (D : LiftStepData n L)

@[expose] def sourceAnchor : D.CommonCoords →L[ℝ] D.CommonCoords :=
  (fst ℝ _ _).prod 0

theorem sourceAnchor_apply (p : D.CommonCoords) : sourceAnchor D p = (p.1, 0) := rfl

theorem sourceAnchor_norm : ‖sourceAnchor D‖ ≤ 1 := by
  apply opNorm_le_bound _ zero_le_one
  intro p
  rw [sourceAnchor_apply, one_mul, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]
  exact norm_fst_le p

theorem sourceAnchor_box (hs : 1 ≤ Real.log D.strength) {p : D.CommonCoords}
    (hp : p ∈ D.commonBox 58) : sourceAnchor D p ∈ D.commonBox 58 := by
  rw [sourceAnchor_apply]
  exact ⟨hp.1, by simp only [norm_zero]; positivity⟩

theorem sourceAnchor_open (hs : 1 ≤ Real.log D.strength) {p : D.CommonCoords}
    (hp : p ∈ LiftFlat.commonOpen D) : sourceAnchor D p ∈ LiftFlat.commonOpen D := by
  rw [sourceAnchor_apply]
  exact ⟨hp.1, by simp only [norm_zero]; positivity⟩

abbrev sourceRadius := (2 * (n + 1) : ℝ) * Real.log D.strength ^ 58

theorem sourceBox_norm (hs : 1 ≤ Real.log D.strength) {p : D.CommonCoords}
    (hp : p ∈ D.commonBox 58) : (n + 1 : ℝ) * max 1 ‖p‖ ≤ sourceRadius D := by
  have hw : ‖p.1‖ ≤ Real.log D.strength ^ 45 := hp.1
  have hz : ‖p.2‖ ≤ Real.log D.strength ^ (58 : ℕ) := by
    have h := hp.2
    rw [show (58 : ℝ) = (58 : ℕ) by norm_num, Real.rpow_natCast] at h
    exact h
  have hh : ‖p‖ ≤ Real.log D.strength ^ (58 : ℕ) :=
    max_le (hw.trans (pow_le_pow_right₀ hs (by decide))) hz
  have h := mul_le_mul_of_nonneg_left (max_le (one_le_pow₀ hs) hh)
    (show 0 ≤ (n + 1 : ℝ) by positivity)
  exact h.trans (by nlinarith [pow_nonneg (zero_le_one.trans hs) 58])

theorem small_projection (e : Sph n) (p : D.CommonCoords)
    (hs : 1 ≤ Real.log D.strength)
    (hgR : |spinNoise D.strength| * sourceRadius D ≤ 1 / 64)
    (hp : p ∈ LiftFlat.commonOpen D) :
    (∀ y, |spinNoise D.strength| * ‖projection e (siteVector y p.1)‖ < 1 / 4) ∧
    (∀ x, |spinNoise D.strength| * ‖projection e (siteVector x p.2)‖ < 1 / 4) := by
  have hsite {I : Type} [Fintype I] (i : I) (v : I × Fin n → ℝ)
      (hv : ‖v‖ < 2 * Real.log D.strength ^ 58) :
      ‖projection e (siteVector i v)‖ ≤ sourceRadius D := by
    refine ((LiftFlatProof.projection_norm e _).trans ((siteVector i).le_opNorm v)).trans ?_
    exact (mul_le_mul (siteVector_norm i) hv.le (norm_nonneg _) (Nat.cast_nonneg _)).trans
      (by nlinarith [pow_nonneg (zero_le_one.trans hs) 58])
  exact ⟨fun y => ((mul_le_mul_of_nonneg_left (hsite y _ hp.1) (abs_nonneg _)).trans
    hgR).trans_lt (by norm_num), fun x =>
    ((mul_le_mul_of_nonneg_left (hsite x _ hp.2) (abs_nonneg _)).trans hgR).trans_lt
      (by norm_num)⟩

theorem small_tangent (e : Sph n) (p : D.CommonCoords)
    (hs : 1 ≤ Real.log D.strength)
    (hgR : |spinNoise D.strength| * sourceRadius D ≤ 1 / 64)
    (hp : p ∈ LiftFlat.commonOpen D) :
    (∀ y, |spinNoise D.strength| * ‖tangentAt e y p.1‖ < 1) ∧
    (∀ x, |spinNoise D.strength| * ‖tangentAt e x p.2‖ < 1) := by
  have h := small_projection D e p hs hgR hp
  constructor
  · intro y
    change |spinNoise D.strength| * ‖(SpinOutput.project e (siteVector y p.1) : Amb n)‖ < 1
    rw [SpinOutput.project_coe, ← projection_apply]
    exact (h.1 y).trans (by norm_num)
  · intro x
    change |spinNoise D.strength| * ‖(SpinOutput.project e (siteVector x p.2) : Amb n)‖ < 1
    rw [SpinOutput.project_coe, ← projection_apply]
    exact (h.2 x).trans (by norm_num)

theorem graphRead_germ (e : Sph n) (p : D.CommonCoords)
    (hs : 1 ≤ Real.log D.strength) (hR : sourceRadius D ≤ Real.log D.strength ^ 60)
    (hgR : |spinNoise D.strength| * sourceRadius D ≤ 1 / 64)
    (hp : p ∈ D.commonBox 58) :
    graphRead e (spinNoise D.strength) D.chart.parent =ᶠ[𝓝 p]
      (fun t => (ambientConfig (D.commonRead e t).1, ambientConfig (D.commonRead e t).2)) := by
  filter_upwards [(LiftFlat.commonOpen_isOpen D).mem_nhds
    (LiftFlat.commonBox_subset_open D hs hp)] with t ht
  exact graphRead_eq_commonRead D e t hs hR hgR ht

theorem graphRead_site_jets (n : ℕ) :
    ∃ H b₀ : ℝ, 1 ≤ H ∧ Real.exp 1 < b₀ ∧
      ∀ (L : ℕ) [NeZero L] (D : LiftStepData n L), b₀ ≤ D.strength →
        1 ≤ Real.log D.strength → spinNoise D.strength ≤ 1 →
        sourceRadius D ≤ Real.log D.strength ^ 60 →
        |spinNoise D.strength| * sourceRadius D ≤ 1 / 64 →
        ∀ (e : Sph n) (p : D.CommonCoords), p ∈ D.commonBox 58 →
        (∀ x, LiftFlatScore.JetAt 3
          (fun t => (graphRead e (spinNoise D.strength) D.chart.parent t).1 x)
          p H) ∧
        (∀ y, LiftFlatScore.JetAt 3
          (fun t => (graphRead e (spinNoise D.strength) D.chart.parent t).2 y)
          p H) := by
  obtain ⟨A, bA, hA, hbA, hfine⟩ := commonPoint_jets n 3
  obtain ⟨B, bB, hB, hbB, hcoarse⟩ := output_commonPoint_jets n 3
  refine ⟨max A B, max bA bB, hA.trans (le_max_left _ _),
    hbA.trans_le (le_max_left _ _), ?_⟩
  intro L _ D hb hs hg hR hgR e p hp
  have hg₀ : 0 ≤ spinNoise D.strength := by unfold spinNoise; positivity
  have he := graphRead_germ D e p hs hR hgR hp
  constructor
  · intro x
    obtain ⟨hcd, hd⟩ := hfine L D ((le_max_left _ _).trans hb) e x p hp
    have hj : LiftFlatScore.JetAt 3 (D.readSite e x) p A := ⟨hcd, fun j hj => (hd j hj).trans
      (mul_le_of_le_one_right (zero_le_one.trans hA) (pow_le_one₀ hg₀ hg))⟩
    exact (hj.congr (he.mono fun t ht => congrFun (congrArg Prod.fst ht) x)).mono
      (le_max_left _ _)
  · intro y
    obtain ⟨hcd, hd⟩ := hcoarse L D ((le_max_right _ _).trans hb) e y p hp.1
    have hj : LiftFlatScore.JetAt 3
        (fun t : D.CommonCoords => (D.chart.outputAt e t.1 y : Amb n)) p B :=
      ⟨hcd, fun j hj => (hd j hj).trans
        (mul_le_of_le_one_right (zero_le_one.trans hB) (pow_le_one₀ hg₀ hg))⟩
    exact (hj.congr (he.mono fun t ht => congrFun (congrArg Prod.snd ht) y)).mono
      (le_max_right _ _)

theorem graphRead_values (e : Sph n) (p : D.CommonCoords)
    (hs : 1 ≤ Real.log D.strength) (hR : sourceRadius D ≤ Real.log D.strength ^ 60)
    (hgR : |spinNoise D.strength| * sourceRadius D ≤ 1 / 64)
    (hp : p ∈ D.commonBox 58) :
    (∀ x, ‖(graphRead e (spinNoise D.strength) D.chart.parent p).1 x‖ ≤ 1) ∧
    (∀ y, ‖(graphRead e (spinNoise D.strength) D.chart.parent p).2 y‖ ≤ 1 ∧
      0 ≤ inner ℝ ((graphRead e (spinNoise D.strength) D.chart.parent p).2 y) (e : Amb n)) := by
  have he := (graphRead_germ D e p hs hR hgR hp).eq_of_nhds
  constructor
  · intro x
    rw [he]
    simp [ambientConfig]
  · intro y
    refine ⟨?_, ?_⟩
    · rw [he]
      simp [ambientConfig]
    · change 0 ≤ inner ℝ (graphPoint e (spinNoise D.strength) (tangentAt e y p.1)) (e : Amb n)
      have ht := (tangentAt e y p.1).property
      have ho := Submodule.mem_orthogonal_singleton_iff_inner_right.mp ht
      have ho' : inner ℝ (↑(tangentAt e y p.1) : Amb n) (e : Amb n) = 0 := by
        rw [real_inner_comm, ho]
      simp [graphPoint, inner_add_left, real_inner_smul_left, ho', height]

theorem plane_norm_le (a : RotPlane n) : ‖planeGenerator a‖ ≤ 1 := by
  let α : LiftLabel Unit n := ((), a)
  have h := LiftOffsetNear.plane_word_unit α
  exact (h ((), planeGenerator a) (by simp [α])).2

end
end SigmaModel.LiftSource


