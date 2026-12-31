module

public import SigmaModel.Proofs.Step.Long.Prediction
public import SigmaModel.Proofs.Step.OrbitDomination.Chart
public import SigmaModel.Proofs.Exp.LargeStep.IncidentGeometry
public import SigmaModel.Proofs.Exp.IntegralBase.SizeBounds

/-! Tested sites, their local windows and cardinality for MovedLong (L1820, L1871–L1883). -/

public section

namespace SigmaModel.MovedLongAux

open OrbitDomination ObsLoads
open scoped Matrix

variable {𝕜 G G' : Type} [RCLike 𝕜] [AddCommGroup G] [AddCommGroup G'] {n : ℕ}
  (X : StepOn 𝕜 n G G') (x : G) (Q : Finset G)

theorem place_mem {Y : G'} (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    {t : ℝ} (ht : 0 ≤ t) (hY : Y ∈ X.placeOf x Q) :
    Y ∈ wide X.g X.T' X.M t (X.placeOf x Q) := by
  apply (Tools.wide_mem_iff hg hc _ _ _ _).mpr
  exact ⟨Y, hY, by rw [Tools.placeDist_self]; positivity⟩

theorem site_mem_angle (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T') {y : G}
    (hy : y ∈ Q) : y ∈ angleSites X x Q := by
  classical
  have hY : X.T.blockOf X.g X.T' y ∈ X.placeOf x Q :=
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hy)
  have hB : X.T.blockOf X.g X.T' y ∈ X.regionOf x Q :=
    place_mem X x Q hg hc (by norm_num : 0 ≤ (20 : ℝ)) hY
  have hfree : y ∈ X.free (X.regionOf x Q) ∅ := by
    simp only [StepOn.free, Finset.mem_filter, near_empty X, not_false_eq_true, and_true]
    exact (Tools.step_mem_sites_iff X hg hc _ _).mpr hB
  exact free_mem_angle X x Q hy hfree

theorem angle_window (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (hM : (X.g.side : ℝ) ≤ X.M) (y : angleSites X x Q) :
    wide X.g X.T' X.M 1 {X.T.blockOf X.g X.T' y} ⊆ X.regionOf x Q := by
  classical
  exact window_in_region X x Q hg hc hM (Finset.mem_filter.mp y.property).2

theorem angle_good (V : Config G' n) (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (hM : (X.g.side : ℝ) ≤ X.M) (y : angleSites X x Q)
    (hV : ∀ e ∈ X.T'.bondsIn (X.regionOf x Q), ‖X.T'.diff V e‖ < 4 * X.u') :
    X.IsGood ⟨X.regionOf x Q, ∅, V, fun y => X.parent V y⟩
      (wide X.g X.T' X.M 1 {X.T.blockOf X.g X.T' y}) := by
  intro f hf _
  apply hV
  have h := angle_window X x Q hg hc hM y
  classical
  simp only [Periods.bondsIn, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
    and_true] at hf ⊢
  exact ⟨h hf.1, h hf.2⟩

/-- Every site in the region has a parent in the region, and each old term's graph is
contained among its angle sites. -/
theorem angle_parent (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (y : angleSites X x Q) :
    X.T.blockOf X.g X.T' y ∈ X.regionOf x Q := by
  classical
  have h := angleSites_free X x Q y
  exact (Tools.step_mem_sites_iff X hg hc _ _).mp (Finset.mem_filter.mp h).1

/-- Uniform cardinality in graph balls, including the plane. -/
theorem card_of_diameter {G : Type} [AddCommGroup G] (T : Periods G) (P : Finset G)
    (x : G) (R : ℝ) (hR : 0 ≤ R)
    (h : ∀ y ∈ P, (T.graphDist y x : ℝ) ≤ R) :
    (P.card : ℝ) ≤ (2 * R + 3) ^ 2 := by
  classical
  have hs : P ⊆ ResidualWalks.graphBall T ⌈R⌉₊ x := by
    intro y hy
    apply (ResidualWalks.graphBall_mem T).mpr
    rw [graphDist_symm]
    exact_mod_cast (h y hy).trans (Nat.le_ceil R)
  have hm := (Finset.card_le_card hs).trans (ResidualWalks.graphBall_card T ⌈R⌉₊ x)
  have hm' : (P.card : ℝ) ≤ (2 * (⌈R⌉₊ : ℝ) + 1) ^ 2 := by exact_mod_cast hm
  exact hm'.trans (pow_le_pow_left₀ (by positivity) (by
    linarith [Nat.ceil_lt_add_one hR]) _)

end SigmaModel.MovedLongAux
