module

public import SigmaModel.Proofs.Screen.PairScore.Tensor
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-! Geometry of a single score tile and the disjoint conditioning regions, L5924. -/

public section

namespace SigmaModel.ScreenPairScore

open Bg FormCalc ScreenRouting PathGeometry

variable {n t w : ℕ}

/-- The geometric and profile data attached to a score tile. -/
structure TileData (t w : ℕ) where
  X : Finset (Site t w)
  D : Finset (Site t w)
  y : Site t w
  ℓ : ℕ
  r : ℕ
  f : Site t w → ℝ
  d : ℝ
  side_pos : 0 < ℓ
  side_le : ℓ ≤ r
  center_mem : y ∈ D
  diameter : ∀ x ∈ D, ∀ z ∈ D, siteMaxDist x z ≤ ℓ
  margin : ∀ x ∉ X, (10 * r : ℕ) ≤ siteDist y x
  profile_const : ∀ x z, siteMaxDist y x ≤ 8 * r + 1 →
    siteMaxDist y z ≤ 8 * r + 1 → f x = f z
  profile_zero : ∀ x, (∃ x' ∉ X, siteDist x x' ≤ 1) → f x = 0

namespace TileData

variable (P : TileData t w)

@[expose] noncomputable def E : Finset (Site t w) :=
  screenBall P.X P.y (8 * (P.r : ℝ))

@[expose] def Y : Finset (Site t w) := enlarge P.X P.D P.ℓ

@[expose] noncomputable def I : Finset (Site t w) := P.X \ P.E

@[expose] noncomputable def regions : Fin 2 → Finset (Site t w) := ![P.Y, P.I]

theorem enlarge_props :
    (∀ x, (∃ z ∈ P.D, siteMaxDist x z ≤ P.ℓ) → x ∈ P.X) ∧
    P.D ⊆ P.Y ∧
    (∀ x ∈ P.Y, siteMaxDist P.y x ≤ 2 * P.ℓ) ∧
    (∀ x ∈ P.Y, ∀ z, siteDist x z ≤ 1 → z ∈ P.E) :=
  enlargement_hole P.side_pos P.side_le P.center_mem P.diameter P.margin

theorem D_subset_Y : P.D ⊆ P.Y := P.enlarge_props.2.1

theorem Y_subset_X : P.Y ⊆ P.X := Finset.filter_subset _ _

theorem Y_collar (x : Site t w) (hx : x ∈ P.Y) (z : Site t w) (hz : siteDist x z ≤ 1) :
    z ∈ P.E := P.enlarge_props.2.2.2 x hx z hz

theorem Y_subset_E : P.Y ⊆ P.E := by
  intro x hx
  exact P.Y_collar x hx x (by simp [siteDist])

theorem disjoint_YI : Disjoint P.Y P.I :=
  Finset.disjoint_left.mpr fun _x hx hy => (Finset.mem_sdiff.mp hy).2 (P.Y_subset_E hx)

theorem region_disjoint : ∀ i j, i ≠ j → Disjoint (P.regions i) (P.regions j) := by
  intro i j h
  fin_cases i <;> fin_cases j
  · contradiction
  · exact P.disjoint_YI
  · exact P.disjoint_YI.symm
  · contradiction

theorem region_separated :
    ∀ i j, i ≠ j → ∀ x ∈ P.regions i, ∀ k : Fin 2, x + step t w k ∉ P.regions j := by
  intro i j hij x hx k hk
  have hstep := dist_step_le (x, k)
  fin_cases i <;> fin_cases j
  · contradiction
  · exact (Finset.mem_sdiff.mp hk).2 (P.Y_collar x hx _ hstep)
  · exact (Finset.mem_sdiff.mp hx).2
      (P.Y_collar _ hk x ((dist_comm _ _).trans_le hstep))
  · contradiction

theorem region_subset : Finset.univ.biUnion P.regions ⊆ P.X := by
  intro x hx
  obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.mp hx
  fin_cases j
  · exact P.Y_subset_X hj
  · exact Finset.sdiff_subset hj

theorem score_depends (β : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (q q' : Config (Site t w) n) (hqq : ∀ x ∈ P.I, q x = q' x) :
    screenBoxScore β P.X A P.f q = screenBoxScore β P.X A P.f q' := by
  refine score_only_region β P.X P.E A P.f P.profile_zero ?_ q q' hqq
  intro x hx z hz
  have hx' : siteMaxDist P.y x ≤ 8 * P.r := by
    have h := (Finset.mem_filter.mp hx).2
    exact_mod_cast h
  have hd := maxDist_triangle P.y x z
  have hz' := maxDist_le_dist x z
  exact P.profile_const _ _ (by omega) (by omega)

theorem cutoff_support (hne : P.D.Nonempty) (x : Site t w)
    (hx : tileCutoff P.D hne P.ℓ x ≠ 0) : x ∈ P.Y := by
  obtain ⟨z, hz, hzx⟩ := tileCutoff_witness hne P.side_pos hx
  have he : ∃ y ∈ P.D, siteMaxDist x y ≤ P.ℓ := ⟨z, hz, hzx.le⟩
  exact Finset.mem_filter.mpr ⟨P.enlarge_props.1 x he, he⟩

end TileData

theorem profile_margin {r : ℕ} (hr : 0 < r) {v : ℝ}
    (hv : Real.exp 1 * screenProfileInner r (1 / 100) ≤ v)
    {X : Finset (Site t w)} {y : Site t w} {χ : Amb 2 → ℝ} {f : Site t w → ℝ} {d : ℝ}
    (hf : IsScreenScoreProfile X r (screenProfileInner r (1 / 100)) v χ y f d) :
    ∀ x ∉ X, (10 * r : ℕ) ≤ siteDist y x := by
  have hu : 0 ≤ screenProfileInner r (1/100) := by unfold screenProfileInner; positivity
  have hv' := (le_mul_of_one_le_left hu (Real.one_le_exp (by norm_num))).trans hv
  have hv'' : (10000 : ℝ) * r ≤ v := by
    unfold screenProfileInner at hv'
    linarith
  intro x hx
  have h := hf.1 x hx
  have : (10 : ℝ) * r ≤ siteDist y x := by linarith
  exact_mod_cast this

end SigmaModel.ScreenPairScore
