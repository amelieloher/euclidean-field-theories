module

public import SigmaModel.Statements.Cluster.Geometry
import SigmaModel.Proofs.Cluster.Geometry.Distance
import SigmaModel.Proofs.Bg.Lattice.Paths.TorusPaths
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Slowed speeds

`ScreenSpeed` proves the speed estimates in L5812–L5815 and L5835–L5839.

-/

public section

namespace SigmaModel

private theorem screenDist_empty {t w : ℕ} (x y : Site t w) :
    screenDist ∅ x y = siteDist x y := by
  simp [screenDist]

theorem ScreenSpeed.proof : ScreenSpeed.Stmt := by
  classical
  intro εloc hloc hloc₁ t w ht hw h ε hh hε hεloc X E hEX s
  let D : Site t w → ℕ := fun x => sInf {d : ℕ | ∃ y ∈ E, d = siteDist x y}
  have hs (hE : E.Nonempty) (x : Site t w) : s x = min h (ε + εloc * D x) :=
    ite_eq_left hE
  have hs_empty (hE : ¬ E.Nonempty) (x : Site t w) : s x = h := ite_eq_right hE
  have hD₀ (x : Site t w) (hx : x ∈ E) : D x = 0 := by
    have hxx := ((Bg.TorusPaths.proof t w x x).2.2.2.2.2.1 x x).mpr rfl
    exact Nat.sInf_eq_zero.mpr (Or.inl ⟨x, hx, hxx.symm⟩)
  have hD (hE : E.Nonempty) (x y : Site t w) : D x ≤ siteDist x y + D y := by
    have hne : {d : ℕ | ∃ z ∈ E, d = siteDist y z}.Nonempty := by
      obtain ⟨z, hz⟩ := hE
      exact ⟨_, z, hz, rfl⟩
    obtain ⟨z, hz, hd⟩ := Nat.sInf_mem hne
    have htri : siteDist x z ≤ siteDist x y + siteDist y z := by
      simpa only [screenDist_empty] using
        (ScreenDistance.proof t w ht hw ∅ E x y z).2.2.1
    exact (Nat.sInf_le (show siteDist x z ∈ {d : ℕ | ∃ u ∈ E, d = siteDist x u} from
      ⟨z, hz, rfl⟩)).trans (htri.trans (by rw [← hd]))
  have hlip (x y : Site t w) : s x ≤ s y + εloc * siteDist x y := by
    have hnonneg : 0 ≤ εloc * (siteDist x y : ℝ) := by positivity
    by_cases hE : E.Nonempty
    · rw [hs hE, hs hE]
      have hdist : (D x : ℝ) ≤ siteDist x y + D y := by exact_mod_cast hD hE x y
      rcases le_total h (ε + εloc * D y) with hle | hle
      · rw [min_eq_left hle]
        exact (min_le_left _ _).trans (le_add_of_nonneg_right hnonneg)
      · rw [min_eq_right hle]
        exact (min_le_right _ _).trans
          (by linarith [mul_le_mul_of_nonneg_left hdist hloc.le])
    · rw [hs_empty hE, hs_empty hE]
      exact le_add_of_nonneg_right hnonneg
  have hsymm (x y : Site t w) : siteDist x y = siteDist y x :=
    (Bg.TorusPaths.proof t w x y).2.2.2.2.2.2.1 x y
  refine ⟨fun x => ?_, fun x hx => ?_, fun x y => ?_, fun x hx y hxy => ?_⟩
  · by_cases hE : E.Nonempty
    · rw [hs hE]
      exact ⟨lt_min (by linarith) (by positivity), min_le_left _ _⟩
    · rw [hs_empty hE]
      exact ⟨by linarith, le_rfl⟩
  · have hvalue : s x = ε := by
      rw [hs ⟨x, hx⟩, hD₀ x hx]
      simp
      linarith
    exact ⟨hvalue, Finset.mem_filter.mpr ⟨hEX hx, by rw [hvalue]; linarith⟩⟩
  · rw [abs_le]
    have hforward := hlip x y
    have hback := hlip y x
    rw [hsymm y x] at hback
    constructor <;> linarith
  · have hback := hlip y x
    rw [hsymm y x] at hback
    have hslow := (Finset.mem_filter.mp hx).2
    have hdist : (siteDist x y : ℝ) ≤ 1 := by exact_mod_cast hxy
    linarith [mul_le_mul_of_nonneg_left hdist hloc.le]

end SigmaModel
