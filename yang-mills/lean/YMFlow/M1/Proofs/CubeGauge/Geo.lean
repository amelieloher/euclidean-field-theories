module

public import YMFlow.M1.Statements.Energy
import YMFlow.Lib.Misc.Misc01
import YMFlow.Lib.Taylor.Taylor03

/-!
# Statement 5.11 (CubeGauge): distances on the torus and the links near a coarse link

The distance `pdist` changes by at most one under `x ↦ x + e_i`; the plaquettes and the links of `ℤ⁴`
near `0` are sent by the translate of the periodic extension to links inside the cube.
-/

@[expose] public section

namespace YMFlow.M1.CubeGauge

open YMFlow
open YMFlow.CubeGauge (InCornerCube)

variable {L : ℕ+}

theorem pdist_add_unit_le (x c : Pt (Torus L)) (i : Dir) : pdist (x + unit i) c ≤ pdist x c + 1 := by
  unfold pdist
  refine Finset.sup_le fun k _ => ?_
  have h1 : CoordAbs.cabs (x k - c k) ≤ Finset.univ.sup fun i => CoordAbs.cabs (x i - c i) :=
    Finset.le_sup (f := fun i => CoordAbs.cabs (x i - c i)) (Finset.mem_univ k)
  have h2 : (x + unit i : Pt (Torus L)) k - c k = (x k - c k) + unit i k := by simp; ring
  rw [h2]
  refine (Lib.Taylor.cabs_add_le _ _).trans ?_
  have : CoordAbs.cabs (unit i k : Torus L) ≤ 1 := by
    by_cases h : k = i
    · subst h; simpa [unit] using Lib.Misc.cabs_one_le (L := L)
    · simp [unit, h, Lib.Misc.cabs_def]
  omega

theorem plaqWithin_of_near {c : Pt (Torus L)} {ρ : ℕ} (P : Pt (Torus L) → Prop)
    (hP : ∀ x, pdist x c ≤ ρ + 1 → P x) (p : Plaq (Torus L))
    (hp : ∀ k, pdist (p.links k).1 c ≤ ρ) : PlaqWithin P p := by
  intro k
  refine ⟨hP _ ((hp k).trans (by omega)), hP _ ?_⟩
  have := pdist_add_unit_le (p.links k).1 c (p.links k).2
  have h2 := hp k
  show pdist ((p.links k).1 + unit (p.links k).2) c ≤ ρ + 1
  omega

theorem ball_link_within {c : Pt (Torus L)} {ρ : ℕ} (P : Pt (Torus L) → Prop)
    (hP : ∀ x, pdist x c ≤ ρ + 1 → P x) (f : Link ℤ) (hf : f ∈ ballLinks ρ) :
    ((fun k => (f.1 k : Torus L) + c k), f.2) ∈ linksWithin P := by
  have hb : pdist (fun k => (f.1 k : Torus L) + c k) c ≤ ρ := by
    refine Finset.sup_le fun k _ => ?_
    have hk := (Fintype.mem_piFinset.mp (Finset.mem_product.mp hf).1) k
    rw [Finset.mem_Icc] at hk
    have : (f.1 k : Torus L) + c k - c k = (f.1 k : Torus L) := by ring
    rw [this]
    exact ((@Lib.Misc.cabs_torus_le _ _)).trans (by omega)
  refine ⟨hP _ (hb.trans (by omega)), hP _ ?_⟩
  have := pdist_add_unit_le (fun k => (f.1 k : Torus L) + c k) c f.2
  show pdist ((fun k => (f.1 k : Torus L) + c k) + unit f.2) c ≤ ρ + 1
  omega

end YMFlow.M1.CubeGauge
