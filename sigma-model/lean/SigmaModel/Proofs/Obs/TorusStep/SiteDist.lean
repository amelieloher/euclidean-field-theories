module

public import SigmaModel.Statements.Obs.Energy
import SigmaModel.Proofs.Obs.TorusStep.Distance
import Mathlib.Data.Int.Interval

/-!
# TorusSiteDist (L1165-L1188, L2982)

Shortest displacements give an injection from each ball into an integer square.
-/

public section

namespace SigmaModel

open ObsTorus

private theorem torus_ball_card {G : Type} [AddCommGroup G] [DecidableEq G]
    (T : Periods G) (x : G) (s : ℝ) (S : Finset G) (hs : 0 ≤ s)
    (hS : ∀ y ∈ S, T.dist y x ≤ s) : (S.card : ℝ) ≤ 4 * (1 + s) ^ 2 := by
  classical
  choose z hz hnorm using fun y => exists_shortest T y x
  let m := ⌊s⌋
  let J := Finset.Icc (-m) m
  have hm : 0 ≤ m := Int.le_floor.mpr (by simpa using hs)
  have hcard : (J.card : ℝ) ≤ 2 * (1 + s) := by
    have hh : (J.card : ℤ) = 2 * m + 1 := by
      dsimp [J]
      rw [Int.card_Icc, Int.toNat_of_nonneg (by omega)]
      ring
    have hh' : (J.card : ℝ) = 2 * (m : ℝ) + 1 := by exact_mod_cast hh
    linarith [Int.floor_le s]
  have hinj : Set.InjOn (fun y => (z y 0, z y 1)) (↑S : Set G) := by
    intro a _ b _ hab
    have he : z a = z b := by
      funext i
      fin_cases i
      · exact congrArg Prod.fst hab
      · exact congrArg Prod.snd hab
    have hp := congrArg T.proj he
    rw [hz, hz] at hp
    exact (sub_right_inj.mp hp)
  have hmap : Set.MapsTo (fun y => (z y 0, z y 1)) (↑S : Set G) (↑(J ×ˢ J)) := by
    intro y hy
    have hcoord (i : Fin 2) : z y i ∈ J := by
      have h := (coord_abs_le (z y) i).trans ((hnorm y).le.trans (hS y hy))
      obtain ⟨hl, hu⟩ := abs_le.mp h
      have hl' : -(z y i) ≤ m := Int.le_floor.mpr (by push_cast; linarith)
      exact Finset.mem_Icc.mpr ⟨by omega, Int.le_floor.mpr hu⟩
    exact Finset.mem_product.mpr ⟨hcoord 0, hcoord 1⟩
  have hc := Finset.card_le_card_of_injOn _ hmap hinj
  rw [Finset.card_product] at hc
  calc
    (S.card : ℝ) ≤ (J.card : ℝ) * J.card := by exact_mod_cast hc
    _ ≤ (2 * (1 + s)) ^ 2 := by
      rw [pow_two]
      exact mul_le_mul hcard hcard (Nat.cast_nonneg _) (by positivity)
    _ = _ := by ring

theorem TorusSiteDist.proof : TorusSiteDist.Stmt := by
  refine ⟨4, by norm_num, ?_⟩
  intro G _ _ T
  refine ⟨?_, ?_, ?_, ?_, torus_ball_card T⟩
  · intro x
    obtain ⟨z, _, hz⟩ := exists_shortest T x x
    apply le_antisymm _ (hz ▸ euclNorm_nonneg z)
    simpa [euclNorm] using dist_le T (x := x) (y := x) (z := 0) (by simp)
  · intro x y
    obtain ⟨z, _, hz⟩ := exists_shortest T x y
    exact hz ▸ euclNorm_nonneg z
  · have h (x y : G) : T.dist x y ≤ T.dist y x := by
      obtain ⟨z, hp, hz⟩ := exists_shortest T y x
      rw [← hz, ← euclNorm_neg]
      apply dist_le
      rw [map_neg, hp, neg_sub]
    exact fun x y => le_antisymm (h x y) (h y x)
  · intro x y z
    obtain ⟨u, hu, hu'⟩ := exists_shortest T x y
    obtain ⟨v, hv, hv'⟩ := exists_shortest T y z
    rw [← hu', ← hv']
    apply (dist_le T (z := u + v) ?_).trans (euclNorm_add_le _ _)
    rw [map_add, hu, hv]
    abel

end SigmaModel
