module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Ring

/-! Convex interpolation on the integer lattice for Steps 2 and 4 of Lemma 8.11. -/

open Set

namespace KPZ.BoundedInputProof

private theorem box_upper {ι : Type*} [Finite ι] (i : ι → ℤ) {g : (ι → ℝ) → ℝ}
    (hg : ConvexOn ℝ univ g) {x : ι → ℝ} {M : ℝ}
    (hx : ∀ j, |x j - i j| ≤ 1)
    (hM : ∀ k : ι → ℤ, (∀ j, |(k j : ℝ) - i j| ≤ 1) → g (fun j => k j) ≤ M) :
    g x ≤ M := by
  let vertices : ι → Set ℝ := fun j => {(i j : ℝ) - 1, (i j : ℝ) + 1}
  have hbox : x ∈ convexHull ℝ (univ.pi vertices) := by
    rw [convexHull_pi]
    intro j _
    change x j ∈ convexHull ℝ ({(i j : ℝ) - 1, (i j : ℝ) + 1} : Set ℝ)
    rw [convexHull_pair, segment_eq_Icc (by linarith : (i j : ℝ) - 1 ≤ i j + 1)]
    obtain ⟨hl, hu⟩ := abs_le.mp (hx j)
    exact ⟨by linarith, by linarith⟩
  obtain ⟨z, hz, hle⟩ := hg.exists_ge_of_mem_convexHull (subset_univ _) hbox
  have hex (j : ι) : ∃ k : ℤ, (k : ℝ) = z j ∧ |(k : ℝ) - i j| ≤ 1 := by
    have hj : z j = (i j : ℝ) - 1 ∨ z j = (i j : ℝ) + 1 := hz j (mem_univ j)
    rcases hj with hj | hj
    · exact ⟨i j - 1, by simpa only [Int.cast_sub, Int.cast_one] using hj.symm,
        by simp [Int.cast_sub]⟩
    · exact ⟨i j + 1, by simpa only [Int.cast_add, Int.cast_one] using hj.symm,
        by simp [Int.cast_add]⟩
  choose k hk hb using hex
  exact hle.trans (funext hk ▸ hM k hb)

/-- Interpolation with an arbitrary nonnegative correction centered at the lattice point.
The correction is bounded on the interpolation box. -/
public theorem abs_le_of_convex_lattice {ι : Type*} [Finite ι] {f q : (ι → ℝ) → ℝ}
    {x : ι → ℝ} {M A : ℝ}
    (hq0 : q (fun j => (⌊x j⌋ : ℝ)) = 0)
    (hq : ∀ z, 0 ≤ q z)
    (hc : ConvexOn ℝ univ (fun z => f z + q z))
    (hA : ∀ z : ι → ℝ, (∀ j, |z j - (⌊x j⌋ : ℤ)| ≤ 1) → q z ≤ A)
    (hM : ∀ k : ι → ℤ, (∀ j, |(k j : ℝ) - (⌊x j⌋ : ℤ)| ≤ 1) →
      |f (fun j => k j)| ≤ M) :
    |f x| ≤ 3 * M + 2 * A := by
  let i : ι → ℤ := fun j => ⌊x j⌋
  let w : ι → ℝ := fun j => 2 * (i j : ℝ) - x j
  have hx (j : ι) : |x j - i j| ≤ 1 := by
    change |x j - (⌊x j⌋ : ℝ)| ≤ 1
    rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
    exact sub_le_iff_le_add'.mpr (Int.lt_floor_add_one (x j)).le
  have hw (j : ι) : |w j - i j| ≤ 1 := by
    change |2 * (i j : ℝ) - x j - i j| ≤ 1
    rw [show 2 * (i j : ℝ) - x j - i j = -(x j - i j) by ring, abs_neg]
    exact hx j
  have hvertices (k : ι → ℤ) (hk : ∀ j, |(k j : ℝ) - i j| ≤ 1) :
      f (fun j => k j) + q (fun j => k j) ≤ M + A :=
    add_le_add ((le_abs_self _).trans (hM k hk)) (hA (fun j => k j) hk)
  have hu := box_upper i hc hx hvertices
  have hv := box_upper i hc hw hvertices
  have hmid := @hc.2 x (mem_univ x) w (mem_univ w) (1 / 2) (1 / 2)
    (by norm_num) (by norm_num) (by norm_num)
  have he : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • w = fun j => (i j : ℝ) := by
    funext j
    change 1 / 2 * x j + 1 / 2 * (2 * (i j : ℝ) - x j) = i j
    ring
  rw [he] at hmid
  change q (fun j => (i j : ℝ)) = 0 at hq0
  simp only [hq0, add_zero, smul_eq_mul] at hmid
  have hii (j : ι) : |(i j : ℝ) - (⌊x j⌋ : ℤ)| ≤ 1 := by
    change |(i j : ℝ) - (i j : ℝ)| ≤ 1
    simp
  have hm := (abs_le.mp (hM i hii)).1
  have hAn : 0 ≤ A := (hq x).trans (hA x hx)
  have hMn : 0 ≤ M := (abs_nonneg _).trans (hM i hii)
  exact abs_le.mpr ⟨by linarith [hA x hx], by linarith [hq x]⟩

end KPZ.BoundedInputProof
