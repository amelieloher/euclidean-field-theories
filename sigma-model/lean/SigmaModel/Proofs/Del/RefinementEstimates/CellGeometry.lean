module

public import SigmaModel.Proofs.Del.RefinementEstimates.MeshIntegral
import SigmaModel.Proofs.Replace.Caccioppoli.Geometry
import SigmaModel.Proofs.Del.PairedReverse.Tools
import Mathlib.Data.Int.Interval

/-!
# DelRefinementEstimates: injective buffered cells
Relate the physical disks of P2:L4446–4464 to torus squares in coordinates based at their
nearest lower mesh corner.
-/

public section

namespace SigmaModel.DelRefinementEstimates

open Compact Del

private theorem floor_sub_bound {h d x y : ℝ} (hh : 0 < h) (hxy : |x-y| ≤ d) :
    |((⌊x/h⌋-⌊y/h⌋ : ℤ) : ℝ)| ≤ d/h+1 := by
  rw [abs_le] at hxy ⊢
  have h₁ : (x-y)/h ≤ d/h := div_le_div_of_nonneg_right hxy.2 hh.le
  have h₂ : (y-x)/h ≤ d/h := div_le_div_of_nonneg_right (by linarith only [hxy.1]) hh.le
  rw [sub_div] at h₁ h₂
  push_cast
  obtain hx := Int.floor_le (x/h)
  obtain hy := Int.floor_le (y/h)
  obtain hx' := Int.lt_floor_add_one (x/h)
  obtain hy' := Int.lt_floor_add_one (y/h)
  constructor <;> linarith only [h₁, h₂, hx, hy, hx', hy']

private theorem int_abs_le_natCeil {x : ℤ} {v : ℝ} (hx : |(x : ℝ)| ≤ v) :
    |x| ≤ (Nat.ceil v : ℤ) := by
  exact_mod_cast (hx.trans (Nat.le_ceil _))

/-- A physical disk lies over a square of mesh indices with the prescribed centre. -/
theorem meshIndex_closedBall {h d : ℝ} (hh : 0 < h) (z w : E2)
    (hw : w ∈ Metric.closedBall z d) (i : Fin 2) :
    |⌊w i/h⌋-⌊z i/h⌋| ≤ (Nat.ceil (d/h+1) : ℤ) := by
  apply int_abs_le_natCeil
  apply floor_sub_bound hh
  exact (PiLp.norm_apply_le (w-z) i).trans (by simpa only [Metric.mem_closedBall, dist_eq_norm]
    using hw)

private theorem injective_cast_interval {R : ℕ} [NeZero R] {p q c : ℤ} {s : ℕ}
    (hR : 2*s < R) (hp : |p-c| ≤ (s : ℤ)) (hq : |q-c| ≤ (s : ℤ))
    (he : (p : ZMod R) = q) : p = q := by
  have hd : (R : ℤ) ∣ p-q := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    simp [Int.cast_sub, he]
  have hab : |p-q| < (R : ℤ) := by
    have hR' : (2 : ℤ)*s < R := by exact_mod_cast hR
    rw [abs_le] at hp hq
    rw [abs_lt]
    omega
  exact sub_eq_zero.mp (Int.eq_zero_of_abs_lt_dvd hd hab)

private theorem coord_mem_ball {R : ℕ} {o : ZMod R} {p : ℤ} {r : ℕ}
    (hp : |p| ≤ (r : ℤ)) :
    ∃ j < 2*r+1, o+(p : ZMod R) = o-(r : ZMod R)+(j : ZMod R) := by
  have hp₀ : 0 ≤ p+r := by rw [abs_le] at hp; omega
  refine ⟨(p+r).toNat, by rw [abs_le] at hp; omega, ?_⟩
  have he : (((p+r).toNat : ℕ) : ZMod R) = ((p+(r : ℤ) : ℤ) : ZMod R) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hp₀]
  rw [he]
  push_cast
  ring

/-- An integer point whose coordinates lie in the square projects to the torus square. -/
theorem meshSite_mem_ball {R : ℕ} (o : Site R R) (p c : ℤ × ℤ) {r : ℕ}
    (h0 : |p.1-c.1| ≤ (r : ℤ)) (h1 : |p.2-c.2| ≤ (r : ℤ)) :
    meshSite o p ∈ ball (meshSite o c) r := by
  rw [DelPairedReverse.mem_ball_iff]
  have h : meshSite o p = meshSite (meshSite o c) (p-c) := by
    apply Prod.ext <;> simp [meshSite, Prod.fst_sub, Prod.snd_sub, Int.cast_sub]
  rw [h]
  exact ⟨coord_mem_ball h0, coord_mem_ball h1⟩

private def indexSquare (p : ℤ × ℤ) (r : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (p.1-r) (p.1+r)).product (Finset.Icc (p.2-r) (p.2+r))

private theorem mem_indexSquare (p c : ℤ × ℤ) (r : ℕ) :
    p ∈ indexSquare c r ↔ |p.1-c.1| ≤ (r : ℤ) ∧ |p.2-c.2| ≤ (r : ℤ) := by
  unfold indexSquare
  change p ∈ (Finset.Icc (c.1-r) (c.1+r)) ×ˢ (Finset.Icc (c.2-r) (c.2+r)) ↔ _
  rw [Finset.mem_product]
  simp only [Finset.mem_Icc, abs_le]
  omega

/-- A disk of radius d and its forward quotient stencil fit a square of radius
ceil ((d+6)/h), measured from the lower mesh corner of its centre. -/
theorem exists_cells {R : ℕ} [NeZero R] {h d : ℝ} (hh : 0 < h) (hh₁ : h ≤ 1)
    (hd : 0 ≤ d) (o : Site R R) (z : E2) (m : ℕ) (hm : h*m ≤ 2)
    (hR : 2*Nat.ceil ((d+6)/h) < R) (i : Fin 2) :
    ∃ S : Finset (ℤ × ℤ),
      (∀ w ∈ Metric.closedBall z d, meshIndex h w ∈ S) ∧
      Set.InjOn (meshSite o) ↑S ∧
      ∀ p ∈ S, ∀ t ∈ meshDifferenceStencil m,
        meshSite o (p+(t.1 : ℤ) • meshStep i+(t.2.1.val : ℤ) • meshStep (1-i)) ∈
          ball (meshSite o (meshIndex h z)) (Nat.ceil ((d+6)/h)) := by
  let r := Nat.ceil (d/h+1)
  let c := meshIndex h z
  let S := indexSquare c r
  have hr : r+m+1 ≤ ⌈(d+6)/h⌉₊ := by
    have hpos : 0 ≤ d/h+1 := by positivity
    have hr' := (Nat.ceil_lt_add_one hpos).le
    have h := (le_div_iff₀ hh).1 (show (r : ℝ) ≤ (d+2*h)/h by
      rw [add_div, mul_div_cancel_right₀ _ hh.ne']
      linarith only [hr'])
    refine Nat.cast_le.mp (le_trans ?_ (Nat.le_ceil _))
    apply (le_div_iff₀ hh).2
    push_cast
    nlinarith only [h, hm, hh₁]
  have hr' : 2*r < R := by omega
  refine ⟨S, fun w hw => (mem_indexSquare _ _ _).mpr
    ⟨meshIndex_closedBall hh z w hw 0, meshIndex_closedBall hh z w hw 1⟩, ?_, ?_⟩
  · intro p hp q hq he
    obtain ⟨hp₀,hp₁⟩ := (mem_indexSquare p c r).mp (show p ∈ S from hp)
    obtain ⟨hq₀,hq₁⟩ := (mem_indexSquare q c r).mp (show q ∈ S from hq)
    have he₀ : (p.1 : ZMod R) = q.1 :=
      add_left_cancel (a := o.1) (congrArg Prod.fst he)
    have he₁ : (p.2 : ZMod R) = q.2 :=
      add_left_cancel (a := o.2) (congrArg Prod.snd he)
    exact Prod.ext (injective_cast_interval hr' hp₀ hq₀ he₀)
      (injective_cast_interval hr' hp₁ hq₁ he₁)
  · intro p hp t ht
    have hh' : t.1 ≤ m := by simpa [meshDifferenceStencil] using ht
    obtain ⟨hp₀,hp₁⟩ := (mem_indexSquare p c r).mp hp
    have hbound : meshSite o (p+(t.1 : ℤ) • meshStep i+(t.2.1.val : ℤ) • meshStep (1-i)) ∈
        ball (meshSite o c) (r+m+1) := by
      apply meshSite_mem_ball
      all_goals
        have ht' := t.2.1.isLt
        rw [abs_le] at hp₀ hp₁ ⊢
        fin_cases i <;> simp [meshStep, Prod.fst_add, Prod.snd_add] <;> omega
    exact DelPairedReverse.ball_mono hr hbound

end SigmaModel.DelRefinementEstimates
