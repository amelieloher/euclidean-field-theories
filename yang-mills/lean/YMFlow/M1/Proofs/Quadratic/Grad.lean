module

public import YMFlow.M1.Proofs.Quadratic.Basic
import YMFlow.Lib.Taylor.Taylor07

/-!
# Quadratic: a kernel which vanishes on gradients has no divergence moments

`φ = δ_y` gives `∑_{i'} F(e,(y - e_{i'}, i')) = ∑_{i'} F(e,(y,i'))`; multiplying by a polynomial `p(y)`
and summing gives `∑_{e'} F(e,e') (p(e'.1 + e_{e'.2}) - p(e'.1)) = 0`.
-/

public section

noncomputable section

namespace YMFlow.M1.Quadratic

open YMFlow

variable {F : Kern}

theorem div_eq (hV : F.VanishesOnGrad) (e : Link ℤ) (y : Pt ℤ) :
    ∑ i' : Dir, F e (y - unit i', i') = ∑ i' : Dir, F e (y, i') := by
  classical
  have h := hV (Finsupp.single y 1) e
  have e1 : ∀ e' : Link ℤ, F e e' * gradFin (Finsupp.single y (1 : ℝ)) e' =
      F e e' * (if y = e'.1 + unit e'.2 then 1 else 0) - F e e' * (if y = e'.1 then 1 else 0) := by
    intro e'
    rw [gradFin_apply]
    simp only [grad, Link.tgt, Finsupp.single_apply]
    ring
  simp only [e1] at h
  set s1 : Finset (Link ℤ) := Finset.univ.image fun i' : Dir => (y - unit i', i') with hs1
  set s2 : Finset (Link ℤ) := Finset.univ.image fun i' : Dir => (y, i') with hs2
  have hz1 : ∀ e' ∉ s1, F e e' * (if y = e'.1 + unit e'.2 then 1 else 0) = 0 := by
    intro e' he'
    have : ¬ y = e'.1 + unit e'.2 := by
      intro hy
      apply he'
      rw [hs1, Finset.mem_image]
      exact ⟨e'.2, Finset.mem_univ _, Prod.ext (by simp [hy]) rfl⟩
    simp [this]
  have hz2 : ∀ e' ∉ s2, F e e' * (if y = e'.1 then 1 else 0) = 0 := by
    intro e' he'
    have : ¬ y = e'.1 := by
      intro hy
      apply he'
      rw [hs2, Finset.mem_image]
      exact ⟨e'.2, Finset.mem_univ _, Prod.ext hy rfl⟩
    simp [this]
  rw [Summable.tsum_sub (summable_of_ne_finset_zero hz1) (summable_of_ne_finset_zero hz2),
    tsum_eq_sum hz1, tsum_eq_sum hz2, hs1, hs2,
    Finset.sum_image (fun _ _ _ _ hab => (Prod.mk.inj hab).2),
    Finset.sum_image (fun _ _ _ _ hab => (Prod.mk.inj hab).2)] at h
  simp only [sub_add_cancel, if_true, mul_one] at h
  linarith

theorem summable_slice {f : Link ℤ → ℝ} (hs : Summable f) (i' : Dir) :
    Summable fun z : Pt ℤ => f (z, i') :=
  hs.comp_injective fun _ _ h => (Prod.mk.inj h).1

/-- The moment of the divergence vanishes. -/
theorem grad_moment (hV : F.VanishesOnGrad) (hF : F.norm4 ≠ ⊤) (e : Link ℤ)
    (gp gm : Dir → (Dir → ℝ) → ℝ) (hgp : Adm gp) (hgm : Adm gm) (p : Pt ℤ → ℝ)
    (hp1 : ∀ (x : Pt ℤ) (j : Dir), p (x + unit j) = gp j (dv e (x, j)))
    (hp0 : ∀ (x : Pt ℤ) (j : Dir), p x = gm j (dv e (x, j))) : mom F e gp = mom F e gm := by
  have sp := summable_mom hF hgp e
  have sm := summable_mom hF hgm e
  have e1 : mom F e gp = ∑ i' : Dir, ∑' x : Pt ℤ, F e (x, i') * p (x + unit i') := by
    unfold mom
    rw [(@Lib.Taylor.tsum_link _ sp)]
    exact Finset.sum_congr rfl fun i' _ => tsum_congr fun x => by simp [hp1]
  have e2 : mom F e gm = ∑ i' : Dir, ∑' x : Pt ℤ, F e (x, i') * p x := by
    unfold mom
    rw [(@Lib.Taylor.tsum_link _ sm)]
    exact Finset.sum_congr rfl fun i' _ => tsum_congr fun x => by rw [hp0 x i']
  have s2 : ∀ i' : Dir, Summable fun x : Pt ℤ => F e (x, i') * p x := fun i' =>
    (summable_slice sm i').congr fun x => by rw [hp0 x i']
  have s1 : ∀ i' : Dir, Summable fun x : Pt ℤ => F e (x, i') * p (x + unit i') := fun i' =>
    (summable_slice sp i').congr fun x => by simp [hp1]
  have e3 : ∀ i' : Dir, ∑' x : Pt ℤ, F e (x, i') * p (x + unit i') =
      ∑' y : Pt ℤ, F e (y - unit i', i') * p y := by
    intro i'
    have := (Equiv.addRight (unit i' : Pt ℤ)).tsum_eq (fun y : Pt ℤ => F e (y - unit i', i') * p y)
    exact (tsum_congr fun x => by simp).trans this
  have s3 : ∀ i' : Dir, Summable fun y : Pt ℤ => F e (y - unit i', i') * p y := by
    intro i'
    have h : Summable ((fun y : Pt ℤ => F e (y - unit i', i') * p y) ∘
        ⇑(Equiv.addRight (unit i' : Pt ℤ))) := (s1 i').congr fun x => by simp
    exact (Equiv.addRight (unit i' : Pt ℤ)).summable_iff.1 h
  rw [e1, e2]
  simp only [e3]
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
  have e4 : ∀ i' : Dir, ∑' y : Pt ℤ, F e (y - unit i', i') * p y - ∑' x : Pt ℤ, F e (x, i') * p x =
      ∑' y : Pt ℤ, (F e (y - unit i', i') - F e (y, i')) * p y := by
    intro i'
    rw [← Summable.tsum_sub (s3 i') (s2 i')]
    exact tsum_congr fun y => by ring
  simp only [e4]
  have s4 : ∀ i' : Dir, Summable fun y : Pt ℤ => (F e (y - unit i', i') - F e (y, i')) * p y :=
    fun i' => ((s3 i').sub (s2 i')).congr fun y => by ring
  rw [← Summable.tsum_finsetSum fun i' _ => s4 i']
  have hz : ∀ y : Pt ℤ, ∑ i' : Dir, (F e (y - unit i', i') - F e (y, i')) * p y = 0 := by
    intro y
    rw [← Finset.sum_mul, Finset.sum_sub_distrib, div_eq hV e y, sub_self, zero_mul]
  simp [hz]

end YMFlow.M1.Quadratic
