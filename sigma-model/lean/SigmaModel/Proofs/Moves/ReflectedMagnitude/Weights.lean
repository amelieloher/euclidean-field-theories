module

public import SigmaModel.Proofs.Compact.Quartic.Geometry

/-! Exponential summation transverse to an interval, P2:L1216–1218. -/

public section

namespace SigmaModel.CompactReflectedMagnitude

noncomputable section

variable {R : ℕ} [NeZero R]

/-- Exponential influence from a stripe, majorized by the sum over its transverse interval. -/
def stripeWeight (c : ℝ) (J : Finset (ZMod R)) (y : ZMod R) : ℝ :=
  Real.exp c * ∑ z ∈ J, Real.exp (-c * (z - y).valMinAbs.natAbs)

omit [NeZero R] in
theorem stripeWeight_agreement {c : ℝ} (hc : 0 < c) (J : Finset (ZMod R))
    (hJ : J.Nonempty) (x : Site R R) :
    1 ≤ stripeWeight c J x.2 ∨ ∃ s : ℕ, Real.exp (-c * s) ≤ stripeWeight c J x.2 ∧
      ∀ y : Site R R, siteDist y x ≤ s → y.2 ∉ J := by
  obtain ⟨z, hz, hmin⟩ := Finset.exists_min_image J
    (fun z => (z - x.2).valMinAbs.natAbs) hJ
  let d := (z - x.2).valMinAbs.natAbs
  have hw : Real.exp c * Real.exp (-c * d) ≤ stripeWeight c J x.2 := by
    exact mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (fun y _ => Real.exp_nonneg (-c * (y-x.2).valMinAbs.natAbs)) hz)
      (Real.exp_nonneg c)
  by_cases hd : d = 0
  · left
    rw [hd, Nat.cast_zero, mul_zero, Real.exp_zero, mul_one] at hw
    exact (by simpa using Real.exp_le_exp.mpr hc.le : 1 ≤ Real.exp c).trans hw
  · right
    refine ⟨d-1, ?_, ?_⟩
    · refine le_trans ?_ hw
      rw [← Real.exp_add, Nat.cast_sub (by omega : 1 ≤ d)]
      apply Real.exp_le_exp.mpr
      push_cast
      ring_nf
      linarith
    · intro y hy hj
      have h := hmin y.2 hj
      have hdist : (y.2 - x.2).valMinAbs.natAbs ≤ siteDist y x := by
        unfold siteDist
        omega
      omega

theorem axis_exp_mass {c M : ℝ} (hM : ∀ (R : ℕ) [NeZero R] (x : Site R R),
    ∑ y, Real.exp (-c * siteDist x y) ≤ M) (z : ZMod R) :
    ∑ y : ZMod R, Real.exp (-c * (z - y).valMinAbs.natAbs) ≤ M := by
  have h := Finset.single_le_sum
    (f := fun i : ZMod R => ∑ y : ZMod R, Real.exp (-c * siteDist (0,z) (i,y)))
    (fun _ _ => Finset.sum_nonneg fun _ _ => Real.exp_nonneg _) (Finset.mem_univ 0)
  calc
    _ ≤ ∑ x : ZMod R, ∑ y : ZMod R, Real.exp (-c * siteDist (0,z) (x,y)) := by
      simpa [siteDist] using h
    _ = ∑ x : Site R R, Real.exp (-c * siteDist (0,z) x) := by
      rw [Fintype.sum_prod_type]
    _ ≤ M := hM R (0,z)

theorem stripeWeight_sum {c M : ℝ} (hM : ∀ (R : ℕ) [NeZero R] (x : Site R R),
    ∑ y, Real.exp (-c * siteDist x y) ≤ M) (I J : Finset (ZMod R)) :
    ∑ x ∈ I ×ˢ (Finset.univ : Finset (ZMod R)), stripeWeight c J x.2 ≤
      (I.card : ℝ) * (J.card : ℝ) * Real.exp c * M := by
  rw [Finset.sum_product]
  have h : ∑ y : ZMod R, stripeWeight c J y ≤ Real.exp c * (J.card : ℝ) * M := by
    unfold stripeWeight
    rw [← Finset.mul_sum, Finset.sum_comm]
    calc
      _ ≤ Real.exp c * ∑ _z ∈ J, M := by
        gcongr with z hz
        exact axis_exp_mass hM z
      _ = _ := by simp; ring
  calc
    _ ≤ ∑ _x ∈ I, Real.exp c * (J.card : ℝ) * M := Finset.sum_le_sum fun _ _ => h
    _ = _ := by simp; ring

end

end SigmaModel.CompactReflectedMagnitude
