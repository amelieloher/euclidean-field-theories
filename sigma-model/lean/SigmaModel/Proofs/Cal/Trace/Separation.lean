module

public import SigmaModel.Proofs.Cal.EntropyJoint.Geometry
public import SigmaModel.Defs.Hist.Hypotheses
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Separation of ancestors for CalTrace, P2:L5157

The loss through a rectangular reference block is its side ratio plus the
rounding in the two cyclic coordinates.
-/

public section

namespace SigmaModel.CalTrace

open Compact Cal Filter

noncomputable section

private theorem cyclic_distance_le {f d R : ℕ} [NeZero f] (hf : f = d * R) (hd : 0 < d)
    (a b : ZMod f) :
    (a - b).valMinAbs.natAbs ≤ d *
      (((a.val / d : ℕ) : ZMod R) - ((b.val / d : ℕ) : ZMod R)).valMinAbs.natAbs + d := by
  let k := (((a.val / d : ℕ) : ZMod R) - ((b.val / d : ℕ) : ZMod R)).valMinAbs
  let r := ((a.val % d : ℕ) : ℤ) - ((b.val % d : ℕ) : ℤ)
  have hk : (k : ZMod R) = ((a.val / d : ℕ) : ZMod R) - ((b.val / d : ℕ) : ZMod R) :=
    ZMod.coe_valMinAbs _
  have hdiv : (R : ℤ) ∣ ((a.val / d : ℕ) : ℤ) - ((b.val / d : ℕ) : ℤ) - k := by
    apply (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ R).mp
    simpa only [Int.cast_sub, Int.cast_natCast] using hk
  have hval (u : ZMod f) : (d : ℤ) * ((u.val / d : ℕ) : ℤ) + (u.val % d : ℕ) = u.val := by
    exact_mod_cast Nat.div_add_mod u.val d
  have hrepr : ((d * k + r : ℤ) : ZMod f) = a - b := by
    have hcast : (((a.val : ℤ) - (b.val : ℤ) : ℤ) : ZMod f) = a - b := by simp
    rw [← hcast, ZMod.intCast_eq_intCast_iff_dvd_sub]
    have hf' : (f : ℤ) = (d : ℤ) * (R : ℤ) := by exact_mod_cast hf
    rw [hf']
    have h : (a.val : ℤ) - (b.val : ℤ) - (d * k + r) =
        (d : ℤ) * (((a.val / d : ℕ) : ℤ) - ((b.val / d : ℕ) : ℤ) - k) := by
      calc
        _ = ((d : ℤ) * ((a.val / d : ℕ) : ℤ) + (a.val % d : ℕ)) -
            ((d : ℤ) * ((b.val / d : ℕ) : ℤ) + (b.val % d : ℕ)) - (d * k + r) := by
              rw [hval a, hval b]
        _ = _ := by dsimp [r]; ring
    rw [h]
    exact mul_dvd_mul_left _ hdiv
  have hmin := ZMod.natAbs_min_of_le_div_two f (a - b).valMinAbs (d * k + r)
      ((ZMod.coe_valMinAbs _).trans hrepr.symm) (ZMod.natAbs_valMinAbs_le _)
  have hr : r.natAbs ≤ d := by
    dsimp [r]
    have ha := Nat.mod_lt a.val hd
    have hb := Nat.mod_lt b.val hd
    omega
  exact hmin.trans ((Int.natAbs_add_le _ _).trans (by
    rw [Int.natAbs_mul, Int.natAbs_natCast]
    exact Nat.add_le_add_left hr _))

/-- Fine-grid distance is controlled by coarse-grid distance and block rounding. -/
theorem fine_dist_le_ancestor {s : Schedule} (hs : s.Valid) {i j : Fin (s.J+1)}
    (hij : i ≤ j) (x y : s.LevelSite true i) :
    siteDist x y ≤ s.L ^ (j.val - i.val) *
      (siteDist (Cal.ancestor s true i j x) (Cal.ancestor s true i j y) + 2) := by
  have := s.levelNeZero hs true i
  have hL : 0 < s.L := by have := hs.2.1; omega
  let d := s.L ^ (j.val - i.val)
  have hd : 0 < d := pow_pos hL _
  have hf : s.sideAt true i = d * s.sideAt true j := CalEntropyJoint.sideAt_reference hij
  rw [TiltPathGain.ancestor_reference s i j hij, TiltPathGain.ancestor_reference s i j hij]
  unfold siteDist
  have h₁ := cyclic_distance_le hf hd x.1 y.1
  have h₂ := cyclic_distance_le hf hd x.2 y.2
  change _ ≤ d * (_ + 2)
  dsimp only [Prod.fst, Prod.snd]
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_two]
  exact (Nat.add_le_add h₁ h₂).trans_eq (by ring)

/-- The minimum of the pair distances retains a common lower bound. -/
theorem le_setDistance_of_pairwise {R : ℕ} {A B : Finset (Site R R)}
    (hA : A.Nonempty) (hB : B.Nonempty) {b : ℝ}
    (h : ∀ x ∈ A, ∀ y ∈ B, b ≤ siteDist x y) : b ≤ Hist.setDistance A B := by
  classical
  have hAB : (A ×ˢ B).Nonempty := hA.product hB
  rw [Hist.setDistance, dite_eq_left hAB]
  obtain ⟨p, hp, hmin⟩ := Finset.exists_mem_eq_inf' (s := A ×ˢ B) hAB
    (fun p => siteDist p.1 p.2)
  rw [hmin]
  exact h p.1 (Finset.mem_product.mp hp).1 p.2 (Finset.mem_product.mp hp).2

/-- An exponential covariance error at distance at least b beats any power of b. -/
theorem eventually_exp_mul_pow_le {c : ℝ} (hc : 0 < c) (P : ℕ) (M : ℝ) :
    ∀ᶠ b : ℝ in Filter.atTop, b ^ P * Real.exp (-c * b) ≤ b ^ (-M) := by
  have ht := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((P : ℝ) + M) c hc
  have h := ht.eventually_le_const (by norm_num : (0 : ℝ) < 1)
  filter_upwards [h, Filter.eventually_gt_atTop 0] with b hb hb0
  rw [Real.rpow_add hb0, Real.rpow_natCast, mul_right_comm] at hb
  rw [Real.rpow_neg hb0.le, ← one_div]
  exact (le_div_iff₀ (Real.rpow_pos_of_pos hb0 M)).mpr hb

end
end SigmaModel.CalTrace
