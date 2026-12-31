module

public import SigmaModel.Proofs.FieldLimit.DyadicDrift.Scales
public import SigmaModel.Proofs.Cost.LiftOne.Period

/-! The margin makes the planar weight support inject into the coarse period (L7906). -/

public section

namespace SigmaModel.FieldDyadicDrift

theorem support_injective {R : ℕ} [NeZero R] {m : ℝ}
    (hR : 8 * m^2 < R) (o : Lattice) (w : Lattice →₀ ℝ)
    (hw : ∀ z ∈ w.support, Bg.latticeRadius z ≤ 4 * m^2) :
    Set.InjOn (fun z => (Periods.square R R).proj (o+z)) w.support := by
  intro x hx y hy hxy
  have hcoord (z : Lattice) (hz : z ∈ w.support) (i : Fin 2) : |(z i : ℝ)| ≤ 4 * m^2 :=
    (show |(z i : ℝ)| ≤ Bg.latticeRadius z from PiLp.norm_apply_le
      (WithLp.toLp 2 (fun j => (z j : ℝ)) : Amb 2) i).trans (hw z hz)
  have hd (i : Fin 2) : (R : ℤ) ∣ x i - y i := by
    fin_cases i
    · have h := congrArg Prod.fst hxy
      change ((o 0 + x 0 : ℤ) : ZMod R) = ((o 0 + y 0 : ℤ) : ZMod R) at h
      rw [Int.cast_add, Int.cast_add, add_right_inj] at h
      exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp h.symm
    · have h := congrArg Prod.snd hxy
      change ((o 1 + x 1 : ℤ) : ZMod R) = ((o 1 + y 1 : ℤ) : ZMod R) at h
      rw [Int.cast_add, Int.cast_add, add_right_inj] at h
      exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp h.symm
  funext i
  have hlt : |(x i : ℝ) - y i| < R := by
    exact (abs_sub _ _).trans_lt (by linarith [hcoord x hx i, hcoord y hy i])
  have hl : -(R : ℤ) < x i - y i := by exact_mod_cast (abs_lt.mp hlt).1
  have hu : x i - y i < (R : ℤ) := by exact_mod_cast (abs_lt.mp hlt).2
  have hz := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (hd i) (by omega)
  omega

theorem period_lower {L J k j N : ℕ} {T : ℕ → ℕ} [∀ i, NeZero (T i)]
    {φ : ℝ → ℝ} (hL : 0 < L) (hk : k ≤ J)
    (hc : (rectChain T T).IsCompatible (fun _ => ordinaryGrid φ L) J)
    {B P : ℝ} (hm : LocMarginAt L N k j (T 0) (T 0) B P) :
    B ^ P ≤ (T k : ℝ) := by
  have hside := CostLiftOne.rectangular_side hc k hk
  obtain ⟨u, hu⟩ := hm.2.2.1
  have hmul : L^k * T k = L^k * (L^(j-k)*u) := by
    rw [← hside, hu, ← mul_assoc, ← pow_add, Nat.add_sub_of_le hm.1.le]
  have ht := Nat.eq_of_mul_eq_mul_left (pow_pos hL _) hmul
  exact hm.2.2.2.2.trans (by exact_mod_cast Nat.le_of_dvd (NeZero.pos (T k)) ⟨u,ht⟩)

end SigmaModel.FieldDyadicDrift
