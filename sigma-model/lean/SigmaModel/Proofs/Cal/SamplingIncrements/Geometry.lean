module

public import SigmaModel.Defs.Cal.Sampling
public import SigmaModel.Defs.Compact.Grid
import SigmaModel.Proofs.Bg.Lattice.Paths.Geometry
import SigmaModel.Proofs.Compact.Increment.Geometry

/-!
# The faces around a vertex, for CalSamplingIncrements

P2:L4586, L4606: one vertex changes the sampled field on its four incident faces only. These
lie in a square of radius `2K` around the spin site of the vertex, and the spin distance of two
such sites is at least `K` times the vertex distance, up to `2K`.
-/

public section

namespace SigmaModel.CalSamplingIncrements

open Compact Cal

variable {R K : ℕ}

/-- The next spin site of a coordinate is one width further, also across the cut. -/
private theorem terminalStart_next [NeZero (R/K)] (v : ZMod (R/K)) :
    ((terminalStart K R (v+1).val : ℕ) : ZMod R) =
      ((terminalStart K R v.val + axisWidth K R v.val : ℕ) : ZMod R) := by
  have hv : v.val < R/K := ZMod.val_lt v
  have hsum : terminalStart K R v.val + axisWidth K R v.val = K * (v.val + 1) + R % K := by
    unfold terminalStart axisWidth
    rw [Nat.mul_add, Nat.mul_one]
    split_ifs <;> omega
  have hcast : v + 1 = ((v.val + 1 : ℕ) : ZMod (R/K)) := by
    rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
  rw [hsum]
  rcases Nat.lt_or_ge (v.val + 1) (R/K) with h | h
  · have hval : (v+1).val = v.val + 1 := by rw [hcast, ZMod.val_natCast_of_lt h]
    rw [hval]
    unfold terminalStart
    rw [ite_eq_right (Nat.succ_ne_zero _)]
  · have hm : v.val + 1 = R/K := by omega
    have hval : (v+1).val = 0 := by rw [hcast, hm, ZMod.natCast_self, ZMod.val_zero]
    rw [hval, hm, Nat.div_add_mod]
    simp [terminalStart]

private theorem axisWidth_le (hK : 0 < K) (v : ℕ) : axisWidth K R v ≤ 2 * K := by
  have := Nat.mod_lt R hK
  unfold axisWidth
  split_ifs <;> omega

/-- The sites within `2K` of `c` in both coordinates. -/
private def Near (K : ℕ) (c x : Site R R) : Prop :=
  ∃ d₁ d₂ : ℤ, d₁.natAbs ≤ 2 * K ∧ d₂.natAbs ≤ 2 * K ∧ x = c + ((d₁ : ZMod R), (d₂ : ZMod R))

private theorem near_of_face [NeZero (R/K)] (hK : 0 < K) (y y' : Site (R/K) (R/K))
    (h₁ : y.1 = y'.1 ∨ y.1 = y'.1 + 1) (h₂ : y.2 = y'.2 ∨ y.2 = y'.2 + 1)
    {x : Site R R} (hx : x ∈ faceSites (R := R) (K := K) y') :
    Near K (spinSite R K y) x := by
  obtain ⟨z, -, rfl⟩ := Finset.mem_image.mp hx
  have axis : ∀ (v v' : ZMod (R/K)), v = v' ∨ v = v' + 1 → ∀ k : ℕ, k ≤ axisWidth K R v'.val →
      ∃ d : ℤ, d.natAbs ≤ 2 * K ∧ ((terminalStart K R v'.val : ℕ) : ZMod R) + (k : ZMod R) =
        ((terminalStart K R v.val : ℕ) : ZMod R) + (d : ZMod R) := by
    intro v v' h k hk
    have hw := axisWidth_le (R := R) hK v'.val
    rcases h with rfl | rfl
    · exact ⟨k, by simp only [Int.natAbs_natCast]; omega, by rw [Int.cast_natCast]⟩
    · refine ⟨(k : ℤ) - axisWidth K R v'.val, by omega, ?_⟩
      rw [terminalStart_next, Nat.cast_add, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
      ring
  have hz₁ : z.1.val ≤ axisWidth K R y'.1.val := by
    have h : z.1.val < sideLen y' 0 + 1 := z.1.isLt
    simp only [sideLen, ite_true] at h
    omega
  have hz₂ : z.2.val ≤ axisWidth K R y'.2.val := by
    have h : z.2.val < sideLen y' 1 + 1 := z.2.isLt
    simp only [sideLen, Fin.reduceEq, ite_false] at h
    omega
  obtain ⟨d₁, hd₁, e₁⟩ := axis y.1 y'.1 h₁ _ hz₁
  obtain ⟨d₂, hd₂, e₂⟩ := axis y.2 y'.2 h₂ _ hz₂
  exact ⟨d₁, d₂, hd₁, hd₂, Prod.ext e₁ e₂⟩

private theorem near_of_incident [NeZero (R/K)] (hK : 0 < K) {y : Site (R/K) (R/K)}
    {x : Site R R} (hx : x ∈ incident (R := R) (K := K) y) : Near K (spinSite R K y) x := by
  simp only [incident, Finset.mem_union] at hx
  rcases hx with ((hx | hx) | hx) | hx
  · exact near_of_face hK y y (Or.inl rfl) (Or.inl rfl) hx
  · refine near_of_face hK y (y - step (R/K) (R/K) 0) (Or.inr ?_) (Or.inl ?_) hx <;>
      simp [step]
  · refine near_of_face hK y (y - step (R/K) (R/K) 1) (Or.inl ?_) (Or.inr ?_) hx <;>
      simp [step]
  · refine near_of_face hK y (y - step (R/K) (R/K) 0 - step (R/K) (R/K) 1)
      (Or.inr ?_) (Or.inr ?_) hx <;> simp [step]

/-- The four faces at a vertex lie in the square of radius `2K` around its spin site. -/
theorem incident_subset_ball [NeZero (R/K)] (hK : 0 < K) (y : Site (R/K) (R/K)) :
    incident (R := R) (K := K) y ⊆ ball (spinSite R K y) (2 * K) := by
  intro x hx
  obtain ⟨d₁, d₂, h₁, h₂, rfl⟩ := near_of_incident hK hx
  unfold ball square
  have cast : ∀ d : ℤ, d.natAbs ≤ 2 * K → ∃ a : ℕ, a < 2 * (2 * K) + 1 ∧
      (a : ZMod R) = ((2 * K : ℕ) : ZMod R) + (d : ZMod R) := by
    intro d hd
    refine ⟨(((2 * K : ℕ) : ℤ) + d).toNat, by omega, ?_⟩
    have h0 : (0 : ℤ) ≤ ((2 * K : ℕ) : ℤ) + d := by omega
    rw [← Int.cast_natCast (R := ZMod R), Int.toNat_of_nonneg h0, Int.cast_add,
      Int.cast_natCast]
  obtain ⟨a₁, ha₁, e₁⟩ := cast d₁ h₁
  obtain ⟨a₂, ha₂, e₂⟩ := cast d₂ h₂
  refine Finset.mem_image.mpr ⟨(a₁, a₂), ?_, ?_⟩
  · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr ha₁, Finset.mem_range.mpr ha₂⟩
  · apply Prod.ext <;>
      simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, e₁, e₂] <;> ring

theorem card_incident_le [NeZero (R/K)] (hK : 0 < K) (y : Site (R/K) (R/K)) :
    (incident (R := R) (K := K) y).card ≤ (4 * K + 1) ^ 2 := by
  refine (Finset.card_le_card (incident_subset_ball hK y)).trans ?_
  refine (ball_card_le_square _ _).trans_eq ?_
  ring

private theorem natAbs_centered_le {n : ℕ} [NeZero n] (a : ℤ) :
    (a : ZMod n).valMinAbs.natAbs ≤ a.natAbs :=
  ZMod.natAbs_min_of_le_div_two n _ a (ZMod.coe_valMinAbs _) (ZMod.natAbs_valMinAbs_le _)

private theorem dist_near [NeZero R] {c x : Site R R} (h : Near K c x) :
    siteDist x c ≤ 4 * K := by
  obtain ⟨d₁, d₂, h₁, h₂, rfl⟩ := h
  have e₁ : (c + ((d₁ : ZMod R), (d₂ : ZMod R))).1 - c.1 = (d₁ : ZMod R) := by simp
  have e₂ : (c + ((d₁ : ZMod R), (d₂ : ZMod R))).2 - c.2 = (d₂ : ZMod R) := by simp
  unfold siteDist
  rw [e₁, e₂]
  have a₁ := natAbs_centered_le (n := R) d₁
  have a₂ := natAbs_centered_le (n := R) d₂
  omega

/-- One coordinate of the comparison of the spin distance with the vertex distance. -/
private theorem axis_dist [NeZero R] [NeZero (R/K)] (hK : 0 < K) (v v' : ZMod (R/K)) :
    K * (v - v').valMinAbs.natAbs ≤
      (((terminalStart K R v.val : ℕ) : ZMod R) -
        ((terminalStart K R v'.val : ℕ) : ZMod R)).valMinAbs.natAbs + K := by
  obtain ⟨m, hm⟩ : ∃ m, m = R/K := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = v.val := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = v'.val := ⟨_, rfl⟩
  have ham : a < m := by rw [ha, hm]; exact ZMod.val_lt v
  have hbm : b < m := by rw [hb, hm]; exact ZMod.val_lt v'
  rw [← ha, ← hb]
  set e := (((terminalStart K R a : ℕ) : ZMod R) -
    ((terminalStart K R b : ℕ) : ZMod R)).valMinAbs with he
  set D : ℤ := (terminalStart K R a : ℤ) - (terminalStart K R b : ℤ) with hD
  have hcast : (e : ZMod R) = (D : ZMod R) := by
    rw [he, ZMod.coe_valMinAbs, hD, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub D e R).mp hcast.symm
  have hR : R = K * m + R % K := by rw [hm]; exact (Nat.div_add_mod R K).symm
  have hr : R % K < K := Nat.mod_lt R hK
  have hR0 : 0 < R := Nat.pos_of_ne_zero (NeZero.ne R)
  -- the vertex distance is at most every lift
  have low (j : ℤ) : (v - v').valMinAbs.natAbs ≤ ((a : ℤ) - b + j * m).natAbs := by
    rw [hm]
    refine ZMod.natAbs_min_of_le_div_two (R/K) _ _ ?_ (ZMod.natAbs_valMinAbs_le _)
    rw [ZMod.coe_valMinAbs, Int.cast_add, Int.cast_mul, Int.cast_sub, Int.cast_natCast,
      Int.cast_natCast, Int.cast_natCast, ZMod.natCast_self, mul_zero, add_zero, ha, hb,
      ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  have ha' : (terminalStart K R a : ℤ) = K * a + (if a = 0 then 0 else ((R % K : ℕ) : ℤ)) := by
    unfold terminalStart; split_ifs <;> push_cast <;> ring
  have hb' : (terminalStart K R b : ℤ) = K * b + (if b = 0 then 0 else ((R % K : ℕ) : ℤ)) := by
    unfold terminalStart; split_ifs <;> push_cast <;> ring
  set ε : ℤ := (if a = 0 then 0 else ((R % K : ℕ) : ℤ)) -
    (if b = 0 then 0 else ((R % K : ℕ) : ℤ)) with hε
  have hDe : D = K * ((a : ℤ) - b) + ε := by rw [hD, ha', hb', hε]; ring
  have hεr : -((R % K : ℕ) : ℤ) ≤ ε ∧ ε ≤ ((R % K : ℕ) : ℤ) := by
    rw [hε]; split_ifs <;> omega
  have hRZ : (R : ℤ) = K * m + ((R % K : ℕ) : ℤ) := by exact_mod_cast hR
  have hrZ : ((R % K : ℕ) : ℤ) < K := by exact_mod_cast hr
  have hR0Z : (0 : ℤ) < R := by exact_mod_cast hR0
  have heR : 2 * e.natAbs ≤ R := by
    have h := ZMod.natAbs_valMinAbs_le (((terminalStart K R a : ℕ) : ZMod R) -
      ((terminalStart K R b : ℕ) : ZMod R))
    rw [← he] at h
    omega
  have hamZ : (a : ℤ) < m := by exact_mod_cast ham
  have hbmZ : (b : ℤ) < m := by exact_mod_cast hbm
  have hKZ : (0 : ℤ) < K := by exact_mod_cast hK
  have hDR : -(R : ℤ) < D ∧ D < R := by
    have h1 : (terminalStart K R a : ℤ) < R := by
      have : (K : ℤ) * a + K ≤ K * m := by nlinarith
      rw [ha']; split_ifs <;> omega
    have h2 : (terminalStart K R b : ℤ) < R := by
      have : (K : ℤ) * b + K ≤ K * m := by nlinarith
      rw [hb']; split_ifs <;> omega
    constructor <;> omega
  have hk1 : -1 ≤ k ∧ k ≤ 1 := by
    have h1 : (R : ℤ) * k < R * 2 := by omega
    have h2 : (R : ℤ) * (-2) < R * k := by omega
    have := lt_of_mul_lt_mul_left h1 hR0Z.le
    have := lt_of_mul_lt_mul_left h2 hR0Z.le
    omega
  have key : (K : ℤ) * ((v - v').valMinAbs.natAbs : ℤ) ≤ (e.natAbs : ℤ) + K := by
    have use (j : ℤ) : (K : ℤ) * ((v - v').valMinAbs.natAbs : ℤ) ≤
        K * (((a : ℤ) - b + j * m).natAbs : ℤ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast low j) hKZ.le
    have hk' : k = -1 ∨ k = 0 ∨ k = 1 := by omega
    rcases hk' with rfl | rfl | rfl
    · have hpos : (a : ℤ) - b - m < 0 := by omega
      have h := use (-1)
      rw [Int.ofNat_natAbs_of_nonpos (by omega : (a : ℤ) - b + -1 * m ≤ 0)] at h
      have : (K : ℤ) * (-((a : ℤ) - b + -1 * m)) ≤ -e := by
        have e' : e = D - R := by omega
        rw [e', hDe, hRZ]
        linarith [hεr.2]
      omega
    · have h := use 0
      rw [zero_mul, add_zero] at h
      have e' : e = D := by omega
      have : (K : ℤ) * (((a : ℤ) - b).natAbs : ℤ) ≤ (e.natAbs : ℤ) + K := by
        rcases le_total 0 ((a : ℤ) - b) with hab | hab
        · rw [Int.natAbs_of_nonneg hab]
          have : (K : ℤ) * ((a : ℤ) - b) ≤ e + K := by rw [e', hDe]; linarith [hεr.1]
          omega
        · rw [Int.ofNat_natAbs_of_nonpos hab]
          have : (K : ℤ) * (-((a : ℤ) - b)) ≤ -e + K := by rw [e', hDe]; linarith [hεr.2]
          omega
      omega
    · have hpos : 0 < (a : ℤ) - b + m := by omega
      have h := use 1
      rw [one_mul, Int.natAbs_of_nonneg hpos.le] at h
      have : (K : ℤ) * ((a : ℤ) - b + m) ≤ e := by
        have e' : e = D + R := by omega
        rw [e', hDe, hRZ]
        linarith [hεr.1]
      omega
  have result : K * (v - v').valMinAbs.natAbs ≤ e.natAbs + K := by exact_mod_cast key
  exact result

/-- Sites of the faces at two vertices are at least `K` times their distance minus `10K`
apart. P2:L4606, "margin K dist(z,w) - 20K - 1". -/
theorem incident_far [NeZero R] [NeZero (R/K)] (hK : 0 < K) (z w : Site (R/K) (R/K))
    {x x' : Site R R} (hx : x ∈ incident (R := R) (K := K) z)
    (hx' : x' ∈ incident (R := R) (K := K) w) :
    K * siteDist z w ≤ siteDist x x' + 10 * K := by
  have h₁ := dist_near (near_of_incident hK hx)
  have h₂ := dist_near (near_of_incident hK hx')
  have t₁ := Bg.PathGeometry.dist_triangle (spinSite R K z) x (spinSite R K w)
  have t₂ := Bg.PathGeometry.dist_triangle x x' (spinSite R K w)
  rw [Bg.PathGeometry.dist_comm (spinSite R K z) x] at t₁
  have a₁ := axis_dist (R := R) hK z.1 w.1
  have a₂ := axis_dist (R := R) hK z.2 w.2
  have hc : K * siteDist z w ≤ siteDist (spinSite R K z) (spinSite R K w) + 2 * K := by
    unfold siteDist spinSite
    dsimp only
    rw [Nat.mul_add]
    omega
  omega

end SigmaModel.CalSamplingIncrements
