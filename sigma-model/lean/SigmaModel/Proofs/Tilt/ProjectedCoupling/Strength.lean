module

public import SigmaModel.Defs.Cal.Averages
public import SigmaModel.Defs.Cal.Setup
public import SigmaModel.Proofs.Tilt.PathGain.Windows
public import SigmaModel.Proofs.Tilt.ProjectedCoupling.Blocks
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Noise scales below the lag, the lag itself and the joint windows

Support for `TiltProjectedCoupling` (P2:L5634–5640): on the levels of the lag the noise scales
are comparable to that of the starting level, the lag is at most half of the depth, and the
sites of the estimate lie in the joint window of their anchor.
-/

public section

open SigmaModel.Compact SigmaModel.Stiff SigmaModel.Tilt Filter

namespace SigmaModel.TiltProjectedCoupling

theorem logScale_nonneg {b : ℝ} (hb : 0 ≤ b) : 0 ≤ Cal.logScale b :=
  Real.log_nonneg (by linarith)

theorem bumpLag_mono' {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : Cal.bumpLag a ≤ Cal.bumpLag b := by
  refine Nat.ceil_mono (mul_le_mul_of_nonneg_left ?_ zero_le_two)
  exact pow_le_pow_left₀ (logScale_nonneg ha)
    (Real.log_le_log (by linarith) (by linarith)) 2

/-- The lag is at most half of the depth, at every large depth. -/
theorem exists_lag_le (CL H : ℝ) (hCL : 0 < CL) :
    ∃ k₁ : ℕ, ∀ k ≥ k₁, 2 * Cal.bumpLag (CL*(H+k)) ≤ k := by
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = 1/(8*(CL+1)) := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hε]; positivity
  have h1 : ∀ᶠ x : ℝ in atTop, Real.log x ^ 2 ≤ ε * x := by
    have h := Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
    filter_upwards [h.eventually_lt_const hε0, eventually_gt_atTop (0:ℝ)] with x hx hx0
    rw [one_mul, add_zero, div_lt_iff₀ hx0] at hx
    exact hx.le
  have h2 : Tendsto (fun k : ℕ => 2 + CL*(H+k)) atTop atTop :=
    tendsto_atTop_add_const_left _ _
      ((tendsto_atTop_add_const_left _ H tendsto_natCast_atTop_atTop).const_mul_atTop hCL)
  obtain ⟨k₂, hk₂⟩ := eventually_atTop.mp (h2.eventually h1)
  obtain ⟨k₃, hk₃⟩ := exists_nat_ge (4*(4*ε*(2 + CL*H) + 2))
  refine ⟨max k₂ k₃, fun k hk => ?_⟩
  have hlog := hk₂ k ((le_max_left _ _).trans hk)
  have hk3 : 4*(4*ε*(2 + CL*H) + 2) ≤ (k:ℝ) :=
    hk₃.trans (by exact_mod_cast (le_max_right _ _).trans hk)
  have hk0 : (0:ℝ) ≤ k := Nat.cast_nonneg _
  have hceil : (Cal.bumpLag (CL*(H+k)) : ℝ) ≤ 2 * Real.log (2 + CL*(H+k)) ^ 2 + 1 :=
    (Nat.ceil_lt_add_one (mul_nonneg zero_le_two (sq_nonneg _))).le
  have h4 : 4*ε*CL ≤ 1/2 := by
    rw [hε, mul_one_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith
  have h5 := mul_le_mul_of_nonneg_right h4 hk0
  have : (2 * Cal.bumpLag (CL*(H+k)) : ℝ) ≤ k := by
    nlinarith
  exact_mod_cast this

variable {s : Schedule} {hs : s.Valid} {D : Chain s hs} {r : Cal.Rules}

/-- The clock bounds of the strengths. -/
theorem clock_bounds (hCI : r.ChainInput D) {m : ℕ} (hm : m ≤ s.J) :
    s.H ≤ D.b m ∧ (s.H + (s.J-m : ℕ))/r.CL ≤ D.b m ∧ D.b m ≤ r.CL*(s.H+(s.J-m : ℕ)) := by
  have h := hCI.2.2.2.2.2.2.2.2.2.1
  exact ⟨h.2.2.1 m hm, (h.2.2.2.2.1 m hm).2.1, (h.2.2.2.2.1 m hm).2.2⟩

theorem one_le_CL (hCI : r.ChainInput D) (hCL : 0 < r.CL) (hH : 1 ≤ s.H) : 1 ≤ r.CL := by
  obtain ⟨-, h1, h2⟩ := clock_bounds hCI (le_refl s.J)
  have h := h1.trans h2
  rw [Nat.sub_self, Nat.cast_zero, add_zero, div_le_iff₀ hCL] at h
  have h3 : 1 ≤ r.CL * r.CL := by
    have : s.H * 1 ≤ s.H * (r.CL * r.CL) := by linarith
    exact le_of_mul_le_mul_left this (by linarith)
  nlinarith

/-- A level in the upper half of the depth `k` has a noise scale comparable to that of the
depth `k`. -/
theorem noise_le (hCI : r.ChainInput D) (hCL : 0 < r.CL) (hH : 1 ≤ s.H) {m i : ℕ}
    (hm : m ≤ s.J) (hi : i ≤ s.J) (hhalf : s.J - i ≤ 2*(s.J - m)) :
    spinNoise (D.b m) ≤ 2 * r.CL * spinNoise (D.b i) := by
  have hCL1 := one_le_CL hCI hCL hH
  have h1 := (clock_bounds hCI hm).2.1
  have h2 := (clock_bounds hCI hi).2.2
  have hbm : 0 < D.b m := lt_of_lt_of_le (by linarith) (clock_bounds hCI hm).1
  have hbi : 0 < D.b i := lt_of_lt_of_le (by linarith) (clock_bounds hCI hi).1
  have hcast : ((s.J - i : ℕ) : ℝ) ≤ 2 * ((s.J - m : ℕ) : ℝ) := by exact_mod_cast hhalf
  rw [div_le_iff₀ hCL] at h1
  have h3 : D.b i ≤ (2*r.CL)^2 * D.b m := by
    have h4 : s.H + ((s.J - i : ℕ) : ℝ) ≤ 2 * (D.b m * r.CL) := by
      have : (0:ℝ) ≤ s.H := by linarith
      linarith
    have h5 := h2.trans (mul_le_mul_of_nonneg_left h4 hCL.le)
    nlinarith [mul_nonneg (mul_nonneg hCL.le hCL.le) hbm.le]
  have h6 : Real.sqrt (D.b i) ≤ 2*r.CL * Real.sqrt (D.b m) := by
    refine (Real.sqrt_le_sqrt h3).trans_eq ?_
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]
  unfold spinNoise
  rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (Real.sqrt_pos.mpr hbm)
    (Real.sqrt_pos.mpr hbi), one_mul]
  exact h6

/-- The powers of one half are below the noise scale. -/
theorem half_pow_le (hCI : r.ChainInput D) (hCL : 0 < r.CL) (hH : 1 ≤ s.H) {m : ℕ}
    (hm : m ≤ s.J) :
    (1/2 : ℝ)^(s.J - m) ≤ Real.sqrt (r.CL * s.H) * spinNoise (D.b m) := by
  have h2 := (clock_bounds hCI hm).2.2
  have hbm : 0 < D.b m := lt_of_lt_of_le (by linarith) (clock_bounds hCI hm).1
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = s.J - m := ⟨_, rfl⟩
  rw [← hn] at h2 ⊢
  unfold spinNoise
  rw [← div_eq_mul_inv, le_div_iff₀ (Real.sqrt_pos.mpr hbm)]
  have h4 : (1:ℝ) + n ≤ 4^n := by
    have := one_add_mul_le_pow (show (-2:ℝ) ≤ 3 by norm_num) n
    norm_num at this
    nlinarith [show (0:ℝ) ≤ n from Nat.cast_nonneg n]
  have h5 : s.H + n ≤ s.H * 4^n := by
    have h6 : s.H + n ≤ s.H * (1 + n) := by
      nlinarith [show (0:ℝ) ≤ n from Nat.cast_nonneg n]
    exact h6.trans (mul_le_mul_of_nonneg_left h4 (by linarith))
  have h7 : D.b m ≤ (r.CL * s.H) * (2^n)^2 := by
    have e : ((2:ℝ)^n)^2 = 4^n := by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    rw [e, mul_assoc]
    exact h2.trans (mul_le_mul_of_nonneg_left h5 hCL.le)
  have h8 : Real.sqrt (D.b m) ≤ Real.sqrt (r.CL * s.H) * 2^n := by
    refine (Real.sqrt_le_sqrt h7).trans_eq ?_
    rw [Real.sqrt_mul (mul_nonneg hCL.le (by linarith)), Real.sqrt_sq (by positivity)]
  rw [div_pow, one_pow, one_div, inv_mul_le_iff₀ (by positivity), mul_comm]
  exact h8

/-- Every offset in a box is a child offset of an offset in the same box. -/
theorem exists_parent_offset {L N : ℕ} (hL : 0 < L) {a : Site 0 0} (ha : a ∈ offsetBox N) :
    ∃ a' ∈ offsetBox N, ∃ e : Fin L × Fin L, childOffset a' e = a := by
  have hL0 : (0:ℤ) < L := by exact_mod_cast hL
  have hL1 : (1:ℤ) ≤ L := by omega
  have key : ∀ v : ℤ, -(N:ℤ) ≤ v → v ≤ N →
      (-(N:ℤ) ≤ v / (L:ℤ) ∧ v / (L:ℤ) ≤ N) ∧
        ∃ e : Fin L, (L:ℤ) * (v / (L:ℤ)) + e.val = v := by
    intro v h1 h2
    have r0 := Int.emod_nonneg v hL0.ne'
    have r1 := Int.emod_lt_of_pos v hL0
    have r2 := Int.mul_ediv_add_emod v L
    have hN : (0:ℤ) ≤ N := Int.natCast_nonneg _
    refine ⟨⟨?_, ?_⟩, ⟨(v % (L:ℤ)).toNat, by omega⟩, ?_⟩
    · by_contra h
      have h3 : v / (L:ℤ) + 1 ≤ -(N:ℤ) := by omega
      have h4 := mul_le_mul_of_nonpos_left hL1 (show v / (L:ℤ) + 1 ≤ 0 by omega)
      nlinarith
    · by_contra h
      have h3 := mul_le_mul_of_nonneg_right hL1 (show 0 ≤ v / (L:ℤ) by omega)
      linarith
    · simp only [Int.toNat_of_nonneg r0]
      exact r2
  obtain ⟨v, w, rfl⟩ : ∃ v w : ℤ, ((v, w) : Site 0 0) = a := ⟨a.1, a.2, rfl⟩
  have hb := (PathBoxes.mem_offsetBox_iff N v w).mp ha
  obtain ⟨c1, e1, h1⟩ := key v hb.1.1 hb.1.2
  obtain ⟨c2, e2, h2⟩ := key w hb.2.1 hb.2.2
  exact ⟨((v / (L:ℤ) : ℤ), (w / (L:ℤ) : ℤ)),
    (PathBoxes.mem_offsetBox_iff N _ _).mpr ⟨c1, c2⟩, (e1, e2), Prod.ext h1 h2⟩

/-- The site with an offset in the box lies in the joint window of its anchor. -/
theorem placed_mem_window (hs : s.Valid) (ik m : Fin (s.J+1)) (hm : ik ≤ m) (hmJ : m.val < s.J)
    (hg : (s.grid hs true ⟨m.val, hmJ⟩).Legal) (N : ℕ)
    (x : s.LevelSite true (Fin.last s.J)) {a : Site 0 0} (ha : a ∈ offsetBox N) :
    (placed s.L (s.J-m.val) x a : s.LevelSite true m) ∈
      (TiltPathGain.anchorWindows hs ik N x).1 ⟨m, hm⟩ := by
  obtain ⟨l, rfl⟩ : ∃ l : Fin s.J, l.castSucc = m := ⟨⟨m.val, hmJ⟩, rfl⟩
  have hL : 0 < s.L := Nat.lt_of_lt_of_le Nat.two_pos hs.2.1
  obtain ⟨a', ha', e, rfl⟩ := exists_parent_offset hL ha
  have h1 : s.J - l.castSucc.val = (s.J - l.succ.val) + 1 := by
    have := l.isLt
    simp only [Fin.val_succ, Fin.val_castSucc]
    omega
  have hc := child_placed (hs := hs) l x a' e (s.J - l.succ.val)
  rw [← h1] at hc
  refine TiltPathGain.block_mem_anchorWindows ik N x l hm hg ha' _ ?_
  refine (congrArg _ hc.symm).trans ?_
  exact index_child l _ e

end SigmaModel.TiltProjectedCoupling
