module

public import SigmaModel.Statements.Stiff.ClockSteps
import SigmaModel.Proofs.Point.Susceptibility.Scales
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Buffer geometry for the compact and reference grids, P2:L874–885 and P2:L2976–2980.
The floor estimate follows the schedule proof in
`SigmaModel/Proofs/Compact/GridFacts/Schedule.lean`. -/

public section

open Filter

namespace SigmaModel.CompactBufferGeometry

open Compact

private theorem top_power_le {s : Schedule} (hL : 2 ≤ s.L)
    (hx : 0 ≤ logLength s.n s.β - logLength s.n s.H - s.D₀) :
    ((s.L ^ s.J : ℕ) : ℝ) ≤
      Real.exp (logLength s.n s.β - logLength s.n s.H - s.D₀) := by
  have hL₁ : (1 : ℝ) < s.L := by exact_mod_cast (show 1 < s.L by omega)
  have hlog := Real.log_pos hL₁
  have hfloor := (le_div_iff₀ hlog).mp (Nat.floor_le (div_nonneg hx hlog.le))
  change (s.J : ℝ) * Real.log s.L ≤ _ at hfloor
  rw [Nat.cast_pow, ← Real.exp_log (show (0 : ℝ) < s.L by linarith), ← Real.exp_nat_mul]
  exact Real.exp_le_exp.mpr hfloor

private theorem compact_side_lower {s : Schedule} {a : ℝ} (ha : 0 < a)
    (hR : a * rBeta s.n s.β ≤ s.R) (hv : s.Valid) {j : ℕ} (hj : j ≤ s.J) :
    a * rBeta s.n s.H * (s.L : ℝ) ^ (s.J - j) < (s.sideAt false j : ℝ) + 1 := by
  have hL := hv.2.1
  have hLj : 0 < s.L ^ j := pow_pos (by omega) _
  have hpower := top_power_le hL hv.2.2.2.2.2.2.2.1
  have htotal : a * rBeta s.n s.H * ((s.L ^ s.J : ℕ) : ℝ) ≤ s.R := by
    calc
      _ ≤ a * rBeta s.n s.H *
          Real.exp (logLength s.n s.β - logLength s.n s.H - s.D₀) :=
        mul_le_mul_of_nonneg_left hpower (by unfold rBeta; positivity)
      _ ≤ a * rBeta s.n s.β := by
        simp only [rBeta, mul_assoc, ← Real.exp_add]
        gcongr
        linarith [hv.2.2.2.2.2.2.1]
      _ ≤ _ := hR
  have hdiv : s.R < (s.sideAt false j + 1) * s.L ^ j :=
    (Nat.div_lt_iff_lt_mul hLj).1 (Nat.lt_succ_self (s.sideAt false j))
  have hdivReal : (s.R : ℝ) < ((s.sideAt false j : ℝ) + 1) * (s.L : ℝ) ^ j := by
    exact_mod_cast hdiv
  rw [show s.L ^ s.J = s.L ^ (s.J - j) * s.L ^ j by
    rw [← pow_add, Nat.sub_add_cancel hj]] at htotal
  push_cast at htotal
  rw [← mul_assoc] at htotal
  exact lt_of_mul_lt_mul_right (htotal.trans_lt hdivReal) (by positivity)

private theorem reference_side_ge {s : Schedule} (hv : s.Valid) {j : ℕ} (hj : j ≤ s.J) :
    4 * s.sideAt false j ≤ s.sideAt true j := by
  have hL := hv.2.1
  have hLJ : 0 < s.L ^ s.J := pow_pos (by omega) _
  have hdiv : s.R < (side s.L s.R s.J + 1) * s.L ^ s.J :=
    (Nat.div_lt_iff_lt_mul hLJ).1 (Nat.lt_succ_self (side s.L s.R s.J))
  rw [show s.L ^ s.J = s.L ^ (s.J - j) * s.L ^ j by
    rw [← pow_add, Nat.sub_add_cancel hj], ← mul_assoc] at hdiv
  have hjdiv := (Nat.div_lt_iff_lt_mul (pow_pos (show 0 < s.L by omega) j)).2 hdiv
  let t := 4 * (side s.L s.R s.J + 1)
  have hm := hv.2.2.2.1
  have hmod := Nat.mod_lt (t + s.mesh - 1) hm
  have hsplit := Nat.div_add_mod (t + s.mesh - 1) s.mesh
  have hround : t ≤ referenceTerminal s.mesh s.R s.J s.L := by
    change t ≤ s.mesh * ((t + s.mesh - 1) / s.mesh)
    omega
  change 4 * side s.L s.R j ≤ referenceTerminal s.mesh s.R s.J s.L * s.L ^ (s.J - j)
  calc
    _ ≤ 4 * ((side s.L s.R s.J + 1) * s.L ^ (s.J - j)) :=
      Nat.mul_le_mul_left 4 hjdiv.le
    _ = t * s.L ^ (s.J - j) := by rw [mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_right _ hround

private theorem eventual_side_power {n L : ℕ} (hn : 3 ≤ n) (hL : 2 ≤ L)
    {a K : ℝ} (ha : 0 < a) (hK : 1 ≤ K) (q : ℕ) :
    ∃ H₀ : ℝ, 1 ≤ H₀ ∧ ∀ H ≥ H₀, ∀ k : ℕ,
      K * (H + k) ^ q + 1 ≤ a * rBeta n H * (L : ℝ) ^ k := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hL' : (1 : ℝ) < L := by exact_mod_cast (show 1 < L by omega)
  have hL₀ : (0 : ℝ) < L := by linarith
  let δ := min (1 / ((n : ℝ) - 2)) (Real.log L)
  have hδ : 0 < δ := lt_min (one_div_pos.mpr (by linarith)) (Real.log_pos hL')
  have hev := (tendsto_exp_mul_div_rpow_atTop (q : ℝ) δ hδ).eventually_ge_atTop (2 * K / a)
  obtain ⟨T, hT⟩ := eventually_atTop.1 hev
  refine ⟨max 1 T, le_max_left _ _, fun H hH k => ?_⟩
  have hH₁ : 1 ≤ H := (le_max_left _ _).trans hH
  have ht₁ : 1 ≤ H + (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have htq : 1 ≤ (H + (k : ℝ)) ^ q := one_le_pow₀ ht₁
  have hlarge := hT (H + (k : ℝ)) (by linarith [le_max_right 1 T, Nat.cast_nonneg (α := ℝ) k])
  rw [Real.rpow_natCast] at hlarge
  have hlarge' := (le_div_iff₀ (by positivity : 0 < (H + (k : ℝ)) ^ q)).mp hlarge
  rw [div_mul_eq_mul_div] at hlarge'
  have hlarge'' := (div_le_iff₀ ha).mp hlarge'
  have hrateH : δ * H ≤ logLength n H := calc
    _ ≤ (1 / ((n : ℝ) - 2)) * H :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) (by linarith)
    _ = H / ((n : ℝ) - 2) := by ring
    _ ≤ _ := PointSusceptibilityTools.logLength_lower hn hH₁
  have hratek : δ * (k : ℝ) ≤ k * Real.log L := by
    rw [mul_comm (k : ℝ)]
    exact mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg k)
  calc
    _ ≤ 2 * K * (H + (k : ℝ)) ^ q := by
      linarith [one_le_mul_of_one_le_of_one_le hK htq]
    _ ≤ a * Real.exp (δ * (H + (k : ℝ))) := by simpa only [mul_comm a] using hlarge''
    _ ≤ a * rBeta n H * (L : ℝ) ^ k := by
      conv_rhs => rw [← Real.exp_log hL₀, ← Real.exp_nat_mul]
      simp only [rBeta, mul_assoc, ← Real.exp_add]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) ha.le

end SigmaModel.CompactBufferGeometry

namespace SigmaModel

open Compact CompactBufferGeometry

theorem CompactBufferGeometry.proof : CompactBufferGeometry.Stmt := by
  intro n L hn hL _ a C c B ha hC hc hB m p _
  let q := max p 1
  let K := 1 + B * (2 * C) ^ p + 4 * C / c
  have hBcoef : B * (2 * C) ^ p ≤ K := by
    dsimp [K]
    linarith [show 0 ≤ 4 * C / c by positivity]
  have hccoef : 4 * C / c ≤ K := by
    dsimp [K]
    linarith [show 0 ≤ B * (2 * C) ^ p by positivity]
  have hK : 1 ≤ K := by
    dsimp [K]
    linarith [show 0 ≤ B * (2 * C) ^ p by positivity, show 0 ≤ 4 * C / c by positivity]
  obtain ⟨H₀, hH₀, hscale⟩ := eventual_side_power hn hL ha hK q
  refine ⟨H₀, hH₀, fun s hsn hsL _ hH _ _ hR hv i hi b hb hbmax => ?_⟩
  let k := s.J - (i + 1)
  let t : ℝ := s.H + k
  have ht : 1 ≤ t := (hH₀.trans hH).trans (le_add_of_nonneg_right (Nat.cast_nonneg _))
  have hb' : b ≤ 2 * C * t := by
    have hsub : s.J - i = k + 1 := by dsimp [k]; omega
    rw [hsub, Nat.cast_add, Nat.cast_one, ← add_assoc] at hbmax
    change b ≤ C * (t + 1) at hbmax
    exact hbmax.trans (by nlinarith)
  have hbpos : 0 < b := by linarith
  have hlog := Real.log_le_sub_one_of_pos hbpos
  have hside : K * t ^ q ≤ (s.sideAt false (i + 1) : ℝ) := by
    rw [← hsn] at hR
    have hsc := hscale s.H hH k
    rw [← hsn, ← hsL] at hsc
    linarith [hsc.trans_lt (compact_side_lower ha hR hv (Nat.succ_le_of_lt hi))]
  have href : 4 * s.sideAt false (i + 1) ≤ s.sideAt true (i + 1) :=
    reference_side_ge hv (Nat.succ_le_of_lt hi)
  have hcompNat : s.sideAt false (i + 1) ≤ s.sideAt true (i + 1) := by omega
  have hcomp : (s.sideAt false (i + 1) : ℝ) ≤ s.sideAt true (i + 1) := by
    exact_mod_cast hcompNat
  have hpoly : B * (1 + Real.log b) ^ p ≤ K * t ^ q := calc
    _ ≤ B * (2 * C * t) ^ p := by
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by linarith [Real.log_nonneg hb]) (by linarith) p) hB.le
    _ = (B * (2 * C) ^ p) * t ^ p := by rw [mul_pow, mul_assoc]
    _ ≤ _ := mul_le_mul hBcoef (pow_le_pow_right₀ ht (le_max_left p 1))
      (by positivity) (by linarith [hK])
  have htq : t ≤ t ^ q := by
    simpa only [pow_one] using pow_le_pow_right₀ ht (le_max_right p 1)
  have hexp : 2 * Real.log b ≤ c * (s.sideAt true (i + 1) : ℝ) := calc
    _ ≤ 4 * C * t := by linarith
    _ = c * ((4 * C / c) * t) := by field_simp
    _ ≤ c * (K * t ^ q) := mul_le_mul_of_nonneg_left
      (mul_le_mul hccoef htq (by linarith) (by linarith [hK])) hc.le
    _ ≤ _ := mul_le_mul_of_nonneg_left (hside.trans hcomp) hc.le
  refine ⟨hpoly.trans hside, href, ?_⟩
  calc
    _ ≤ Real.exp (-(2 * Real.log b)) := Real.exp_le_exp.mpr (by linarith)
    _ = (b⁻¹) ^ 2 := by
      rw [show -(2 * Real.log b) = (↑(2 : ℕ) : ℝ) * (-Real.log b) by push_cast; ring,
        Real.exp_nat_mul, Real.exp_neg, Real.exp_log hbpos]

end SigmaModel

