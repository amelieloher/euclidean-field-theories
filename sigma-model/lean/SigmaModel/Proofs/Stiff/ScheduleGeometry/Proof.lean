module

public import SigmaModel.Statements.Stiff.ClockSupply
import SigmaModel.Proofs.Compact.GridFacts.Schedule
import SigmaModel.Proofs.Stiff.ScheduleGeometry.Growth

/-! `ScheduleGeometry.Stmt`: the geometry of all levels of a schedule, P2:L2976–2980.
Validity and legality of the grids come from `CompactScheduleLegal`. The sides at level `i` are
at least `a r_H L^(J-i) - 1`, which beats every power of `1 + log b` for the strengths
`b ≤ C' (H + J - i + 1)`. The thresholds are chosen as `H₀`, then `β₀` after `H`. -/

public section

namespace SigmaModel

open Compact Stiff

namespace ScheduleGeometry

/-- The sides of the actual grids are at least `a r_H L^(J-i)`, up to one. -/
private theorem lt_side_add_one {s : Schedule} (hv : s.Valid) {a : ℝ} (ha : 0 ≤ a)
    (hR : a * rBeta s.n s.β ≤ s.R) {i : ℕ} (hi : i ≤ s.J) :
    a * rBeta s.n s.H * (s.L : ℝ) ^ (s.J - i) < (s.sideAt false i : ℝ) + 1 := by
  obtain ⟨-, hL, -, -, -, -, hD, hx, -⟩ := hv
  have hL₁ : (1 : ℝ) < s.L := by exact_mod_cast (show 1 < s.L by omega)
  have hlog := Real.log_pos hL₁
  have hpow : (s.L : ℝ) ^ s.J ≤
      Real.exp (logLength s.n s.β - logLength s.n s.H - s.D₀) := by
    have hfloor := (le_div_iff₀ hlog).mp (Nat.floor_le (div_nonneg hx hlog.le))
    change (s.J : ℝ) * Real.log s.L ≤ _ at hfloor
    rw [← Real.exp_log (show (0 : ℝ) < s.L by linarith), ← Real.exp_nat_mul]
    exact Real.exp_le_exp.mpr hfloor
  have htotal : a * rBeta s.n s.H * (s.L : ℝ) ^ s.J ≤ s.R := by
    calc
      _ ≤ a * rBeta s.n s.H *
          Real.exp (logLength s.n s.β - logLength s.n s.H - s.D₀) :=
        mul_le_mul_of_nonneg_left hpow (by unfold rBeta; positivity)
      _ ≤ a * rBeta s.n s.β := by
        simp only [rBeta, mul_assoc, ← Real.exp_add]
        gcongr
        linarith
      _ ≤ _ := hR
  have hdiv : s.R < (s.sideAt false i + 1) * s.L ^ i :=
    (Nat.div_lt_iff_lt_mul (pow_pos (by omega) _)).1 (Nat.lt_succ_self (s.sideAt false i))
  have hdivReal : (s.R : ℝ) < ((s.sideAt false i : ℝ) + 1) * (s.L : ℝ) ^ i := by
    exact_mod_cast hdiv
  rw [show (s.L : ℝ) ^ s.J = (s.L : ℝ) ^ (s.J - i) * (s.L : ℝ) ^ i by
    rw [← pow_add, Nat.sub_add_cancel hi], ← mul_assoc] at htotal
  exact lt_of_mul_lt_mul_right (htotal.trans_lt hdivReal) (by positivity)

/-- The reference sides are at least four times the actual ones. -/
private theorem four_mul_side_le {s : Schedule} (hv : s.Valid) {i : ℕ} (hi : i ≤ s.J) :
    4 * s.sideAt false i ≤ s.sideAt true i := by
  obtain ⟨-, hL, -, hm, -⟩ := hv
  have hdiv : s.R < (side s.L s.R s.J + 1) * s.L ^ s.J :=
    (Nat.div_lt_iff_lt_mul (pow_pos (by omega) _)).1 (Nat.lt_succ_self (side s.L s.R s.J))
  rw [show s.L ^ s.J = s.L ^ (s.J - i) * s.L ^ i by
    rw [← pow_add, Nat.sub_add_cancel hi], ← mul_assoc] at hdiv
  have hidiv := (Nat.div_lt_iff_lt_mul (pow_pos (show 0 < s.L by omega) i)).2 hdiv
  have hround : 4 * (side s.L s.R s.J + 1) ≤ referenceTerminal s.mesh s.R s.J s.L := by
    have hmod := Nat.mod_lt (4 * (side s.L s.R s.J + 1) + s.mesh - 1) hm
    have hsplit := Nat.div_add_mod (4 * (side s.L s.R s.J + 1) + s.mesh - 1) s.mesh
    unfold referenceTerminal
    omega
  change 4 * side s.L s.R i ≤ referenceTerminal s.mesh s.R s.J s.L * s.L ^ (s.J - i)
  calc
    _ ≤ 4 * ((side s.L s.R s.J + 1) * s.L ^ (s.J - i)) := Nat.mul_le_mul_left 4 hidiv.le
    _ = 4 * (side s.L s.R s.J + 1) * s.L ^ (s.J - i) := by rw [mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_right _ hround

private theorem mesh_dvd_reference (s : Schedule) (i : ℕ) : s.mesh ∣ s.sideAt true i :=
  Dvd.dvd.mul_right (dvd_mul_right _ _) _

private theorem reference_remainder {s : Schedule} (hv : s.Valid) (i : Fin s.J) :
    (s.grid hv true i).remainder = 0 := by
  have hi : (i : ℕ) < s.J := i.isLt
  change referenceSide s.L (referenceTerminal s.mesh s.R s.J s.L) s.J i -
    s.L * referenceSide s.L (referenceTerminal s.mesh s.R s.J s.L) s.J (i + 1) = 0
  unfold referenceSide
  rw [show s.J - (i : ℕ) = s.J - (i + 1) + 1 by omega, pow_succ,
    Nat.sub_eq_zero_of_le (le_of_eq (by ring))]

/-- The bounds of the sides from one lower bound of the actual side. -/
private theorem side_bounds {B c C' t b S S' : ℝ} {m q : ℕ} (hB : 0 ≤ B) (hc : 0 < c)
    (hC : 0 ≤ C') (hmq : m ≤ q) (h1q : 1 ≤ q) (ht : 1 ≤ t) (hb : 1 ≤ b) (hbt : b ≤ C' * t)
    (hS : (B * (1 + C') ^ m + 2 * C' / c) * t ^ q ≤ S) (hSS : S ≤ S') :
    B * (1 + Real.log b) ^ m ≤ S ∧ Real.exp (-c * S') ≤ b⁻¹ ^ 2 := by
  have hbpos : 0 < b := by linarith
  have hlog : Real.log b ≤ C' * t := (Real.log_le_self hbpos.le).trans hbt
  have hlog₀ := Real.log_nonneg hb
  have htq : t ≤ t ^ q := le_self_pow₀ ht (by omega)
  have hK₁ : 0 ≤ B * (1 + C') ^ m * t ^ q := by positivity
  have hK₂ : 0 ≤ 2 * C' / c * t ^ q := by positivity
  rw [add_mul] at hS
  constructor
  · calc
      _ ≤ B * ((1 + C') * t) ^ m :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) m) hB
      _ = B * (1 + C') ^ m * t ^ m := by rw [mul_pow, mul_assoc]
      _ ≤ B * (1 + C') ^ m * t ^ q :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht hmq) (by positivity)
      _ ≤ S := by linarith
  · have hexp : 2 * Real.log b ≤ c * S' := calc
      _ ≤ 2 * C' * t ^ q := by
        have := mul_le_mul_of_nonneg_left htq hC
        linarith
      _ = c * (2 * C' / c * t ^ q) := by field_simp
      _ ≤ c * S' := mul_le_mul_of_nonneg_left (by linarith) hc.le
    calc
      _ ≤ Real.exp (-(2 * Real.log b)) := Real.exp_le_exp.mpr (by linarith)
      _ = b⁻¹ ^ 2 := by
        rw [show -(2 * Real.log b) = ((2 : ℕ) : ℝ) * (-Real.log b) by push_cast; ring,
          Real.exp_nat_mul, Real.exp_neg, Real.exp_log hbpos]

end ScheduleGeometry

open ScheduleGeometry in
theorem ScheduleGeometry.proof : ScheduleGeometry.Stmt := by
  intro n L mesh hn hL hdy hm a D₀ B c C' ha hD hB hc hC m
  let q := max m 1
  let K := (B * (1 + C') ^ m + 2 * C' / c) * 2 ^ q
  obtain ⟨H₁, hH₁, hlegal⟩ := CompactScheduleLegal.proof n L hn hL hdy a D₀ mesh 0 ha hD hm
  obtain ⟨H₂, -, hsides⟩ := exists_pow_le_rBeta_mul_pow hn hL ha K q
  obtain ⟨H₃, -, hstart⟩ := exists_pow_le_rBeta_mul_pow hn hL ha B q
  refine ⟨max H₁ H₂, hH₁.trans (le_max_left _ _), fun H hH => ?_⟩
  obtain ⟨β₁, hβ₁, hsched⟩ := hlegal H ((le_max_left _ _).trans hH)
  refine ⟨max β₁ H₃, hβ₁.trans (le_max_left _ _), fun β hβ R hR => ?_⟩
  obtain ⟨hs, -, hgrid⟩ := hsched β ((le_max_left _ _).trans hβ) R hR
  have hH1 : 1 ≤ H := hH₁.trans ((le_max_left _ _).trans hH)
  have hβ1 : 1 ≤ β := hH1.trans (hβ₁.trans ((le_max_left _ _).trans hβ))
  refine ⟨hs, hgrid, reference_remainder hs, fun i hi => ?_, ?_, fun i hi b hb hbC => ?_⟩
  · exact ⟨four_mul_side_le hs hi, mesh_dvd_reference _ i⟩
  · -- level zero: the side is `R ≥ a r_β`
    have h0 := hstart β ((le_max_right _ _).trans hβ) 0
    simp only [Nat.cast_zero, add_zero, pow_zero, mul_one] at h0
    have hside : (⟨n, L, H, β, D₀, R, mesh⟩ : Schedule).sideAt false 0 = R := by
      simp [Schedule.sideAt, side]
    rw [hside]
    have hlog : 1 + Real.log β ≤ β := by
      linarith [Real.log_le_sub_one_of_pos (show 0 < β by linarith)]
    have hlog₀ := Real.log_nonneg hβ1
    calc
      _ ≤ B * β ^ q := mul_le_mul_of_nonneg_left
        ((pow_le_pow_left₀ (by linarith) hlog m).trans
          (pow_le_pow_right₀ hβ1 (le_max_left m 1))) hB.le
      _ ≤ _ := by linarith
  · set s : Schedule := ⟨n, L, H, β, D₀, R, mesh⟩ with hsdef
    set k := s.J - i with hk
    have hk₀ : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have h1 := hsides H ((le_max_right _ _).trans hH) k
    have h2 : a * rBeta n H * (L : ℝ) ^ k < (s.sideAt false i : ℝ) + 1 :=
      lt_side_add_one hs ha.le hR hi
    have hS : (B * (1 + C') ^ m + 2 * C' / c) * (H + k + 1) ^ q ≤ (s.sideAt false i : ℝ) := by
      have h3 : (H + k + 1) ^ q ≤ 2 ^ q * (H + k) ^ q := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (by linarith) (by linarith) q
      have h4 := mul_le_mul_of_nonneg_left h3
        (show 0 ≤ B * (1 + C') ^ m + 2 * C' / c by positivity)
      rw [← mul_assoc] at h4
      change _ ≤ K * (H + k) ^ q at h4
      linarith
    have h4 : s.sideAt false i ≤ s.sideAt true i := by
      have := four_mul_side_le hs hi
      omega
    exact side_bounds hB.le hc hC.le (le_max_left m 1) (le_max_right m 1)
      (show 1 ≤ H + k + 1 by linarith) hb hbC hS (by exact_mod_cast h4)

end SigmaModel
