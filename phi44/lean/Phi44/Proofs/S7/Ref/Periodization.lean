module

public import Phi44.Statements.Foundations.Fnd.Fourier
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Periodization of the contour estimate

Paper lines 660–663 and 671. A coefficient bound at rate `ϱ / s` on
the integer lattice retains a rate proportional to `ϱ / s` after
periodization on every torus of side at least `s`.
-/

open scoped Topology
open Complex

namespace Phi44.Proofs

private theorem ref_exp_int_summable {r : ℝ} (hr : 0 < r) :
    Summable fun k : ℤ => Real.exp (-r * |(k : ℝ)|) := by
  have he : Real.exp (-r) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hr)
  have hn := summable_geometric_of_lt_one (Real.exp_pos _).le he
  rw [summable_int_iff_summable_nat_and_neg]
  constructor
  · refine hn.congr fun k => ?_
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _), ← Real.exp_nat_mul, mul_comm]
  · refine hn.congr fun k => ?_
    rw [Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_nonneg (Nat.cast_nonneg _),
      ← Real.exp_nat_mul, mul_comm]

private theorem ref_exp_pi_summable {r : ℝ} (hr : 0 < r) (d : ℕ) :
    Summable fun z : Fin d → ℤ => Real.exp (-r * ∑ k, |(z k : ℝ)|) := by
  induction d with
  | zero => exact Summable.of_finite
  | succ d ih =>
    let e : (ℤ × (Fin d → ℤ)) ≃ (Fin (d + 1) → ℤ) := Fin.consEquiv (fun _ => ℤ)
    have h := (ref_exp_int_summable hr).mul_of_nonneg ih
      (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)
    refine e.summable_iff.mp (h.congr ?_)
    intro z
    have he (k : Fin (d + 1)) : e z k = Fin.cons (α := fun _ : Fin (d + 1) => ℤ) z.1 z.2 k := rfl
    simp only [Function.comp_apply, he, Fin.sum_univ_succ, Fin.cons_zero,
      Fin.cons_succ, mul_add, Real.exp_add]

/-- An exponential in the four-dimensional graph norm is summable. -/
public theorem l1Site_exp_summable {r : ℝ} (hr : 0 < r) :
    Summable (fun z : Site => Real.exp (-r * l1Site z)) :=
  ref_exp_pi_summable hr 4

/-- Any integer lift of a displacement bounds its circular distance. -/
public theorem cdist_intCast_le {N : ℕ} [NeZero N] {x y : ZMod N}
    (z : ℤ) (hz : (z : ZMod N) = x - y) : (cdist x y : ℝ) ≤ |(z : ℝ)| := by
  have hn : ∀ (k : ℕ), ((k : ZMod N).val : ℝ) ≤ (k : ℝ) := fun k => by
    exact_mod_cast (show (k : ZMod N).val ≤ k by rw [ZMod.val_natCast]; exact Nat.mod_le _ _)
  cases z with
  | ofNat k =>
    change (((k : ℕ) : ℤ) : ZMod N) = x - y at hz
    change (cdist x y : ℝ) ≤ |(((k : ℕ) : ℤ) : ℝ)|
    rw [Int.cast_natCast] at hz ⊢
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact (Nat.cast_le.mpr (min_le_left _ _)).trans (hz ▸ hn k)
  | negSucc k =>
    have h : ((k + 1 : ℕ) : ZMod N) = y - x := by
      have hh : -((Int.negSucc k : ℤ) : ZMod N) = -(x - y) := congrArg Neg.neg hz
      rwa [← Int.cast_neg, Int.neg_negSucc, Int.cast_natCast, neg_sub] at hh
    have hz' : ((Int.negSucc k : ℤ) : ℝ) = -((k + 1 : ℕ) : ℝ) := by
      push_cast
      rfl
    rw [hz', abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
    exact (Nat.cast_le.mpr (min_le_right _ _)).trans (h ▸ hn (k + 1))

private theorem torusDist_period_le {N : ℕ} [NeZero N] (x y : TorusSite N) (v : Site) :
    torusDist x y ≤ l1Site (liftSite x - liftSite y + (N : ℤ) • v) := by
  let z := liftSite x - liftSite y + (N : ℤ) • v
  have h (k : Fin 4) : (cdist (x k) (y k) : ℝ) ≤ |(z k : ℝ)| := by
    apply cdist_intCast_le
    simp [z, liftSite]
  apply (Real.sqrt_le_iff).mpr ⟨Finset.sum_nonneg fun _ _ => abs_nonneg _, ?_⟩
  exact (Finset.sum_le_sum fun k _ => pow_le_pow_left₀ (Nat.cast_nonneg _) (h k) 2).trans
    (Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => abs_nonneg _)

private theorem period_l1_lower {N : ℕ} [NeZero N] (x y : TorusSite N)
    (v : Site) {s : ℝ} (hs : 0 < s) (hsN : s ≤ N) :
    l1Site v - 4 ≤ l1Site (liftSite x - liftSite y + (N : ℤ) • v) / s := by
  rw [sub_le_iff_le_add, l1Site, l1Site, Finset.sum_div]
  have hfour : (4 : ℝ) = ∑ _ : Fin 4, (1 : ℝ) := by norm_num
  rw [hfour, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro k _
  have hx : ((x k).val : ℝ) ≤ N := Nat.cast_le.mpr (ZMod.val_lt (x k)).le
  have hy : ((y k).val : ℝ) ≤ N := Nat.cast_le.mpr (ZMod.val_lt (y k)).le
  have hxy : |((x k).val : ℝ) - (y k).val| ≤ N := abs_le.mpr
    ⟨by linarith only [hy, Nat.cast_nonneg (α := ℝ) (x k).val],
      by linarith only [hx, Nat.cast_nonneg (α := ℝ) (y k).val]⟩
  simp only [liftSite, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Int.cast_sub, Int.cast_add, Int.cast_natCast, Int.cast_mul]
  let a := ((x k).val : ℝ) - (y k).val + N * (v k : ℝ)
  have hlower : (N : ℝ) * (|(v k : ℝ)| - 1) ≤ |a| := by
    have h := abs_sub_abs_le_abs_sub ((N : ℝ) * (v k : ℝ))
      (-(((x k).val : ℝ) - (y k).val))
    rw [abs_neg, sub_neg_eq_add, add_comm, abs_mul, abs_of_nonneg (Nat.cast_nonneg N)] at h
    linarith only [h, hxy]
  change |(v k : ℝ)| ≤ |a| / s + 1
  by_cases hu : |(v k : ℝ)| ≤ 1
  · linarith only [hu, div_nonneg (abs_nonneg a) hs.le]
  · have hh := mul_le_mul_of_nonneg_right hsN (sub_nonneg.mpr (le_of_not_ge hu))
    have hgoal : |(v k : ℝ)| - 1 ≤ |a| / s :=
      (le_div_iff₀ hs).mpr (by simpa only [mul_comm s] using hh.trans hlower)
    linarith only [hgoal]

private theorem wavePhase_difference {N : ℕ} [NeZero N] (j x y : TorusSite N) :
    momentumDot (torusMomentum j) (liftSite x - liftSite y) =
      wavePhase j x - wavePhase j y := by
  simp only [momentumDot, torusMomentum, liftSite, Pi.sub_apply, Int.cast_sub,
    Int.cast_natCast, wavePhase, Nat.cast_mul, Finset.mul_sum,
    Finset.sum_div, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- Uniform periodization on the torus of the shifted-contour estimate
with a strip width of order `1 / s` and an averaged bound `B`. -/
public theorem torus_symbol_decay_of (hpoisson : TorusPoissonSummation.Stmt)
    (hcontour : ContourShift.periodic.Stmt) {r : ℝ} (hr : 0 < r) :
    ∃ K > (0 : ℝ), ∀ (N : ℕ) [NeZero N] (s : ℝ), 0 < s → s ≤ N →
      ∀ (H : (Fin 4 → ℂ) → ℂ) (B : ℝ), 0 ≤ B →
        DifferentiableOn ℂ H (complexStrip (2 * (r / s))) →
        (∀ q ∈ complexStrip (2 * (r / s)), ∀ k,
          H (Function.update q k (q k + 2 * Real.pi)) = H q) →
        (∀ q' : Fin 4 → ℝ, (∀ k, |q' k| ≤ r / s) →
          (2 * Real.pi)⁻¹ ^ 4 * ∫ q in brillouinZone, ‖H (shiftedMomentum q q')‖ ≤ B) →
        ∀ x y : TorusSite N,
          ‖((N : ℂ) ^ 4)⁻¹ * ∑ j : TorusSite N,
            H (fun k => (torusMomentum j k : ℂ)) * exp (wavePhase j x * I) *
              exp (-(wavePhase j y * I))‖ ≤ K * B *
                Real.exp (-(r / (2 * s)) * torusDist x y) := by
  let G (v : Site) := Real.exp (-(r / 2) * l1Site v)
  have hG : Summable G := ref_exp_pi_summable (half_pos hr) 4
  let K := Real.exp (2 * r) * ∑' v, G v
  have hK : 0 < K := mul_pos (Real.exp_pos _) (hG.tsum_pos (fun _ => (Real.exp_pos _).le) 0
    (Real.exp_pos _))
  refine ⟨K, hK, ?_⟩
  intro N _ s hs hsN H B hB hH hper havg x y
  let Hreal (q : Fin 4 → ℝ) := H fun k => (q k : ℂ)
  have hreal_mem (q : Fin 4 → ℝ) : (fun k => (q k : ℂ)) ∈ complexStrip (2 * (r / s)) := by
    intro k
    simp only [ofReal_im, abs_zero]
    positivity
  have hcont : Continuous Hreal :=
    hH.continuousOn.comp_continuous (continuous_pi fun k => continuous_ofReal.comp (continuous_apply k))
      hreal_mem
  have hperiod (q : Fin 4 → ℝ) (k : Fin 4) :
      Hreal (Function.update q k (q k + 2 * Real.pi)) = Hreal q := by
    have h := hper (fun i => (q i : ℂ)) (hreal_mem q) k
    have he : (fun i => (Function.update q k (q k + 2 * Real.pi) i : ℂ)) =
        Function.update (fun i => (q i : ℂ)) k ((q k : ℂ) + 2 * Real.pi) := by
      funext i
      by_cases hi : i = k
      · subst i; simp
      · simp [Function.update_of_ne hi]
    simpa only [Hreal, he] using h
  have hcoeff := (hcontour (r / s) H (div_pos hr hs) hH hper).2 B havg
  have hsummable : Summable (fun z : Site => ‖fourierCoeff4 Hreal z‖) := by
    apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun z => (hcoeff z).trans_eq (mul_comm _ _))
    simpa only [l1Site, neg_mul] using (ref_exp_pi_summable (div_pos hr hs) 4).mul_left B
  let z := liftSite x - liftSite y
  have hsample :
      ((N : ℂ) ^ 4)⁻¹ * ∑ j : TorusSite N, Hreal (torusMomentum j) * exp (wavePhase j x * I) *
          exp (-(wavePhase j y * I)) =
        ∑' v : Site, fourierCoeff4 Hreal (z + (N : ℤ) • v) := by
    rw [← hpoisson Hreal hcont hperiod hsummable N z]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_assoc, ← Complex.exp_add, show momentumDot (torusMomentum j) z =
      wavePhase j x - wavePhase j y from wavePhase_difference j x y]
    push_cast
    ring_nf
  change ‖((N : ℂ) ^ 4)⁻¹ * ∑ j : TorusSite N, Hreal (torusMomentum j) *
    exp (wavePhase j x * I) * exp (-(wavePhase j y * I))‖ ≤ _
  rw [hsample]
  let C := B * Real.exp (2 * r) * Real.exp (-(r / (2 * s)) * torusDist x y)
  have hterm (v : Site) : ‖fourierCoeff4 Hreal (z + (N : ℤ) • v)‖ ≤ C * G v := by
    have hdist := (div_le_div_iff_of_pos_right hs).mpr (torusDist_period_le x y v)
    have hper := period_l1_lower x y v hs hsN
    have hη : -(r / s * l1Site (z + (N : ℤ) • v)) ≤
        2 * r + -(r / (2 * s)) * torusDist x y + -(r / 2) * l1Site v := by
      rw [show -(r / s * l1Site (z + (N : ℤ) • v)) = -r *
        (l1Site (z + (N : ℤ) • v) / s) by ring,
        show -(r / (2 * s)) * torusDist x y = -(r / 2) * (torusDist x y / s) by ring]
      nlinarith only [mul_le_mul_of_nonneg_left hdist (half_pos hr).le,
        mul_le_mul_of_nonneg_left hper (half_pos hr).le]
    calc
      _ ≤ Real.exp (-(r / s * l1Site (z + (N : ℤ) • v))) * B := hcoeff _
      _ ≤ Real.exp (2 * r + -(r / (2 * s)) * torusDist x y + -(r / 2) * l1Site v) * B :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hη) hB
      _ = C * G v := by
        simp only [Real.exp_add, C, G]
        ring
  have hsum := hG.mul_left C
  have hnorm := hsum.of_nonneg_of_le (fun _ => norm_nonneg _) hterm
  exact (norm_tsum_le_tsum_norm hnorm).trans
    ((hnorm.tsum_le_tsum hterm hsum).trans_eq (by rw [tsum_mul_left]; dsimp only [C, K]; ring))

end Phi44.Proofs
