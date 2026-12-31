module

public import SigmaModel.Proofs.Point.TailShorten.Component
public import SigmaModel.Proofs.Point.TailShorten.Bounds
public import SigmaModel.Proofs.Excess.Spectra.CountSpectra
public import SigmaModel.Proofs.Loc.RectanglePressure.Pressure

/-! # PointTailShorten (L7813–L7833)
Use the excited-state gap to remove powers from the two-insertion trace, and
the trace bound on the shorter rectangle to change its partition normalization. -/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace SigmaModel

namespace PointTailShorten

open Bg ExcessHilbertSchmidt PointAxial

private theorem signed_separation {R : ℕ} [NeZero R] (z : ZMod R) :
    z = (z.valMinAbs.natAbs : ZMod R) ∨ z = -(z.valMinAbs.natAbs : ZMod R) := by
  rcases Int.natAbs_eq z.valMinAbs with h | h
  · left
    calc
      z = (z.valMinAbs : ZMod R) := (ZMod.coe_valMinAbs _).symm
      _ = _ := by rw [h]; simp
  · right
    calc
      z = (z.valMinAbs : ZMod R) := (ZMod.coe_valMinAbs _).symm
      _ = _ := by rw [h]; simp

private theorem pair_difference {n R : ℕ} [NeZero R] (hn : 0 < n) (β : ℝ)
    (f : Sph n → ℝ) (hf : Continuous f) (x y : Site R R) :
    (∫ q, f (q x) * f (q y) ∂torusLaw β R R n) =
      ∫ q, f (q 0) * f (q (y - x)) ∂torusLaw β R R n := by
  have h := pair_translate hn β f hf (0 : Site R R) (y - x) x
  simpa only [add_zero, show x + (y - x) = y by abel] using h

private theorem pair_orient {n R : ℕ} [NeZero R] (hn : 0 < n) (β : ℝ)
    (x y : Site R R) (k : ℕ) (hk : k = (y.1 - x.1).valMinAbs.natAbs) :
    ∃ j : Fin R, ∀ (f : Sph n → ℝ), Continuous f →
      (∫ q, f (q x) * f (q y) ∂torusLaw β R R n) =
        ∫ q, f (q 0) * f (q ((k : ZMod R), (j.val : ZMod R))) ∂torusLaw β R R n := by
  rcases signed_separation (y.1 - x.1) with h | h
  · let j : Fin R := ⟨(y.2 - x.2).val, ZMod.val_lt _⟩
    refine ⟨j, fun f hf => ?_⟩
    rw [pair_difference hn β f hf x y]
    have he : y - x = ((k : ZMod R), (j.val : ZMod R)) := by
      apply Prod.ext
      · change y.1 - x.1 = (k : ZMod R)
        simpa only [hk] using h
      · exact (ZMod.natCast_zmod_val _).symm
    rw [he]
  · let j : Fin R := ⟨(x.2 - y.2).val, ZMod.val_lt _⟩
    refine ⟨j, fun f hf => ?_⟩
    rw [show (∫ q, f (q x) * f (q y) ∂torusLaw β R R n) =
      (∫ q, f (q y) * f (q x) ∂torusLaw β R R n) from by simp only [mul_comm]]
    rw [pair_difference hn β f hf y x]
    have he : x - y = ((k : ZMod R), (j.val : ZMod R)) := by
      apply Prod.ext
      · change x.1 - y.1 = (k : ZMod R)
        rw [← neg_sub, h, neg_neg, hk]
      · exact (ZMod.natCast_zmod_val _).symm
    rw [he]

private theorem siteDist_bound {R : ℕ} [NeZero R] (x y : Site R R) (k : ℕ)
    (hk : k = (y.1 - x.1).valMinAbs.natAbs)
    (hxy : (y.2 - x.2).valMinAbs.natAbs ≤ k) :
    siteDist x y ≤ 2 * k := by
  unfold siteDist
  rw [← ZMod.natAbs_valMinAbs_neg (x.1 - y.1),
    ← ZMod.natAbs_valMinAbs_neg (x.2 - y.2), neg_sub, neg_sub, ← hk]
  omega

private theorem siteDist_zero_eq {R : ℕ} [NeZero R] {x y : Site R R}
    (h : siteDist x y = 0) : x = y := by
  unfold siteDist at h
  have h1 : (x.1 - y.1).valMinAbs = 0 := Int.natAbs_eq_zero.mp (by omega)
  have h2 : (x.2 - y.2).valMinAbs = 0 := Int.natAbs_eq_zero.mp (by omega)
  apply Prod.ext
  · apply sub_eq_zero.mp
    rw [← ZMod.coe_valMinAbs (x.1 - y.1), h1, Int.cast_zero]
  · apply sub_eq_zero.mp
    rw [← ZMod.coe_valMinAbs (x.2 - y.2), h2, Int.cast_zero]

end PointTailShorten

open PointTailShorten ExcessHilbertSchmidt PointAxial in
theorem PointTailShorten.proof_of (hSpectrum : PointTailSpectrum.Stmt) :
    PointTailShorten.Stmt := by
  classical
  intro n hn a ha l hl
  obtain ⟨c, C, R₀, β₀, hc, hC, hR₀, hβ₀, hspec⟩ := hSpectrum n hn a ha
  let J := Real.exp (c + c * R₀ / 8)
  let C' := max 1 C
  have hJ : 1 ≤ J := by
    dsimp [J]
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by positivity)
  have hC' : 1 ≤ C' := le_max_left _ _
  refine ⟨c / 8, C' * J, max 1 β₀, by positivity, by positivity, by positivity, ?_⟩
  intro β hβ R _ hR haR x y
  dsimp only
  intro hxy
  let k := (y.1 - x.1).valMinAbs.natAbs
  let m := k / 4
  let t := R - 2 * m
  change (y.2 - x.2).valMinAbs.natAbs ≤ k at hxy
  change ∃ h : NeZero t, 3 ≤ t ∧ 3 * R ≤ 4 * t ∧ 2 * (k-m) ≤ t ∧
    letI := h
    corrHarmonic (torusLaw β R R n) l 0 x y ≤
      C' * J * Real.exp (-((c / 8) * siteDist x y / rBeta n β)) *
        corrHarmonic (torusLaw β t R n) l 0 0 ((↑(k-m) : ZMod t), 0)
  have hk : 2 * k ≤ R := by
    have h := ZMod.natAbs_valMinAbs_le (y.1 - x.1)
    dsimp [k]
    omega
  have hd := siteDist_bound x y k rfl hxy
  obtain ⟨ht, htR, hhalf⟩ := shortened_side_arithmetic R k hR hk
  change 3 ≤ t at ht
  let h : NeZero t := ⟨by omega⟩
  refine ⟨h, ht, htR, hhalf, ?_⟩
  have : IsProbabilityMeasure (torusLaw β R R n) :=
    isProbabilityMeasure_torusLaw (by omega) β R R
  have : IsProbabilityMeasure (torusLaw β t R n) :=
    isProbabilityMeasure_torusLaw (by omega) β t R
  by_cases hk0 : k = 0
  · have hd0 : siteDist x y = 0 := by omega
    have hxy' := siteDist_zero_eq hd0
    have hv : k - m = 0 := by omega
    rw [← hxy', corrHarmonic_zero_self (by omega : 2 ≤ n), hv, Nat.cast_zero,
      show ((0 : ZMod t), (0 : ZMod R)) = 0 from rfl,
      corrHarmonic_zero_self (by omega : 2 ≤ n)]
    have hdxx : siteDist x x = 0 := by simpa only [← hxy'] using hd0
    rw [hdxx, Nat.cast_zero, mul_zero, zero_div, neg_zero, Real.exp_zero, mul_one, mul_one]
    exact one_le_mul_of_one_le_of_one_le hC' hJ
  have hβ1 : 1 ≤ β := (le_max_left _ _).trans hβ
  have hβp : 0 < β := by linarith
  have hr := weak_length_ge_one hn hβ1
  obtain ⟨p, hp⟩ := LocPressureExists.proof n hn β hβp
  obtain ⟨D⟩ := CountSpectra.proof n hn
  let S := D β hβp R hR
  obtain ⟨hgap, htrace⟩ := hspec β p hβp ((le_max_right _ _).trans hβ) hp R hR haR D
  have ht_le : t ≤ R := Nat.sub_le ..
  have htrace' : 1 + S.excited (t : ℝ) ≤ C' :=
    (htrace t ht htR ht_le).trans (le_max_right _ _)
  have hside : t + 2 * m = R := by dsimp [t,m]; omega
  have hratio := partition_ratio hn hβp hR S t R m ht hR hside C' (by positivity) htrace'
  let B := J * Real.exp (-((c / 8) * siteDist x y / rBeta n β))
  have hB : 0 ≤ B := by positivity
  have hcap (i j : S.Index) (hij : i ≠ S.top ∨ j ≠ S.top) :
      S.eigenvalue i ^ m * S.eigenvalue j ^ m ≤ ‖S.operator‖ ^ (2 * m) * B := by
    apply eigenvalue_removed_bound
    exact removed_weight_bound S hr hc hR₀ (siteDist x y) k hd hk hgap i j hij
  obtain ⟨j, hj⟩ := pair_orient (by omega : 0 < n) β x y k rfl
  unfold corrHarmonic
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  simp only [harmonic_inner_zero]
  let f (q : Sph n) : ℝ := harmonic l (q : Amb n) i
  have hf : Continuous f :=
    (PiLp.continuous_apply 2 _ i).comp (harmonic_sphere (by omega : 2 ≤ n)).1
  rw [hj f hf]
  have hcomp := component_shorten hn hβp hR ht hR S l hl i k m (by omega)
    (by dsimp [m]; omega) hk rfl j B C' hB hcap hratio
  exact hcomp.trans_eq (by dsimp [B]; ring)

end SigmaModel
