module

public import SigmaModel.Proofs.Lift.FlatScore.Model
public import SigmaModel.Proofs.Lift.FlatScore.RotationPullback
import SigmaModel.Proofs.Lift.Chart.Scales

/-!
# Scaled jets of the folded smooth remainder

The six scaled Spin jets of L3259–L3260 and L3280–L3285 are pulled back to the
clipped parent chart in L3892–L3900.
-/

@[expose] public section

open Filter
open scoped RealInnerProductSpace

namespace SigmaModel.LiftFlatScore

open Bg

private theorem patch_card {σ : ℝ} (hσ : 1 ≤ σ) :
    (Fintype.card (spinActionPatch σ 0) : ℝ) ≤ 25 * σ ^ 12 := by
  let c := ⌈σ ^ 6⌉₊
  have hc : (c : ℝ) ≤ 2 * σ ^ 6 :=
    (Nat.ceil_lt_add_one (by positivity : 0 ≤ σ ^ 6)).le.trans
      (by linarith [one_le_pow₀ hσ (n := 6)])
  have hcard : Fintype.card (spinActionPatch σ 0) = (2 * c + 1) ^ 2 := by
    rw [Fintype.card_coe, spinActionPatch, spinWindow, Fintype.card_piFinset]
    change (∏ i : Fin 2, (Finset.Icc ((0 : Lattice) i - (c : ℤ)) ((0 : Lattice) i + c)).card) = _
    have he (i : Fin 2) :
        (Finset.Icc ((0 : Lattice) i - (c : ℤ)) ((0 : Lattice) i + c)).card = 2 * c + 1 := by
      rw [Int.card_Icc]
      simp only [Pi.zero_apply, zero_sub, zero_add]
      omega
    simp only [he, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hcard]
  push_cast
  have hh : 2 * (c : ℝ) + 1 ≤ 5 * σ ^ 6 := by
    linarith [one_le_pow₀ hσ (n := 6)]
  exact (pow_le_pow_left₀ (by positivity) hh 2).trans_eq (by ring)

theorem folded_remainder_jets {n L : ℕ} [NeZero L] (D : LiftStepData n L)
    (d : ℕ) {A J : ℝ} (hA : 1 ≤ A) (hJ : 1 ≤ J)
    (hs : 1 ≤ Real.log D.strength) (hb : 1 ≤ D.strength)
    {p : D.CommonCoords} (e : Sph n)
    (q : D.CommonCoords → Config (Fine D) n) (ξ : D.CommonCoords → Fine D → Amb n)
    (hq : ∀ x, JetAt 5 (fun u => (q u x : Amb n)) p A)
    (hξ : ∀ x, JetAt 5 (fun u => ξ u x) p A)
    (hform : ∀ᶠ u in nhds p, ∀ x, (q u x : Amb n) = e + scale D • ξ u x)
    (hR : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) D.remainder)
    (hword : ∀ q (w : LocWord (spinActionPatch (1 + Real.log D.strength) 0) n),
      w.IsUnit → w.length ≤ 5 →
        spinNoise D.strength ^ w.length * |Bg.rotWord w D.remainder (Bg.ambientConfig q)| ≤
          J * spinNoise D.strength ^ 6 * (1 + Real.log D.strength) ^ d) :
    let C := 1 + 25 * 2 ^ (12 : ℕ) * (Fintype.card (RotPlane n) : ℝ) * 2 ^ (10 : ℕ) * A ^ 2
    JetAt 5 (fun u => spinActionFold ((liftAux L D.strength).per 0)
      (spinActionTranslate D.remainder) (q u)) p
        (4 * (L : ℝ) ^ 2 * J * 2 ^ d * C ^ 5 *
          D.strength⁻¹ * Real.log D.strength ^ (740 + d)) := by
  classical
  intro C
  let g := spinNoise D.strength
  let s := Real.log D.strength
  let σ := 1 + s
  let S := spinActionPatch σ 0
  let R := radius D
  let P := (liftAux L D.strength).per 0
  have hR₁ : 1 ≤ R := one_le_pow₀ hs
  have hσ : 1 ≤ σ := by dsimp [σ, s]; linarith
  have hσ' : σ ≤ 2 * s := by dsimp [σ, s]; linarith
  have hg : 0 < g := inv_pos.mpr (Real.sqrt_pos.mpr (zero_lt_one.trans_le hb))
  have hg₂ : g ^ 2 = D.strength⁻¹ := by
    dsimp [g, spinNoise]
    rw [inv_pow, Real.sq_sqrt (zero_le_one.trans hb)]
  have hg₆ : g ^ 6 ≤ D.strength⁻¹ := by
    rw [show (6 : ℕ) = 2 * 3 from rfl, pow_mul, hg₂]
    rw [pow_succ]
    exact mul_le_of_le_one_left (by positivity)
      (pow_le_one₀ (inv_nonneg.mpr (zero_le_one.trans hb)) (inv_le_one_of_one_le₀ hb))
  have hlarge : 1 ≤ A * R := one_le_mul_of_one_le_of_one_le hA hR₁
  have hjets x k (hk : 1 ≤ k) (hk' : k ≤ 5) :
      ‖iteratedFDeriv ℝ k (fun u => (q u x : Amb n)) p‖ ≤ g * (A * R) := by
    have he : (fun u => (q u x : Amb n)) =ᶠ[nhds p]
        (fun u => (e : Amb n) + scale D • ξ u x) := hform.mono fun u hu => hu x
    rw [(he.iteratedFDeriv ℝ k).eq_of_nhds]
    have hcd : ContDiffAt ℝ 5 (scale D • (fun u => ξ u x)) p := ((hξ x).smul (scale D)).smooth
    have hk'' : (k : WithTop ℕ∞) ≤ 5 := by exact_mod_cast hk'
    change ‖iteratedFDeriv ℝ k ((fun _ : D.CommonCoords => (e : Amb n)) +
      scale D • (fun u => ξ u x)) p‖ ≤ _
    rw [iteratedFDeriv_add_apply contDiffAt_const (hcd.of_le hk''),
      iteratedFDeriv_const_of_ne (by omega), Pi.zero_apply, zero_add,
      iteratedFDeriv_const_smul_apply ((hξ x).smooth.of_le hk''), norm_smul]
    have hh : ‖scale D‖ = g * R := Real.norm_of_nonneg (by
      change 0 ≤ g * R
      positivity)
    rw [hh]
    calc
      _ ≤ (g * R) * A := mul_le_mul_of_nonneg_left ((hξ x).norm_le k hk')
        (mul_nonneg hg.le (zero_le_one.trans hR₁))
      _ = _ := by ring
  let Q := fun x u (i : S) => (q u (P.proj (P.lift x + i.1)) : Amb n)
  have htotal : (Fintype.card (S × RotPlane n) : ℝ) ≤
      25 * 2 ^ (12 : ℕ) * s ^ 12 * Fintype.card (RotPlane n) := by
    rw [Fintype.card_prod, Nat.cast_mul]
    refine mul_le_mul_of_nonneg_right ((patch_card hσ).trans ?_) (by positivity)
    calc
      _ ≤ 25 * (2 * s) ^ 12 := by gcongr
      _ = _ := by rw [mul_pow, mul_assoc]
  have hN : 1 + (Fintype.card (S × RotPlane n) : ℝ) * (2 ^ (5 : ℕ)) ^ 2 * (A * R) ^ 2 ≤
      C * s ^ 132 := by
    have hmul : (Fintype.card (S × RotPlane n) : ℝ) * (2 ^ (5 : ℕ)) ^ 2 * (A * R) ^ 2 ≤
        (25 * 2 ^ (12 : ℕ) * s ^ 12 * Fintype.card (RotPlane n)) *
          (2 ^ (5 : ℕ)) ^ 2 * (A * R) ^ 2 := by gcongr
    refine (add_le_add (show (1 : ℝ) ≤ 1 from le_rfl) hmul).trans ?_
    have hh : (25 * 2 ^ (12 : ℕ) * s ^ 12 * Fintype.card (RotPlane n)) *
        (2 ^ (5 : ℕ)) ^ 2 * (A * R) ^ 2 =
        (25 * 2 ^ (12 : ℕ) * Fintype.card (RotPlane n) * 2 ^ (10 : ℕ) * A ^ 2) * s ^ 132 := by
      dsimp [R, radius, s]
      ring_nf
    rw [hh]
    dsimp only [C]
    rw [add_mul, one_mul]
    gcongr
    exact one_le_pow₀ hs
  let bound := J * g ^ 6 * σ ^ d
  have hbound : 0 ≤ bound := by dsimp [bound]; positivity
  have hper x : JetAt 5 (D.remainder ∘ Q x) p
      (J * 2 ^ d * C ^ 5 * D.strength⁻¹ * s ^ (660 + d)) := by
    have hh := scaled_rotation_pullback (Q x) D.remainder 5 hlarge hg hbound
      (fun i => (hq _).mono (le_mul_of_one_le_right (zero_le_one.trans hA) hR₁))
      (fun i k hk hk' => hjets (P.proj (P.lift x + i.1)) k hk hk') hR
      (Eventually.of_forall fun u i => by simp [Q]) (fun w hw hlen => ?_)
    · refine hh.mono ((mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hN 5) hbound).trans ?_)
      dsimp only [bound]
      calc
        _ ≤ J * D.strength⁻¹ * (2 * s) ^ d * (C * s ^ 132) ^ 5 := by gcongr
        _ = _ := by rw [mul_pow, mul_pow, ← pow_mul, pow_add s 660]; ring
    · apply (le_div_iff₀ (pow_pos hg _)).mpr
      rw [mul_comm, Real.norm_eq_abs]
      exact hword (fun i => q p (P.proj (P.lift x + i.1))) w hw hlen
  refine (JetAt.sum Finset.univ fun x _ => hper x).mono ?_
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard : (Fintype.card (Fine D) : ℝ) ≤ 4 * (L : ℝ) ^ 2 * s ^ 80 := by
    simpa only [Fine, LiftChart.Coord, Fintype.card_prod, Fintype.card_fin, Nat.cast_one, mul_one]
      using LiftChartBounds.aux_card_le 1 L hs
  refine (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq ?_
  change _ = 4 * (L : ℝ) ^ 2 * J * 2 ^ d * C ^ 5 * D.strength⁻¹ * s ^ (740 + d)
  rw [pow_add s 740, pow_add s 660, show (740 : ℕ) = 80 + 660 from rfl, pow_add s 80]
  ring

end SigmaModel.LiftFlatScore
