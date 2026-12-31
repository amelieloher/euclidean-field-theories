module

public import SigmaModel.Proofs.Loc.Far.PlaneDistances
import SigmaModel.Proofs.Loc.SiteSums.KineticGeometry
import SigmaModel.Proofs.Loc.SiteSums.RootOscillation
import SigmaModel.Proofs.Loc.SiteSums.PlaneGeometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Exponentially localized dependence of each masked kinetic square (L2890, L3012–L3015). -/

public section

namespace SigmaModel.LocFar

open Classical

variable {G : Type} [AddCommGroup G] {n : ℕ}

private theorem planeChord_le (q : Config (Site 0 0) n) (e : Bond 0) : ‖bondDiff q e‖ ≤ 2 := by
  exact (norm_sub_le _ _).trans_eq (by norm_num)

private theorem diffUpdate {T : Periods G} {q : Config G n} {x : G} {v : Sph n} {f : Bond 0}
    (h₁ : T.proj (toLattice f.1) ≠ x) (h₂ : T.proj (toLattice f.tip) ≠ x) :
    bondDiff (T.extend (Function.update q x v)) f = bondDiff (T.extend q) f := by
  simp [bondDiff, Periods.extend, Function.update_of_ne h₁, Function.update_of_ne h₂]

private theorem baseLeOffset (a y : Site 0 0) : siteDist (a + y) a = siteDist y 0 := by
  simp [siteDist, add_sub_cancel_left]

private theorem liftBase (T : Periods G) (e : EdgeOf G) :
    T.proj (toLattice (T.liftBond e).1) = e.1 := by
  rw [show (T.liftBond e).1 = toPlane (T.lift e.1) from rfl, latticeOnPlane, T.proj_lift]

private theorem rowEstimate (T : Periods G) (S : StepGeometry) (i : ℕ) (e : EdgeOf G)
    {C : ℝ} (hR : 0 < S.rStar)
    (hrow : ∀ Y : Finset (Site 0 0),
      ∑ y ∈ Y, ∑ ν, |S.edge i y e.2 ν| * Real.exp (2 / S.rStar * siteDist y 0) ≤ C)
    (q : Config G n) (x : G) (v : Sph n) :
    let f := fun p : Config G n => S.apply i (bondDiff (T.extend p)) (T.liftBond e)
    ‖f q‖ ≤ 2 * C ∧
    ‖f (Function.update q x v) - f q‖ ≤
      4 * C * Real.exp (2 / S.rStar) * Real.exp (-(2 / S.rStar) * T.graphDist e.1 x) := by
  let a := 2 / S.rStar
  have ha : 0 < a := by dsimp [a]; positivity
  let A (y : Site 0 0) := ∑ ν, |S.edge i y e.2 ν| * Real.exp (a * siteDist y 0)
  let p := T.liftBond e
  let g (z : Config G n) (y : Site 0 0) := ∑ ν, S.edge i y e.2 ν •
    bondDiff (T.extend z) (p.1 + y, ν)
  have hA : Summable A := summable_of_sum_le (fun y => Finset.sum_nonneg fun ν _ => by positivity)
    hrow
  have hAC : ∑' y, A y ≤ C := hA.tsum_le_of_sum_le hrow
  have hterm (z : Config G n) (y : Site 0 0) : ‖g z y‖ ≤ A y * 2 := by
    refine (norm_sum_le _ _).trans ?_
    rw [show A y * 2 = ∑ ν, (|S.edge i y e.2 ν| * Real.exp (a * siteDist y 0)) * 2 by
      simp only [A, Finset.sum_mul]]
    apply Finset.sum_le_sum
    intro ν _
    rw [norm_smul, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((planeChord_le _ _).trans (by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right
        (Real.one_le_exp (show 0 ≤ a * (siteDist y 0 : ℝ) by positivity)) (by norm_num)))
      (abs_nonneg _)
  have hs (z : Config G n) : Summable (fun y => ‖g z y‖) :=
    (hA.mul_right 2).of_nonneg_of_le (fun _ => norm_nonneg _) (hterm z)
  have hsum (z : Config G n) : S.apply i (bondDiff (T.extend z)) (T.liftBond e) =
      ∑' y, g z y := rfl
  constructor
  · change ‖S.apply i (bondDiff (T.extend q)) (T.liftBond e)‖ ≤ _
    rw [hsum]
    exact ((norm_tsum_le_tsum_norm (hs q)).trans ((hs q).tsum_le_tsum (hterm q)
      (hA.mul_right 2))).trans (by
        rw [tsum_mul_right, mul_comm 2 C]
        exact mul_le_mul_of_nonneg_right hAC (by norm_num))
  · let q' := Function.update q x v
    let d : ℝ := T.graphDist e.1 x
    let B := 4 * Real.exp a * Real.exp (-a * d)
    have hbound (y : Site 0 0) : ‖g q' y - g q y‖ ≤ A y * B := by
      simp only [g, ← Finset.sum_sub_distrib, A, Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ν _ => ?_)
      let f : Bond 0 := (p.1 + y, ν)
      rw [← smul_sub, norm_smul, Real.norm_eq_abs, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      by_cases h : x = T.proj (toLattice f.1) ∨ x = T.proj (toLattice f.tip)
      · have hd : d ≤ siteDist y 0 + 1 := by
          have h₁ := projectedDistance T p.1 f.1
          have h₂ := projectedTipDistance T p.1 f
          change T.graphDist (T.proj (toLattice (T.liftBond e).1)) _ ≤ _ at h₁ h₂
          rw [liftBase] at h₁ h₂
          have ht : siteDist f.1 p.1 = siteDist y 0 := baseLeOffset p.1 y
          rw [ht] at h₁ h₂
          rcases h with h | h
          · rw [show d = T.graphDist e.1 (T.proj (toLattice f.1)) by simp [d, h]]
            exact_mod_cast h₁.trans (Nat.le_succ _)
          · rw [show d = T.graphDist e.1 (T.proj (toLattice f.tip)) by simp [d, h]]
            exact_mod_cast h₂
        have hB : (4 : ℝ) ≤ Real.exp (a * siteDist y 0) * B := by
          dsimp [B]
          rw [show Real.exp (a * (siteDist y 0 : ℝ)) *
            (4 * Real.exp a * Real.exp (-a * d)) =
              4 * Real.exp (a * (siteDist y 0 + 1 - d)) by
            calc
              _ = 4 * (Real.exp (a * (siteDist y 0 : ℝ)) * Real.exp a *
                  Real.exp (-a * d)) := by ring
              _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 2; ring]
          exact le_mul_of_one_le_right (by norm_num) (Real.one_le_exp (by
            exact mul_nonneg ha.le (sub_nonneg.mpr hd)))
        refine (norm_sub_le _ _).trans ?_
        exact ((add_le_add (planeChord_le _ _) (planeChord_le _ _)).trans_eq
          (by norm_num)).trans hB
      · have nh := not_or.mp h
        rw [diffUpdate (Ne.symm nh.1) (Ne.symm nh.2), sub_self, norm_zero]
        exact mul_nonneg (Real.exp_pos _).le (by dsimp [B]; positivity)
    have hsum' : Summable (fun y => ‖g q' y - g q y‖) :=
      (hA.mul_right B).of_nonneg_of_le (fun _ => norm_nonneg _) hbound
    change ‖S.apply i (bondDiff (T.extend q')) (T.liftBond e) -
      S.apply i (bondDiff (T.extend q)) (T.liftBond e)‖ ≤ _
    rw [hsum, hsum, ← (hs q').of_norm.tsum_sub (hs q).of_norm]
    refine ((norm_tsum_le_tsum_norm hsum').trans
      (hsum'.tsum_le_tsum hbound (hA.mul_right B))).trans ?_
    rw [tsum_mul_right]
    exact (mul_le_mul_of_nonneg_right hAC (by dsimp [B]; positivity)).trans_eq
      (by dsimp [B, a, d]; ring)

private theorem maskUnit (T : Periods G) (R u : ℝ) (q : Config G n) (e : EdgeOf G) :
    0 ≤ T.mask R u q e ∧ T.mask R u q e ≤ 1 := by
  unfold Periods.mask
  split_ifs <;> norm_num

open LocSiteSums in
/-- The exponential bound on a kinetic summand uses a radius proportional to the strength
for the mask and the fixed exponential row bound for the convolution. -/
theorem kineticBondChange {L : ℕ} [NeZero L] (T : Periods G) {S : StepGeometry} {φ : ℝ → ℝ} {C : ℝ}
    (hv : S.IsValid φ L C) (hc : S.c₀ ≤ 1) (i : ℕ) {b u : ℝ} (hb : 1 ≤ b) (hu : (2 * b)⁻¹ ≤ u)
    (e : EdgeOf G) (q : Config G n) (x : G) (v : Sph n) :
    let q' := Function.update q x v
    let a := 2 / S.rStar
    let H := 8 + (2 * C) ^ 2 / 2
    let d : ℝ := T.graphDist e.1 x
    let K (q : Config G n) := surrogate S.c₀ S.dStar u ‖T.diff q e‖ +
        T.mask S.rStar u q e * (‖S.apply i (bondDiff (T.extend q)) (T.liftBond e)‖ ^ 2 / 2)
    |K q' - K q| ≤
      (H * Real.exp (a * (4 * S.rStar + 3)) + 8 * C ^ 2 * Real.exp a) * Real.exp (-a * d / b) := by
  intro q' a H d K
  have hR := hv.pos.2.2
  have ha : 0 < a := by unfold a; positivity
  have hC : 0 ≤ C := by simpa using hv.bound i e.2 ∅
  have hEq : Set.EqOn q' q ({x} : Set G)ᶜ := fun y hy =>
    Function.update_of_ne (a := y) (a' := x) (by simpa using hy) _ _
  let R := kineticRadius S.rStar b
  have hsmall : 1 ≤ R := kineticRadius_pos hR hb
  have hR' : (R : ℝ) ≤ (4 * S.rStar + 3) * b := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ (4 * S.rStar + 2) * b by positivity)
    change (R : ℝ) < _ at h
    linarith
  have hud : 0 ≤ u := (by positivity : 0 ≤ (2 * b)⁻¹).trans hu
  have hsurr (z : Config G n) : 0 ≤ surrogate S.c₀ S.dStar u ‖T.diff z e‖ ∧
      surrogate S.c₀ S.dStar u ‖T.diff z e‖ ≤ 4 := by
    have hz := chord_le_two T z e
    have hc' : 0 ≤ S.c₀ := by linarith [hv.pos.1, hv.pos.2.1]
    unfold surrogate
    split_ifs with h
    · refine ⟨by positivity, ?_⟩
      calc
        _ ≤ 1 * (2 : ℝ) ^ 2 / 2 := by gcongr
        _ ≤ _ := by norm_num
    · have hu2 : u ≤ 2 := (lt_of_not_ge h).le.trans hz
      have hd : S.dStar ≤ 1 := by linarith [hv.pos.2.1]
      have hdpos := hv.pos.1
      refine ⟨by positivity, ?_⟩
      calc
        _ ≤ 1 * 2 * (2 : ℝ) := by gcongr
        _ = _ := by norm_num
  let f := fun p : Config G n => S.apply i (bondDiff (T.extend p)) (T.liftBond e)
  let m := fun p : Config G n => T.mask S.rStar u p e
  have hm₁ := maskUnit T S.rStar u q' e
  have hm₀ := maskUnit T S.rStar u q e
  have hr₁ := (rowEstimate T S i e hR (hv.bound i e.2) q' x v).1
  have ⟨hr₀, hr⟩ := rowEstimate T S i e hR (hv.bound i e.2) q x v
  have hrq : ‖f q'‖ ≤ 2 * C ∧ ‖f q‖ ≤ 2 * C := ⟨hr₁, hr₀⟩
  have hs : |‖f q'‖ ^ 2 / 2 - ‖f q‖ ^ 2 / 2| ≤ 2 * C * ‖f q' - f q‖ := by
    rw [show ‖f q'‖ ^ 2 / 2 - ‖f q‖ ^ 2 / 2 =
      (‖f q'‖ - ‖f q‖) * ((‖f q'‖ + ‖f q‖) / 2) by ring,
      abs_mul, abs_of_nonneg (by positivity : 0 ≤ (‖f q'‖ + ‖f q‖) / 2)]
    exact (mul_le_mul (abs_norm_sub_norm_le _ _) (by linarith [hrq.1, hrq.2])
      (by positivity) (norm_nonneg _)).trans_eq (mul_comm ..)
  have hpert : |m q * (‖f q'‖ ^ 2 / 2 - ‖f q‖ ^ 2 / 2)| ≤
      8 * C ^ 2 * Real.exp a * Real.exp (-a * d / b) := by
    rw [abs_mul, abs_of_nonneg hm₀.1]
    have hpos : 0 ≤ 2 * C := by positivity
    calc
      _ ≤ 1 * (2 * C * ‖f q' - f q‖) := mul_le_mul hm₀.2 hs (abs_nonneg _) zero_le_one
      _ ≤ (2 * C) * (4 * C * Real.exp a * Real.exp (-a * d)) := by
        rw [one_mul]
        exact mul_le_mul_of_nonneg_left hr hpos
      _ ≤ _ := by
        have hle : (-a * d) / b ≥ -a * d := by
          apply (le_div_iff₀ (zero_lt_one.trans_le hb)).2
          have hd : 0 ≤ d := Nat.cast_nonneg _
          exact (mul_le_mul_of_nonpos_left hb (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le)
            hd)).trans_eq
            (by ring)
        refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle)
          (show 0 ≤ 8 * C ^ 2 * Real.exp a by positivity)).trans_eq' ?_
        ring
  let sur := fun (q : Config G n) => surrogate S.c₀ S.dStar u ‖T.diff q e‖
  have hloc :
      |sur q' - sur q| + |(m q' - m q) * (‖f q'‖ ^ 2 / 2)| ≤
        H * Real.exp (a * (4 * S.rStar + 3)) * Real.exp (-a * d / b) := by
    by_cases h : T.graphDist e.1 x ≤ R
    · have h₁ : |sur q' - sur q| ≤ 8 :=
        (abs_sub _ _).trans (by
          rw [abs_of_nonneg (hsurr q').1, abs_of_nonneg (hsurr q).1]
          linarith [(hsurr q').2, (hsurr q).2])
      have h₂ : |(m q' - m q) * (‖f q'‖ ^ 2 / 2)| ≤ (2 * C) ^ 2 / 2 := by
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖f q'‖ ^ 2 / 2)]
        have hm : |m q' - m q| ≤ 1 := abs_le.mpr ⟨by linarith [hm₁.1, hm₀.2],
          by linarith [hm₁.2, hm₀.1]⟩
        calc
          _ ≤ 1 * ((2 * C) ^ 2 / 2) := by gcongr
          _ = _ := one_mul _
      refine (add_le_add h₁ h₂).trans ?_
      change H ≤ _
      rw [mul_assoc, ← Real.exp_add]
      apply le_mul_of_one_le_right (by unfold H; positivity)
      have hD : d / b ≤ 4 * S.rStar + 3 := (div_le_iff₀ (zero_lt_one.trans_le hb)).2
        ((Nat.cast_le.mpr h).trans hR')
      apply Real.one_le_exp
      rw [show a * (4 * S.rStar + 3) + -a * d / b =
        a * ((4 * S.rStar + 3) - d / b) by ring]
      exact mul_nonneg ha.le (sub_nonneg.mpr hD)
    · have he : m q' = m q := mask_eq_of_far T hR hb hu hEq e (lt_of_not_ge h)
      have ha : e.1 ≠ x := by
        rintro rfl
        exact h (by rw [ObsLoads.graphDist_self]; exact Nat.zero_le _)
      have ht : T.tip e ≠ x := fun hx => h (hx ▸ (graphDist_tip_le T e).trans hsmall)
      have he' : sur q' = sur q := by
        simp [sur, Periods.diff, hEq (by simpa using ha), hEq (by simpa using ht)]
      simp only [he, he', sub_self, zero_mul, abs_zero, add_zero]
      unfold H
      positivity
  change |(sur q' + m q' * (‖f q'‖ ^ 2 / 2)) - (sur q + m q * (‖f q‖ ^ 2 / 2))| ≤ _
  rw [show (sur q' + m q' * (‖f q'‖ ^ 2 / 2)) - (sur q + m q * (‖f q‖ ^ 2 / 2)) =
    ((sur q' - sur q) + (m q' - m q) * (‖f q'‖ ^ 2 / 2)) +
      m q * (‖f q'‖ ^ 2 / 2 - ‖f q‖ ^ 2 / 2) by ring]
  exact ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans hloc) hpert)).trans_eq
    (by ring)

end SigmaModel.LocFar

