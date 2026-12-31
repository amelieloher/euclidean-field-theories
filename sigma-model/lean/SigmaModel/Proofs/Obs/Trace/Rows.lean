module

public import SigmaModel.Proofs.Obs.Trace.Star
public import SigmaModel.Proofs.Obs.Trace.RowEstimates
public import SigmaModel.Proofs.Obs.Trace.RowMass
import SigmaModel.Proofs.Obs.Covariance.Prediction

/-! TraceRows, zero-sum contraction and uniform rows of chains (L879-L897). -/

public section

namespace SigmaModel
namespace ObsTrace
open ObsTorus

private theorem entry {P : Lattice → Lattice → ℝ} {d : Lattice → Lattice → ℝ}
    {a b B : ℝ} (h : KernelLe d a P b B) (x Y : Lattice) :
    |P x Y| ≤ b * Real.exp (-a * d x Y) := by
  have he := ((h.1 x).1.le_tsum Y (fun _ _ => by positivity)).trans (h.1 x).2
  rw [Real.norm_eq_abs] at he
  calc
    |P x Y| = Real.exp (-a * d x Y) * (Real.exp (a * d x Y) * |P x Y|) := by
      rw [← mul_assoc, ← Real.exp_add]
      simp
    _ ≤ _ := by rw [mul_comm b]; exact mul_le_mul_of_nonneg_left he (Real.exp_nonneg _)

private theorem zero_push_bound {a b K t : ℝ} (ha : 0 < a)
    (hK : 0 ≤ K) {z Z : Lattice} {f : Lattice → ℝ} {P : Lattice → Lattice → ℝ}
    (hf : StarLe (a / 4) z f t) (hm : HasSum f 0)
    (hP : ∀ y Y, |P y Y| ≤ b)
    (hd : ∀ y Y, |P y Y - P z Y| ≤ K * weight (a / 4) (euclNorm (y - z)) *
      Real.exp (-a * euclNorm (Y - Z))) :
    StarLe (a / 4) Z (fun Y => ∑' y, f y * P y Y) (K * t * expWeightSum a) := by
  have ht : 0 ≤ t := by simpa only [Finset.sum_empty] using hf ∅
  have hs := star_summable (by positivity : 0 ≤ a / 4) hf
  let W (y : Lattice) := weight (a / 4) (euclNorm (y - z)) * |f y|
  have hw (y : Lattice) : 0 ≤ W y :=
    mul_nonneg (weight_nonneg _ (euclNorm_nonneg _)) (abs_nonneg _)
  have hws : Summable W := summable_of_sum_le hw hf
  have hwt : (∑' y, W y) ≤ t := Real.tsum_le_of_sum_le hw hf
  apply star_of_exp ha (mul_nonneg hK ht)
  intro Y
  have hp : Summable (fun y => f y * P y Y) := by
    apply Summable.of_norm
    refine (hs.mul_right b).of_nonneg_of_le (fun _ => norm_nonneg _) fun y => ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (hP y Y) (abs_nonneg _)
  have he : (∑' y, f y * (P y Y - P z Y)) = ∑' y, f y * P y Y := by
    simp only [mul_sub]
    rw [hp.tsum_sub (hm.summable.mul_right _), tsum_mul_right, hm.tsum_eq, zero_mul, sub_zero]
  let D := K * Real.exp (-a * euclNorm (Y - Z))
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hle (y : Lattice) : |f y * (P y Y - P z Y)| ≤ D * W y := by
    rw [abs_mul]
    calc
      _ ≤ |f y| * (K * weight (a / 4) (euclNorm (y - z)) *
          Real.exp (-a * euclNorm (Y - Z))) :=
        mul_le_mul_of_nonneg_left (hd y Y) (abs_nonneg _)
      _ = _ := by dsimp [D, W]; ring
  have hdS := (hws.mul_left D).of_nonneg_of_le (fun _ => abs_nonneg _) hle
  rw [← he]
  calc
    _ ≤ ∑' y, |f y * (P y Y - P z Y)| := by
      simpa only [Real.norm_eq_abs] using
        norm_tsum_le_tsum_norm (f := fun y => f y * (P y Y - P z Y))
          (by simpa only [Real.norm_eq_abs] using hdS)
    _ ≤ ∑' y, D * W y := hdS.tsum_le_tsum hle (hws.mul_left D)
    _ = D * (∑' y, W y) := tsum_mul_left
    _ ≤ D * t := mul_le_mul_of_nonneg_left hwt hD
    _ = _ := by dsimp [D]; ring

private theorem one_step {g : StepGrid} (hg : g.IsLawful) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hside : (4 : ℝ) ≤ g.side)
    {P : Lattice → Lattice → ℝ}
    (hP : ∀ ds : List (Fin 2), ds.length ≤ 3 →
      KernelLe (fun x Y => g.centreDist x Y / g.side) a
        (fun x Y => latticeDiff ds (fun x => P x Y) x) (b / (g.side : ℝ) ^ ds.length)
        (b * (g.side : ℝ) ^ (2 - (ds.length : ℤ)))) :
    (∀ z, StarLe (a / 4) (g.index z) (P z) (b * Real.exp a * expWeightSum a)) ∧
    ∀ z f t, StarLe (a / 4) z f t → HasSum f 0 →
      StarLe (a / 4) (g.index z) (fun Y => ∑' y, f y * P y Y)
        ((2 * b * Real.exp a * expWeightSum a) / g.side * t) := by
  have hL : (0 : ℝ) < g.side := by linarith
  have h0 : ∀ x Y, |P x Y| ≤ b * Real.exp (-a * (g.centreDist x Y / g.side)) := by
    intro x Y
    simpa only [latticeDiff, List.length_nil, pow_zero, div_one] using
      entry (hP [] (by simp)) x Y
  have h1 : ∀ (i : Fin 2) x Y, |latticeDiff [i] (fun x => P x Y) x| ≤
      b / g.side * Real.exp (-a * (g.centreDist x Y / g.side)) := by
    intro i x Y
    simpa only [List.length_cons, List.length_nil, Nat.zero_add, pow_one] using
      entry (hP [i] (by simp)) x Y
  refine ⟨fun z => ?_, fun z f t hf hm => ?_⟩
  · apply star_of_exp ha (by positivity)
    intro Y
    simpa only [sub_self, euclNorm, Pi.zero_apply, Int.cast_zero, zero_pow (by decide : 2 ≠ 0),
      add_zero, Real.sqrt_zero, zero_div, mul_one] using
        point_at_ancestor hg ha.le hb.le h0 z z Y
  · have hpb (x Y : Lattice) : |P x Y| ≤ b := by
      refine (h0 x Y).trans (mul_le_of_le_one_right hb.le (Real.exp_le_one_iff.mpr ?_))
      have hD : 0 ≤ g.centreDist x Y / g.side := by unfold StepGrid.centreDist; positivity
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) hD
    have h := zero_push_bound ha
      (show 0 ≤ 2 * b * Real.exp a / g.side by positivity) hf hm hpb
      (fun y Y => row_difference hg ha.le hb.le hside h1 y z Y)
    convert h using 1
    ring

private theorem chain_abs {g : ℕ → StepGrid} {C : ℕ → Lattice → Lattice → ℝ}
    (hP : ∀ i, ObsFold.AbsBound ((g i).pred (C i))) (k m : ℕ) :
    ObsFold.AbsBound (predChain g C k m) := by
  induction m with
  | zero => exact ObsFold.absBound_one
  | succ m ih => exact (ih.mul (hP (k + m))).2

private theorem chain_defect {g : ℕ → StepGrid} {C : ℕ → Lattice → Lattice → ℝ}
    {c R : ℝ} (hR : 0 ≤ R)
    (hP : ∀ i, ObsFold.AbsBound ((g i).pred (C i)))
    (hMass : ∀ i z, HasSum ((g i).pred (C i) z) 1)
    (hRow : ∀ i z, StarLe c ((g i).index z) ((g i).pred (C i) z) (R / 2 - 1))
    (hCancel : ∀ i z f, StarLe c z f R → HasSum f 0 →
      StarLe c ((g i).index z) (fun Y => ∑' y, f y * (g i).pred (C i) y Y) (R / 2))
    (k m : ℕ) (x : Lattice) :
    StarLe c (ancestor g k x m)
      (fun y => predChain g C k m x y - kerOne (ancestor g k x m) y) R ∧
    HasSum (predChain g C k m x) 1 := by
  induction m with
  | zero =>
    refine ⟨fun S => ?_, delta_mass x⟩
    simpa only [predChain, ancestor, sub_self, abs_zero, mul_zero, Finset.sum_const_zero]
      using hR
  | succ m ih =>
    let z := ancestor g k x m
    let P := (g (k + m)).pred (C (k + m))
    let T := predChain g C k m
    have hf : HasSum (fun y => T x y - kerOne z y) 0 := by
      simpa only [sub_self] using ih.2.sub (delta_mass z)
    have hd := hCancel (k + m) z _ ih.1 hf
    have hdef := star_sub (hRow (k + m) z) (star_delta c ((g (k + m)).index z))
    have he (Y : Lattice) :
        (∑' y, (T x y - kerOne z y) * P y Y) = predChain g C k (m + 1) x Y - P z Y := by
      simp only [sub_mul]
      rw [(((chain_abs hP k m).mul (hP (k + m))).1 x Y).of_norm.tsum_sub
        (((ObsFold.absBound_one.mul (hP (k + m))).1 z Y).of_norm)]
      change kerMul T P x Y - kerMul kerOne P z Y = _
      rw [ObsFold.kerMul_one_left]
      rfl
    constructor
    · change StarLe c ((g (k + m)).index z)
        (fun Y => ∑' y, (T x y - kerOne z y) * P y Y) (R / 2) at hd
      rw [show (fun Y => ∑' y, (T x y - kerOne z y) * P y Y) =
        (fun Y => predChain g C k (m + 1) x Y - P z Y) from funext he] at hd
      have hh := star_add hd hdef
      have hb : R / 2 + (R / 2 - 1 + 1) = R := by ring
      rw [hb] at hh
      change StarLe c ((g (k + m)).index z)
        (fun Y => predChain g C k (m + 1) x Y - kerOne ((g (k + m)).index z) Y) R
      have hfun :
          (fun Y => predChain g C k (m + 1) x Y - P z Y +
            (P z Y - kerOne ((g (k + m)).index z) Y)) =
          (fun Y => predChain g C k (m + 1) x Y - kerOne ((g (k + m)).index z) Y) :=
        funext fun Y => sub_add_sub_cancel _ _ _
      change StarLe c ((g (k + m)).index z)
        (fun Y => predChain g C k (m + 1) x Y - P z Y +
          (P z Y - kerOne ((g (k + m)).index z) Y)) R at hh
      rwa [hfun] at hh
    · have h := kerMul_mass (chain_abs hP k m) (hP (k + m)) (hMass (k + m)) x
      rw [ih.2.tsum_eq] at h
      exact h

end ObsTrace

open ObsTrace in
theorem TraceRows.proof : TraceRows.Stmt := by
  intro A F
  obtain ⟨a,b,N,ha,hb,hpred⟩ := Prediction.proof A F
  let H := expWeightSum a
  have hH : 0 < H := expWeightSum_pos ha
  let R := 2 * (b * Real.exp a * H + 1)
  let B := R + 1
  have hR : 0 < R := by dsimp [R]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  obtain ⟨M,hM⟩ := exists_nat_gt (max 4 (2 * B))
  let N' := max M N
  have hside (g : StepGrid) (h : N' ≤ g.side) : (4 : ℝ) ≤ g.side ∧ 2 * B ≤ g.side := by
    have h' : (M : ℝ) ≤ g.side := by exact_mod_cast (le_max_left M N).trans h
    exact ⟨(le_max_left _ _).trans (hM.le.trans h'), (le_max_right _ _).trans (hM.le.trans h')⟩
  have hstep (g : StepGrid) (hg : g.IsRegular A) (h : N' ≤ g.side)
      (κ : Lattice → ℝ) (C : Lattice → Lattice → ℝ) (hκ : IsForm F κ)
      (hC : g.IsCovariance κ C) :=
    one_step hg.lawful ha hb (hside g h).1
      (hpred g hg ((le_max_right M N).trans h) κ C hκ hC).1
  have hcontract : 2 * b * Real.exp a * H ≤ B := by dsimp [B,R]; linarith
  have hc (g : StepGrid) (hg : g.IsRegular A) (h : N' ≤ g.side)
      (κ : Lattice → ℝ) (C : Lattice → Lattice → ℝ) (hκ : IsForm F κ)
      (hC : g.IsCovariance κ C) (z : Lattice) (f : Lattice → ℝ) (t : ℝ)
      (hf : StarLe (a / 4) z f t) (hm : HasSum f 0) :
      StarLe (a / 4) (g.index z) (fun Y => ∑' y, f y * g.pred C y Y)
        (B / g.side * t) := by
    have ht : 0 ≤ t := by simpa only [Finset.sum_empty] using hf ∅
    apply star_mono ((hstep g hg h κ C hκ hC).2 z f t hf hm)
    have hs : (0 : ℝ) < g.side := by have := (hside g h).1; linarith
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hcontract hs.le) ht
  refine ⟨a / 4, B, N', by positivity, hB, hc, ?_⟩
  intro g κ C hg ht k m x
  have hp (i : ℕ) := hpred (g i) (hg i).1 ((le_max_right M N).trans (hg i).2.1)
    (κ i) (C i) (hg i).2.2 (ht.cov i)
  have hAbs (i : ℕ) : ObsFold.AbsBound ((g i).pred (C i)) := by
    apply ObsFold.AbsBound.of_weighted ha.le
      (d := fun x Y => (g i).centreDist x Y / (g i).side)
    · intro x Y
      unfold StepGrid.centreDist
      positivity
    · simpa only [latticeDiff, List.length_nil, pow_zero, div_one] using (hp i).1 [] (by simp)
  have hRow (i : ℕ) (z : Lattice) :
      StarLe (a / 4) ((g i).index z) ((g i).pred (C i) z) (R / 2 - 1) := by
    have hh := (hstep (g i) (hg i).1 (hg i).2.1 (κ i) (C i) (hg i).2.2 (ht.cov i)).1 z
    convert hh using 1
    dsimp [R,H]
    ring
  have hCancel (i : ℕ) (z : Lattice) (f : Lattice → ℝ) (hf : StarLe (a / 4) z f R)
      (hm : HasSum f 0) :
      StarLe (a / 4) ((g i).index z) (fun Y => ∑' y, f y * (g i).pred (C i) y Y) (R / 2) := by
    apply star_mono (hc (g i) (hg i).1 (hg i).2.1 (κ i) (C i) (hg i).2.2
      (ht.cov i) z f R hf hm)
    have hs : (0 : ℝ) < (g i).side := by have := (hside (g i) (hg i).2.1).1; linarith
    have hh : B / (g i).side ≤ 1 / 2 := (div_le_iff₀ hs).mpr
      (by nlinarith only [(hside (g i) (hg i).2.1).2])
    simpa only [one_div, inv_mul_eq_div] using mul_le_mul_of_nonneg_right hh hR.le
  have h := (chain_defect hR.le hAbs
    (fun i => (hp i).2.1) hRow hCancel k m x).1
  have hh := star_add h (star_delta (a / 4) (ancestor g k x m))
  simpa only [sub_add_cancel, B] using hh

end SigmaModel
