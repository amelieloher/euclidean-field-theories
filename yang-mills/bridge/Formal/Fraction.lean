import Family

/-!
Prescribed accuracy at fixed large ratio using only the original drift bound.
This part uses the represented inverse noise strength. It does not assume
estimates on any new response and does not reach a fixed weak threshold.
-/
set_option autoImplicit false
noncomputable section

namespace YM.HS

open Filter Lattice RG RG.Supply RG.Shoot
open scoped Topology

variable {G : Gauge} {p : Sheet G} {L : Side}

lemma cubic_error {z w d ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1/4)
    (hz : 0 < z) (hd : 0 < d) (small : 4*d ≤ ε*z)
    (price : |w-z-d| ≤ (ε/32)*d) :
    z < w ∧ |2*((g z-g w)/(d*g w^3))-1| ≤ ε := by
  have b := abs_le.mp price
  have gap : z < w := by nlinarith
  have hw := hz.trans gap
  let r := Real.sqrt (z/w)
  have hr : r ^ 2 = z/w := Real.sq_sqrt (by positivity)
  have hpos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have h1 : r ≤ 1 := by nlinarith [(div_le_one hw).mpr gap.le]
  have h2 : 1-ε/2 ≤ r^2 := by
    rw [hr, le_div_iff₀ hw]
    nlinarith
  have hlow : 2-ε ≤ r*(1+r) := by nlinarith
  have hhigh : r*(1+r) ≤ 2 := by nlinarith
  have hu : 0 < r*(1+r) := by positivity
  have hA : 1-ε/32 ≤ (w-z)/d ∧ (w-z)/d ≤ 1+ε/32 :=
    ⟨(le_div_iff₀ hd).mpr (by linarith), (div_le_iff₀ hd).mpr (by linarith)⟩
  refine ⟨gap, ?_⟩
  rw [← cubic_id hz hw hd, abs_le]
  change -ε ≤ 2*((w-z)/d/(r*(1+r)))-1 ∧ 2*((w-z)/d/(r*(1+r)))-1 ≤ ε
  rw [← mul_div_assoc, le_sub_iff_add_le, sub_le_iff_le_add, le_div_iff₀ hu, div_le_iff₀ hu]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left hhigh (by linarith : 0 ≤ 1-ε)]
  · nlinarith [mul_le_mul_of_nonneg_left hlow (by positivity : 0 ≤ ε+1)]

/-- A fixed choice of stage data admits every sufficiently large ratio
at any preassigned relative drift tolerance. -/
theorem cheap_ratio (p : Sheet G) (hG : G.Simple) {ε : ℝ} (he : 0 < ε) :
    ∃ B : ℕ, ∀ L : Side, B ≤ L.val →
      (p.profile p.first).drift ≤ ε^2/64*(G.slopeConstant*Real.log L.val) := by
  let ρ := ε^2/64*G.slopeConstant
  have hρ : 0 < ρ := mul_pos (by positivity) (Gauge.slopeConstant_pos hG)
  have ht : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨B,hB⟩ := eventually_atTop.1
    ((ht.const_mul_atTop hρ).eventually_ge_atTop (p.profile p.first).drift)
  refine ⟨B, fun L h => ?_⟩
  rw [← mul_assoc]
  exact hB L.val h

namespace PrefixFamily

variable (F : PrefixFamily p L)

abbrev rise (G : Gauge) (L : Side) := G.slopeConstant * Real.log L.val

/-- This predicate retains the native exact trial, in particular the
pointwise density push and the true prescribed Wilson initial action. -/
def Fraction (ε β : ℝ) (N k : ℕ) : Prop :=
  let d := rise G L
  let a := F.levels (N+1)
  let R := F.R (N+1)
  H a N ≤ β ∧ β < H a (N+1) ∧ k < N ∧ ε*β/4 ≤ H a k ∧ H a k ≤ ε*β/2 ∧
  |((N-k:ℕ):ℝ)*d-β| ≤ ε*β ∧
  ∀ v, ∃ T : Trail a v, Competes R v N k T ∧ (T N).beta=β ∧
    (∀ i, k ≤ i → i ≤ N → |(T i).beta - H a i| ≤ ε * H a i) ∧
    ∀ i, k ≤ i → i < N →
      (T i).beta < (T (i+1)).beta ∧
      |(T (i+1)).beta - (T i).beta - d| ≤ (p.profile p.first).drift ∧
      |2*((g (T i).beta-g (T (i+1)).beta)/(d*g (T (i+1)).beta^3))-1| ≤ ε

/-- The factor, all stage choices and the period floor are fixed before
this choice of depth, which works simultaneously at all supplied periods. -/
theorem fraction_window (hG : G.Simple) {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1/4)
    (low : (p.profile p.first).drift ≤ ε^2/64 * rise G L) :
    ∀ᶠ β : ℝ in atTop, ∃ N k, F.Fraction ε β N k := by
  classical
  let d := rise G L
  have hd : 0 < d := by
    have := F.large.size
    exact mul_pos (Gauge.slopeConstant_pos hG) (Real.log_pos
      (by exact_mod_cast (show 1 < L.val by omega)))
  have hbar : 0 < F.bar := lt_trans zero_lt_one F.bar_gt
  let ρ := ε^2/64
  have hr : 0 < ρ := by unfold ρ; positivity
  have hr' : ρ ≤ ε/32 := by unfold ρ; nlinarith
  filter_upwards [eventually_gt_atTop (F.bar/(ε/4)), eventually_ge_atTop (d/ρ),
    eventually_gt_atTop (0:ℝ)] with β hβ hh hb
  have high : F.bar < ε*β/4 := by
    linarith [(div_lt_iff₀ (by positivity : 0 < ε/4)).mp hβ]
  have tiny : d ≤ ρ*β := by linarith [(div_le_iff₀ hr).mp hh]
  have small : d ≤ ε*β/32 := by linarith [mul_le_mul_of_nonneg_right hr' hb.le]
  have upper : ε*β ≤ β/4 := by linarith [mul_le_mul_of_nonneg_right he' hb.le]
  have ex : ∃ j : ℕ, β < F.bar+j*d := by
    obtain ⟨j,hj⟩ := exists_nat_gt ((β-F.bar)/d)
    exact ⟨j, by linarith [(div_lt_iff₀ hd).mp hj]⟩
  let j := Nat.find ex
  have gt : β < F.bar+j*d := Nat.find_spec ex
  have hj : 0 < j := by
    by_contra! h
    rw [show j=0 by omega, Nat.cast_zero] at gt
    linarith
  let N := j-1
  let a := F.levels (N+1)
  let R := F.R (N+1)
  have eq (i : ℕ) (hi : i ≤ N+1) : H a i = F.bar+i*d := F.hat _ _ hi
  have left : H a N ≤ β := by
    rw [eq N (by omega)]
    exact le_of_not_gt (Nat.find_min ex (show N < j by omega))
  have right : β < H a (N+1) := by
    rw [eq _ le_rfl, show N+1=j by omega]
    exact gt
  have step : H a (N+1) - H a N = d := by
    rw [eq _ le_rfl,eq N (by omega), Nat.cast_succ]; ring
  have le : ε*β/4 ≤ H a N := by linarith
  have base : H a 0 < ε*β/4 := by simpa [eq 0 (by omega)] using high
  obtain ⟨k,hkn,_,hk,hmax⟩ := first_ge a hG base le
  have hk' : H a k ≤ ε*β/2 := by linarith
  have ltN : k < N := (h_mono a hG).lt_iff_lt.mp (by linarith : H a k < H a N)
  have ht : 0 < H a k := by linarith
  have total : |β-H a N| + charge a N ≤ ε * H a k := by
    have ht' : (N:ℝ)*d ≤ β := by linarith [eq N (by omega)]
    have cost : charge a N ≤ ρ*β := by
      rw [F.exact_charge (N+1) N (by omega)]
      calc
        _ ≤ (N:ℝ)*(ρ*d) := mul_le_mul_of_nonneg_left low (by positivity)
        _ = ρ*(N*d) := by ring
        _ ≤ ρ*β := mul_le_mul_of_nonneg_left ht' hr.le
    have hρ : 2*(ρ*β) ≤ ε * H a k := by
      calc
        _ ≤ ε * (ε*β/4) := by unfold ρ; nlinarith [mul_pos (sq_pos_of_pos he) hb]
        _ ≤ ε * H a k := mul_le_mul_of_nonneg_left hk he.le
    rw [abs_of_nonneg (sub_nonneg.mpr left)]
    linarith
  have safe : |β-H a N| + charge a N ≤ H a k/2 :=
    total.trans (by nlinarith)
  refine ⟨N,k,left,right,ltN,hk,hk',?_,?_⟩
  · change |((N-k:ℕ):ℝ)*d-β| ≤ ε*β
    have tag : ((N-k:ℕ):ℝ)*d = H a N - H a k := by
      rw [Nat.cast_sub hkn, eq N (by omega), eq k (by omega)]
      ring
    rw [tag, abs_le]
    constructor <;> linarith [mul_pos he hb]
  intro v
  obtain ⟨T,trial,bare,tax⟩ := descend hG (F.ready (N+1)) v hkn safe
  refine ⟨T,trial,bare,?_,?_⟩
  · intro i hi hin
    have hit := mul_le_mul_of_nonneg_left ((h_mono a hG).monotone hi) he.le
    change |(T i).beta-H a i| ≤ ε * H a i
    linarith [tax i hi hin, charge_nonneg a i]
  intro i hi hin
  have rel := (trial.persists i hi hin).drift
  rw [F.block _ _ (by omega), F.params _ _ (by omega)] at rel
  have cap : |(T (i+1)).beta - (T i).beta - d| ≤ ε/32*d :=
    rel.trans (low.trans (mul_le_mul_of_nonneg_right hr' hd.le))
  have bandlo : H a i/2 ≤ (T i).beta := (trial.prices i hi hin.le).2.1
  have hi' := (h_mono a hG).monotone hi
  have h₀ : 0 < (T i).beta := by linarith
  have h₁ : 4*d ≤ ε*(T i).beta := by
    have u : ε*β/8 ≤ (T i).beta := by linarith
    have hε := mul_le_mul_of_nonneg_left u he.le
    unfold ρ at tiny
    nlinarith
  obtain ⟨hstep,hg⟩ := cubic_error he he' h₀ hd h₁ cap
  exact ⟨hstep,rel,hg⟩

end PrefixFamily

#print axioms cheap_ratio
#print axioms PrefixFamily.fraction_window

end YM.HS
