import Cost
import Circle
import Slope
import Prescribed

/-!
Comparison between magnetic stiffness and the noise parameter.
The delays used below can be imposed after the stage parameters are set.
-/

set_option autoImplicit false
noncomputable section

namespace YM.HS.Flux

open Filter Lattice Wilson RG RG.Shoot Native
open scoped Matrix.Norms.Frobenius Topology

variable {G : Gauge}

def chargeRate (s : Stage) := (2*((64*s.paths+2)/s.clip.direct))^40

/-- At stage changes the outgoing stage is allowed to be arbitrarily
expensive. Its cost is required to fit the inverse coupling before use. -/
def Delayed (a : Levels G) : Prop :=
  ∀ i, chargeRate (a.params i) ≤ H a i

def rate (a : Levels G) (i : ℕ) := (H a i)^(-(1/40):ℝ)

variable {a : Levels G} {i : ℕ}

lemma rate_pos (a : Levels G) (i : ℕ) : 0 < rate a i :=
  Real.rpow_pos_of_pos (zero_lt_one.trans (a.fits.delayed i)) _

lemma rate_inv (a : Levels G) (i : ℕ) : rate a i ^ 40 = (H a i)⁻¹ := by
  have hh : 0 < H a i := zero_lt_one.trans (a.fits.delayed i)
  rw [rate,← Real.rpow_mul_natCast hh.le,show -(1/40:ℝ)*↑(40:ℕ)=-1 by norm_num,
    Real.rpow_neg_one]

lemma coupling (a : Levels G) (i : ℕ) : a.clock.hatCoupling i = rate a i^20 := by
  have hh : 0 < H a i := zero_lt_one.trans (a.fits.delayed i)
  change (Real.sqrt (H a i))⁻¹ = _
  rw [Real.sqrt_eq_rpow,← Real.rpow_neg hh.le,rate,← Real.rpow_mul_natCast hh.le]
  norm_num

lemma allowance (a : Levels G) (i : ℕ) : a.clock.allowance i = rate a i^44 := by
  have hh : 0 < H a i := zero_lt_one.trans (a.fits.delayed i)
  rw [Calendar.allowance,coupling,rate,← Real.rpow_mul_natCast hh.le,
      ← Real.rpow_mul hh.le,← Real.rpow_mul_natCast hh.le]
  norm_num

theorem rate_zero (hG : G.Simple) (a : Levels G) : Tendsto (rate a) atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/40)).comp (h_top a hG)

lemma small (hr : rate a i ≤ 1/2) : 2*rate a i^21 ≤ a.clock.threshold i := by
  have hm : 1 ≤ a.clock.monitor i := Real.one_le_exp (sq_nonneg _)
  rw [Calendar.threshold, coupling, pow_succ, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

lemma balance {β d : ℝ} (hb : 0 ≤ β) (hb' : β ≤ 2*H a i)
    (hc : rate a i^21 ≤ d) (hd : d ≤ 2*rate a i^21) :
    2*β*((a.params i).paths*d^4)+2*a.clock.allowance i ≤
      ((64*(a.params i).paths+2)/(a.params i).clip.direct * rate a i^2) *
        ((a.params i).clip.direct * d^2) := by
  let z := rate a i
  let C := (a.params i).paths
  let s := (a.params i).clip.direct
  have hz : 0 < z := rate_pos ..
  have hp : 0 < C := (a.params i).paths_pos
  have hs : 0 < s := (a.params i).clip.quadratic_pos
  have dd : 0 ≤ d := (pow_nonneg hz.le _).trans hc
  have top : β*z^40 ≤ 2 := by
    rw [show z^40 = (H a i)⁻¹ from rate_inv ..,← div_eq_mul_inv,
      div_le_iff₀ (zero_lt_one.trans (a.fits.delayed i))]
    exact hb'
  rw [allowance]
  change 2*β*(C*d^4)+2*z^44 ≤ ((64*C+2)/s*z^2)*(s*d^2)
  calc
    _ ≤ 2*β*(C*(2*z^21)^4)+2*z^44 :=
      add_le_add_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dd hd 4) hp.le) (by positivity)) _
    _ = (β*z^40)*(32*C*z^44)+2*z^44 := by ring
    _ ≤ 2*(32*C*z^44)+2*z^44 :=
      add_le_add_left (mul_le_mul_of_nonneg_right top (by positivity)) _
    _ = ((64*C+2)/s*z^2)*(s*(z^21)^2) := by field_simp; ring
    _ ≤ _ := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hc 2) hs.le) (by positivity)

lemma cost_fits (h : Delayed a) (i : ℕ) :
    (64*(a.params i).paths+2)/(a.params i).clip.direct * rate a i^2 ≤ rate a i/2 := by
  have hh : 0 < H a i := zero_lt_one.trans (a.fits.delayed i)
  have he : 2*((64*(a.params i).paths+2)/(a.params i).clip.direct) * rate a i ≤ 1 := by
    apply le_of_pow_le_pow_left₀ (n:=40) (by decide) zero_le_one
    rw [mul_pow,rate_inv,one_pow,← div_eq_mul_inv,div_le_one hh]
    exact h i
  linarith [mul_le_mul_of_nonneg_right he (rate_pos a i).le]

/-- All four-sided tori in the native schedule admit the background. -/
def Fit (a : Levels G) (i : ℕ) (u : G.El) (v : ℕ) : Prop :=
  u^(a.S.side i v).val=1 ∧ rate a i ^ 21 ≤ G.chord u ∧ G.chord u ≤ 2*rate a i^21

theorem compare {R : Recipe a} {v N k : ℕ} {T : Trail a v} (h : Competes R v N k T)
    (hk : k ≤ i) (hn : i ≤ N) (hr : rate a i ≤ 1/2)
    {u : G.El} (hu : Fit a i u v) :
    |stiffness (density (T i)) (a.params i).clip u - (T i).beta| ≤
      (64*(a.params i).paths+2)/(a.params i).clip.direct * rate a i^2 := by
  have hd := (native h _ hk hn).1
  obtain ⟨hl,lo,hi⟩ := h.prices _ hk hn
  have hb : 0 ≤ (T i).beta := (half_pos (zero_lt_one.trans (a.fits.delayed i))).le.trans lo
  have ht := hu.2.2.trans (small hr)
  have hz := rate_pos a i
  have hd' := (T i).clip.quadratic_pos
  have hc := (a.params i).paths_pos
  rw [← hl.clip]
  have ht' : G.chord u ≤ (T i).p.threshold := by rw [hl.point]; exact ht
  refine estimate hd hl.valid hb hu.1 ht' ((pow_pos hz _).trans_le hu.2.1) ?_ ?_
  · positivity
  rw [hl.clip]
  exact balance hb hi hu.2.1 hu.2.2

theorem high (a : Levels G) :
    ∀ᶠ i in atTop, 2*Real.pi*H a i ≤ (a.S.denominator i).val := by
  let x (i : ℕ) := ((a.S.denominator i).val : ℝ)
  have ht : Tendsto x atTop atTop :=
    tendsto_natCast_atTop_atTop.comp a.S.den_strict.tendsto_atTop
  have hlog : Tendsto (fun i => Real.log (x i) / x i) atTop (𝓝 0) := by
    simpa only [Real.rpow_one, Function.comp_def] using
      ((isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1)).tendsto_div_nhds_zero.comp ht)
  have hg : Tendsto (fun i => 2*Real.pi * (a.clock.bar / x i +
      G.slopeConstant * (Real.log (x i) / x i))) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x:=a.clock.bar) |>.div_atTop ht).add
      (hlog.const_mul G.slopeConstant)).const_mul (2*Real.pi)
  filter_upwards [hg.eventually_le_const zero_lt_one] with i hi
  have hx : 0 < x i := by unfold x; positivity
  rw [← div_le_one hx,H, Calendar.hatBeta,Schedule.scale,Schedule.a,inv_inv]
  simpa only [x,mul_div_assoc,add_div] using hi

namespace Special

variable {n : ℕ} (a : Levels (SU.group n))

theorem fit_at (i : ℕ) (v : ℕ)
    (hi : 2*Real.pi*H a i ≤ (a.S.side i v).val)
    (hr : rate a i ≤ 1/2)
    (he : rate a i^21 ≤ (SU.group n).chord (SU.phase n Real.pi)) :
    ∃ u, Fit a i u v := by
  have hz := rate_pos a i
  have heven := even_iff_two_dvd.mpr (dvd_trans (by decide : 2 ∣ 4) (a.S.side_four i v))
  apply SU.quantize n _ heven (pow_pos hz _) _ he
  have hl : 2*Real.pi / (a.S.side i v).val ≤ (H a i)⁻¹ := by
    rw [div_le_iff₀ (by positivity),inv_mul_eq_div,
      le_div_iff₀ (zero_lt_one.trans (a.fits.delayed i))]
    exact hi
  rw [← rate_inv] at hl
  exact hl.trans (pow_le_pow_of_le_one hz.le (by linarith : rate a i ≤ 1) (by decide))

theorem available :
    ∀ᶠ i in atTop, rate a i ≤ 1/4 ∧ ∀ v, ∃ u, Fit a i u v := by
  have hG := SU.simple n
  have h := rate_zero hG a
  have h' : Tendsto (fun i => rate a i^21) atTop (𝓝 0) := by simpa using h.pow 21
  filter_upwards [high a, h.eventually_le_const (by norm_num : (0:ℝ)<1/4),
    h'.eventually_le_const (SU.phase_far n)] with i hi hr he
  refine ⟨hr,fun v => ?_⟩
  exact fit_at a i v (hi.trans (by
    exact_mod_cast Nat.le_mul_of_pos_left (a.S.denominator i).val (a.S.period v).property)) (by linarith) he

end Special

#print axioms compare
#print axioms Special.available

end YM.HS.Flux
