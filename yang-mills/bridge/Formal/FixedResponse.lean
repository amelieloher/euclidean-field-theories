import Tracks
import Power

/-!
Physical measurements at one fixed ratio. The relative tolerance
is set before choosing L. Bare depth, volume and the trial can vary.
-/

set_option autoImplicit false
noncomputable section

namespace YM.HS.Flux

open Filter Lattice Wilson RG RG.Shoot RG.Supply PrefixFamily
open scoped Matrix.Norms.Frobenius InnerProductSpace Topology

variable {G : Gauge} {a : Levels G} {R : Recipe a}

lemma within {x y d ε : ℝ} (hG : G.Simple)
    (he : 0 < ε) (he' : ε ≤ 1/4) {i : ℕ} (hx : 0 < x)
    (hd : d=G.slopeConstant * width a i)
    (small : 4*d ≤ ε*x) (drift : |y-x-d| ≤ (ε/32)*d) :
    GoodStep a (ε*G.slopeConstant) i x y := by
  have hc := Gauge.slopeConstant_pos hG
  have hw : 0 < width a i := step_pos a i
  have hp : 0 < d := hd.symm ▸ mul_pos hc hw
  obtain ⟨hl,hu⟩ := cubic_error he he' hx hp small drift
  refine ⟨hx,hl,?_,?_⟩
  · rw [div_sub' hw.ne',mul_comm _ G.slopeConstant,← hd,abs_div,abs_of_pos hw,
      div_lt_iff₀ hw,mul_assoc,← hd]
    linarith [mul_pos he hp]
  have same :
      (g x-g y)/(width a i*g y^3)-G.slopeConstant/2 =
      (2*((g x-g y)/(d*g y^3))-1)*(G.slopeConstant/2) := by
    have hg : 0 < g y := inv_pos.mpr (Real.sqrt_pos.mpr (hx.trans hl))
    rw [hd]
    field_simp
  rw [same,abs_mul,abs_of_pos (half_pos hc)]
  exact (mul_le_mul_of_nonneg_right hu (half_pos hc).le).trans_lt
    (mul_lt_mul_of_pos_left (half_lt_self hc) he)

variable {n : ℕ} {p : Sheet (SU.group n)} {L : Side}
    (F : PrefixFamily p L)

private theorem side_high :
    ∀ᶠ i in atTop, ∀ b, i ≤ b → ∀ v,
    2*Real.pi*H (F.levels b) i ≤ ((F.levels b).S.side i v).val := by
  have hl : 1 < (L.val:ℝ) := by
    have h := F.large.size
    exact_mod_cast (show 1 < L.val by omega)
  let d := rise (SU.group n) L
  have h : Tendsto (fun i : ℕ => 2*Real.pi * (F.bar * ((i:ℝ)^0/L.val^i) +
      d*((i:ℝ)^1/L.val^i))) atTop (𝓝 0) := by
    simpa using (((tendsto_pow_const_div_const_pow_of_one_lt 0 hl).const_mul F.bar).add
      ((tendsto_pow_const_div_const_pow_of_one_lt 1 hl).const_mul d)).const_mul (2*Real.pi)
  filter_upwards [h.eventually_le_const zero_lt_one] with i hi b hib v
  have lo : L.val^i ≤ ((F.levels b).S.side i v).val := by
    rw [F.side _ _ _ hib]
    exact Nat.le_mul_of_pos_left _ (by omega)
  refine le_trans ?_ (Nat.cast_le.mpr lo)
  rw [Nat.cast_pow,F.hat _ _ hib]
  change 2*Real.pi*(F.bar+i*d) ≤ (L.val:ℝ)^i
  rw [← div_le_one (by positivity)]
  simpa only [pow_zero,pow_one,mul_div_assoc,add_div,mul_comm (i:ℝ) d,
    mul_one_div] using hi

def fixedRate (i : ℕ) := (F.grid i)^(-(1/40):ℝ)

lemma present {i b} (hi : i ≤ b) :
    rate (F.levels b) i = fixedRate F i := by
  rw [rate,F.hat _ _ hi]
  rfl

theorem uniform (hd : ∀ b, Delayed (F.levels b)) :
    ∀ᶠ i in atTop, ∀ b, i ≤ b → Accurate (F.R b) i := by
  haveI := SU.connected n
  have limit : Tendsto (fixedRate F) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/40)).comp (F.above (SU.simple n))
  have small : Tendsto (fun i => fixedRate F i^21) atTop (𝓝 0) := by simpa using limit.pow 21
  filter_upwards [side_high F,limit.eventually_le_const (by norm_num : (0:ℝ)<1/4),
    small.eventually_le_const (SU.phase_far n)] with i hi hr he b hib
  rw [← present F hib] at hr he
  have ht (v) := fit_chosen (Special.fit_at (F.levels b) i v (hi b hib v) (by linarith) he)
  refine ⟨hr,ht,fun v N k T H hk hn => ?_⟩
  exact measured (SU.simple n) (hd b) H hk hn hr (ht v)

variable {ε : ℝ}

theorem fixed_tracks (hd : ∀ b, Delayed (F.levels b)) (he : 0 < ε) (he' : ε ≤ 1/4)
    (low : (p.profile p.first).drift ≤ ε^2/64 * rise (SU.group n) L) :
    ∀ᶠ k in atTop, ∀ b N, k ≤ N → N ≤ b → ∀ v (T : Trail (F.levels b) v),
    Competes (F.R b) v N k T → Track (F.R b) (ε*(SU.group n).slopeConstant) N k v T := by
  haveI := SU.connected n
  have hG := SU.simple n
  let d := rise (SU.group n) L
  have dpos : 0 < d := positive hG F.large
  have lim : Tendsto (fixedRate F) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/40)).comp (F.above hG)
  obtain ⟨m,hm⟩ := eventually_atTop.mp ((uniform F hd).and
    ((lim.eventually_le_const (show 0<ε/128*d by positivity)).and
      (((F.above hG).eventually_ge_atTop 2).and
       ((F.above hG).eventually_ge_atTop (16*d/ε)))))
  filter_upwards [eventually_ge_atTop m] with k hk b N hN hNb v T ht
  have accurate' (i) (hi : k ≤ i) (hj : i ≤ N) := (hm i (hk.trans hi)).1 b (hj.trans hNb)
  have read (i) (hi : k ≤ i) (hj : i ≤ N) :=
    (accurate' i hi hj).2.2 _ _ _ T ht hi hj
  have H' (i) (hj : i ≤ N) : H (F.levels b) i = F.grid i := F.hat _ _ (hj.trans hNb)
  have high (i) (hi : k ≤ i) (hj : i ≤ N) : H (F.levels b) i/4 ≤ Z T i := by
    have hlo : H (F.levels b) i/2 ≤ (T i).beta := (ht.prices _ hi hj).2.1
    have hx := abs_le.mp (read i hi hj)
    linarith [(accurate' i hi hj).1,(hm i (hk.trans hi)).2.2.1,H' i hj]
  refine ⟨ht,hN,Native.top ht,realized ht,fun i hi hj => (accurate' i hi hj).2.1 _,
    fun i hi hj => tested ht hi hj ((accurate' i hi hj).2.1 v)
      (accurate' i hi hj).1 (half_pos (rate_pos ..)),
    read,high,?_,?_⟩
  · intro i hi hj
    have hbi := hj.trans_le hNb
    have lower := high i hi hj.le
    have hx : 0 < Z T i := lt_of_lt_of_le (by
      linarith [H' i hj.le,(hm i (hk.trans hi)).2.2.1]) lower
    have eq : d = (SU.group n).slopeConstant * width (F.levels b) i := by
      unfold width
      rw [F.block _ _ hbi]
    apply within hG he he' hx eq
    · have hlim := (div_le_iff₀ he).mp (hm i (hk.trans hi)).2.2.2
      rw [H' i hj.le] at lower
      linarith [mul_le_mul_of_nonneg_left lower he.le]
    have cost := (ht.persists _ hi hj).drift
    rw [F.block _ _ hbi,F.params _ _ hbi] at cost
    have hstep : |(T (i+1)).beta-(T i).beta-d| ≤ ε/64*d :=
      cost.trans (low.trans (mul_le_mul_of_nonneg_right (by nlinarith) dpos.le))
    have lhs := read i hi hj.le
    have rhs := read (i+1) (by omega) hj
    rw [present F hbi.le] at lhs
    rw [present F hbi] at rhs
    have hx' := abs_le.mp (lhs.trans (hm i (hk.trans hi)).2.1)
    have hy' := abs_le.mp (rhs.trans (hm _ (by omega)).2.1)
    rw [abs_le]
    constructor <;> linarith [abs_le.mp hstep]
  have cost := abs_le.mp (telescope ht hN)
  have err := abs_le.mp (read k le_rfl hN)
  rw [abs_le]
  constructor <;> linarith

def StartAt (F : PrefixFamily p L) (ε : ℝ) : Prop :=
  ∀ᶠ β : ℝ in atTop, ∃ N k, F.grid N ≤ β ∧ β < F.grid (N+1) ∧ k < N ∧
    ε*β/4 ≤ F.grid k ∧ F.grid k ≤ ε*β/2 ∧
    |((N-k:ℕ):ℝ)*rise (SU.group n) L-β| ≤ ε*β ∧
    ∀ v, ∃ T : Trail (F.levels (N+1)) v,
      Track (F.R (N+1)) (ε*(SU.group n).slopeConstant) N k v T ∧ (T N).beta=β

def EndAt (F : PrefixFamily p L) (ε : ℝ) : Prop :=
  ∀ᶠ z : ℝ in atTop, ∃ k, F.grid k ≤ z ∧ z < F.grid (k+1) ∧
    ∀ N, k ≤ N → ∀ v, ∃ T : Trail (F.levels N) v,
      Track (F.R N) (ε*(SU.group n).slopeConstant) N k v T ∧ Z T k=z

theorem fixed_flow (hd : ∀ b, Delayed (F.levels b)) (he : 0 < ε) (he' : ε ≤ 1/4)
    (low : (p.profile p.first).drift ≤ ε^2/64 * rise (SU.group n) L) :
    StartAt F ε ∧ EndAt F ε := by
  classical
  haveI := SU.connected n
  have hG := SU.simple n
  let d := rise (SU.group n) L
  have hp : 0 < d := positive hG F.large
  have mono : StrictMono F.grid := strictMono_nat_of_lt_succ fun i => by
    rw [F.next]
    exact lt_add_of_pos_right _ hp
  obtain ⟨m,hm⟩ := eventually_atTop.mp ((fixed_tracks F hd he he' low).and
    ((uniform F hd).and ((F.above hG).eventually_ge_atTop (F.bar+d+2))))
  constructor
  · filter_upwards [F.fraction_window hG he he' low,
      eventually_ge_atTop (4*F.grid m/ε)] with β hβ big
    obtain ⟨N,k,h₁,h₂,hk,h₃,h₄,span,window⟩ := hβ
    have eq (i) (hi : i ≤ N+1) : H (F.levels (N+1)) i = F.grid i := F.hat _ _ hi
    rw [eq _ (by omega)] at h₁ h₃ h₄
    rw [eq _ le_rfl] at h₂
    have mk : m ≤ k := mono.le_iff_le.mp (by linarith [(div_le_iff₀ he).mp big])
    refine ⟨N,k,h₁,h₂,hk,h₃,h₄,span,fun v => ?_⟩
    obtain ⟨T,ht,hbare,_⟩ := window v
    exact ⟨T,(hm _ mk).1 _ _ hk.le (Nat.le_succ _) v T ht,hbare⟩
  filter_upwards [eventually_ge_atTop (F.grid m)] with z hz
  have ex := ((F.above hG).eventually_gt_atTop z).exists
  let j := Nat.find ex
  have above : z < F.grid j := Nat.find_spec ex
  have mj : m < j := mono.lt_iff_lt.mp (hz.trans_lt above)
  let k := j-1
  have below := le_of_not_gt (Nat.find_min ex (show k < j by omega))
  rw [show j=k+1 by omega] at above
  refine ⟨k,below,above,fun N hN v => ?_⟩
  obtain ⟨track,accurate',high⟩ := hm k (by omega)
  have hc := accurate' N hN
  have bar : (F.levels N).clock.bar=F.bar := by
    have h := F.hat N 0 (Nat.zero_le _)
    simpa [H,Calendar.hatBeta] using h
  have floor : floorBeta (F.levels N) k = (F.grid k+F.bar)/2 := by
    rw [floorBeta,bar,F.scale N k hN]
    unfold grid rise
    ring
  have ceil : ceilBeta (F.levels N) k = 2*F.grid k - F.bar := by
    rw [ceilBeta,bar,F.scale N k hN]
    unfold grid rise
    ring
  rw [F.next] at above
  change z < F.grid k + d at above
  obtain ⟨T,ht,out⟩ := shoot hG (F.paid N) (F.ready N) hc hN v (z:=z)
    (by linarith [hc.1]) (by linarith [hc.1])
  exact ⟨T,track N N hN le_rfl v T ht,out⟩

#print axioms fixed_tracks
#print axioms fixed_flow

end YM.HS.Flux
