import Tuning

/-!
Two quantifier orders for the weak trajectory. The shot trial attains
a prescribed weak response exactly. The other trial starts at any
sufficiently large prescribed bare parameter. It covers an asymptotically
full fraction of the one-loop length.
-/

set_option autoImplicit false
noncomputable section

namespace YM.HS.Flux

open Filter MeasureTheory Lattice Wilson RG RG.Shoot Native
open scoped Matrix.Norms.Frobenius InnerProductSpace Topology

variable {G : Gauge} {a : Levels G} {R : Recipe a}

def length (a : Levels G) (k N : ℕ) := Real.log (a.S.a k / a.S.a N)

lemma mesh (a : Levels G) (k N : ℕ) : length a k N = a.S.scale N - a.S.scale k := by
  rw [length,Real.log_div (a.S.a_pos _).ne' (a.S.a_pos _).ne',
    Schedule.scale,Schedule.scale,Real.log_inv,Real.log_inv]
  ring

/-- All conclusions concern the same trial, including the pointwise
push in Competes and the unshifted inverse at each reached level. -/
structure Track (R : Recipe a) (ε : ℝ) (N k v : ℕ) (T : Trail a v) : Prop where
  valid : Competes R v N k T
  bottom : k ≤ N
  law_top : law (T N) = Wilson.law G (a.S.side N v) (T N).beta
  inverse (i : ℕ) : k ≤ i → i ≤ N →
    ∃ hp : IsProbabilityMeasure (law (T i)),
      letI := hp
      Weak.Signal (law (T i)) (Weak.signal (law (T i))) ∧
      ∃! u, Weak.Inverse (law (T i)) (Weak.elementary G (a.S.side i v)) u ∧
        ⟪u,Weak.grad (law (T i)) (Weak.elementary G (a.S.side i v))⟫_ℝ =
          Native.variance (T i)
  chosen (i : ℕ) : k ≤ i → i ≤ N → Fit a i (rotor a v i) v
  panel (i : ℕ) : k ≤ i → i ≤ N → Tested a i v (rotor a v i) (rate a i/2)
  proximity (i : ℕ) : k ≤ i → i ≤ N → |Z T i - (T i).beta| ≤ rate a i
  high (i : ℕ) : k ≤ i → i ≤ N → H a i/4 ≤ Z T i
  step (i : ℕ) : k ≤ i → i < N → GoodStep a ε i (Z T i) (Z T (i+1))
  span : |(T N).beta - G.slopeConstant * length a k N - Z T k| ≤ charge a N + rate a k

lemma telescope {N k v} {T : Trail a v} (h : Competes R v N k T) (hk : k ≤ N) :
    |(T N).beta - G.slopeConstant * length a k N - (T k).beta| ≤ charge a N := by
  have H (i) (hi : k ≤ i) (hj : i ≤ N) :
      |(T i).beta - (H a i-H a k) - (T k).beta| ≤ charge a i := by
    induction i,hi using Nat.le_induction with
    | base => simpa using charge_nonneg a k
    | succ i hi ih =>
      have he := abs_le.mp (h.persists i hi hj).drift
      have hh := abs_le.mp (ih (Nat.le_of_succ_le hj))
      rw [charge,h_step,abs_le]
      constructor <;> linarith
  rw [mesh, show G.slopeConstant * (a.S.scale N - a.S.scale k) =
    YM.HS.H a N - YM.HS.H a k by unfold YM.HS.H Calendar.hatBeta; ring]
  exact H N hk le_rfl

variable [PreconnectedSpace G.El]

theorem tracks (hG : G.Simple) (h : ∀ᶠ j in atTop, Accurate R j)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ N, k ≤ N → ∀ v (T : Trail a v),
      Competes R v N k T → Track R ε N k v T := by
  obtain ⟨m,hm⟩ := eventually_atTop.mp (h.and
    ((every_step hG h he).and ((h_top a hG).eventually_ge_atTop 2)))
  filter_upwards [eventually_ge_atTop m] with k hk N hN v T hT
  have reading (i) (hi : k ≤ i) (hj : i ≤ N) :=
    (hm i (hk.trans hi)).1.2.2 _ _ _ T hT hi hj
  refine ⟨hT,hN,Native.top hT,realized hT,fun i hi _ => (hm i (hk.trans hi)).1.2.1 _,
    fun i hi hj => tested hT hi hj ((hm i (hk.trans hi)).1.2.1 v)
      (hm i (hk.trans hi)).1.1 (half_pos (rate_pos a i)),
    reading,?_,fun i hi hj => (hm i (hk.trans hi)).2.1 _ _ _ T hT hi hj,?_⟩
  · intro i hi hj
    have low : H a i/2 ≤ (T i).beta := (hT.prices i hi hj).2.1
    have top := hm i (hk.trans hi)
    have err := abs_le.mp (reading i hi hj)
    linarith [top.1.1,top.2.2]
  have cost := abs_le.mp (telescope hT hN)
  have err := abs_le.mp (reading k le_rfl hN)
  rw [abs_le]
  constructor <;> linarith

def FixedTarget (R : Recipe a) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ z : ℝ in atTop,
    ∃ k, H a k ≤ z ∧ z < H a (k+1) ∧ ∀ N, k ≤ N → ∀ v,
      ∃ T : Trail a v, Track R ε N k v T ∧ Z T k = z

theorem fixed_target (hG : G.Simple) (hd : Drifting a)
    (ready : ∀ N v, R.Issues N v) (h : ∀ᶠ j in atTop, Accurate R j) :
    FixedTarget R := by
  classical
  intro ε he
  obtain ⟨m,hm⟩ := eventually_atTop.mp (h.and ((tracks hG h he).and
    ((allowance_small a hG (by norm_num : (0:ℝ)<1/4)).and
     ((h_top a hG).eventually_ge_atTop (4*a.clock.bar+4)))))
  filter_upwards [eventually_ge_atTop (H a m)] with z hz
  have ex := ((h_top a hG).eventually_gt_atTop z).exists
  let j := Nat.find ex
  have high : z < H a j := Nat.find_spec ex
  have above : m < j := (h_mono a hG).lt_iff_lt.mp (hz.trans_lt high)
  let k := j-1
  have low : H a k ≤ z := le_of_not_gt (Nat.find_min ex (show k < j by omega))
  rw [show j=k+1 by omega] at high
  obtain ⟨ha,htrack,hstep,hbar⟩ := hm k (by omega)
  have step : H a (k+1) - H a k ≤ H a k/4 := by
    unfold YM.HS.allowance at hstep
    linarith [charge_nonneg a k]
  have he₁ : floorBeta a k = (H a k + a.clock.bar)/2 := by
    unfold floorBeta H Calendar.hatBeta
    ring
  have he₂ : ceilBeta a k = 2*H a k - a.clock.bar := by
    unfold ceilBeta H Calendar.hatBeta
    ring
  refine ⟨k,low,high,fun N hN v => ?_⟩
  obtain ⟨T,ht,hz'⟩ := shoot hG hd ready ha hN v (z:=z)
    (by linarith [ha.1,a.clock.bar_pos]) (by linarith [ha.1,a.clock.bar_pos])
  exact ⟨T,htrack N hN v T ht,hz'⟩

def PrescribedStart (R : Recipe a) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ j₀, ∀ᶠ β : ℝ in atTop, ∃ N k,
    H a N ≤ β ∧ β < H a (N+1) ∧ j₀ < k ∧ k < N ∧
    |G.slopeConstant * length a k N - β| ≤ ε*β ∧
    ∀ v, ∃ T : Trail a v, Track R ε N k v T ∧ (T N).beta = β ∧ Z T k ≤ ε*β

theorem prescribed_start (hG : G.Simple)
    (ready : ∀ N v, R.Issues N v) (h : ∀ᶠ j in atTop, Accurate R j) :
    PrescribedStart R := by
  intro ε he j₀
  let e := min (ε/4) (1/4)
  have hp : 0 < e := by unfold e; positivity
  obtain ⟨m,hm⟩ := eventually_atTop.mp ((tracks hG h he).and h)
  filter_upwards [prescribed hG ready hp (max j₀ m),
    eventually_ge_atTop (2/ε),eventually_gt_atTop (0:ℝ)] with β hx hb hpβ
  obtain ⟨N,k,hN,hβ,hk,hkn,_,_,_,small,span,window⟩ := hx
  have pos : 0 < H a N := zero_lt_one.trans (a.fits.delayed N)
  have strict : k < N := (h_mono a hG).lt_iff_lt.mp
    (by linarith [mul_le_mul_of_nonneg_right (show e ≤ 1/4 from min_le_right ..) pos.le]
      : H a k < H a N)
  have hs : e * H a N ≤ ε/4*β :=
    mul_le_mul (min_le_left ..) hN pos.le (by positivity)
  have hm' := hm k (by omega)
  refine ⟨N,k,hN,hβ,by omega,strict,?_,fun v => ?_⟩
  · rw [mesh]
    exact span.trans (mul_le_mul_of_nonneg_right
      ((min_le_left ..).trans (show ε/4 ≤ ε by linarith)) hpβ.le)
  obtain ⟨T,ht,hbare,_⟩ := window v
  have high : (T k).beta ≤ 2*H a k := (ht.prices _ le_rfl hkn).2.2
  have err := abs_le.mp (hm'.2.2.2 _ _ _ T ht le_rfl hkn)
  exact ⟨T,hm'.1 N hkn v T ht,hbare,by
    linarith [hm'.2.1,(div_le_iff₀ he).mp hb]⟩

omit [PreconnectedSpace G.El] in
theorem asymptotic_length (hG : G.Simple) (ε z : ℝ) (he : 0 < ε) :
    ∀ᶠ N in atTop, ∀ k v (T : Trail a v) (δ : ℝ), Track R δ N k v T →
      Z T k = z → |G.slopeConstant*length a k N-(T N).beta| ≤ ε*(T N).beta := by
  filter_upwards [charge_small a hG (show 0<ε/4 by positivity),
    (h_top a hG).eventually_ge_atTop (4*(|z|+1)/ε)] with N h₁ h₂ k v T δ ht hz
  have hh : H a N/2 ≤ (T N).beta := (ht.valid.prices N ht.bottom le_rfl).2.1
  have top := (div_le_iff₀ he).mp h₂
  have below := mul_le_mul_of_nonneg_left hh he.le
  have rate' : rate a k ≤ 1 := by
    refine le_of_pow_le_pow_left₀ (n:=40) (by decide) zero_le_one ?_
    rw [rate_inv,one_pow]
    exact inv_le_one_of_one_le₀ (a.fits.delayed k).le
  have h := abs_le.mp ht.span
  rw [hz] at h
  rw [abs_le]
  constructor <;> linarith [le_abs_self z,neg_le_abs z]

#print axioms fixed_target
#print axioms prescribed_start
#print axioms asymptotic_length

end YM.HS.Flux
