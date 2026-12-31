import Calibrate
import Flow

/-!
Physical one-plaquette reading. Inputs are a uniform error on a single
represented step and an asymptotic estimate of the actual normalized
variance on a buffered interval. These are mathematical hypotheses.
-/
set_option autoImplicit false
noncomputable section

namespace YM.HS

open Filter Lattice RG RG.Supply RG.Shoot
open scoped Topology

namespace Calibration

variable {a : Calibration} {K x y H q d : ℝ}

/-- The drift in the represented inverse noise strength. -/
def RawStep (a : Calibration) (r : ℕ) (q d K H x y : ℝ) : Prop :=
  |x-y+d-a.C r+a.C (r+1) - (q*d+a.E r-a.E (r+1))/y| ≤ K/H^2

def majorant (K q d : ℝ) : ℝ := 3*K+8*K*d+16*K*|q*d|+4*cost K

private lemma useful (hk : 0 ≤ K) (hd : 0 < d) :
    2*K ≤ majorant K q d ∧ 4*cost K ≤ majorant K q d ∧
    K+8*K*d+16*K*|q*d| ≤ majorant K q d := by
  have hc := cost_nn hk
  unfold majorant
  have hp : 0 ≤ K*|q*d| := by positivity
  exact ⟨by nlinarith,by nlinarith,by nlinarith⟩

lemma e_small (u : a.Bounded K) (r : ℕ) (large : 8*K ≤ H) (hx : H/2 ≤ x) :
    |a.E r/x| ≤ 2*K/H ∧ 2*K/H ≤ K := by
  have hk := u.one
  have hh : 0 < H := by linarith
  have hp : 0 < x := by linarith
  rw [abs_div,abs_of_pos hp,div_le_div_iff₀ hp hh, div_le_iff₀ hh]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right (u.E r) hh.le]
  · nlinarith

lemma aux_close (u : a.Bounded K) (r : ℕ) (large : 8*K ≤ H) (hx : H/2 ≤ x) :
    |a.aux r x - x| ≤ 2*K := by
  unfold aux
  have h := e_small u r large hx
  apply abs_le.mpr
  constructor <;> linarith [abs_le.mp (u.C r),abs_le.mp (h.1.trans h.2)]

private lemma divisor {z w A D : ℝ} (hh : 0 < H) (hz : H/2 ≤ z) (hw : H/4 ≤ w)
    (h : |w-z| ≤ D) : |A/z-A/w| ≤ 8*|A| * D/H^2 := by
  have zp : 0 < z := by linarith
  have wp : 0 < w := by linarith
  have hn : 0 ≤ D := (abs_nonneg _).trans h
  have he : H^2 ≤ 8*(z*w) := by
    nlinarith [mul_le_mul hz hw (by linarith : 0 ≤ H/4) zp.le]
  have hi : |w-z|/(z*w) ≤ 8*D/H^2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul h he (sq_nonneg _) hn]
  rw [show A/z-A/w=A*(w-z)/(z*w) by field_simp,
    abs_div,abs_mul,abs_of_pos (mul_pos zp wp),mul_div_assoc]
  exact (mul_le_mul_of_nonneg_left hi (abs_nonneg _)).trans_eq (by ring)

lemma converted (u : a.Bounded K) (r : ℕ) (large : 8*K ≤ H) (hd : 0 < d)
    (hx : H/2 ≤ x) (hy : H/2 ≤ y) (rough : |y-x| ≤ 2*d)
    (raw : a.RawStep r q d K H x y) :
    |a.aux (r+1) x-a.aux r y+d-q*d/a.aux r y| ≤ majorant K q d/H^2 := by
  have hk := u.one
  have hh : 0 < H := by linarith
  have hz := aux_close u r large hy
  have low : H/4 ≤ a.aux r y := by linarith [abs_le.mp hz]
  have e₁ : |a.E (r+1)/x-a.E (r+1)/y| ≤ 8*K*d/H^2 := by
    have H₁ : 0 < x := by linarith
    have H₂ : 0 < y := by linarith
    have small : H^2 ≤ 4*(x*y) := by
      nlinarith [mul_le_mul hx hy (by linarith : 0 ≤ H/2) H₁.le]
    rw [show a.E (r+1)/x-a.E (r+1)/y=a.E (r+1)*(y-x)/(x*y) by field_simp,
      abs_div,abs_mul,abs_of_pos (mul_pos H₁ H₂),div_le_div_iff₀ (by positivity) (by positivity)]
    have he := mul_le_mul (u.E (r+1)) rough (abs_nonneg _) (by linarith)
    exact (mul_le_mul he small (sq_nonneg _) (by nlinarith)).trans_eq (by ring)
  have e₂ : |q*d/y-q*d/a.aux r y| ≤ 16*K*|q*d|/H^2 :=
    (divisor hh hy low hz).trans_eq (by ring)
  have end₀ := (useful (q:=q) (by linarith : 0 ≤ K) hd).2.2
  refine le_trans ?_ (div_le_div_of_nonneg_right end₀ (sq_nonneg H))
  unfold RawStep at raw
  unfold aux at *
  apply abs_le.mpr
  obtain ⟨a₁,a₂⟩ := abs_le.mp raw
  obtain ⟨b₁,b₂⟩ := abs_le.mp e₁
  obtain ⟨c₁,c₂⟩ := abs_le.mp e₂
  constructor
  · linear_combination a₁+b₁+c₁
  · linear_combination a₂+b₂+c₂

end Calibration

namespace PrefixFamily

variable {G : Gauge} {p : Sheet G} {L : Side} (F : PrefixFamily p L)

/-- This uses only the actual variance, the number of previous blockings
and the predetermined calibration. -/
def plaquette (a : Calibration) : F.Readings :=
  fun N _ i u => a.read (N-i) (Native.variance u)

def auxiliary (a : Calibration) : F.Readings :=
  fun N _ i u => a.aux (N-i) u.beta

/-- Two uniform analytic estimates with their domains of validity.
The drift is for arbitrary admitted segments. The variance may require
an additional stretch of coarser levels. -/
structure Estimates (a : Calibration) (q K : ℝ) (s : ℕ) : Prop where
  bounded : a.Bounded K
  drift N v k (T : Trail (F.levels N) v) : s ≤ k → Competes (F.R N) v N k T →
    ∀ i, k ≤ i → i < N → a.RawStep (N-(i+1)) q (rise G L) K (F.grid i)
      (T i).beta (T (i+1)).beta
  response : ∀ᶠ m : ℕ in atTop, ∃ t : ℕ, m ≤ t ∧ ∀ N v, t ≤ N → ∀ T : Trail (F.levels N) v,
    Competes (F.R N) v N m T → ∀ i, t ≤ i → i ≤ N →
      a.Accurate (N-i) K (T i).beta (Native.variance (T i))

variable {F} {a : Calibration} {K q : ℝ} {s : ℕ}

private lemma band_lower {N v k : ℕ} {T : Trail (F.levels N) v}
    (h : Competes (F.R N) v N k T) {i : ℕ} (hi : k ≤ i) (hj : i ≤ N) :
    F.grid i/2 ≤ (T i).beta := by
  rw [show F.grid i = H (F.levels N) i from (F.hat N i hj).symm]
  exact (h.prices i hi hj).2.1

theorem Estimates.flat (hG : G.Simple) (u : F.Estimates a q K s) :
    ∃ r : ℕ, F.LocalBounds (F.auxiliary a) q (a.C 0) (Calibration.majorant K q (rise G L)) r := by
  have hd := positive hG F.large
  have hk := u.bounded.one
  have hb := (Calibration.useful (q:=q) (by linarith : 0 ≤ K) hd).1
  obtain ⟨n,hn⟩ := eventually_atTop.1 ((F.above hG).eventually_ge_atTop (8*K))
  refine ⟨max s n,by linarith,?_,?_,?_⟩
  · intro N v k T hk h i hi hj
    exact (Calibration.aux_close u.bounded (N-i) (hn i (by omega))
      (band_lower h hi hj)).trans hb
  · intro N v k T h₁ h kj
    unfold auxiliary Calibration.aux
    rw [Nat.sub_self,show (T N).beta + a.C 0 + a.E 0/(T N).beta - (T N).beta - a.C 0 =
      a.E 0/(T N).beta by ring]
    have hp : 0 < F.grid N := lt_trans zero_lt_one (F.grid_pos hG N)
    exact (Calibration.e_small u.bounded 0 (hn N (by omega)) (band_lower h kj le_rfl)).1.trans
      (div_le_div_of_nonneg_right hb hp.le)
  intro N v k T h₁ h i hi hj
  have hy : F.grid i/2 ≤ (T (i+1)).beta := by
    have H := band_lower h (Nat.le_succ_of_le hi) hj
    rw [F.next] at H
    linarith
  have rough : |(T (i+1)).beta-(T i).beta| ≤ 2*rise G L := by
    have r := (h.persists i hi hj).drift.trans (F.drift N i hj)
    rw [F.block _ _ hj] at r
    change |(T (i+1)).beta-(T i).beta-rise G L| ≤ rise G L/4 at r
    apply abs_le.mpr
    constructor <;> linarith [abs_le.mp r]
  unfold auxiliary
  rw [show N-i = N-(i+1)+1 by omega]
  exact Calibration.converted u.bounded (N-(i+1)) (hn i (by omega)) hd
    (band_lower h hi hj.le) hy rough (u.drift N v k T (by omega) h i hi hj)

theorem Estimates.attachment (hG : G.Simple) (u : F.Estimates a q K s) :
    F.Attached (F.auxiliary a) (F.plaquette a) (Calibration.majorant K q (rise G L)) := by
  have hd := positive hG F.large
  have hk := u.bounded.one
  have h₀ : 0 ≤ K := by linarith
  have hn := Calibration.cost_nn h₀
  have hb := (Calibration.useful (q:=q) h₀ hd).2.1
  obtain ⟨b,hb'⟩ := eventually_atTop.1 ((F.above hG).eventually_ge_atTop (12*K))
  filter_upwards [u.response,eventually_ge_atTop b] with m hm ha
  obtain ⟨t,mt,ht⟩ := hm
  refine ⟨t,mt,?_⟩
  intro N v hN T h i hi hj
  have hmi := mt.trans hi
  have high := hb' i (ha.trans hmi)
  have lower := band_lower h hmi hj
  have pos := (Native.physical hG h i hmi hj).2.2.2.2.2
  refine (Calibration.calibrated u.bounded _ (by linarith) pos (ht N v hN T h i hi hj)).trans ?_
  have hI : 0 < F.grid i := by linarith
  have hT : 0 < (T i).beta := by linarith
  refine le_trans ?_ (div_le_div_of_nonneg_right hb (sq_nonneg _))
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have l : F.grid i ^2 ≤ 4*(T i).beta^2 := by nlinarith
  exact (mul_le_mul_of_nonneg_left l hn).trans_eq (by ring)

/-- Conditional reduction from represented drift and the expansion of a
single native response. No calibration uses a beta in the measurement. -/
theorem plaquette_flow (hG : G.Simple) (u : F.Estimates a q K s) :
    ∃ C : ℝ, 1 ≤ C ∧ rise G L ≤ C ∧ |a.C 0| ≤ C ∧ ∃ m t : ℕ, m ≤ t ∧ ∀ᶠ β : ℝ in atTop,
      F.Flow (F.plaquette a) q (a.C 0) C m t β := by
  obtain ⟨r,h⟩ := u.flat hG
  exact measured_flow hG h (u.attachment hG)

#print axioms plaquette_flow

end PrefixFamily
end YM.HS
