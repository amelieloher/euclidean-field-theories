import Slope
import Plaquette
import Signal

/-!
Physical units for the conditional step. The numerical factor multiplying
the logarithm is determined by the two-loop input. Neither the two-loop
Ward argument nor the estimates in the formal interface are axiomatized.
-/
set_option autoImplicit false
noncomputable section

namespace YM.HS.SU

open Filter Lattice RG RG.Supply RG.Shoot PrefixFamily MeasureTheory
open scoped Topology InnerProductSpace

/-- Ratio of the proposed second coefficient to the first, with infrared sign. -/
def ratio (n : ℕ) := -(51/121 : ℝ) * (group n).slopeConstant

theorem units (n : ℕ) (L : Side) :
    rise (group n) L = 11*((n:ℝ)+2)^2/(12*Real.pi^2)*Real.log L.val ∧
    ratio n*rise (group n) L = -17*((n:ℝ)+2)^4/(48*Real.pi^4)*Real.log L.val := by
  unfold ratio rise
  rw [slope]
  exact ⟨rfl,by ring⟩

variable {n : ℕ} {p : Sheet (group n)} {L : Side} {F : PrefixFamily p L}
  {N i : ℕ} {C β W w : ℝ}

lemma mesh (F : PrefixFamily p L) (hi : i ≤ N) :
    Real.log ((F.levels N).S.a i/(F.levels N).S.a N) =
      ((N-i:ℕ):ℝ)*Real.log L.val := by
  rw [Real.log_div ((F.levels N).S.a_pos i).ne' ((F.levels N).S.a_pos N).ne',
    Nat.cast_sub hi]
  have hi' := F.scale N i hi
  have hn := F.scale N N le_rfl
  rw [Schedule.scale,Real.log_inv] at hi' hn
  linarith

private lemma clock (F : PrefixFamily p L) (hc : 1 ≤ C) (hcd : rise (group n) L ≤ C)
    (hcw : |W| ≤ C) (hi : i ≤ N) (hb : 0 < β) (hw : 0 < w)
    (e : |((N-i:ℕ):ℝ)*rise (group n) L - (D (ratio n) β - D (ratio n) w + W)| ≤
      C/F.grid i + 2*rise (group n) L + 3*C) :
    |Real.log ((F.levels N).S.a i/(F.levels N).S.a N) -
      ((β-w)/(group n).slopeConstant - 51/121 * Real.log (β/w))| ≤
      7*C/(group n).slopeConstant := by
  have hp := Gauge.slopeConstant_pos (simple n)
  have he := div_le_self (by linarith : 0 ≤ C) (F.grid_pos (simple n) i).le
  rw [mesh F hi,Real.log_div hb.ne' hw.ne',le_div_iff₀ hp, ← abs_of_pos hp, ← abs_mul]
  rw [abs_of_pos hp]
  unfold ratio D rise at *
  rw [sub_mul,sub_mul,div_mul_cancel₀ _ hp.ne']
  exact abs_le.mpr (by constructor <;> linarith [abs_le.mp e,abs_le.mp hcw])

/-- The measured physical crossing assertion for every sufficiently high
threshold, using the native schedule, calibration and law. -/
def Window (F : PrefixFamily p L) (a : Calibration) (C : ℝ) (m t : ℕ) (β : ℝ) : Prop :=
  let d := rise (group n) L
  let q := ratio n
  ∃ N : ℕ, t ≤ N ∧ (∀ i, t ≤ i → i < N → Y q (F.grid i) < β) ∧
    β ≤ Y q (F.grid N) ∧ ∀ v, ∃ T : Trail (F.levels N) v,
      let z := fun i => a.read (N-i) (Native.variance (T i))
      Competes (F.R N) v N m T ∧ (T N).beta = β ∧
      Native.law (T N) = Wilson.law (group n) ((F.levels N).S.side N v) β ∧
      (∀ i, i ≤ N → ((F.levels N).S.side i v).val = 4*(F.M+v+1)*L.val^i) ∧
      (∀ i, m ≤ i → i ≤ N → IsProbabilityMeasure (Native.law (T i)) ∧
        0 < Native.variance (T i) ∧
        ∃ hp : IsProbabilityMeasure (Native.law (T i)),
          letI := hp
          let P := Weak.elementary (group n) ((F.levels N).S.side i v)
          ∃! u, Weak.Inverse (Native.law (T i)) P u ∧
            ⟪u,Weak.grad (Native.law (T i)) P⟫_ℝ = Native.variance (T i)) ∧
      |z N - β - a.C 0| ≤ C/F.grid N ∧
      (∀ i, t ≤ i → i ≤ N → F.grid i/4 ≤ z i ∧ z i ≤ 4*F.grid i ∧
        |z i - (T i).beta| ≤ C ∧ |z i - Y q (F.grid i)| ≤ 13*C ∧
        |D q (z i) - D q β - a.C 0 + ((N-i:ℕ):ℝ)*d| ≤ C/F.grid i) ∧
      (∀ i, t ≤ i → i < N → Increment q d C (z i) (z (i+1))) ∧
      (∀ w, max (Y q (F.grid m)) (Y q (F.grid t))+13*C ≤ w → w < z N →
        ∃ i, t ≤ i ∧ i < N ∧ z i ≤ w ∧ (∀ j, i < j → j ≤ N → w < z j) ∧
          |Real.log ((F.levels N).S.a i/(F.levels N).S.a N) -
            ((β-w)/(group n).slopeConstant - 51/121 * Real.log (β/w))| ≤
            7*C/(group n).slopeConstant)

/-- Conditional only on the family and the stated analytic estimates.
The Lie group, trajectory, law, calibration and crossing use the same data. -/
theorem weak_flow {a : Calibration} {K : ℝ} {s : ℕ}
    (u : F.Estimates a (ratio n) K s) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ m t : ℕ, m ≤ t ∧ ∀ᶠ β : ℝ in atTop, Window F a C m t β := by
  obtain ⟨C,hc,hcd,hcw,m,t,mt,run⟩ := plaquette_flow (simple n) u
  refine ⟨C,hc,m,t,mt,?_⟩
  filter_upwards [run,eventually_gt_atTop (0:ℝ)] with β flow hb
  obtain ⟨N,tN,first,last,get⟩ := flow
  refine ⟨N,tN,first,last,?_⟩
  intro v
  obtain ⟨T,trial,top,side,bare,steps,inc,cross⟩ := get v
  refine ⟨T,trial,top,?_,side,?_,bare,steps,inc,?_⟩
  · rw [Native.top trial,top]
  · intro j hj hjN
    have facts := Native.physical (simple n) trial j hj hjN
    haveI := connected n
    haveI := facts.2.2.1
    exact ⟨facts.2.2.1,facts.2.2.2.2.2,facts.2.2.1,
      Weak.elementary_inverse (Native.positive trial j hj hjN)⟩
  intro w low high
  obtain ⟨i,hi,iN,below,above,e⟩ := cross w low high
  have hw : 0 < w :=
    (div_pos (lt_trans zero_lt_one (F.grid_pos (simple n) i)) (by norm_num : (0:ℝ) < 4)).trans_le
      ((steps i hi iN.le).1.trans below)
  exact ⟨i,hi,iN,below,above,clock F hc hcd hcw iN.le hb hw e⟩

#print axioms units
#print axioms weak_flow

end YM.HS.SU
