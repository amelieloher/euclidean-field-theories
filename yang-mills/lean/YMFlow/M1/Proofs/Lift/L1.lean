module

public import YMFlow.M1.Defs.Fourier
public import YMFlow.M1.Proofs.Lift.Lat
import YMFlow.Lib.Haar.Haar03
public import YMFlow.Lib.Misc.Misc13
public import YMFlow.Lib.Series.Series03
import YMFlow.Lib.Torus.Torus02

/-!
# Lift: kernels on `ℓ¹` fields, Fourier transforms of `ℓ¹` fields (helper of Lift)

A kernel with bounded absolute column sums maps `ℓ¹` to `ℓ¹`; the Fourier transform of an `ℓ¹` field
is bounded by its norm; truncations of an `ℓ¹` field converge in `ℓ¹`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Lift

open YMFlow Filter
open scoped ENNReal NNReal

theorem ColB.act_sub {J : Kern} {M : ℝ} (hJ : Lib.Series.ColB J M) (B B' : Field ℤ ℝ)
    (hB : Summable fun f => |B f|) (hB' : Summable fun f => |B' f|) :
    J.act (B - B') = J.act B - J.act B' := by
  funext e
  simp only [Kern.act, Pi.sub_apply, smul_eq_mul, mul_sub]
  exact Summable.tsum_sub ((hJ.act_summable B hB e).of_abs) ((hJ.act_summable B' hB' e).of_abs)

/-! ## Fourier transforms of `ℓ¹` fields -/

/-! ## Truncations -/

theorem trunc_summable (S : Finset (Link ℤ)) (B : Field ℤ ℝ) :
    Summable fun e => |Lib.Misc.truncF S B e| := by
  refine summable_of_hasFiniteSupport ?_
  refine (S.finite_toSet).subset fun e he => ?_
  have : e ∈ S := by
    by_contra h'
    apply he
    simp [Lib.Misc.truncF_apply, h']
  exact this

theorem tendsto_trunc (B : Field ℤ ℝ) :
    Tendsto (fun S : Finset (Link ℤ) => ∑' e, |(B - ⇑(Lib.Misc.truncF S B)) e|) atTop (nhds 0) := by
  have h := tendsto_tsum_compl_atTop_zero (fun e => |B e|)
  refine h.congr fun S => ?_
  refine (tsum_subtype {e : Link ℤ | e ∉ S} (fun e => |B e|)).trans ?_
  refine tsum_congr fun e => ?_
  by_cases he : e ∈ S
  · simp [Set.indicator, Lib.Misc.truncF_apply, he]
  · simp [Set.indicator, Lib.Misc.truncF_apply, he]

theorem summable_sub_trunc (S : Finset (Link ℤ)) (B : Field ℤ ℝ) (hB : Summable fun e => |B e|) :
    Summable fun e => |(B - ⇑(Lib.Misc.truncF S B)) e| := by
  refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun e => ?_) (hB.add (trunc_summable S B))
  simpa [Pi.sub_apply] using abs_sub _ _

/-- A family of `ℓ¹` fields whose distance to the limit is bounded by `M` times the tail of `B`. -/
theorem tendsto_fourier_of_bound {A : Finset (Link ℤ) → Field ℤ ℝ} {A0 B : Field ℤ ℝ}
    (hA : ∀ S, Summable fun e => |A S e|) (hA0 : Summable fun e => |A0 e|) (M : ℝ)
    (hb : ∀ S, ∑' e, |(A0 - A S) e| ≤ M * ∑' e, |(B - ⇑(Lib.Misc.truncF S B)) e|)
    (hT : Tendsto (fun S : Finset (Link ℤ) => ∑' e, |(B - ⇑(Lib.Misc.truncF S B)) e|) atTop (nhds 0))
    (k : Dir → ℝ) :
    Tendsto (fun S => fourierField (A S) k) atTop (nhds (fourierField A0 k)) := by
  rw [tendsto_pi_nhds]
  intro i
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hM : Tendsto (fun S : Finset (Link ℤ) => M * ∑' e, |(B - ⇑(Lib.Misc.truncF S B)) e|) atTop (nhds 0) := by
    simpa using hT.const_mul M
  refine squeeze_zero (fun _ => norm_nonneg _) (fun S => ?_) hM
  have hs : Summable fun e => |(A0 - A S) e| := by
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun e => ?_) (hA0.add (hA S))
    simpa [Pi.sub_apply] using abs_sub _ _
  have h1 := Lib.Haar.norm_fourierField_le (A0 - A S) hs k i
  rw [Lib.Torus.fourierField_sub A0 (A S) hA0 (hA S) k] at h1
  have h2 : ‖fourierField (A S) k i - fourierField A0 k i‖ =
      ‖(fourierField A0 k - fourierField (A S) k) i‖ := by
    rw [← norm_neg]; simp
  rw [h2]
  exact h1.trans (hb S)

end YMFlow.M1.Lift

end
