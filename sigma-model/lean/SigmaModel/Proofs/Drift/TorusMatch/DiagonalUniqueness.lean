module

public import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# Taylor uniqueness from a punctured higher-order bound, L2236

The Taylor argument follows
`SigmaModel/Proofs/Drift/FoldedJets/TaylorUniqueness.lean`, with the
punctured filter in place of the full neighbourhood.
-/

public section

namespace SigmaModel.DriftTorusMatch

open Classical Filter Asymptotics Set
open scoped Topology

/-- A smooth scalar function with a higher-order bound away from the
centre has zero Taylor coefficients at the centre. -/
theorem punctured_taylor_zero {f : ℝ → ℝ} {r p : ℕ}
    (hf : ContDiffAt ℝ r f 0) (h : f =O[𝓝[≠] (0:ℝ)] fun t => t^p) (hp : r < p) :
    ∀ k ≤ r, iteratedDeriv k f 0 = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    have hsmall : f =o[𝓝[≠] (0:ℝ)] fun t => t^k := h.trans_isLittleO
      ((isLittleO_pow_pow (hk.trans_lt hp)).mono nhdsWithin_le_nhds)
    have hfk : ContDiffAt ℝ k f 0 := hf.of_le (by exact_mod_cast hk)
    obtain ⟨s, hs, hsf⟩ := hfk.contDiffOn (m := (k : WithTop ℕ∞)) le_rfl (by simp)
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hs
    let U := Metric.ball (0:ℝ) δ
    have hU : U ∈ 𝓝 (0:ℝ) := Metric.ball_mem_nhds _ hδ
    have hU0 : (0:ℝ) ∈ U := Metric.mem_ball_self hδ
    have ht := taylor_isLittleO (convex_ball _ _) hU0 (hsf.mono hball)
    rw [nhdsWithin_eq_nhds.mpr hU] at ht
    have hP (t : ℝ) : taylorWithinEval f k U 0 t =
        iteratedDeriv k f 0 / k.factorial * t^k := by
      rw [taylor_within_apply]
      simp only [sub_zero, smul_eq_mul]
      have he (j : ℕ) (hj : j ≤ k) :
          iteratedDerivWithin j f U 0 = iteratedDeriv j f 0 :=
        iteratedDerivWithin_eq_iteratedDeriv Metric.isOpen_ball.uniqueDiffOn
          (hf.of_le (by exact_mod_cast hj.trans hk)) hU0
      rw [Finset.sum_eq_single k]
      · rw [he k le_rfl]
        ring
      · intro j hj hjk
        rw [he j (by have := Finset.mem_range.mp hj; omega),
          ih j (by have := Finset.mem_range.mp hj; omega) (by
            have := Finset.mem_range.mp hj; omega), mul_zero]
      · exact fun hn => (hn (Finset.mem_range.mpr (Nat.lt_succ_self _))).elim
    have ht' : (fun t => f t - (iteratedDeriv k f 0 / k.factorial * t^k)) =o[𝓝 0]
        fun t => t^k := by
      simp only [sub_zero] at ht
      exact ht.congr_left (fun t => by rw [hP])
    have hh : (fun t : ℝ => (iteratedDeriv k f 0 / k.factorial) * t^k) =o[𝓝[≠] (0:ℝ)]
        fun t => t^k := (hsmall.sub (ht'.mono nhdsWithin_le_nhds)).congr_left (fun _ => by ring)
    have hne : ∀ᶠ t : ℝ in 𝓝[≠] (0:ℝ), t^k ≠ 0 :=
      (eventually_mem_nhdsWithin (s := {0}ᶜ) (a := (0:ℝ))).mono fun t ht =>
        pow_ne_zero _ (by simpa using ht)
    have hlim := (isLittleO_iff_tendsto' (hne.mono fun _ ht hz => (ht hz).elim)).mp hh
    have he : (fun t : ℝ => (iteratedDeriv k f 0 / k.factorial) * t^k / t^k)
        =ᶠ[𝓝[≠] (0:ℝ)] fun _ => iteratedDeriv k f 0 / k.factorial :=
      hne.mono fun t ht => mul_div_cancel_right₀ _ ht
    have hz := tendsto_nhds_unique (hlim.congr' he) tendsto_const_nhds
    exact (div_eq_zero_iff.mp hz.symm).resolve_right (by positivity)

end SigmaModel.DriftTorusMatch
