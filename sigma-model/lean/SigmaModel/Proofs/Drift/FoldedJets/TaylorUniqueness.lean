module

public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# Uniqueness of local Taylor coefficients with a higher-order remainder,
L2219–2236. Applies to the determinant and precision truncations.
-/

public section

namespace SigmaModel.DriftFoldedJets

open Filter Asymptotics Set
open scoped Topology

theorem iterated_deriv_zero_of_high_order {f : ℝ → ℝ} {r p : ℕ}
    (hf : ContDiffAt ℝ r f 0) (h : f =O[𝓝 0] fun t => t^p) (hp : r < p) :
    ∀ k ≤ r, iteratedDeriv k f 0 = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    have hsmall : f =o[𝓝 0] fun t => t^k := h.trans_isLittleO
      (isLittleO_pow_pow (hk.trans_lt hp))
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
    dsimp only [U] at hP
    simp only [hP, sub_zero] at ht
    have hh : (fun t : ℝ => (iteratedDeriv k f 0 / k.factorial) * t^k) =o[𝓝 0]
        fun t => t^k := by
      have ht' := hsmall.sub ht
      exact ht'.congr_left (fun _ => by ring)
    have hne : ∀ᶠ t : ℝ in 𝓝[≠] (0:ℝ), t^k ≠ 0 :=
      (eventually_mem_nhdsWithin (s := {0}ᶜ) (a := (0:ℝ))).mono fun t ht =>
        pow_ne_zero _ (by simpa using ht)
    have hlim := (isLittleO_iff_tendsto' (hne.mono fun _ ht hz => (ht hz).elim)).mp
      (hh.mono nhdsWithin_le_nhds)
    have he : (fun t : ℝ => (iteratedDeriv k f 0 / k.factorial) * t^k / t^k)
        =ᶠ[𝓝[≠] (0:ℝ)] fun _ => iteratedDeriv k f 0 / k.factorial :=
      hne.mono fun t ht => mul_div_cancel_right₀ _ ht
    have hz := tendsto_nhds_unique (hlim.congr' he) tendsto_const_nhds
    exact (div_eq_zero_iff.mp hz.symm).resolve_right (by positivity)

end SigmaModel.DriftFoldedJets
