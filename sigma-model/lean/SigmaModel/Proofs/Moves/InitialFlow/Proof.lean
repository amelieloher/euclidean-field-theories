module

public import SigmaModel.Statements.Moves.FlowTests
public import SigmaModel.Proofs.Moves.InitialFlow.Directions
public import SigmaModel.Proofs.Moves.InitialFlow.Reflection
public import SigmaModel.Proofs.Moves.InitialFlow.Taylor

/-! CompactInitialFlowTests, P2:L1583–1598. Strict caps and the weak-test energy drop. -/

public section

namespace SigmaModel.CompactInitialFlowTests

open Compact MeasureTheory Set

private theorem initial_path_bound {R n : ℕ} [NeZero R] {η : Site R R → ℝ}
    {q : Config (Site R R) n} {z : Sph n} {Q : ℝ → Config (Site R R) n}
    (hQ : IsProjectedPath η z q Q) {T h s : ℝ} (hT : 0 < T)
    (hs : flowFirst η (torusEnergy 1) q z ≤ s)
    (hc : ∀ u ∈ Icc 0 T, deriv (deriv (energyCurve η q z)) u ≤ -h) :
    ∀ t, 0 ≤ t → t ≤ 1 →
      torusEnergy 1 (Q (T * t)) - torusEnergy 1 q ≤
        T * s * t - h * T^2 / 2 * t^2 := by
  intro t ht ht₁
  have hu : T * t ∈ Icc (0 : ℝ) T :=
    ⟨mul_nonneg hT.le ht, mul_le_of_le_one_right hT.le ht₁⟩
  have hh := quadratic_upper_of_deriv2_le
    (fun u _ => (energyCurve_deriv η q z u).differentiableAt)
    (fun u _ => (energyCurve_second η q z u).differentiableAt)
    (fun u hu => hc u (interior_subset hu)) hu
  rw [← energyCurve_flowFirst, energyCurve_eq hQ, energyCurve_zero, sub_zero] at hh
  calc
    _ ≤ s * (T * t) + -h / 2 * (T * t)^2 :=
      hh.trans (add_le_add (mul_le_mul_of_nonneg_right hs hu.1) le_rfl)
    _ = _ := by ring

private theorem inverse_sqrt_bound {b A : ℝ} (hA : 0 < A) (hb₁ : 1 ≤ b) (hb₂ : A^2 ≤ b) :
    b ^ (-1 / 2 : ℝ) ≤ A⁻¹ := by
  have hb : 0 < b := zero_lt_one.trans_le hb₁
  rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.rpow_neg hb.le, ← Real.sqrt_eq_rpow]
  exact inv_anti₀ hA ((Real.le_sqrt hA.le hb.le).mpr hb₂)

private theorem initial_path_and_drop {R n : ℕ} [NeZero R] {η : Site R R → ℝ}
    {q : Config (Site R R) n} {z : Sph n} {Q : ℝ → Config (Site R R) n}
    (hQ : IsProjectedPath η z q Q) {T h b : ℝ} (hT : 0 < T) (hh : 0 < h)
    (hb : max 1 ((4 / (h * T))^2) ≤ b)
    (hs : flowFirst η (torusEnergy 1) q z ≤ b ^ (-1 / 2 : ℝ))
    (hc : ∀ u ∈ Icc 0 T, deriv (deriv (energyCurve η q z)) u ≤ -h) :
    (∀ t, 0 ≤ t → t ≤ 1 →
      torusEnergy 1 (Q (T * t)) - torusEnergy 1 q ≤
        T * b ^ (-1 / 2 : ℝ) * t - h * T^2 / 2 * t^2) ∧
    torusEnergy 1 (Q T) - torusEnergy 1 q ≤ -h * T^2 / 4 := by
  have hpath := initial_path_bound hQ hT hs hc
  refine ⟨hpath, ?_⟩
  have hb' := inverse_sqrt_bound (show 0 < 4 / (h * T) by positivity)
    ((le_max_left _ _).trans hb) ((le_max_right _ _).trans hb)
  rw [show (4 / (h * T))⁻¹ = h * T / 4 by field_simp] at hb'
  have hend := hpath 1 zero_le_one le_rfl
  simp only [mul_one, one_pow] at hend
  nlinarith [mul_le_mul_of_nonneg_left hb' hT.le]

end SigmaModel.CompactInitialFlowTests

namespace SigmaModel

open Compact CompactInitialFlowTests

theorem CompactInitialFlowTests.proof : CompactInitialFlowTests.Stmt := by
  intro n hn δ hδ hδ₁
  obtain ⟨k, a, hk, ha, htrace⟩ := CompactInitialTrace.proof n hn δ hδ hδ₁
  let h : ℝ := a / (5 * n)
  have hn₀ : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hh : 0 < h := div_pos ha (by positivity)
  have hscale : -5 * (n : ℝ) * h = -a := by dsimp [h]; field_simp
  obtain ⟨M, hM, hbound, hmod⟩ := energyCurve_curvature_uniform n k
  obtain ⟨T, hT, hsmall⟩ := hmod h hh
  obtain ⟨m, hm, hcap⟩ := initial_caps n hn M h hh hM
  refine ⟨k, T, h, T, m, max 1 ((4 / (h * T))^2), hk, hT, hh, hT, hm, le_max_left _ _, ?_⟩
  intro R _ hR e q y hy
  have hfit : 2 * (k + 1) + 1 ≤ R := by omega
  let η := logMoveCutoff y k
  obtain ⟨hη, _, hs⟩ := MoveSpinTrace.log_cutoff_bounds y k hk
  refine ⟨?_, ?_⟩
  · intro hc
    apply hcap R η q
    · intro z
      rw [energyCurve_flowSecond]
      exact hbound R hfit y η hη hs q z
    · rw [hscale]
      have ht (p : Config (Site R R) n) (hp : δ ≤ chord p e) :
          flowTrace (logMoveCutoff e.1 k) (torusEnergy 1) p ≤ -a :=
        (htrace R hR e p hp).2.2.2.2
      rcases hy with rfl | rfl
      · exact ht q hc
      · exact trace_bound_at_tip δ a e q hc ht
  · intro b hb z hfirst hsecond Q hQ
    apply initial_path_and_drop hQ hT hh hb hfirst
    intro u hu
    have hdiff := (abs_le.mp (hsmall R hfit y η hη hs q z u hu)).2
    rw [← energyCurve_flowSecond] at hdiff
    linarith

end SigmaModel
