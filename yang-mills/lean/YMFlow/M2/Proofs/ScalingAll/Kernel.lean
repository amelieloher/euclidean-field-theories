module

public import YMFlow.M1.Statements.Kernels
public import YMFlow.M2.Statements.Common
public import YMFlow.M1.Defs.Cstar
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import YMFlow.Lib.Misc.Misc08
public import YMFlow.Lib.Resolvent.Resolvent02
import YMFlow.Lib.Resolvent.XU2
import YMFlow.Lib.Series.Series01

/-!
# Scaling, Step 1: the weighted sums of the kernels `J_{m,j}` (Statement 4.17)

`wt ν e f = exp(ν max(0, |f| - |e|))` is submultiplicative, `kw ν K e = Σ_f |K(e,f)| wt ν e f` is
submultiplicative for the composition of kernels, and bounded by one step (Statement 4.14), so
`kw ν J_{m,j} ≤ Q^j`.
-/

public section

open scoped ENNReal

noncomputable section

namespace YMFlow.M2.Proofs.ScalingAll

open YMFlow

theorem kw_rec {ν : ℝ} (hν : 0 ≤ ν) (Js jm : ℕ → Kern) (h0 : jm 0 = Kern.idK)
    (hs : ∀ j, jm (j + 1) = (jm j).comp (Js j)) (Q : ℝ≥0∞)
    (hQ : ∀ (n : ℕ) (g : Link ℤ), Lib.Resolvent.kw ν (Js n) g ≤ Q) :
    ∀ (j : ℕ) (e : Link ℤ), Lib.Resolvent.kw ν (jm j) e ≤ Q ^ j
  | 0, e => by simp [h0, Lib.Resolvent.kw_idK]
  | j + 1, e => by
    rw [hs, pow_succ]
    exact (Lib.Resolvent.kw_comp hν _ _ Q (hQ j) e).trans (mul_le_mul_left (kw_rec hν Js jm h0 hs Q hQ j e) Q)

/-- One step: `Σ_f |J_m(g,f)| wt ν g f ≤ C0 · 4 Σ_x e^{-(c0/2)|x|}` (Statement 4.14). -/
theorem kw_Jseq_le {p : BlockParams} (hb : 1 ≤ p.b) {c0 C0 ν : ℝ} (J : Kern) (hν0 : 0 ≤ ν)
    (hν : ν ≤ c0 / 2) (hC0 : 0 ≤ C0)
    (hJ : ∀ e f : Link ℤ,
      |J e f| ≤ C0 * Real.exp (-(c0 * (pdist e.1 (coarseZ p.b f.1) : ℝ)))) (g : Link ℤ) :
    Lib.Resolvent.kw ν J g ≤
      ENNReal.ofReal C0 * (4 * ∑' x : Pt ℤ, ENNReal.ofReal (Real.exp (-((c0 / 2) * (pdist x 0 : ℝ))))) := by
  unfold Lib.Resolvent.kw
  have h1 : ∀ f : Link ℤ, ENNReal.ofReal (|J g f| * Lib.Resolvent.wt ν g f) ≤
      ENNReal.ofReal C0 *
        ENNReal.ofReal (Real.exp (-((c0 / 2) * (pdist g.1 (coarseZ p.b f.1) : ℝ)))) := by
    intro f
    rw [← ENNReal.ofReal_mul hC0]
    refine ENNReal.ofReal_le_ofReal ?_
    set d : ℝ := (pdist g.1 (coarseZ p.b f.1) : ℝ) with hd
    have hw : Lib.Resolvent.wt ν g f ≤ Real.exp (ν * d) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (Lib.Resolvent.max_pdist_le hb g f) hν0)
    have hd0 : 0 ≤ d := Nat.cast_nonneg _
    calc |J g f| * Lib.Resolvent.wt ν g f ≤ (C0 * Real.exp (-(c0 * d))) * Real.exp (ν * d) :=
          mul_le_mul (hJ g f) hw (Lib.Resolvent.wt_pos _ _ _).le (by positivity)
      _ = C0 * Real.exp (-(c0 * d) + ν * d) := by rw [mul_assoc, ← Real.exp_add]
      _ ≤ C0 * Real.exp (-((c0 / 2) * d)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) hC0
  calc ∑' f, ENNReal.ofReal (|J g f| * Lib.Resolvent.wt ν g f)
      ≤ ∑' f : Link ℤ, ENNReal.ofReal C0 *
        ENNReal.ofReal (Real.exp (-((c0 / 2) * (pdist g.1 (coarseZ p.b f.1) : ℝ)))) :=
        ENNReal.tsum_le_tsum h1
    _ = ENNReal.ofReal C0 * ∑' f : Link ℤ,
        ENNReal.ofReal (Real.exp (-((c0 / 2) * (pdist g.1 (coarseZ p.b f.1) : ℝ)))) :=
        ENNReal.tsum_mul_left
    _ ≤ _ := mul_le_mul_right (Lib.Series.tsum_coarse_le_Scaling hb _ _) _

attribute [local instance] Lib.Resolvent.normSMulCML

/-- Step 1 for forms: `‖J^*F‖_ν ≤ Q^l ‖F‖_ν` when `Σ_f |J(e,f)| wt ν e f ≤ Q`. -/
theorem onorm_pullJ_le {N : ℕ} {ν : ℝ} (hν : 0 ≤ ν) (K : Kern) (l : ℕ) (Q : ℝ≥0∞)
    (hQ : ∀ e, Lib.Resolvent.kw ν K e ≤ Q) (F : Form N l) :
    (formPullK K F).onorm ν ≤ Q ^ l * F.onorm ν :=
  Lib.Resolvent.onorm_pull_le hν K l Q hQ F

end YMFlow.M2.Proofs.ScalingAll

end
