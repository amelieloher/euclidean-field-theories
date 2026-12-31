module

public import Phi44.Statements.Foundations.Fnd.Fourier
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Periodic extension of an annular Fourier symbol

For the rescaled test in paper lines 4946–4950, the symbol vanishes outside
the open Brillouin zone. Its periodic extension agrees with the original
symbol on the entire closed zone, including its boundary.
-/

open Filter MeasureTheory Set Topology

namespace Phi44.Proofs

@[expose] public noncomputable def ou_symbolTranslate (q : Fin 4 → ℝ) (v : Site) : Fin 4 → ℝ :=
  fun k => q k + (2 * Real.pi) * v k

/-- Extend a symbol by summing its translates by the reciprocal lattice. -/
@[expose] public noncomputable def ouPeriodicSymbol (H : (Fin 4 → ℝ) → ℂ) (q : Fin 4 → ℝ) : ℂ :=
  ∑' v : Site, H (ou_symbolTranslate q v)

private theorem ou_symbol_support_local (H : (Fin 4 → ℝ) → ℂ)
    (hH : ∀ q, H q ≠ 0 → ∀ k, |q k| < Real.pi) (q : Fin 4 → ℝ) :
    ∃ B : Finset Site, ∀ p : Fin 4 → ℝ, ‖p - q‖ ≤ 1 →
      ∀ v : Site, v ∉ B → H (ou_symbolTranslate p v) = 0 := by
  let n := ⌈Real.pi + (1 + ‖q‖)⌉₊
  refine ⟨box n, fun p hp v hv => by_contra fun hn => hv ?_⟩
  rw [box, Fintype.mem_piFinset]
  intro k
  have hc : |(p - q) k| ≤ ‖p - q‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm (p - q : Fin 4 → ℝ) k
  have hq : |q k| ≤ ‖q‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm q k
  have hP : |p k| ≤ 1 + ‖q‖ := by
    have he := (abs_sub_abs_le_abs_sub (p k) (q k)).trans (hc.trans hp)
    linarith only [he, hq]
  have hh := (abs_sub _ _).trans (add_le_add (hH _ hn k).le hP)
  change |ou_symbolTranslate p v k - p k| ≤ _ at hh
  rw [show ou_symbolTranslate p v k - p k = (2 * Real.pi) * (v k : ℝ) by
    unfold ou_symbolTranslate; ring, abs_mul, abs_of_nonneg (by positivity)] at hh
  have hpk : 1 ≤ 2 * Real.pi := by linarith only [Real.pi_gt_three]
  have hle : |(v k : ℝ)| ≤ (n : ℝ) :=
    ((le_mul_of_one_le_left (abs_nonneg _) hpk).trans hh).trans (Nat.le_ceil _)
  rw [Finset.mem_Icc, ← abs_le]
  exact_mod_cast hle

/-- A symbol supported strictly within a period cell has a continuous
periodization. Each point has a neighborhood with only finitely many
contributing translates. -/
public theorem ou_periodicSymbol_continuous {H : (Fin 4 → ℝ) → ℂ} (hC : Continuous H)
    (hH : ∀ q, H q ≠ 0 → ∀ k, |q k| < Real.pi) :
    Continuous (ouPeriodicSymbol H) := by
  rw [continuous_iff_continuousAt]
  intro q
  obtain ⟨B, hB⟩ := ou_symbol_support_local H hH q
  have he : ouPeriodicSymbol H =ᶠ[𝓝 q]
      fun p => ∑ v ∈ B, H (ou_symbolTranslate p v) := by
    filter_upwards [Metric.ball_mem_nhds q (zero_lt_one : (0 : ℝ) < 1)] with p hp
    unfold ouPeriodicSymbol
    exact tsum_eq_sum (fun v hv => hB p (le_of_lt (by rwa [Metric.mem_ball, dist_eq_norm] at hp)) v hv)
  have hc : Continuous (fun p => ∑ v ∈ B, H (ou_symbolTranslate p v)) :=
    continuous_finsetSum _ fun v _ => hC.comp (by unfold ou_symbolTranslate; fun_prop)
  exact hc.continuousAt.congr he.symm

/-- The extension is invariant under every reciprocal lattice shift. -/
public theorem ou_periodicSymbol_translate (H : (Fin 4 → ℝ) → ℂ) (q : Fin 4 → ℝ) (w : Site) :
    ouPeriodicSymbol H (ou_symbolTranslate q w) = ouPeriodicSymbol H q := by
  unfold ouPeriodicSymbol
  rw [← (Equiv.addLeft w).tsum_eq (fun v : Site => H (ou_symbolTranslate q v))]
  apply tsum_congr
  intro v
  congr 1
  funext k
  change (q k + (2 * Real.pi) * (w k : ℝ)) + (2 * Real.pi) * (v k : ℝ) =
    q k + (2 * Real.pi) * ((w k + v k : ℤ) : ℝ)
  rw [Int.cast_add]
  ring

/-- The periodization agrees with its symbol at every point of the
Brillouin zone. -/
public theorem ou_periodicSymbol_eq_on_bz {H : (Fin 4 → ℝ) → ℂ}
    (hH : ∀ q, H q ≠ 0 → ∀ k, |q k| < Real.pi) {q : Fin 4 → ℝ} (hq : q ∈ brillouinZone) :
    ouPeriodicSymbol H q = H q := by
  have hh (v : Site) (hv : v ≠ 0) : H (ou_symbolTranslate q v) = 0 := by
    by_contra hn
    obtain ⟨k, hk⟩ : ∃ k, v k ≠ 0 := by
      by_contra! h
      exact hv (funext h)
    have hqk : |q k| ≤ Real.pi := abs_le.mpr ⟨hq.1 k, hq.2 k⟩
    have hb := (abs_sub (ou_symbolTranslate q v k) (q k)).trans_lt
      (add_lt_add_of_lt_of_le (hH _ hn k) hqk)
    rw [show ou_symbolTranslate q v k - q k = (2 * Real.pi) * (v k : ℝ) by
      unfold ou_symbolTranslate; ring, abs_mul, abs_of_pos (by positivity)] at hb
    have hV : 1 ≤ |(v k : ℝ)| := by
      exact_mod_cast (show (1 : ℤ) ≤ |v k| by
        have := abs_pos.mpr hk
        omega)
    rw [← two_mul] at hb
    exact (not_lt_of_ge (le_mul_of_one_le_right (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) Real.pi_pos.le) hV)) hb
  rw [ouPeriodicSymbol, tsum_eq_single 0 hh]
  congr 1
  funext k
  simp [ou_symbolTranslate]

end Phi44.Proofs
