module

public import Phi44Eps.Proofs.S7.Start.Norms
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Grönwall's inequality in the norms of `Norms.lean`

Paper `paper/phi44eps.tex`, line 1980 ("By Grönwall's inequality"). A function `F_t` of configurations, `0 ≤ t ≤ 1`, has a derivative which, in the direction of the sign of `F_t`, is at most `G_t`, and the norm of `G_t` is
at most `K` times that of `F_t` plus `D`. Then the norm of `F_t` is at most `e^{K+1} (N + D)` with the norm `N` of `F_0`.

The norm of `F_t` is the maximum of finitely many sums `∑_x ± F_t(x) w(x)`, so the function `e^{-(K+1)t} |F_t|` takes its maximum over `t` at a time at which one of these sums can be differentiated.
-/

public section

open Finset Filter
open scoped Topology

namespace Phi44Eps.Proofs.FixedLength

/-- At a maximum over `[0,1]` that is not at `0` the derivative is not negative. -/
private theorem deriv_nonneg_of_max {u : ℝ → ℝ} {u' t : ℝ} (hu : HasDerivAt u u' t) (ht : t ∈ Set.Ioc (0 : ℝ) 1) (hmax : ∀ s ∈ Set.Icc (0 : ℝ) 1, u s ≤ u t) :
    0 ≤ u' := by
  have h1 : Tendsto (slope u t) (𝓝[<] t) (𝓝 u') := (hasDerivAt_iff_tendsto_slope.1 hu).mono_left (nhdsWithin_mono _ fun x hx => ne_of_lt hx)
  refine ge_of_tendsto h1 ?_
  filter_upwards [Ioo_mem_nhdsLT ht.1] with s hs
  rw [slope_def_field]
  exact div_nonneg_of_nonpos (sub_nonpos.2 (hmax s ⟨hs.1.le, hs.2.le.trans ht.2⟩)) (sub_nonpos.2 hs.2.le)

variable {X ι : Type} [Fintype X] [DecidableEq X] [Fintype ι] [DecidableEq ι]

theorem gronwall {d : X → X → ℝ} {c K N D : ℝ} (hK : 0 ≤ K) (hN : 0 ≤ N) (hD : 0 ≤ D) {F F' G : ℝ → (ι → X) → ℝ}
    (hF : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x, HasDerivAt (fun s => F s x) (F' t x) t)
    (hG : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x, (0 ≤ F t x → F' t x ≤ G t x) ∧ (F t x < 0 → -F' t x ≤ G t x))
    (hGF : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ C, 0 ≤ C → PinBound d c (F t) C → PinBound d c (G t) (K * C + D)) (h0 : PinBound d c (F 0) N) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, PinBound d c (F t) (Real.exp (K + 1) * (N + D)) := by
  classical
  intro t₁ ht₁ i₁ o₁
  let w (x : ι → X) := Real.exp (c * diam d x)
  have hw (x : ι → X) : 0 < w x := Real.exp_pos _
  -- the sums with signs
  let σ (S : Finset (ι → X)) (x : ι → X) : ℝ := if x ∈ S then 1 else -1
  let O := (ι × X) × Finset (ι → X)
  let P (p : O) (H : (ι → X) → ℝ) : ℝ := ∑ x : ι → X, if x p.1.1 = p.1.2 then σ p.2 x * H x * w x else 0
  let M (p : ι × X) (H : (ι → X) → ℝ) : ℝ := ∑ x : ι → X, if x p.1 = p.2 then |H x| * w x else 0
  let S (H : (ι → X) → ℝ) : Finset (ι → X) := {x | 0 ≤ H x}
  have hσ (H : (ι → X) → ℝ) (x : ι → X) : σ (S H) x * H x = |H x| := by
    simp only [σ, S, mem_filter, mem_univ, true_and]
    split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · rw [abs_of_neg (not_le.1 h)]; ring
  have hPM (p : ι × X) (H : (ι → X) → ℝ) : P (p, S H) H = M p H := sum_congr rfl fun x _ => by simp only [hσ, w]
  have hPle (p : O) (H : (ι → X) → ℝ) : P p H ≤ M p.1 H := by
    refine sum_le_sum fun x _ => ?_
    split_ifs
    · refine mul_le_mul_of_nonneg_right ?_ (hw x).le
      simp only [σ]
      split_ifs
      · rw [one_mul]; exact le_abs_self _
      · rw [neg_one_mul]; exact neg_le_abs _
    · exact le_rfl
  let E (t : ℝ) := Real.exp (-((K + 1) * t))
  have hE (t : ℝ) : 0 < E t := Real.exp_pos _
  let u (p : O) (t : ℝ) : ℝ := E t * P p (F t)
  have hEd (t : ℝ) : HasDerivAt E (E t * -(K + 1)) t := by
    have h := (((hasDerivAt_id t).const_mul (K + 1)).neg).exp
    simpa [E] using h
  have hPd (p : O) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : HasDerivAt (fun s => P p (F s)) (P p (F' t)) t := by
    refine HasDerivAt.fun_sum fun x _ => ?_
    split_ifs
    · exact ((hF t ht x).const_mul _).mul_const _
    · exact hasDerivAt_const _ _
  have hud (p : O) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : HasDerivAt (u p) (E t * -(K + 1) * P p (F t) + E t * P p (F' t)) t := (hEd t).mul (hPd p ht)
  -- the maximum
  have hmax (p : O) : ∃ t ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ Set.Icc (0 : ℝ) 1, u p s ≤ u p t :=
    isCompact_Icc.exists_isMaxOn ⟨0, by simp⟩ fun t ht => (hud p ht).continuousAt.continuousWithinAt
  choose T hT hTm using hmax
  have : Nonempty O := ⟨((i₁, o₁), ∅)⟩
  obtain ⟨q, hq⟩ := Finite.exists_max fun p : O => u p (T p)
  set t := T q
  have ht := hT q
  have hall (p : O) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) : u p s ≤ u q t := (hTm p s hs).trans (hq p)
  let r : O := (q.1, S (F t))
  have hr : u r t = u q t := by
    refine le_antisymm (hall r ht) (mul_le_mul_of_nonneg_left ?_ (hE t).le)
    exact (hPle q (F t)).trans (hPM q.1 (F t)).ge
  set m := M q.1 (F t)
  have hm0 : 0 ≤ m := sum_nonneg fun x _ => by split_ifs <;> positivity
  have hum : u q t = E t * m := by rw [← hr]; exact congrArg _ (hPM q.1 (F t))
  have hpin : PinBound d c (F t) m := fun i o => by
    have h := hall ((i, o), S (F t)) ht
    rw [hum] at h
    have h' := le_of_mul_le_mul_left h (hE t)
    rw [hPM] at h'
    exact h'
  have hmND : E t * m ≤ N + D := by
    rcases ht.1.eq_or_lt with h | h
    · have h1 : M q.1 (F 0) ≤ N := h0 q.1.1 q.1.2
      have e : t = 0 := h.symm
      have h3 : E t = 1 := by simp [E, e]
      have h4 : m ≤ N := by simpa only [m, e] using h1
      rw [h3]
      linarith
    · have h1 := deriv_nonneg_of_max (hud r ht) ⟨h, ht.2⟩ fun s hs => (hall r hs).trans hr.ge
      have h2 : P r (F' t) ≤ K * m + D := by
        refine le_trans (sum_le_sum fun x _ => ?_) (hGF t ht m hm0 hpin q.1.1 q.1.2)
        split_ifs
        · refine mul_le_mul_of_nonneg_right (le_trans ?_ (le_abs_self _)) (hw x).le
          simp only [r, σ, S, mem_filter, mem_univ, true_and]
          split_ifs with hx
          · rw [one_mul]; exact (hG t ht x).1 hx
          · rw [neg_one_mul]; exact (hG t ht x).2 (not_le.1 hx)
        · exact le_rfl
      have h3 : P r (F t) = m := hPM q.1 (F t)
      rw [h3] at h1
      have h4 : 0 ≤ E t * (P r (F' t) - (K + 1) * m) := by linarith
      have h5 := nonneg_of_mul_nonneg_right h4 (hE t)
      have h6 : m ≤ D := by linarith
      have h7 : E t ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg (by linarith) ht.1))
      have h8 := mul_le_mul h7 h6 hm0 zero_le_one
      linarith
  have h1 := hall ((i₁, o₁), S (F t₁)) ht₁
  rw [hum] at h1
  have h2 : E t₁ * M (i₁, o₁) (F t₁) ≤ N + D := by
    rw [← hPM]
    exact h1.trans hmND
  have h3 : Real.exp ((K + 1) * t₁) * E t₁ = 1 := by rw [← Real.exp_add]; simp
  calc M (i₁, o₁) (F t₁) = Real.exp ((K + 1) * t₁) * (E t₁ * M (i₁, o₁) (F t₁)) := by rw [← mul_assoc, h3, one_mul]
    _ ≤ Real.exp ((K + 1) * t₁) * (N + D) := mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (mul_le_of_le_one_right (by linarith) ht₁.2)) (by linarith)

end Phi44Eps.Proofs.FixedLength
