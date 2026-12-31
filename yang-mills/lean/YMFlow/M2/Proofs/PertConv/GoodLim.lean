module

public import YMFlow.M2.Proofs.PertConv.Good
import YMFlow.Lib.Misc.Misc14

/-!
# x.pertconv, helper: limits of exponentially convergent forms

A good sequence of forms of degree `l ≥ 1` converges coefficientwise; Fatou's lemma on the finite
partial sums of the norm bounds the distance to the limit (08:340-344).
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open Filter Topology

namespace YMFlow.M2.Proofs.PertConv

open YMFlow

variable {N : ℕ}

theorem GoodF.cauchy {l : ℕ} (hl : 0 < l) {ν C c : ℝ} (hc : 0 < c) {X : ℕ → Form N l}
    (h : GoodF ν C c X) (es : Fin l → Link ℤ) : CauchySeq fun n => X n es := by
  set w := Real.exp (ν * tupleDiam es)
  have hw : 0 < w := Real.exp_pos _
  have hb : ∀ m n, m ≤ n → ‖X n es - X m es‖ ≤ C * Real.exp (-(c * m)) / w := fun m n hmn => by
    rw [le_div_iff₀ hw, mul_comm]
    exact Lib.Misc.coef_le_of_wnorm hl (mul_nonneg h.1 (Real.exp_pos _).le) (X n - X m) (h.2.2 m n hmn) es
  refine cauchySeq_of_le_tendsto_0 (s := fun n => X n es) (fun k => 2 * (C * Real.exp (-(c * k)) / w))
    (fun n m k hn hm => ?_) ?_
  · rw [dist_eq_norm (E := Lib.Misc.CM N l)]
    have e : X n es - X m es = (X n es - X k es) - (X m es - X k es) := by abel
    rw [e]
    refine (norm_sub_le (E := Lib.Misc.CM N l) _ _).trans ?_
    linarith [hb k n hn, hb k m hm]
  · have := (Lib.Misc.tendsto_exp_neg hc (2 * C / w))
    refine this.congr fun k => ?_
    ring

/-- The limit of a good sequence of forms. -/
def limF {l : ℕ} (X : ℕ → Form N l) : Form N l := fun es => limUnder atTop fun n => X n es

theorem tendsto_limF {l : ℕ} (hl : 0 < l) {ν C c : ℝ} (hc : 0 < c) {X : ℕ → Form N l}
    (h : GoodF ν C c X) (es : Fin l → Link ℤ) : Tendsto (fun n => X n es) atTop (𝓝 (limF X es)) :=
  (h.cauchy hl hc es).tendsto_limUnder

theorem GoodF.limit {l : ℕ} (hl : 0 < l) {ν C c : ℝ} (hc : 0 < c) {X : ℕ → Form N l}
    (h : GoodF ν C c X) (m : ℕ) : (X m - limF X).wnorm ν ≤ ENNReal.ofReal (C * Real.exp (-(c * m))) := by
  refine iSup₂_le fun e i => ENNReal.summable.tsum_le_of_sum_le fun s => ?_
  have ht : Tendsto (fun n => ∑ x ∈ s, ENNReal.ofReal (Real.exp (ν * tupleDiam x.1)) *
      (‖X n x.1 - X m x.1‖₊ : ℝ≥0∞)) atTop
      (𝓝 (∑ x ∈ s, ENNReal.ofReal (Real.exp (ν * tupleDiam x.1)) *
        (‖limF X x.1 - X m x.1‖₊ : ℝ≥0∞))) := by
    refine tendsto_finsetSum s fun x _ => ENNReal.Tendsto.const_mul ?_ (Or.inr ENNReal.ofReal_ne_top)
    exact ENNReal.continuous_coe.continuousAt.tendsto.comp
      (((tendsto_limF hl hc h x.1).sub tendsto_const_nhds).nnnorm)
  have hs : ∀ x : {es : Fin l → Link ℤ // es i = e}, (‖(X m - limF X) x.1‖₊ : ℝ≥0∞) =
      ‖limF X x.1 - X m x.1‖₊ := fun x => by
    rw [← nnnorm_neg (E := Lib.Misc.CM N l)]
    congr 2
    show -(X m x.1 - limF X x.1) = limF X x.1 - X m x.1
    abel
  simp_rw [hs]
  refine le_of_tendsto ht (eventually_atTop.2 ⟨m, fun n hn => ?_⟩)
  exact (Lib.Misc.finsum_le_wnorm ν (X n - X m) e i s).trans (h.2.2 m n hn)

end YMFlow.M2.Proofs.PertConv
