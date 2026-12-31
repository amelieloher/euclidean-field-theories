module

public import KPZ.Statements.Weak.SmallTorus
import KPZ.Proofs.Sec08.Resolvent.BlockSchur
import KPZ.Proofs.Sec08.Resolvent.BlockSum
import KPZ.Proofs.Sec08.Resolvent.Diagonal
import KPZ.Proofs.Sec08.Resolvent.MarginChoice
import KPZ.Proofs.Sec08.Resolvent.OffDiagonal
import KPZ.Proofs.Sec08.Resolvent.Mollifier
import KPZ.Proofs.Weak.SmallTorus.HeatBounds
import KPZ.Proofs.Weak.SmallTorus.Diagonal
import KPZ.Proofs.Weak.SmallTorus.OffDiagonal

/-!
# Resolvent margin between pairs

Copy of `lean/KPZ/Proofs/Sec08/Resolvent.lean` (original paper)
for tori of side `1 ≤ l` in place of `4 ≤ l`, in the namespace `KPZ.SmallTorus` under the
same names, for paper 1, Lemma A.4 (`l.de.pairs`). The
hypothesis on `l` enters only through `KPZ.SmallTorus.resolvent_shifted_heat_bounds`
(`Proofs/Weak/SmallTorus/HeatBounds.lean`), which has the same conclusion for `1 ≤ l`.

Steps 2 and 3 of the proof of Lemma 8.4.
-/

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace KPZ.SmallTorus

private theorem resolvent_pair_card {n : ℕ} (hn : n = 2 ∨ n = 3) :
    Fintype.card (ResolventPair n) ≤ 3 := by
  rcases hn with rfl | rfl <;> decide

private theorem resolvent_pair_two_eq (e e' : ResolventPair 2) : e = e' := by
  revert e e'
  decide

private theorem resolvent_pair_form (η : Mollifier) {d : ℝ} (hd : 0 < d) {l : ℝ≥0∞}
    (hl : 0 < l) (lam : ℝ) {n : ℕ} (e e' : ResolventPair n)
    {w w' : (Fin n → Plane) → ℝ} (hw : Measurable w) (hw' : Measurable w')
    (hw₀ : ∀ x, 0 < w x) (hw'₀ : ∀ x, 0 < w' x)
    {g h : (Fin n → Plane) → ℝ≥0∞} (hg : Measurable g) (hh : Measurable h)
    {C : ℝ≥0∞}
    (hr : ∀ x, (∫⁻ y, freeResolventKernel lam x y *
      ((ENNReal.ofReal (pairFactor η d l e' y)) ^ (2 : ℕ) * ENNReal.ofReal (w' y))) ≤
        C * ENNReal.ofReal (w x))
    (hc : ∀ y, (∫⁻ x, freeResolventKernel lam y x *
      ((ENNReal.ofReal (pairFactor η d l e x)) ^ (2 : ℕ) * ENNReal.ofReal (w x))) ≤
        C * ENNReal.ofReal (w' y)) :
    (∫⁻ x, ∫⁻ y, g x * resolventBlock η d l lam e e' (x, y) * h y) ≤
      C * (∫⁻ x, g x ^ (2 : ℕ)) ^ (1 / 2 : ℝ) * (∫⁻ y, h y ^ (2 : ℕ)) ^ (1 / 2 : ℝ) :=
  resolvent_block_schur (R := fun xy => freeResolventKernel lam xy.1 xy.2)
    (μ := volume) (a := fun x => ENNReal.ofReal (pairFactor η d l e x))
    (b := fun y => ENNReal.ofReal (pairFactor η d l e' y))
    (resolvent_measurable_freeResolvent lam) (resolvent_freeResolvent_symm lam)
    (resolvent_measurable_pairFactor η hd hl e) (resolvent_measurable_pairFactor η hd hl e')
    (fun _ => ENNReal.ofReal_ne_top) (fun _ => ENNReal.ofReal_ne_top)
    hw hw' hw₀ hw'₀ hg hh hr hc

private theorem resolvent_pair_form_one (η : Mollifier) {d : ℝ} (hd : 0 < d) {l : ℝ≥0∞}
    (hl : 0 < l) (lam : ℝ) {n : ℕ} (e e' : ResolventPair n)
    {g h : (Fin n → Plane) → ℝ≥0∞} (hg : Measurable g) (hh : Measurable h)
    {C : ℝ≥0∞}
    (hr : ∀ x, (∫⁻ y, freeResolventKernel lam x y *
      (ENNReal.ofReal (pairFactor η d l e' y)) ^ (2 : ℕ)) ≤ C)
    (hc : ∀ y, (∫⁻ x, freeResolventKernel lam y x *
      (ENNReal.ofReal (pairFactor η d l e x)) ^ (2 : ℕ)) ≤ C) :
    (∫⁻ x, ∫⁻ y, g x * resolventBlock η d l lam e e' (x, y) * h y) ≤
      C * (∫⁻ x, g x ^ (2 : ℕ)) ^ (1 / 2 : ℝ) * (∫⁻ y, h y ^ (2 : ℕ)) ^ (1 / 2 : ℝ) := by
  refine resolvent_pair_form η hd hl lam e e' (w := fun _ => 1) (w' := fun _ => 1)
    measurable_const measurable_const (fun _ => zero_lt_one) (fun _ => zero_lt_one) hg hh ?_ ?_
  · simpa only [ENNReal.ofReal_one, mul_one] using hr
  · simpa only [ENNReal.ofReal_one, mul_one] using hc

private theorem resolvent_double_half (C u : ℝ≥0∞) :
    C * u ^ (1 / 2 : ℝ) * u ^ (1 / 2 : ℝ) = C * u := by
  rw [mul_assoc, ← ENNReal.rpow_add_of_nonneg (1 / 2) (1 / 2) (by norm_num) (by norm_num)]
  norm_num

public theorem resolventMargin : KPZ.Weak.TwoPathsMargin.Stmt := by
  intro η C₀ hC₀
  obtain ⟨O, hO, hoff⟩ := resolvent_offDiagonal_row η
  let D := η.autocorr 0
  let k := (4 * Real.pi)⁻¹
  have hD : 0 ≤ D := by
    simpa only [D, rescale, one_pow, inv_one, one_smul, one_mul] using
      resolvent_rescale_autocorr_nonneg η (d := 1) 0
  have hk : 0 ≤ k := by dsimp only [k]; positivity
  let A := D + k + 4 + 5 * (k + 2) + 3 * O
  let B := 6 * D
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  obtain ⟨lam, c, hlam, hc, hmargin⟩ := resolvent_choose_margin (B := B) hC₀ hA
  refine ⟨lam, c, hlam, hc, ?_⟩
  intro d v hw l hl hdl
  have hd := hw.d_pos
  have hlam₀ : 0 < lam := by linarith
  have hl₀ : 0 < l := zero_lt_one.trans_le hl
  let J := k * Real.log (lam⁻¹ / min (d ^ 2) lam⁻¹)
  have hJ : 0 ≤ J := by
    apply mul_nonneg hk (Real.log_nonneg _)
    have hmin : 0 < min (d ^ 2) lam⁻¹ := lt_min (by positivity) (by positivity)
    exact (le_div_iff₀ hmin).2 (by simpa only [one_mul] using min_le_right (d ^ 2) lam⁻¹)
  have hbound : min (J + A) (B / (lam * d ^ 2)) ≤ 1 / v - c := hmargin hw
  constructor
  · intro n hn g hg
    classical
    let U : ResolventPair n → ℝ≥0∞ := fun e => ∫⁻ x, g e x ^ (2 : ℕ)
    let M : ResolventPair n → ResolventPair n → ℝ≥0∞ := fun e e' =>
      ∫⁻ x, ∫⁻ y, g e x * resolventBlock η d l lam e e' (x, y) * g e' y
    have hcard : (Fintype.card (ResolventPair n) : ℝ≥0∞) ≤ 3 := by
      exact_mod_cast resolvent_pair_card hn
    have hsmall : (∑ e, ∑ e', M e e') ≤ ENNReal.ofReal (B / (lam * d ^ 2)) * (∑ e, U e) := by
      have hrow (e : ResolventPair n) (x : Fin n → Plane) :=
        resolvent_block_row_small η hd hl hdl hlam₀ e x
      have hsum := resolvent_sum_block_uniform (M := M) (u := U)
        (fun e e' => resolvent_pair_form_one η hd hl₀ lam e e' (hg e) (hg e') (hrow e') (hrow e))
      refine hsum.trans (mul_le_mul' ?_ le_rfl)
      calc
        _ ≤ 3 * ENNReal.ofReal (D / (lam * d ^ 2)) := mul_le_mul' hcard le_rfl
        _ ≤ _ := by
          rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]
          apply ENNReal.ofReal_le_ofReal
          dsimp only [B]
          rw [show 6 * D / (lam * d ^ 2) = 6 * (D / (lam * d ^ 2)) by ring]
          exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    have hlog : (∑ e, ∑ e', M e e') ≤ ENNReal.ofReal (J + A) * (∑ e, U e) := by
      have hdiag (e : ResolventPair n) : M e e ≤ ENNReal.ofReal (J + D + k + 4) * U e := by
        have hrow (x : Fin n → Plane) :=
          (resolvent_diagonal_row η hd hl hdl lam hn e x).trans
            (resolventCutoff_time_log η hd hlam)
        have hform := resolvent_pair_form_one η hd hl₀ lam e e (hg e) (hg e) hrow hrow
        exact hform.trans_eq (resolvent_double_half _ _)
      have hoff' (e e' : ResolventPair n) (he : e ≠ e') :
          M e e' ≤ ENNReal.ofReal O * U e ^ (1 / 2 : ℝ) * U e' ^ (1 / 2 : ℝ) := by
        rcases hn with rfl | rfl
        · exact False.elim (he (resolvent_pair_two_eq e e'))
        let w : (Fin 3 → Plane) → ℝ := fun x => resolventWeight d l (x e'.1.1 - x e'.1.2)
        let w' : (Fin 3 → Plane) → ℝ := fun y => resolventWeight d l (y e.1.1 - y e.1.2)
        have hme (a : ResolventPair 3) : Measurable (fun x : Fin 3 → Plane =>
            resolventWeight d l (x a.1.1 - x a.1.2)) :=
          (resolventWeight_measurable d l).comp
            ((measurable_pi_apply a.1.1).sub (measurable_pi_apply a.1.2))
        exact resolvent_pair_form η hd hl₀ lam e e' (w := w) (w' := w')
          (hme e') (hme e)
          (fun _ => zero_lt_one.trans_le (resolventWeight_one_le _ _ _))
          (fun _ => zero_lt_one.trans_le (resolventWeight_one_le _ _ _))
          (hg e) (hg e') (hoff hd hl hdl hlam e e' he) (hoff hd hl hdl hlam e' e he.symm)
      refine (resolvent_sum_block_bounds hdiag hoff').trans (mul_le_mul' ?_ le_rfl)
      calc
        _ ≤ ENNReal.ofReal (J + D + k + 4) + 3 * ENNReal.ofReal O :=
          add_le_add le_rfl (mul_le_mul' hcard le_rfl)
        _ ≤ _ := by
          rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          apply ENNReal.ofReal_le_ofReal
          dsimp only [A]
          linarith only [hk]
    have htotal : (∑ e, ∑ e', M e e') ≤ ENNReal.ofReal (1 / v - c) * (∑ e, U e) := by
      have hmin : (∑ e, ∑ e', M e e') ≤
          min (ENNReal.ofReal (J + A)) (ENNReal.ofReal (B / (lam * d ^ 2))) * (∑ e, U e) := by
        rw [min_mul]
        exact le_min hlog hsmall
      rw [← ENNReal.ofReal_min] at hmin
      exact hmin.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hbound) le_rfl)
    simpa only [M, U, resolventBlock, mul_assoc] using htotal
  · intro t ht ht₁
    let V := ∫⁻ s in Ioo 0 t, ENNReal.ofReal
      (Real.exp (-lam * s) * resolventCutoff η d s * Real.sqrt (t / (t - s)))
    have hV : V ≤ ENNReal.ofReal (J + A) := by
      refine (resolventCutoff_weighted_log η hd hlam ht ht₁).trans (ENNReal.ofReal_le_ofReal ?_)
      change J + D + k + 4 + 5 * (k + 2) ≤ J + A
      dsimp only [A]
      linarith only [hO.le]
    have hV' : V ≤ ENNReal.ofReal (B / (lam * d ^ 2)) :=
      resolventCutoff_weighted_small η hd hlam₀ ht
    have hV'' := le_min hV hV'
    rw [← ENNReal.ofReal_min] at hV''
    refine (show _ ≤ V from ?_).trans (hV''.trans (ENNReal.ofReal_le_ofReal hbound))
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hheat := resolvent_periodize_heat_zero_le_cutoff hl hs.1
    apply ENNReal.ofReal_le_ofReal
    unfold resolventCutoff
    gcongr

end KPZ.SmallTorus

namespace KPZ.Weak

/-- The margin (8.10) on tori of side at least one (paper 1, Lemma A.4, Step 1). -/
public theorem twoPathsMargin : TwoPathsMargin.Stmt := KPZ.SmallTorus.resolventMargin

end KPZ.Weak
