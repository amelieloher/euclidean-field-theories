module

public import SigmaModel.Proofs.Pred.WeightedInverse.Testing

/-! Weighted gradient norms for the energy test, P2:L2415–2418. -/

public section

namespace SigmaModel.CutInverse

open SigmaModel.Pred

/-- A pointwise envelope consisting of a gradient and a mass term controls
the corresponding edge norm. -/
theorem edge_norm {L : ℕ} (hL : 0 < (L : ℝ)) {q D : ℝ}
    (hq : 0 ≤ q) (hq' : q ≤ 1 / L) (hD : 0 ≤ D)
    {v : Lattice → ℝ} (hv : Summable (fun x => v x^2))
    {b : Edge → ℝ}
    (hb : ∀ e, |b e| ≤ D * (|grad v e| + q * |v e.1|)) :
    Summable (fun e => b e^2) ∧
      Real.sqrt (∑' e, b e^2) ≤
        4 * D * (Real.sqrt (∑' e : Edge, grad v e ^ 2) +
          Real.sqrt (∑' x, v x^2) / L) := by
  have hg := square_grad hv
  have he := (square_edges hv).1
  have hbase : (∑' e : Edge, v e.1^2) = 2 * ∑' x, v x^2 := by
    rw [he.tsum_prod]
    simp [tsum_fintype, ← tsum_mul_left]
  have h₁ (e : Edge) : b e^2 ≤ 2*D^2 * (grad v e^2 + q^2*v e.1^2) := by
    have h := hb e
    have hsq : b e^2 ≤ (D * (|grad v e| + q*|v e.1|))^2 := by
      apply sq_le_sq.mpr
      exact h.trans (le_abs_self _)
    have hsq' : (|grad v e| + q*|v e.1|)^2 ≤
        2 * (grad v e^2 + q^2 * v e.1^2) := by
      nlinarith [sq_nonneg (|grad v e| - q*|v e.1|), sq_abs (grad v e), sq_abs (v e.1)]
    exact hsq.trans (by rw [mul_pow]; nlinarith [mul_le_mul_of_nonneg_left hsq' (sq_nonneg D)])
  have hsum := (hg.add (he.mul_left (q^2))).mul_left (2*D^2)
  have hs := hsum.of_nonneg_of_le (fun e => sq_nonneg (b e)) h₁
  have h := hs.tsum_le_tsum h₁ hsum
  rw [tsum_mul_left, hg.tsum_add (he.mul_left (q^2)), tsum_mul_left, hbase] at h
  refine ⟨hs, ?_⟩
  let V := Real.sqrt (∑' e : Edge, grad v e^2)
  let U := Real.sqrt (∑' x, v x^2) / L
  have hV : 0 ≤ V := Real.sqrt_nonneg _
  have hU : 0 ≤ U := div_nonneg (Real.sqrt_nonneg _) hL.le
  have hV₂ : V^2 = ∑' e : Edge, grad v e^2 := Real.sq_sqrt (tsum_nonneg fun _ => sq_nonneg _)
  have hU₂ : U^2 = (∑' x, v x^2) / (L : ℝ)^2 := by
    dsimp [U]
    rw [div_pow, Real.sq_sqrt (tsum_nonneg fun _ => sq_nonneg _)]
  have hq₂ : q^2 * (∑' x, v x^2) ≤ U^2 := by
    calc
      _ ≤ (1 / (L : ℝ))^2 * (∑' x, v x^2) :=
        mul_le_mul_of_nonneg_right (by gcongr) (tsum_nonneg fun _ => sq_nonneg _)
      _ = _ := by rw [hU₂, div_pow, one_pow]; ring
  have hb₂ := Real.sq_sqrt (show 0 ≤ ∑' e, b e^2 from tsum_nonneg fun _ => sq_nonneg _)
  have hmass : (∑' e, b e^2) ≤ 2 * D^2 * (V^2 + 2*U^2) := by
    rw [hV₂]
    refine h.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (by positivity))
    linarith only [hq₂]
  have hbound : 2 * D^2 * (V^2 + 2*U^2) ≤ (4*D*(V+U))^2 := by
    nlinarith [mul_nonneg (sq_nonneg D) (mul_nonneg hV hU),
      mul_nonneg (sq_nonneg D) (sq_nonneg V),
      mul_nonneg (sq_nonneg D) (sq_nonneg U)]
  have hpos : 0 ≤ 4*D*(V+U) := by positivity
  have hh : (Real.sqrt (∑' e, b e^2))^2 ≤ (4*D*(V+U))^2 :=
    hb₂.trans_le (hmass.trans hbound)
  simpa only [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg hpos] using
    sq_le_sq.mp hh

/-- Both weighted gradient expressions are bounded by the gradient of the
conjugated field and the mass term. -/
theorem weighted_edges {L : ℕ} (hL : 0 < (L : ℝ)) {a H : ℝ} {z : Lattice}
    (ha : 0 ≤ a) (ha' : a ≤ 1) {u : Lattice → ℝ}
    (hu : Summable (fun x => (weight L a z H x * u x)^2)) :
    let χ := weight L a z H
    let v x := χ x * u x
    let W x := χ x * v x
    ∀ b : Edge → ℝ,
      (b = fun e => χ e.1 * grad u e) ∨ (b = fun e => grad W e / χ e.1) →
      Summable (fun e => b e^2) ∧
        Real.sqrt (∑' e, b e^2) ≤ 4 * Real.exp 1 *
          (Real.sqrt (∑' e : Edge, grad v e^2) + Real.sqrt (∑' x, v x^2) / L) := by
  intro χ v W b hb
  have hq : 0 ≤ a/L := div_nonneg ha hL.le
  have hq' : a/L ≤ 1/L := div_le_div_of_nonneg_right ha' hL.le
  have hq₁ : a/L ≤ 1 := by
    have hLn : 0 < L := by exact_mod_cast hL
    have hh : 1 ≤ (L : ℝ) := by exact_mod_cast (show 1 ≤ L by omega)
    exact (div_le_iff₀ hL).mpr (by simpa only [one_mul] using ha'.trans hh)
  apply edge_norm hL hq hq' (Real.exp_pos 1).le hu
  intro e
  obtain ⟨⟨hr, hr'⟩, ⟨hs, hs'⟩⟩ := weight_edge_ratio (H := H) (z := z) hq hq₁ e
  let x := e.1
  let y := x + unitStep e.2
  have hx : 0 < χ x := Real.exp_pos _
  have hy : 0 < χ y := Real.exp_pos _
  have hcalc : ∀ r : ℝ, 0 ≤ r → r ≤ Real.exp 1 →
      |r-1| ≤ (a/L)*Real.exp 1 →
      |r * (v y-v x) + (r-1)*v x| ≤
        Real.exp 1 * (|grad v e| + (a/L)*|v e.1|) := by
    intro r h0 h1 h2
    calc
      _ ≤ |r * (v y-v x)| + |(r-1)*v x| := abs_add_le _ _
      _ ≤ _ := by
        rw [abs_mul, abs_mul, abs_of_nonneg h0, mul_add]
        change r * |v y-v x| + |r-1| * |v x| ≤
          Real.exp 1 * |v y-v x| + Real.exp 1 * (a/L * |v x|)
        apply add_le_add (mul_le_mul_of_nonneg_right h1 (abs_nonneg _))
        exact (mul_le_mul_of_nonneg_right h2 (abs_nonneg _)).trans_eq (by ring)
  rcases hb with rfl | rfl
  · have he : χ x * grad u e =
        (χ x/χ y) * (v y-v x) + (χ x/χ y-1)*v x := by
      change χ x * (u y-u x) =
        (χ x/χ y) * (χ y*u y-χ x*u x) + (χ x/χ y-1)* (χ x*u x)
      field_simp [hy.ne']
      ring
    change |χ x * grad u e| ≤ Real.exp 1 * (|grad v e| + a/L * |v x|)
    rw [he]
    exact hcalc _ (div_nonneg hx.le hy.le) hs hs'
  · have he : grad W e / χ x =
        (χ y/χ x) * (v y-v x) + (χ y/χ x-1)*v x := by
      change (χ y*v y-χ x*v x)/χ x =
        (χ y/χ x) * (v y-v x) + (χ y/χ x-1)*v x
      field_simp [hx.ne']
      ring
    change |grad W e / χ x| ≤ Real.exp 1 * (|grad v e| + a/L * |v x|)
    rw [he]
    exact hcalc _ (div_nonneg hy.le hx.le) hr hr'

end SigmaModel.CutInverse

