module

public import Phi44Eps.Statements.S7.WeakStatements
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! # Comparison along the flow (Lemma 7.9, paper lines 2092–2112) -/

open Set Filter

namespace Phi44Eps.Proofs

/-- The power bound on the forcing at a fixed terminal length gives an explicit
barrier for the upper right derivative inequality. -/
public theorem flowComparison : Phi44Eps.FlowComparison.Stmt := by
  intro a b C₁ r₁ R₁ u w ha hb hC hr₁ hu _ hn hd hw R hR
  have hr₁mem : r₁ ∈ Icc r₁ R₁ := ⟨le_rfl, hR.1.trans hR.2⟩
  have hRpos := hr₁.trans_le hR.1
  have hw₁ := (hn r₁ hr₁mem).2
  have hwR := (hn R hR).2
  let q := a / 2
  have hq : 0 < q := half_pos ha
  have hqq : q + q = a := by dsimp [q]; ring
  let M := C₁ * R ^ q * w R
  let A := r₁ ^ a * u r₁
  let K := b * M / q
  have hM : 0 ≤ M := mul_nonneg (mul_nonneg (zero_le_one.trans hC)
    (Real.rpow_nonneg hRpos.le _)) hwR.le
  have hK : 0 ≤ K := div_nonneg (mul_nonneg hb hM) hq.le
  have hKq : q * K = b * M := by
    change q * (b * M / q) = b * M
    rw [mul_comm q, div_mul_cancel₀ _ hq.ne']
  have hweight (x : ℝ) (hx₁ : r₁ ≤ x) (hxR : x ≤ R) : w x ≤ M / x ^ q := by
    have hx := hr₁.trans_le hx₁
    calc
      w x ≤ C₁ * (R / x) ^ q * w R := hw x R hx₁ hxR hR.2
      _ = M / x ^ q := by
        rw [Real.div_rpow hRpos.le hx.le]
        dsimp [M]
        ring
  -- This barrier uses the antiderivative of the power majorant in line 2109.
  let B : ℝ → ℝ := fun x => A * x ^ (-a) + K * x ^ (-q)
  have hB₀ : u r₁ ≤ B r₁ := by
    have hA₀ : A * r₁ ^ (-a) = u r₁ := by
      rw [Real.rpow_neg hr₁.le]
      dsimp [A]
      field_simp [(Real.rpow_pos_of_pos hr₁ a).ne']
    rw [show B r₁ = A * r₁ ^ (-a) + K * r₁ ^ (-q) from rfl, hA₀]
    exact le_add_of_nonneg_right (mul_nonneg hK (Real.rpow_nonneg hr₁.le _))
  have hB' (x : ℝ) (hx : 0 < x) :
      HasDerivAt B (x⁻¹ * (-a * B x + b * (M / x ^ q))) x := by
    have ha' := Real.hasDerivAt_rpow_const (x := x) (p := -a) (Or.inl hx.ne')
    have hq' := Real.hasDerivAt_rpow_const (x := x) (p := -q) (Or.inl hx.ne')
    convert (ha'.const_mul A).add (hq'.const_mul K) using 1
    dsimp [B]
    rw [Real.rpow_sub_one hx.ne', Real.rpow_sub_one hx.ne',
      Real.rpow_neg hx.le q, ← mul_div_assoc, ← hKq]
    ring
  have hBcont : ContinuousOn B (Icc r₁ R) := fun x hx =>
    (hB' x (hr₁.trans_le hx.1)).continuousAt.continuousWithinAt
  have hcompare : u R ≤ B R := by
    by_contra! hstrict
    let δ := (u R - B R) / 2
    have hδ : 0 < δ := half_pos (sub_pos.mpr hstrict)
    have hupper : u R ≤ B R + δ := by
      refine image_le_of_liminf_slope_right_lt_deriv_boundary'
        (f' := fun x => x⁻¹ * (-a * u x + b * w x))
        (B := fun x => B x + δ) (B' := fun x => x⁻¹ * (-a * B x + b * (M / x ^ q)))
        (hu.mono (Icc_subset_Icc_right hR.2)) ?_ ?_ (hBcont.add continuousOn_const) ?_ ?_
        (right_mem_Icc.mpr hR.1)
      · intro x hx c hc
        exact (hd x ⟨hx.1, hx.2.trans_le hR.2⟩ c hc).frequently
      · exact hB₀.trans (le_add_of_nonneg_right hδ.le)
      · intro x hx
        exact ((hB' x (hr₁.trans_le hx.1)).add_const δ).hasDerivWithinAt
      · intro x hx hcontact
        have hforcing := mul_le_mul_of_nonneg_left (hweight x hx.1 hx.2.le) hb
        apply mul_lt_mul_of_pos_left _ (inv_pos.mpr (hr₁.trans_le hx.1))
        change u x = B x + δ at hcontact
        rw [hcontact]
        nlinarith only [hforcing, mul_pos ha hδ]
    dsimp [δ] at hupper
    linarith only [hupper, hstrict]
  have hstart := (le_div_iff₀ (Real.rpow_pos_of_pos hr₁ q)).1 (hweight r₁ le_rfl hR.1)
  have htransient : A * R ^ (-a) ≤ (r₁ ^ q * u r₁ / w r₁) * M / (R ^ q * R ^ q) := by
    have hfactor : 0 ≤ (r₁ ^ q * u r₁ / w r₁) / (R ^ q * R ^ q) :=
      div_nonneg (div_nonneg (mul_nonneg (Real.rpow_nonneg hr₁.le _) (hn r₁ hr₁mem).1) hw₁.le)
        (mul_nonneg (Real.rpow_nonneg hRpos.le _) (Real.rpow_nonneg hRpos.le _))
    calc
      A * R ^ (-a) = ((r₁ ^ q * u r₁ / w r₁) / (R ^ q * R ^ q)) * (w r₁ * r₁ ^ q) := by
        rw [Real.rpow_neg hRpos.le]
        dsimp [A]
        rw [← hqq, Real.rpow_add hr₁, Real.rpow_add hRpos]
        field_simp [hw₁.ne', (Real.rpow_pos_of_pos hRpos q).ne']
      _ ≤ ((r₁ ^ q * u r₁ / w r₁) / (R ^ q * R ^ q)) * M :=
        mul_le_mul_of_nonneg_left hstart hfactor
      _ = (r₁ ^ q * u r₁ / w r₁) * M / (R ^ q * R ^ q) := by ring
  apply (div_le_iff₀ hwR).2
  calc
    u R ≤ B R := hcompare
    _ ≤ (r₁ ^ q * u r₁ / w r₁) * M / (R ^ q * R ^ q) + K * R ^ (-q) :=
      add_le_add htransient le_rfl
    _ = C₁ * ((r₁ / R) ^ (a / 2) * (u r₁ / w r₁) + 2 * b / a) * w R := by
      change _ = C₁ * ((r₁ / R) ^ q * (u r₁ / w r₁) + 2 * b / a) * w R
      rw [Real.div_rpow hr₁.le hRpos.le, Real.rpow_neg hRpos.le]
      dsimp [K, M]
      rw [show 2 * b / a = b / q by dsimp [q]; ring]
      field_simp [(Real.rpow_pos_of_pos hRpos q).ne']

end Phi44Eps.Proofs
