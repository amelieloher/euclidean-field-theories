module

public import SigmaModel.Proofs.Loc.Difference.FootprintGeometry
public import SigmaModel.Proofs.Loc.Difference.Rectangle

/-! # LocRegionDifference, local costs for the rectangle (L2962–L2974) -/

public section

namespace SigmaModel.LocRegionDifference

open scoped BigOperators Classical

variable {G : Type} [AddCommGroup G]

/-- A cost at a region retains that whole region in its witness. -/
structure LocalFootprintCost (T : Periods G) (I : Finset (EdgeOf G)) (M copies : ℕ)
    (size penalty rate scale : ℝ) (a pts : Finset G) (d : ℝ) : Prop where
  nonneg : 0 ≤ d
  witness : d ≠ 0 → ∃ (Q : Finset G) (h k : ℕ),
    T.Connected Q ∧ a ⊆ Q ∧ pts ⊆ Q ∧ (∃ e ∈ I, e.1 ∈ a ∧ T.tip e ∈ a) ∧
    k ≤ copies * (locMarksIn T I Q).card ∧
    (Q.card : ℝ) ≤ 50 * (M : ℝ) ^ 2 * h + size * k ∧
    d ≤ scale * Real.exp (-rate * h + penalty * k)

theorem local_cost_zero (T : Periods G) (I : Finset (EdgeOf G)) (M copies : ℕ)
    (size penalty rate scale : ℝ) (a pts : Finset G) :
    LocalFootprintCost T I M copies size penalty rate scale a pts 0 :=
  ⟨le_rfl, fun h => (h rfl).elim⟩

private theorem local_cost_max {T : Periods G} {I : Finset (EdgeOf G)} {M copies : ℕ}
    {size penalty rate scale d e : ℝ} {a pts : Finset G}
    (hd : LocalFootprintCost T I M copies size penalty rate scale a pts d)
    (he : LocalFootprintCost T I M copies size penalty rate scale a pts e) :
    LocalFootprintCost T I M copies size penalty rate scale a pts (max d e) := by
  rcases le_total d e with h | h
  · simpa [max_eq_right h] using he
  · simpa [max_eq_left h] using hd

theorem local_cost_rectangle {T : Periods G} {I : Finset (EdgeOf G)} {M : ℕ}
    {size penalty : ℝ} (hp : 0 ≤ penalty) {a : Finset G} {x y : G} (f₀₀ f₁₀ f₀₁ f₁₁ : ℝ)
    (hx₀ : LocalFootprintCost T I M 1 size penalty 4 2 a {x} |f₁₀ - f₀₀|)
    (hx₁ : LocalFootprintCost T I M 1 size penalty 4 2 a {x} |f₁₁ - f₀₁|)
    (hy₀ : LocalFootprintCost T I M 1 size penalty 4 2 a {y} |f₀₁ - f₀₀|)
    (hy₁ : LocalFootprintCost T I M 1 size penalty 4 2 a {y} |f₁₁ - f₁₀|)
    {pts : Finset G} (hpts : ∀ z ∈ pts, z = x ∨ z = y) :
    LocalFootprintCost T I M 2 size penalty 2 4 a pts |f₁₁ - f₁₀ - f₀₁ + f₀₀| := by
  let d := |f₁₁ - f₁₀ - f₀₁ + f₀₀|
  let dx := max |f₁₀ - f₀₀| |f₁₁ - f₀₁|
  let dy := max |f₀₁ - f₀₀| |f₁₁ - f₁₀|
  have hdx := local_cost_max hx₀ hx₁
  have hdy := local_cost_max hy₀ hy₁
  have hsq : d ^ 2 ≤ (2 * dx) * (2 * dy) := by
    refine (rectangle_abs_sq_le f₀₀ f₁₀ f₀₁ f₁₁).trans ?_
    apply mul_le_mul _ _ (by positivity) (mul_nonneg (by norm_num) hdx.nonneg)
    · rw [two_mul]
      exact add_le_add (le_max_left _ _) (le_max_right _ _)
    · rw [two_mul]
      exact add_le_add (le_max_left _ _) (le_max_right _ _)
  refine ⟨abs_nonneg _, fun hd => ?_⟩
  have hnx : dx ≠ 0 := by
    intro he
    rw [he, mul_zero, zero_mul] at hsq
    nlinarith [sq_pos_of_ne_zero hd]
  have hny : dy ≠ 0 := by
    intro he
    rw [he, mul_zero, mul_zero] at hsq
    nlinarith [sq_pos_of_ne_zero hd]
  obtain ⟨Qx, hx, kx, hcX, haX, hpX, ⟨e, he, he₁, he₂⟩, hkx, hsx, hbx⟩ := hdx.witness hnx
  obtain ⟨Qy, hy, ky, hcY, haY, hpY, _, hky, hsy, hby⟩ := hdy.witness hny
  have hconn := connected_union_of_common T hcX hcY (haX he₁) (haY he₁)
  have hxQ : x ∈ Qx := hpX (Finset.mem_singleton_self _)
  have hyQ : y ∈ Qy := hpY (Finset.mem_singleton_self _)
  refine ⟨Qx ∪ Qy, hx + hy, kx + ky, hconn, haX.trans Finset.subset_union_left, ?_,
    ⟨e, he, he₁, he₂⟩, ?_, ?_, ?_⟩
  · intro z hz
    rcases hpts z hz with rfl | rfl
    · exact Finset.mem_union_left _ hxQ
    · exact Finset.mem_union_right _ hyQ
  · have count_mono {P Q : Finset G} (h : P ⊆ Q) :
        (locMarksIn T I P).card ≤ (locMarksIn T I Q).card := by
      apply Finset.card_le_card
      intro e he
      obtain ⟨heI, heP⟩ := Finset.mem_filter.mp he
      exact Finset.mem_filter.mpr ⟨heI, heP.imp (fun hh => h hh) (fun hh => h hh)⟩
    have hx' := count_mono (P := Qx) (Q := Qx ∪ Qy) Finset.subset_union_left
    have hy' := count_mono (P := Qy) (Q := Qx ∪ Qy) Finset.subset_union_right
    -- The one-site witnesses use each mark at most once.
    omega
  · have hcard : ((Qx ∪ Qy).card : ℝ) ≤ (Qx.card : ℝ) + Qy.card := by
      exact_mod_cast Finset.card_union_le Qx Qy
    push_cast
    linarith only [hcard, hsx, hsy]
  · apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
    refine hsq.trans ?_
    have hh := mul_le_mul hbx hby hdy.nonneg
      (mul_nonneg (by norm_num) (Real.exp_pos _).le)
    have hh' : (2 * dx) * (2 * dy) ≤
        16 * (Real.exp (-(4 : ℝ) * hx + penalty * kx) *
          Real.exp (-(4 : ℝ) * hy + penalty * ky)) := by
      nlinarith only [hh]
    refine hh'.trans ?_
    rw [← Real.exp_add, mul_pow, ← Real.exp_nat_mul]
    norm_num
    nlinarith only [mul_nonneg hp (Nat.cast_nonneg (α := ℝ) kx),
      mul_nonneg hp (Nat.cast_nonneg (α := ℝ) ky)]

theorem local_cost_sum_to_footprint {T : Periods G} {I : Finset (EdgeOf G)}
    {A : Finset (Finset G)} {M copies : ℕ} {pts : Finset G}
    {C b E size penalty rate scale : ℝ} {D : Finset G → ℝ}
    (hcopy : copies ≤ 2) (hM : 50 ≤ C) (hsize : size ≤ C * b ^ 4)
    (hpenalty : penalty ≤ C * b ^ (E + 4)) (hscale : 0 ≤ scale) (hsc : scale ≤ C)
    (hD : ∀ a, LocalFootprintCost T I M copies size penalty rate scale a pts (D a)) :
    LocFootprint T I A M b E C rate pts D := by
  refine ⟨fun a => (hD a).nonneg, fun a _ ha => ?_⟩
  obtain ⟨Q, h, k, hc, haQ, hp, ⟨e, he, he₁, he₂⟩, hk, hcard, hcost⟩ := (hD a).witness ha
  refine ⟨Q, h, k, hc, hp, ⟨e, he, he₁, haQ he₁, haQ he₂⟩,
    hk.trans (Nat.mul_le_mul_right _ hcopy), ?_, ?_⟩
  · calc
      _ ≤ 50 * (M : ℝ) ^ 2 * h + size * k := hcard
      _ ≤ C * (M : ℝ) ^ 2 * h + (C * b ^ 4) * k := by gcongr
      _ = _ := by ring
  · refine hcost.trans (mul_le_mul hsc (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
      (hscale.trans hsc))
    exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_right hpenalty (Nat.cast_nonneg k))

end SigmaModel.LocRegionDifference

