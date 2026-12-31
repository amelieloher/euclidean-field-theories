module

public import SigmaModel.Proofs.Loc.PressureShape.Interpolation
public import SigmaModel.Proofs.Loc.LogDet.ShapeSeries
public import SigmaModel.Statements.Loc.PressureMesh

/-! LocShapeInterpolation (L3214–L3216): second-order error on the aspect term. -/

public section

namespace SigmaModel.LocPressureShape

open Set

private theorem mesh_bounds (s h : ℕ) (hh : 1 ≤ h) (hs : 3 + h ≤ h * (s / h)) :
    let b := h * (s / h)
    b ≤ s ∧ s ≤ b + h ∧
      ∀ a ∈ ({b - h, b, b + h, s} : Finset ℕ), 0 < a ∧ s ≤ 3 * a ∧ a ≤ 2 * s := by
  dsimp only
  have hb := Nat.mul_div_le s h
  have hb' : s ≤ h * (s / h) + h := by
    have := Nat.lt_mul_div_succ s (by omega : 0 < h)
    rw [Nat.mul_add, Nat.mul_one] at this
    omega
  have hq : 2 ≤ s / h := by
    by_contra hn
    have hq' : s / h ≤ 1 := by omega
    have hm := Nat.mul_le_mul_left h hq'
    rw [Nat.mul_one] at hm
    omega
  have htwo : 2 * h ≤ h * (s / h) := by
    simpa [Nat.mul_comm] using Nat.mul_le_mul_left h hq
  refine ⟨hb, hb', ?_⟩
  intro a ha
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl | rfl | rfl <;> omega

private theorem ratio_bounds {r₀ r₁ : ℝ} (hr₀ : 0 < r₀) (hr₁ : r₀ ≤ r₁)
    {t w a c : ℕ} (hasp : LocAspect r₀ r₁ t w)
    (hw : 0 < w) (hc : 0 < c) (ha₁ : t ≤ 3 * a) (ha₂ : a ≤ 2 * t)
    (hc₁ : w ≤ 3 * c) (hc₂ : c ≤ 2 * w) :
    (a : ℝ) / c ∈ Icc (r₀ / 6) (6 * r₁) := by
  have hwR : 0 < (w : ℝ) := by exact_mod_cast hw
  have hcR : 0 < (c : ℝ) := by exact_mod_cast hc
  have ht₁ := (le_div_iff₀ hwR).mp hasp.1
  have ht₂ := (div_le_iff₀ hwR).mp hasp.2
  have ha₁R : (t : ℝ) ≤ 3 * a := by exact_mod_cast ha₁
  have ha₂R : (a : ℝ) ≤ 2 * t := by exact_mod_cast ha₂
  have hc₁R : (w : ℝ) ≤ 3 * c := by exact_mod_cast hc₁
  have hc₂R : (c : ℝ) ≤ 2 * w := by exact_mod_cast hc₂
  have hlow := mul_le_mul_of_nonneg_left hc₂R hr₀.le
  have hupp := mul_le_mul_of_nonneg_left hc₁R (hr₀.le.trans hr₁)
  exact ⟨(le_div_iff₀ hcR).2 (by linarith only [ht₁, ha₁R, hlow]),
    (div_le_iff₀ hcR).2 (by linarith only [ht₂, ha₂R, hupp])⟩

/-- Interpolation in the numerator of a positive aspect, with a uniformly comparable denominator. -/
private theorem numerator_error (f : ℝ → ℝ) (hf : ContDiffOn ℝ 2 f (Ioi 0))
    (r₀ r₁ : ℝ) (hr₀ : 0 < r₀) (hr₁ : r₀ ≤ r₁) :
    ∃ C : ℝ, 0 < C ∧ ∀ (t w h : ℕ), LocAspect r₀ r₁ t w → 1 ≤ h →
      3 + h ≤ h * (t / h) → 3 + h ≤ h * (w / h) →
      let b := h * (t / h)
      let x := ((t : ℝ) - b) / h
      ∀ c ∈ ({h * (w / h) - h, h * (w / h), h * (w / h) + h, w} : Finset ℕ),
        |f ((t : ℝ) / c) - ((1 - x) * f ((b : ℝ) / c) +
          x * f ((↑(b + h) : ℝ) / c))| ≤ C * ((h : ℝ) / w) ^ 2 ∧
        |f ((t : ℝ) / c) - ((1 + x) * f ((b : ℝ) / c) -
          x * f ((↑(b - h) : ℝ) / c))| ≤ C * ((h : ℝ) / w) ^ 2 := by
  obtain ⟨M, hM, herror⟩ := adjacentSecant_error isOpen_Ioi hf
    (l := r₀ / 6) (r := 6 * r₁) (fun z hz => show 0 < z by linarith [hz.1])
  refine ⟨9 * M, by positivity, ?_⟩
  intro t w h hasp hh ht hw b x c hc
  obtain ⟨ht₁, ht₂, htb⟩ := mesh_bounds t h hh ht
  obtain ⟨hw₁, _, hwb⟩ := mesh_bounds w h hh hw
  have hwpos : 0 < w := by omega
  obtain ⟨hcpos, hc₁, hc₂⟩ := hwb c hc
  obtain ⟨_, hlow₁, hlow₂⟩ := htb (b - h) (by simp [b])
  obtain ⟨_, hupp₁, hupp₂⟩ := htb (b + h) (by simp [b])
  have hpos : 0 < (c : ℝ) := by exact_mod_cast hcpos
  have hhpos : 0 < (h : ℝ) := by exact_mod_cast hh
  have hbsub : h ≤ b := by dsimp [b]; omega
  have hlo := ratio_bounds hr₀ hr₁ hasp hwpos hcpos hlow₁ hlow₂ hc₁ hc₂
  have hup := ratio_bounds hr₀ hr₁ hasp hwpos hcpos hupp₁ hupp₂ hc₁ hc₂
  rw [Nat.cast_sub hbsub, sub_div] at hlo
  rw [Nat.cast_add, add_div] at hup
  have ht₁R : (b : ℝ) ≤ t := by exact_mod_cast ht₁
  have ht₂R : (t : ℝ) ≤ (b : ℝ) + h := by exact_mod_cast ht₂
  have hest := herror ((b : ℝ) / c) ((h : ℝ) / c) ((t : ℝ) / c)
    (div_pos hhpos hpos) hlo hup (div_le_div_of_nonneg_right ht₁R hpos.le)
    (by rw [← add_div]; exact div_le_div_of_nonneg_right ht₂R hpos.le)
  dsimp only at hest
  have hx : (((t : ℝ) / c - b / c) / ((h : ℝ) / c)) = x := by
    dsimp [x]
    field_simp
  rw [hx, ← add_div, ← sub_div, ← Nat.cast_add, ← Nat.cast_sub hbsub] at hest
  have hwR : 0 < (w : ℝ) := by exact_mod_cast hwpos
  have hc₁R : (w : ℝ) ≤ 3 * c := by exact_mod_cast hc₁
  have hhbound : (↑h : ℝ) / c ≤ 3 * ((h : ℝ) / w) := by
    apply (div_le_iff₀ hpos).2
    rw [show 3 * ((h : ℝ) / w) * c = (h : ℝ) / w * (3 * c) by ring]
    calc
      (h : ℝ) = (h : ℝ) / w * w := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hc₁R (by positivity)
  have herr : M * ((h : ℝ) / c) ^ 2 ≤ 9 * M * ((h : ℝ) / w) ^ 2 := by
    calc
      _ ≤ M * (3 * ((h : ℝ) / w)) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hhbound 2) hM.le
      _ = _ := by ring
  exact ⟨hest.1.trans herr, hest.2.trans herr⟩

private theorem shape_smooth (n : ℕ) : ContDiffOn ℝ 2 (locPressureShape n) (Ioi 0) := by
  unfold locPressureShape
  have hlog : ContDiffOn ℝ 2 (fun r : ℝ => Real.log (2 * Real.pi * r)) (Ioi 0) :=
    (show ContDiff ℝ 2 (fun r : ℝ => 2 * Real.pi * r) by fun_prop).contDiffOn.log
      (fun r hr => ne_of_gt (mul_pos (by positivity) hr))
  exact contDiffOn_const.sub (contDiffOn_const.mul (hlog.add LocShapeSeries.proof.2))

private theorem reciprocal_smooth (n : ℕ) :
    ContDiffOn ℝ 2 (fun r => locPressureShape n r⁻¹) (Ioi 0) := by
  exact (shape_smooth n).comp
    (contDiffOn_id.inv fun r hr => ne_of_gt hr)
    (fun r hr => inv_pos.mpr hr)

private theorem reciprocal_aspect {r₀ r₁ : ℝ} (hr₀ : 0 < r₀) (hr₁ : r₀ ≤ r₁)
    {t w : ℕ} (ht : 0 < t) (hw : 0 < w) (ha : LocAspect r₀ r₁ t w) :
    LocAspect r₁⁻¹ r₀⁻¹ w t := by
  have hp : 0 < (t : ℝ) / w := by positivity
  change (w : ℝ) / t ∈ Icc r₁⁻¹ r₀⁻¹
  rw [← inv_div]
  exact ⟨(inv_le_inv₀ (hr₀.trans_le hr₁) hp).2 ha.2,
    (inv_le_inv₀ hp hr₀).2 ha.1⟩

private theorem add_constant_error {a b c x k E : ℝ}
    (h : |a - ((1 - x) * b + x * c)| ≤ E) :
    |(k + a) - ((1 - x) * (k + b) + x * (k + c))| ≤ E := by
  convert h using 2
  ring

private theorem add_constant_error' {a b c x k E : ℝ}
    (h : |a - ((1 + x) * b - x * c)| ≤ E) :
    |(k + a) - ((1 + x) * (k + b) - x * (k + c))| ≤ E := by
  convert h using 2
  ring

end SigmaModel.LocPressureShape

namespace SigmaModel

open LocPressureShape in
theorem LocShapeInterpolation.proof : LocShapeInterpolation.Stmt := by
  intro n _ r₀ r₁ hr₀ hr₁
  obtain ⟨C, hC, hnum⟩ := numerator_error (locPressureShape n) (shape_smooth n) r₀ r₁ hr₀ hr₁
  obtain ⟨D, hD, hden⟩ := numerator_error (fun r => locPressureShape n r⁻¹)
    (reciprocal_smooth n) r₁⁻¹ r₀⁻¹ (inv_pos.mpr (hr₀.trans_le hr₁))
    ((inv_le_inv₀ (hr₀.trans_le hr₁) hr₀).2 hr₁)
  refine ⟨C + D * r₀⁻¹ ^ 2, by positivity, ?_⟩
  intro B t w h _ hasp hh ht hw R t₀ w₀ x y
  have htpos : 0 < t := by
    have := Nat.mul_div_le t h
    omega
  have hwpos : 0 < w := by
    have := Nat.mul_div_le w h
    omega
  have hs := reciprocal_aspect hr₀ hr₁ htpos hwpos hasp
  have htR : 0 < (t : ℝ) := by exact_mod_cast htpos
  have hwR : 0 < (w : ℝ) := by exact_mod_cast hwpos
  have hrat : (h : ℝ) / t ≤ r₀⁻¹ * ((h : ℝ) / w) := by
    have ht' := (le_div_iff₀ hwR).1 hasp.1
    apply (div_le_iff₀ htR).2
    rw [show r₀⁻¹ * ((h : ℝ) / w) * t =
      ((h : ℝ) / w / r₀) * t by ring]
    calc
      (h : ℝ) = ((h : ℝ) / w / r₀) * (r₀ * w) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left ht' (by positivity)
  have herr₁ : C * ((h : ℝ) / w) ^ 2 ≤ (C + D * r₀⁻¹ ^ 2) * ((h : ℝ) / w) ^ 2 :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (sq_nonneg _)
  have herr₂ : D * ((h : ℝ) / t) ^ 2 ≤ (C + D * r₀⁻¹ ^ 2) * ((h : ℝ) / w) ^ 2 := by
    calc
      _ ≤ D * (r₀⁻¹ * ((h : ℝ) / w)) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hrat 2) hD.le
      _ = (D * r₀⁻¹ ^ 2) * ((h : ℝ) / w) ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC.le) (sq_nonneg _)
  constructor
  · intro c hc
    obtain ⟨hup, hlo⟩ := hnum t w h hasp hh ht hw c hc
    exact ⟨(add_constant_error hup).trans herr₁, (add_constant_error' hlo).trans herr₁⟩
  · intro a ha
    obtain ⟨hup, hlo⟩ := hden w t h hs hh hw ht a ha
    simp only [inv_div] at hup hlo
    exact ⟨(add_constant_error hup).trans herr₂, (add_constant_error' hlo).trans herr₂⟩

end SigmaModel

