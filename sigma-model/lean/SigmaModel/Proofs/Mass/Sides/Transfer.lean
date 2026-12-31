module

public import SigmaModel.Proofs.Mass.Sides.RowTransfer
public import SigmaModel.Proofs.Model.Literal.PartitionPositive

/-!
# MassSides (L6209–L6214, L6235–L6239)

Area cancellation in the pressure window and two one-coordinate norm transfers.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel

namespace MassSides

private abbrev WindowSide (R t : ℕ) : Prop :=
  3 ≤ t ∧ (R : ℝ) / 4 ≤ t ∧ t ≤ 2 * R

private theorem partition_ratio_le {n R t t' u w : ℕ}
    [NeZero t] [NeZero t'] [NeZero u] [NeZero w]
    (hn : 3 ≤ n) {β pressure C₀ : ℝ}
    (hwin : MassPressureWindow n β pressure C₀ R)
    (ht : WindowSide R t) (ht' : WindowSide R t') (hu : WindowSide R u)
    (hw : WindowSide R w) (hsum : t' + u = 2 * t) :
    Real.sqrt (partitionFn β t' w n * partitionFn β u w n) /
        partitionFn β t w n ≤ Real.exp C₀ := by
  have hz := (PartitionPositive.proof n (by omega) β t w).2
  have hz' := (PartitionPositive.proof n (by omega) β t' w).2
  have hzu := (PartitionPositive.proof n (by omega) β u w).2
  have h₁ := (hwin t w ht.1 hw.1 ht.2.1 ht.2.2 hw.2.1 hw.2.2).1
  have h₂ := (hwin t' w ht'.1 hw.1 ht'.2.1 ht'.2.2 hw.2.1 hw.2.2).2
  have h₃ := (hwin u w hu.1 hw.1 hu.2.1 hu.2.2 hw.2.1 hw.2.2).2
  unfold excess at h₁ h₂ h₃
  have hs : (t' : ℝ) + u = 2 * t := by exact_mod_cast hsum
  have harea : (t' : ℝ) * w * pressure + u * w * pressure =
      2 * ((t : ℝ) * w * pressure) := by
    calc
      _ = ((t' : ℝ) + u) * w * pressure := by ring
      _ = _ := by rw [hs]; ring
  rw [← Real.exp_log (show 0 < Real.sqrt (partitionFn β t' w n * partitionFn β u w n) /
    partitionFn β t w n from by positivity)]
  apply Real.exp_le_exp.mpr
  rw [Real.log_div (by positivity) hz.ne', Real.log_sqrt (by positivity),
    Real.log_mul hz'.ne' hzu.ne']
  linarith

private structure SideChange (R s t t' u : ℕ) : Prop where
  source : WindowSide R t
  target : WindowSide R t'
  extra : WindowSide R u
  fits : s ≤ t
  doubled : 2 * s ≤ t'
  area : t' + u = 2 * t

private theorem large_changes {R P s : ℕ} (hR : 5 ≤ R) (hP : 3 ≤ P)
    (hlo : (R : ℝ) / Real.sqrt 2 ≤ P) (hhi : (P : ℝ) ≤ Real.sqrt 2 * R)
    (hs : 4 * s ≤ R) :
    SideChange R s R P (2 * R - P) ∧ SideChange R s P R (2 * P - R) := by
  have hroot : 0 < Real.sqrt 2 := by positivity
  have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hrootlo : (7 : ℝ) / 5 < Real.sqrt 2 := by nlinarith
  have hroothi : Real.sqrt 2 < 3 / 2 := by nlinarith
  have hRpos : 0 < (R : ℝ) := by exact_mod_cast (show 0 < R by omega)
  have hR₅ : (5 : ℝ) ≤ R := by exact_mod_cast hR
  have hlo' : Real.sqrt 2 * R ≤ 2 * P := calc
    _ ≤ Real.sqrt 2 * (P * Real.sqrt 2) :=
      mul_le_mul_of_nonneg_left ((div_le_iff₀ hroot).mp hlo) hroot.le
    _ = (P : ℝ) * (Real.sqrt 2) ^ 2 := by ring
    _ = _ := by rw [hsq]; ring
  have hPlower : (7 : ℝ) / 5 * R < 2 * P :=
    (mul_lt_mul_of_pos_right hrootlo hRpos).trans_le hlo'
  have hPupper : (P : ℝ) < 3 / 2 * R :=
    hhi.trans_lt (mul_lt_mul_of_pos_right hroothi hRpos)
  have h₁ : P + 2 < 2 * R := by
    exact_mod_cast (show (P : ℝ) + 2 < 2 * R by linarith)
  have h₂ : R + 2 < 2 * P := by
    exact_mod_cast (show (R : ℝ) + 2 < 2 * P by linarith)
  have hsR : (4 : ℝ) * s ≤ R := by exact_mod_cast hs
  have hsP : 2 * s ≤ P := by
    exact_mod_cast (show (2 : ℝ) * s ≤ P by linarith)
  have hRwin : WindowSide R R := ⟨by omega, by linarith, by omega⟩
  have hPwin : WindowSide R P :=
    ⟨hP, by linarith, by exact_mod_cast (show (P : ℝ) ≤ 2 * R by linarith)⟩
  have hu₁ : WindowSide R (2 * R - P) := by
    refine ⟨by omega, ?_, by omega⟩
    rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat]
    linarith
  have hu₂ : WindowSide R (2 * P - R) := by
    refine ⟨by omega, ?_, ?_⟩
    · rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat]
      linarith
    · have hh : 2 * P ≤ 3 * R := by
        exact_mod_cast (show (2 : ℝ) * P ≤ 3 * R by linarith)
      omega
  exact ⟨⟨hRwin, hPwin, hu₁, by omega, hsP, by omega⟩,
    ⟨hPwin, hRwin, hu₂, by omega, by omega, by omega⟩⟩

private theorem square_offsets (a : Site 0 0) (s : ℕ) :
    ∃ (r c : square a s → Fin s),
      (∀ i, coordInt i.val.1 = coordInt a.1 + (r i).val) ∧
      (∀ i, coordInt i.val.2 = coordInt a.2 + (c i).val) := by
  classical
  have hmem (i : square a s) :
      ∃ (j k : Fin s),
        coordInt i.val.1 = coordInt a.1 + j.val ∧
        coordInt i.val.2 = coordInt a.2 + k.val := by
    have hi : i.val ∈ square a s := i.property
    unfold SigmaModel.square at hi
    rw [Finset.mem_image] at hi
    obtain ⟨⟨j, k⟩, hjk, heq⟩ := hi
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hjk
    refine ⟨⟨j, hjk.1⟩, ⟨k, hjk.2⟩, ?_, ?_⟩
    · rw [← heq]
      rfl
    · rw [← heq]
      rfl
  choose r c h using hmem
  exact ⟨r, c, fun i => (h i).1, fun i => (h i).2⟩

private theorem transfer_square {n R s t t' u : ℕ} [NeZero t] [NeZero t']
    (hn : 3 ≤ n) {β pressure C₀ : ℝ} (hβ : 0 < β) (hC₀ : 0 ≤ C₀)
    (hwin : MassPressureWindow n β pressure C₀ R)
    (h : SideChange R s t t' u) (hs : 1 ≤ s)
    (a : Site 0 0) {F : Config (square a s) n → ℝ} (hF : Measurable F)
    {p : ℝ} (hp : 1 ≤ p) :
    eLpNorm (massRead Subtype.val F) (ENNReal.ofReal p) (torusLaw β t t n) ≤
      ENNReal.ofReal (Real.exp C₀ * Real.sqrt (Real.exp C₀)) *
        eLpNorm (massRead Subtype.val F) (ENNReal.ofReal (4 * p)) (torusLaw β t' t' n) := by
  have : NeZero u := ⟨by have := h.extra.1; omega⟩
  obtain ⟨r, c, hr, hc⟩ := square_offsets a s
  let pos : square a s → Site 0 0 := Subtype.val
  have hp₀ : 0 < p := by linarith
  have hp₂ : 0 < 2 * p := by positivity
  have hA₁ := partition_ratio_le hn hwin h.source h.target h.extra h.source h.area
  have hA₂ := partition_ratio_le hn hwin h.source h.target h.extra h.target h.area
  have hfirst := row_norm_le hn hβ h.source.1 h.target.1 h.extra.1 h.source.1
    hs h.fits h.doubled h.area hA₁ pos (coordInt a.1) r hr hF hp₀
  have hsecond := row_norm_le hn hβ h.source.1 h.target.1 h.extra.1 h.target.1
    hs h.fits h.doubled h.area hA₂ (fun i => ((pos i).2, (pos i).1))
    (coordInt a.2) c hc hF hp₂
  have horder : 2 * (2 * p) = 4 * p := by ring
  rw [horder, ← swap_norm (t := t') (w := t) (by omega) β pos hF,
    ← swap_norm (t := t') (w := t') (by omega) β pos hF] at hsecond
  let D := ENNReal.ofReal (Real.exp C₀)
  have hD : 1 ≤ D := ENNReal.one_le_ofReal.mpr (Real.one_le_exp hC₀)
  have hpow₁ : D ^ (1 / p) ≤ D := by
    calc
      _ ≤ D ^ (1 : ℝ) :=
        ENNReal.rpow_le_rpow_of_exponent_le hD ((div_le_iff₀ hp₀).mpr (by linarith))
      _ = _ := ENNReal.rpow_one _
  have hpow₂ : D ^ (1 / (2 * p)) ≤ D ^ (1 / 2 : ℝ) :=
    ENNReal.rpow_le_rpow_of_exponent_le hD ((div_le_iff₀ hp₂).mpr (by linarith))
  calc
    _ ≤ D ^ (1 / p) *
        eLpNorm (massRead pos F) (ENNReal.ofReal (2 * p)) (torusLaw β t' t n) := hfirst
    _ ≤ D ^ (1 / p) * (D ^ (1 / (2 * p)) *
        eLpNorm (massRead pos F) (ENNReal.ofReal (4 * p)) (torusLaw β t' t' n)) :=
      mul_le_mul_right hsecond _
    _ ≤ D * (D ^ (1 / 2 : ℝ) *
        eLpNorm (massRead pos F) (ENNReal.ofReal (4 * p)) (torusLaw β t' t' n)) :=
      mul_le_mul' hpow₁ (mul_le_mul_left hpow₂ _)
    _ = _ := by
      rw [← mul_assoc]
      unfold D
      rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_nonneg _) (by norm_num),
        ← Real.sqrt_eq_rpow, ← ENNReal.ofReal_mul (Real.exp_nonneg _)]

private theorem dyadic_four {P : ℕ} (hP : 3 ≤ P) (hd : IsDyadic P)
    (hhi : (P : ℝ) ≤ Real.sqrt 2 * 4) : P = 4 := by
  have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hroot : Real.sqrt 2 < 3 / 2 := by nlinarith
  have hP₆ : P < 6 := by
    exact_mod_cast (show (P : ℝ) < 6 by linarith)
  obtain ⟨k, rfl⟩ := hd
  have hk : k < 3 := by
    by_contra! hk
    have h := Nat.pow_le_pow_right (by decide : 0 < 2) hk
    norm_num at h
    omega
  interval_cases k <;> norm_num at *

private theorem square_zero_empty (a : Site 0 0) : IsEmpty (square a 0) := by
  refine ⟨fun i => ?_⟩
  have hi : i.val ∈ square a 0 := i.property
  unfold SigmaModel.square at hi
  simp at hi

private theorem empty_norm {I : Type*} [IsEmpty I] {n T : ℕ} [NeZero T]
    (hn : 0 < n) (β : ℝ) (pos : I → Site 0 0) (F : Config I n → ℝ)
    (q₀ : Config I n) {p : ℝ} (hp : 0 < p) :
    eLpNorm (massRead pos F) (ENNReal.ofReal p) (torusLaw β T T n) = ‖F q₀‖ₑ := by
  have := isProbabilityMeasure_torusLaw hn β T T
  have hconst : massRead (t := T) (w := T) pos F = fun _ => F q₀ := by
    funext q
    unfold massRead
    congr 1
    funext i
    exact isEmptyElim i
  rw [hconst, eLpNorm_const _ (by simp [hp]) (IsProbabilityMeasure.ne_zero _)]
  simp

end MassSides

theorem MassSides.proof : MassSides.Stmt := by
  intro C₀ hC₀
  let C := Real.exp C₀ * Real.sqrt (Real.exp C₀)
  have hC : 1 ≤ C := by
    have ha := Real.one_le_exp hC₀
    have hb : 1 ≤ Real.sqrt (Real.exp C₀) := by
      simpa using Real.sqrt_le_sqrt ha
    exact one_le_mul_of_one_le_of_one_le ha hb
  have hmul (x : ℝ≥0∞) : x ≤ ENNReal.ofReal C * x := by
    simpa using mul_le_mul_left (ENNReal.one_le_ofReal.mpr hC) x
  refine ⟨C, by linarith, ?_⟩
  intro n hn β pressure hβ _ R P _ _ hR hP hd hlo hhi hwin a s hs F hF p hp
  dsimp only
  have hp₀ : 0 < p := by linarith
  have hp₄ : 0 < 4 * p := by positivity
  by_cases hzero : s = 0
  · subst s
    have := MassSides.square_zero_empty a
    let q₀ : Config (square a 0) n := fun i => isEmptyElim i
    rw [MassSides.empty_norm (T := R) (by omega) β Subtype.val F q₀ hp₀,
      MassSides.empty_norm (T := P) (by omega) β Subtype.val F q₀ hp₄,
      MassSides.empty_norm (T := P) (by omega) β Subtype.val F q₀ hp₀,
      MassSides.empty_norm (T := R) (by omega) β Subtype.val F q₀ hp₄]
    exact ⟨hmul _, hmul _⟩
  by_cases he : R = P
  · subst P
    have := isProbabilityMeasure_torusLaw (n := n) (by omega) β R R
    have hnorm : eLpNorm (massRead Subtype.val F) (ENNReal.ofReal p) (torusLaw β R R n) ≤
        eLpNorm (massRead Subtype.val F) (ENNReal.ofReal (4 * p)) (torusLaw β R R n) :=
      eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal (by linarith))
    exact ⟨hnorm.trans (hmul _), hnorm.trans (hmul _)⟩
  have hR₅ : 5 ≤ R := by
    by_contra! hsmall
    have hfour : R = 4 := by omega
    subst R
    exact he (MassSides.dyadic_four hP hd hhi).symm
  obtain ⟨hRP, hPR⟩ := MassSides.large_changes hR₅ hP hlo hhi hs
  exact ⟨MassSides.transfer_square hn hβ hC₀ hwin hRP (by omega) a hF hp,
    MassSides.transfer_square hn hβ hC₀ hwin hPR (by omega) a hF hp⟩

end SigmaModel
