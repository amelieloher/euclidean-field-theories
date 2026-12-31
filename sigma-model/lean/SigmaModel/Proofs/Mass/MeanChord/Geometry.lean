module

public import SigmaModel.Statements.Mass.Periods
public import SigmaModel.Defs.Mob.Geometry
public import SigmaModel.Proofs.Cost.Tuples.Geometry
public import SigmaModel.Proofs.Loc.History.Translation
public import SigmaModel.Proofs.Loc.Reflection.Density
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! Common square readouts and translation for the mean chords of L6264–L6269. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel

/-- Normalizing a vector costs at most twice its distance to a unit vector. -/
theorem norm_normalized_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v e : E) (he : ‖e‖ = 1) : ‖‖v‖⁻¹ • v - e‖ ≤ 2 * ‖v - e‖ := by
  by_cases hv : v = 0
  · simp [hv, he]
  have hp : 0 < ‖v‖ := norm_pos_iff.mpr hv
  calc
    _ = ‖(‖v‖⁻¹ • v - v) + (v - e)‖ := by congr 1; abel
    _ ≤ ‖‖v‖⁻¹ • v - v‖ + ‖v - e‖ := norm_add_le _ _
    _ = |1 - ‖v‖| + ‖v - e‖ := by
      rw [show ‖v‖⁻¹ • v - v = (‖v‖⁻¹ - 1) • v by simp [sub_smul],
        norm_smul, Real.norm_eq_abs]
      congr 1
      calc
        _ = |‖v‖⁻¹ - 1| * |‖v‖| := by rw [abs_of_nonneg hp.le]
        _ = _ := by rw [← abs_mul, sub_mul, inv_mul_cancel₀ hp.ne', one_mul]
    _ ≤ _ := by
      rw [← he, abs_sub_comm]
      linarith [abs_norm_sub_norm_le v e]

/-- The direction of a positive scalar multiple is unchanged. -/
theorem normalized_pos_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : E) {c : ℝ} (hc : 0 < c) :
    ‖c • v‖⁻¹ • (c • v) = ‖v‖⁻¹ • v := by
  rw [norm_smul, Real.norm_of_nonneg hc.le, mul_inv, smul_smul]
  congr 1
  field_simp

/-- The zero convention for the microscopic mean is Borel. -/
theorem measurable_meanDir {ι : Type*} {n : ℕ} (Q : Finset ι) :
    Measurable (fun q : Config ι n => meanDir q Q) := by
  have hm : Measurable (fun q : Config ι n => ∑ x ∈ Q, (q x : Amb n)) := by
    exact Finset.measurable_sum _ fun x _ => continuous_subtype_val.measurable.comp
      (measurable_pi_apply x)
  unfold meanDir
  exact hm.norm.inv.smul hm

namespace MassMeanChord

/-- The test of two cells uses only their arrays of lifted offsets. -/
theorem meanDir_cell {R n s : ℕ} (hs : s ≤ R) (a : Site R R)
    (q : Config (Site R R) n) :
    meanDir q (square a s) = meanDir (mobCellSpins (s := s) a q) Finset.univ := by
  classical
  let e := CostTuples.squareEquiv a hs
  have hsum : (∑ x ∈ square a s, (q x : Amb n)) =
      ∑ x : MobOffset s, (mobCellSpins a q x : Amb n) := by
    rw [← Finset.sum_coe_sort]
    exact (Equiv.sum_comp e (fun x => (q x : Amb n))).symm
  simp only [meanDir, hsum]

private theorem meanDir_translate {R n s : ℕ} (hs : s ≤ R) (a c : Site R R)
    (q : Config (Site R R) n) :
    meanDir (fun x => q (x + c)) (square a s) = meanDir q (square (a + c) s) := by
  rw [meanDir_cell hs, meanDir_cell hs]
  congr 1
  funext x
  simp [mobCellSpins, mobSite, add_right_comm]

/-- Translating two cells together preserves the chord moment. -/
theorem translate_chord {R n s : ℕ} [NeZero R] (hn : 3 ≤ n) (hs : s ≤ R)
    (β : ℝ) (p : ℝ≥0∞) (a b c : Site R R) :
    eLpNorm (fun q => meanDir q (square (a + c) s) - meanDir q (square (b + c) s))
      p (torusLaw β R R n) =
    eLpNorm (fun q => meanDir q (square a s) - meanDir q (square b s))
      p (torusLaw β R R n) := by
  let f := fun q : Config (Site R R) n => meanDir q (square a s) - meanDir q (square b s)
  let T := fun (q : Config (Site R R) n) x => q (x + c)
  have hf : Measurable f := (measurable_meanDir _).sub (measurable_meanDir _)
  have ht : Measurable T := Measurable.of_eval fun _ => measurable_pi_apply _
  have hm := LocMicroscopicTranslation.proof n hn (Periods.square R R) β c
  change (periodLaw (Bg.reduceSite R R) n β).map T =
    periodLaw (Bg.reduceSite R R) n β at hm
  rw [periodLaw_reduceSite] at hm
  have he : (fun q => meanDir q (square (a + c) s) - meanDir q (square (b + c) s)) =
      f ∘ T := by
    funext q
    simp only [f, T, Function.comp_apply, meanDir_translate hs]
  rw [he, ← eLpNorm_map_measure hf.aestronglyMeasurable ht.aemeasurable, hm]

private theorem coordInt_nat (z : ℕ) : coordInt (z : ZMod 0) = (z : ℤ) := by
  induction z with
  | zero => rfl
  | succ z ih =>
    rw [Nat.cast_succ]
    change coordInt (z : ZMod 0) + 1 = _
    rw [ih]
    push_cast
    rfl

/-- A mean chord between two cells read from the same lifted square on both periods. -/
theorem patch_chord (hTransfer : MassSides.Stmt) {C₀ : ℝ} (hC₀ : 0 ≤ C₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n R P ℓ s : ℕ} [NeZero R] [NeZero P],
    3 ≤ n → 3 ≤ R → 3 ≤ P → ℓ ≤ R → ℓ ≤ P →
    ∀ {β pr : ℝ}, 0 < β → IsPressure n β pr → IsDyadic P →
    (R : ℝ) / Real.sqrt 2 ≤ P → (P : ℝ) ≤ Real.sqrt 2 * R →
    MassPressureWindow n β pr C₀ R → 4 * s ≤ R → ∀ x y x' y' : ℕ,
    x + ℓ ≤ s → y + ℓ ≤ s → x' + ℓ ≤ s → y' + ℓ ≤ s → ∀ p : ℝ, 1 ≤ p →
      eLpNorm (fun q => meanDir q (square ((x : ZMod R), (y : ZMod R)) ℓ) -
        meanDir q (square ((x' : ZMod R), (y' : ZMod R)) ℓ))
        (ENNReal.ofReal p) (torusLaw β R R n) ≤ ENNReal.ofReal C *
      eLpNorm (fun q => meanDir q (square ((x : ZMod P), (y : ZMod P)) ℓ) -
        meanDir q (square ((x' : ZMod P), (y' : ZMod P)) ℓ))
        (ENNReal.ofReal (4 * p)) (torusLaw β P P n) := by
  obtain ⟨C, hC, hTransfer⟩ := hTransfer C₀ hC₀
  refine ⟨C, hC, ?_⟩
  intro n R P ℓ s _ _ hn hR hP hℓR hℓP β pr hβ hpr hd hl hu hw hfit x y x' y'
    hx hy hx' hy' p hp
  let z : Site 0 0 := 0
  let offset (a b : ℕ) (ha : a + ℓ ≤ s) (hb : b + ℓ ≤ s) (i : MobOffset ℓ) :
      square z s :=
    ⟨((a + i.1.val : ℕ), (b + i.2.val : ℕ)), Finset.mem_image.mpr
      ⟨(a + i.1.val, b + i.2.val), by
        simp only [Finset.mem_product, Finset.mem_range]; omega, by simp [z]⟩⟩
  let F (q : Config (square z s) n) := ‖
    meanDir (fun i => q (offset x y hx hy i)) Finset.univ -
    meanDir (fun i => q (offset x' y' hx' hy' i)) Finset.univ‖
  have hreadGrid (a b : ℕ) (ha : a + ℓ ≤ s) (hb : b + ℓ ≤ s) :
      Measurable (fun q : Config (square z s) n => fun i => q (offset a b ha hb i)) :=
    Measurable.of_eval fun _ => measurable_pi_apply _
  have hF : Measurable F := (((measurable_meanDir Finset.univ).comp
    (hreadGrid x y hx hy)).sub ((measurable_meanDir Finset.univ).comp
      (hreadGrid x' y' hx' hy'))).norm
  have hread (T : ℕ) (hℓ : ℓ ≤ T) :
      massRead (t := T) (w := T) Subtype.val F =
        fun q => ‖meanDir q (square ((x : ZMod T), (y : ZMod T)) ℓ) -
          meanDir q (square ((x' : ZMod T), (y' : ZMod T)) ℓ)‖ := by
    funext q
    have he (a b : ℕ) (ha : a + ℓ ≤ s) (hb : b + ℓ ≤ s) :
        (fun i : MobOffset ℓ => q ((coordInt (offset a b ha hb i).val.1 : ZMod T),
          (coordInt (offset a b ha hb i).val.2 : ZMod T))) =
          mobCellSpins ((a : ZMod T), (b : ZMod T)) q := by
      funext i
      change q ((coordInt ((a + i.1.val : ℕ) : ZMod 0) : ZMod T),
        (coordInt ((b + i.2.val : ℕ) : ZMod 0) : ZMod T)) = _
      rw [coordInt_nat, coordInt_nat]
      simp [mobCellSpins, mobSite]
    rw [meanDir_cell hℓ, meanDir_cell hℓ]
    exact congrArg norm (congrArg₂ (· - ·)
      (congrArg (fun q => meanDir q Finset.univ) (he x y hx hy))
      (congrArg (fun q => meanDir q Finset.univ) (he x' y' hx' hy')))
  have h := (hTransfer n hn β pr hβ hpr R P hR hP hd hl hu hw z s hfit F hF p hp).1
  dsimp only at h
  rw [hread R hℓR, hread P hℓP] at h
  have hm (T : ℕ) : Measurable (fun q : Config (Site T T) n =>
      meanDir q (square ((x : ZMod T), (y : ZMod T)) ℓ) -
      meanDir q (square ((x' : ZMod T), (y' : ZMod T)) ℓ)) :=
    (measurable_meanDir _).sub (measurable_meanDir _)
  rw [eLpNorm_norm _ (hm R).aestronglyMeasurable,
      eLpNorm_norm _ (hm P).aestronglyMeasurable] at h
  exact h

end MassMeanChord

end SigmaModel
