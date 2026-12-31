module

public import SigmaModel.Statements.FieldLimit.Values
public import SigmaModel.Proofs.Bg.Lattice.Cell.Geometry
public import SigmaModel.Proofs.Loc.History.Translation
public import SigmaModel.Proofs.Loc.Reflection.Density
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! FieldValueGamma (L7954, L7959): the zero-mass estimate of FieldValueAnchor
also bounds differences of two smooth cell directions. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.FieldValueGamma

noncomputable section

private def cellTest (m : ℝ) (z : Lattice) : E2 → ℝ :=
  (Bg.gridCell 0 m⁻¹ z).indicator (fun _ => m ^ 2)

private theorem cellTest_integrable {m : ℝ} (hm : 0 < m) (z : Lattice) :
    Integrable (cellTest m z) := by
  rw [cellTest, integrable_indicator_iff (Bg.Cell.measurableSet_gridCell _ _ _)]
  apply integrableOn_const
  · rw [Bg.gridCell, Bg.Cell.volume_planeCell _ (inv_nonneg.mpr hm.le)]
    exact ENNReal.ofReal_ne_top
  · simp

private theorem cellTest_mass {m : ℝ} (hm : 0 < m) (z : Lattice) :
    ∫ x, cellTest m z x = 1 := by
  rw [cellTest, integral_indicator (Bg.Cell.measurableSet_gridCell _ _ _),
    setIntegral_const, measureReal_def, Bg.gridCell,
    Bg.Cell.volume_planeCell _ (inv_nonneg.mpr hm.le), ENNReal.toReal_ofReal (sq_nonneg _),
    smul_eq_mul]
  field_simp

private theorem cellTest_weight {m : ℝ} (hm : 0 < m) (z u : Lattice) :
    fieldWeight m⁻¹ (cellTest m z) u = if u = z then 1 else 0 := by
  classical
  by_cases h : u = z
  · subst u
    simp only [ite_true]
    unfold fieldWeight Bg.cellMass
    rw [← integral_indicator (Bg.Cell.measurableSet_gridCell _ _ _)]
    have he : (Bg.gridCell 0 m⁻¹ z).indicator (cellTest m z) = cellTest m z := by
      funext x
      by_cases hx : x ∈ Bg.gridCell 0 m⁻¹ z <;> simp [cellTest, hx]
    rw [he, cellTest_mass hm]
  · rw [ite_eq_right h]
    unfold fieldWeight Bg.cellMass
    rw [setIntegral_congr_fun (Bg.Cell.measurableSet_gridCell _ _ _) (g := fun _ => 0)]
    · simp
    · intro x hx
      exact Set.indicator_of_notMem (fun hz =>
        Set.disjoint_left.mp (Bg.Cell.disjoint_gridCell 0 (inv_pos.mpr hm) h) hx hz) _

private theorem cellTest_support {m : ℝ} (hm : 4 ≤ m) (z : Lattice)
    (hz : ∀ i, |(z i : ℝ)| ≤ m ^ 2 / 4) :
    ∀ x, m < ‖x‖ → cellTest m z x = 0 := by
  intro x hx
  apply Set.indicator_of_notMem
  intro h
  have hc (i : Fin 2) : |x i| ≤ m / 2 := by
    have hi := h i
    simp only [zero_add, PiLp.smul_apply, smul_eq_mul] at hi
    change m⁻¹ * (z i : ℝ) ≤ x i ∧ x i < m⁻¹ * (z i : ℝ) + m⁻¹ at hi
    have hleft := mul_le_mul_of_nonneg_left (abs_le.mp (hz i)).1 (by positivity : 0 ≤ m⁻¹)
    have hright := mul_le_mul_of_nonneg_left (abs_le.mp (hz i)).2 (by positivity : 0 ≤ m⁻¹)
    have he : m⁻¹ * (m ^ 2 / 4) = m / 4 := by field_simp
    rw [he] at hright
    rw [mul_neg, he] at hleft
    have hm' : m⁻¹ ≤ m / 4 := (inv_le_iff_one_le_mul₀ (by linarith)).2 (by nlinarith)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hsq := Bg.Cell.norm_sq_le_of_coords x hc
  nlinarith

private theorem localize_fixed {ζ h f : E2 → ℝ} (hζ : IsFieldCutoff ζ) {m : ℝ}
    (hm : 0 < m) (hf : ∀ x, m < ‖x‖ → f x = 0) :
    fieldLocalize ζ h m f = f := by
  have hz (x : E2) : ζ (m⁻¹ • x) * f x = f x := by
    by_cases hx : ‖x‖ ≤ m
    · rw [hζ.one, one_mul]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hm.le)]
      exact (inv_mul_le_one₀ hm).mpr hx
    · rw [hf x (lt_of_not_ge hx), mul_zero]
  have hc (x : E2) : (1 - ζ (m⁻¹ • x)) * f x = 0 := by
    rw [sub_mul, one_mul, hz, sub_self]
  funext x
  simp [fieldLocalize, hz, hc]

/-- A pair of cells in the interior of the cutoff is a zero-integral test
with total absolute mass at most two. -/
theorem inner_chord {R n L : ℕ} [NeZero L] (ρ : ℝ → ℝ) (c : ℝ) (S : ℕ → ℝ)
    (k : ℕ) {m : ℝ} (hm : 4 ≤ m) (hb : 0 < S k) {ζ h : E2 → ℝ}
    (hζ : IsFieldCutoff ζ) (μ : Measure (Config (Site R R) n)) (p : ℝ≥0∞)
    {A : ℝ} (hA : 0 ≤ A)
    (hz : ∀ f : E2 → ℝ, Integrable f → (∫ x, f x) = 0 →
      eLpNorm (fieldSmooth (L := L) ρ c S k m ζ h f) p μ ≤
        ENNReal.ofReal A * eLpNorm f 1 volume)
    (z : Lattice) (hi : ∀ i, |(z i : ℝ)| ≤ m ^ 2 / 4) :
    eLpNorm (fun q => fieldDirection (L := L) ρ c S k z q -
      fieldDirection (L := L) ρ c S k 0 q) p μ ≤
        ENNReal.ofReal (2 * A / Real.sqrt (S k)) := by
  classical
  let f := cellTest m z - cellTest m 0
  have hm' : 0 < m := by linarith
  have hf := (cellTest_integrable hm' z).sub (cellTest_integrable hm' 0)
  have hmass : ∫ x, f x = 0 := by
    dsimp [f]
    rw [integral_sub (cellTest_integrable hm' z) (cellTest_integrable hm' 0),
      cellTest_mass hm', cellTest_mass hm', sub_self]
  have hloc : fieldLocalize ζ h m f = f := localize_fixed hζ hm' fun x hx => by
    change cellTest m z x - cellTest m 0 x = 0
    rw [cellTest_support hm z hi x hx, cellTest_support hm 0 (by intro i; simp; positivity) x hx,
      sub_self]
  have hw (u : Lattice) : fieldWeight m⁻¹ f u =
      (if u = z then 1 else 0) - (if u = 0 then 1 else 0) := by
    unfold f fieldWeight Bg.cellMass
    change (∫ x in Bg.gridCell 0 m⁻¹ u, cellTest m z x - cellTest m 0 x) = _
    rw [integral_sub (cellTest_integrable hm' z).integrableOn
      (cellTest_integrable hm' 0).integrableOn]
    exact congrArg₂ (· - ·) (cellTest_weight hm' z u) (cellTest_weight hm' 0 u)
  have hnorm (u : Lattice) : eLpNorm (cellTest m u) 1 volume = 1 := by
    rw [eLpNorm_one_eq_lintegral_enorm (cellTest_integrable hm' u).aestronglyMeasurable]
    have he : (fun x => ‖cellTest m u x‖ₑ) =
        fun x => ENNReal.ofReal (cellTest m u x) := by
      funext x
      apply Real.enorm_of_nonneg
      unfold cellTest
      by_cases hx : x ∈ Bg.gridCell 0 m⁻¹ u <;> simp [hx, sq_nonneg]
    rw [he, ← ofReal_integral_eq_lintegral_ofReal (cellTest_integrable hm' u)
      (ae_of_all _ fun x => by
        unfold cellTest
        by_cases hx : x ∈ Bg.gridCell 0 m⁻¹ u <;> simp [hx, sq_nonneg])]
    simp [cellTest_mass hm']
  have hfLp : eLpNorm f 1 volume ≤ 2 := by
    exact (eLpNorm_sub_le (f := cellTest m z) (g := cellTest m 0) le_rfl).trans
        (by rw [hnorm, hnorm]; norm_num)
  have he : fieldSmooth (L := L) ρ c S k m ζ h f =
      Real.sqrt (S k) • (fun q : Config (Site R R) n =>
        fieldDirection (L := L) ρ c S k z q -
          fieldDirection (L := L) ρ c S k 0 q) := by
    funext q
    unfold fieldSmooth fieldSmoothAmbient
    rw [hloc]
    simp_rw [hw, sub_smul]
    rw [Summable.tsum_sub]
    · simp [fieldDirection, ambient, ite_smul]
      rfl
    · apply summable_of_ne_finset_zero (s := {z})
      intro u hu
      simp [show u ≠ z by simpa using hu]
    · apply summable_of_ne_finset_zero (s := {0})
      intro u hu
      simp [show u ≠ 0 by simpa using hu]
  have hbound := (hz f hf hmass).trans (mul_le_mul' le_rfl hfLp)
  rw [he, eLpNorm_const_smul, Real.enorm_of_nonneg (Real.sqrt_nonneg _)] at hbound
  have hpos : 0 < Real.sqrt (S k) := Real.sqrt_pos.2 hb
  apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hpos).ne' ENNReal.ofReal_ne_top).mp
  refine hbound.trans ?_
  rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← ENNReal.ofReal_ofNat,
    ← ENNReal.ofReal_mul hA]
  have hcancel : Real.sqrt (S k) * (2 * A / Real.sqrt (S k)) = A * 2 := by
    field_simp
  rw [hcancel]

private theorem translate_direction {R n L : ℕ} [NeZero L] [NeZero R]
    (hn : 3 ≤ n) (β : ℝ) (ρ : ℝ → ℝ) (c : ℝ) (S : ℕ → ℝ) (k : ℕ)
    (hy : Continuous (mobDirection (n := n) (L := L) ρ c S k))
    (p : ℝ≥0∞) (z w : Lattice) :
    eLpNorm (fun q => fieldDirection (L := L) ρ c S k (z + w) q -
      fieldDirection (L := L) ρ c S k w q) p (torusLaw β R R n) =
    eLpNorm (fun q => fieldDirection (L := L) ρ c S k z q -
      fieldDirection (L := L) ρ c S k 0 q) p (torusLaw β R R n) := by
  let a := fieldCorner R R (L ^ k) w
  let T := fun (q : Config (Site R R) n) x => q (x + a)
  let f := fun q : Config (Site R R) n => fieldDirection (L := L) ρ c S k z q -
    fieldDirection (L := L) ρ c S k 0 q
  have hc (u : Lattice) :
      fieldCorner R R (L ^ k) (u + w) =
        fieldCorner R R (L ^ k) u + a := by
    simp [fieldCorner, Bg.reduceSite, a, mul_add]
  have hread (u : Lattice) (q : Config (Site R R) n) :
      fieldDirection (L := L) ρ c S k u (T q) =
        fieldDirection (L := L) ρ c S k (u + w) q := by
    unfold fieldDirection
    congr 1
    funext d
    simp [ambient, mobCellSpins, mobSite, hc, T, add_right_comm]
  have hcont (u : Lattice) : Continuous (fieldDirection (t := R) (w := R)
      (n := n) (L := L) ρ c S k u) :=
    hy.comp (continuous_pi fun d => continuous_subtype_val.comp (continuous_apply _))
  have hf : Measurable f := (hcont z).measurable.sub (hcont 0).measurable
  have ht : Measurable T := Measurable.of_eval fun _ => measurable_pi_apply _
  have hm := LocMicroscopicTranslation.proof n hn (Periods.square R R) β a
  change (periodLaw (Bg.reduceSite R R) n β).map T = periodLaw (Bg.reduceSite R R) n β at hm
  rw [periodLaw_reduceSite] at hm
  have he : (fun q => fieldDirection (L := L) ρ c S k (z + w) q -
      fieldDirection (L := L) ρ c S k w q) = f ∘ T := by
    funext q
    simp [f, hread]
  rw [he, ← eLpNorm_map_measure hf.aestronglyMeasurable ht.aemeasurable, hm]

/-- A bounded number of translations extends the interior chord estimate to all
cells with nonzero localized weights. -/
theorem extend_chord {R n L : ℕ} [NeZero L] [NeZero R] (hn : 3 ≤ n)
    (β : ℝ) (ρ : ℝ → ℝ) (c : ℝ) (S : ℕ → ℝ) (k : ℕ)
    (hy : Continuous (mobDirection (n := n) (L := L) ρ c S k))
    {m : ℝ} (hm : 8 ≤ m) (p : ℝ≥0∞) (hp : 1 ≤ p) {A : ℝ} (hA : 0 ≤ A)
    (hlocal : ∀ z : Lattice, (∀ i, |(z i : ℝ)| ≤ m ^ 2 / 4) →
      eLpNorm (fun q => fieldDirection (L := L) ρ c S k z q -
        fieldDirection (L := L) ρ c S k 0 q) p (torusLaw β R R n) ≤ ENNReal.ofReal A)
    (z : Lattice) (hz : ∀ i, |(z i : ℝ)| ≤ 3 * m ^ 2) :
    eLpNorm (fun q => fieldDirection (L := L) ρ c S k z q -
      fieldDirection (L := L) ρ c S k 0 q) p (torusLaw β R R n) ≤
        ENNReal.ofReal (17 * A) := by
  let a : Lattice := fun i => z i / 16
  let d : Lattice := fun i => z i % 16
  let y (u : Lattice) := fieldDirection (t := R) (w := R) (n := n) (L := L) ρ c S k u
  have ha (i : Fin 2) : |(a i : ℝ)| ≤ m ^ 2 / 4 := by
    have hh : 16 * a i ≤ z i ∧ z i < 16 * a i + 16 := by
      dsimp [a]
      omega
    have hl : 16 * (a i : ℝ) ≤ z i := by exact_mod_cast hh.1
    have hu : (z i : ℝ) < 16 * (a i : ℝ) + 16 := by exact_mod_cast hh.2
    exact abs_le.mpr ⟨by nlinarith [(abs_le.mp (hz i)).1],
      by nlinarith [(abs_le.mp (hz i)).2]⟩
  have hd (i : Fin 2) : |(d i : ℝ)| ≤ m ^ 2 / 4 := by
    have hh : 0 ≤ d i ∧ d i < 16 := by dsimp [d]; omega
    have hl : (0 : ℝ) ≤ d i := by exact_mod_cast hh.1
    have hu : (d i : ℝ) < 16 := by exact_mod_cast hh.2
    rw [abs_of_nonneg hl]
    nlinarith
  have htrans (u v : Lattice) (hu : ∀ i, |(u i : ℝ)| ≤ m ^ 2 / 4) :
      eLpNorm (y (u + v) - y v) p (torusLaw β R R n) ≤ ENNReal.ofReal A := by
    exact (translate_direction hn β ρ c S k hy p u v).le.trans (hlocal u hu)
  have hnsmul (j : ℕ) : eLpNorm (y (j • a) - y 0) p (torusLaw β R R n) ≤
      ENNReal.ofReal (j * A) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [succ_nsmul, add_comm, show y (a + j • a) - y 0 =
        (y (a + j • a) - y (j • a)) + (y (j • a) - y 0) by abel]
      refine (eLpNorm_add_le hp).trans (add_le_add (htrans a (j • a) ha) ih |>.trans ?_)
      rw [← ENNReal.ofReal_add hA (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      push_cast
      linarith
  have he : z = d + 16 • a := by
    funext i
    change z i = z i % 16 + 16 • (z i / 16)
    rw [nsmul_eq_mul]
    omega
  change eLpNorm (y z - y 0) p (torusLaw β R R n) ≤ _
  rw [he, show y (d + 16 • a) - y 0 =
    (y (d + 16 • a) - y (16 • a)) + (y (16 • a) - y 0) by abel]
  refine (eLpNorm_add_le hp).trans (add_le_add (htrans d (16 • a) hd) (hnsmul 16) |>.trans ?_)
  rw [← ENNReal.ofReal_add hA (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  norm_num
  linarith

end

end SigmaModel.FieldValueGamma
