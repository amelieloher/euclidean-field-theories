module

public import KPZ.Defs.WeakExpansion
import KPZ.Proofs.Sec06.Contraction.Mixing
import KPZ.Proofs.Sec06.Contraction.Heat
import KPZ.Proofs.Sec06.Contraction.Product
import KPZ.Proofs.Sec06.OneStep.Units
import KPZ.Proofs.Sec05.Free.Heat
import Mathlib.MeasureTheory.Integral.Pi

/-! The free transfer after saturation (the proof of Lemma 6.5). -/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace KPZ.Contraction

private abbrev p (t : ℝ) := periodize (1 : ℝ≥0∞) (heatKernel t)

private theorem free_cell_mass {r : ℝ} (hr : 0 < r) :
    Integrable (p r) (volume.restrict (cell 1)) ∧ ∫ y in cell 1, p r y = 1 := by
  let μ : Measure Plane := volume.restrict (cell 1)
  have he : (∫⁻ y, ENNReal.ofReal (p r y) ∂μ) = 1 := by
    simpa only [sub_zero] using periodicHeat_mass (by simp : (0 : ℝ≥0∞) < 1) (by simp) hr 0
  have hm := periodicHeat_measurable 1 r
  have hp (y : Plane) : 0 ≤ p r y := (freeHeat_periodized_pos (by simp) hr _).le
  have hi := integrable_toReal_of_lintegral_ne_top (μ := μ) hm.ennreal_ofReal.aemeasurable
    (by change (∫⁻ y, ENNReal.ofReal (p r y) ∂μ) ≠ ⊤; rw [he]; exact ENNReal.one_ne_top)
  simp_rw [fun y => ENNReal.toReal_ofReal (hp y)] at hi
  refine ⟨hi, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hp) hm.aestronglyMeasurable,
    he, ENNReal.toReal_one]

private theorem unit_transfer_comparison {q D a : ℝ} (hq : 0 < q) (hq₁ : q < 1)
    (hD : 0 < D) (ha : 0 < a)
    (hp : ∀ u ∈ Set.Icc (1 : ℝ) 2, ∀ k : ℕ, ∀ z : Plane,
      a ≤ p (u+k) z ∧ |p (u+k) z - 1| ≤ D*q^k)
    {n : ℕ} {u : ℝ} (hu : u ∈ Set.Icc (1 : ℝ) 2) {i j : ℕ} (hij : i < j)
    (f : (Fin n → Plane) → ℝ) (hf : Measurable f) {M : ℝ} (hb : ∀ X, |f X| ≤ M) :
    let E := 1+2*D/a
    ∃ b : ℝ, |b| ≤ M ∧ ∀ Z : Fin n → Plane,
      |freeTransfer 1 (u+i) (u+j) f Z - b| ≤ M*(n : ℝ)*E^n*(2*D/a) * q^(j-i-1) := by
  let r := u + (i : ℝ)
  let t := u + (j : ℝ)
  let k := j-i-1
  let E := 1+2*D/a
  let L := 2*D/a
  let μ : Measure (Fin n → Plane) := volume.restrict (cellPi 1 n)
  let P := fun X : Fin n → Plane => ∏ i, p r (X i)
  have hr : 0 < r := add_pos_of_pos_of_nonneg (zero_lt_one.trans_le hu.1) (Nat.cast_nonneg _)
  have hrt : r < t := by
    have h : (i : ℝ) < j := by exact_mod_cast hij
    exact add_lt_add_right h u
  have ht : 0 < t := hr.trans hrt
  have he : t-r = 1+(k : ℝ) := by
    have hk : j = i+k+1 := by dsimp only [k]; omega
    dsimp only [t, r]
    nth_rw 1 [hk]
    push_cast
    ring
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hE : 1 ≤ E := by change 1 ≤ 1+L; linarith only [hL]
  have hμ : μ = Measure.pi (fun _ : Fin n => volume.restrict (cell 1)) := by
    dsimp only [μ]
    rw [cellPi, volume_pi, Measure.restrict_pi_pi]
  have hP (X : Fin n → Plane) : 0 ≤ P X := Finset.prod_nonneg fun i _ =>
    (freeHeat_periodized_pos (by simp) hr (X i)).le
  have hPm : Integrable P μ := by
    rw [hμ]
    exact Integrable.fintype_prod fun _ => (free_cell_mass hr).1
  have hPone : ∫ X, P X ∂μ = 1 := by
    rw [hμ]
    change (∫ X, ∏ i, p r (X i) ∂Measure.pi (fun _ : Fin n =>
      (volume : Measure Plane).restrict (cell 1))) = 1
    rw [integral_fintype_prod_eq_prod (fun _ : Fin n => p r)]
    simp only [(free_cell_mass hr).2, Finset.prod_const_one]
  let b := ∫ X, P X * f X ∂μ
  have hbase (X : Fin n → Plane) : ‖P X * f X‖ ≤ M * P X := by
    rw [norm_mul, Real.norm_of_nonneg (hP X), Real.norm_eq_abs, mul_comm M]
    exact mul_le_mul_of_nonneg_left (hb X) (hP X)
  have hPM : Measurable P := Finset.measurable_prod _ fun i _ =>
    (periodicHeat_measurable 1 r).comp (measurable_pi_apply i)
  have hbi := (hPm.const_mul M).mono' (hPM.mul hf).aestronglyMeasurable (ae_of_all _ hbase)
  have hPconst (B : ℝ) : ∫ X, B * P X ∂μ = B := by rw [integral_const_mul, hPone, mul_one]
  refine ⟨b, ?_, ?_⟩
  · rw [show |b| = ‖∫ X, P X * f X ∂μ‖ from (Real.norm_eq_abs _).symm]
    exact (norm_integral_le_integral_norm _).trans
      ((integral_mono hbi.norm (hPm.const_mul M) hbase).trans_eq (hPconst M))
  intro Z
  let R (X : Fin n → Plane) (i : Fin n) := p (t-r) (X i-Z i)/p t (Z i)
  let P' (X : Fin n → Plane) := (∏ i, R X i) * P X
  have hR₀ (X : Fin n → Plane) (i : Fin n) : 0 ≤ R X i :=
    div_nonneg (freeHeat_periodized_pos (by simp) (sub_pos.mpr hrt) _).le
      (freeHeat_periodized_pos (by simp) ht _).le
  have hRdiff (X : Fin n → Plane) (v : Fin n) : |R X v-1| ≤ L*q^k := by
    have hpt : 0 < p t (Z v) := ha.trans_le (hp u hu j _).1
    have hh₁ := (hp 1 (by norm_num) k (X v-Z v)).2
    have hh₂ : |p t (Z v)-1| ≤ D*q^k := ((hp u hu j _).2).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq.le hq₁.le
        (by dsimp only [k]; omega)) hD.le)
    have hdiff : |p (t-r) (X v-Z v)-p t (Z v)| ≤ 2*D*q^k := by
      rw [he, ← sub_sub_sub_cancel_right _ _ 1]
      linarith only [abs_sub (p (1+(k : ℝ)) (X v-Z v)-1) (p t (Z v)-1), hh₁, hh₂]
    dsimp only [R,L]
    rw [div_sub_one hpt.ne', abs_div, abs_of_pos hpt]
    refine (div_le_div_of_nonneg_right hdiff hpt.le).trans ?_
    exact (div_le_div_of_nonneg_left (by positivity) ha (hp u hu j _).1).trans_eq (by ring)
  have hRle (X : Fin n → Plane) (v : Fin n) : R X v ≤ E := by
    have hh := (le_abs_self (R X v-1)).trans (hRdiff X v)
    have hqk : q^k ≤ 1 := pow_le_one₀ hq.le hq₁.le
    have h := mul_le_mul_of_nonneg_left hqk hL
    change R X v ≤ 1+L
    linarith only [hh,h]
  have hprod (X : Fin n → Plane) :
      |(∏ i, R X i) - 1| ≤ ((n : ℝ)*E^n*L)*q^k := by
    have h := abs_prod_sub_le Finset.univ (R X) (fun _ => 1) (fun _ => E)
      (fun _ => L*q^k) (fun i _ => ⟨hR₀ X i,hRle X i⟩)
      (fun _ _ => ⟨zero_le_one,hE⟩)
      (fun i _ => ⟨mul_nonneg hL (pow_nonneg hq.le _), (hRdiff X i).trans
        (le_mul_of_one_le_right (mul_nonneg hL (pow_nonneg hq.le _)) hE)⟩)
    simp only [Finset.prod_const_one, Finset.sum_const, nsmul_eq_mul, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin] at h
    exact h.trans_eq (by ring)
  have hPm' : Measurable P' := by
    refine (Finset.measurable_prod _ fun i _ => ?_).mul hPM
    exact ((periodicHeat_measurable 1 (t-r)).comp
      ((measurable_pi_apply i).sub_const _)).div_const _
  have hPi : Integrable (fun X => P' X * f X) μ := by
    refine (hPm.const_mul (E^n*M)).mono' (hPm'.mul hf).aestronglyMeasurable (ae_of_all _ fun X => ?_)
    have h₀ : 0 ≤ ∏ i, R X i := Finset.prod_nonneg fun i _ => hR₀ X i
    have hh : ∏ i, R X i ≤ E^n := by
      simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
        (Finset.prod_le_prod₀ (s := Finset.univ) (g := fun _ => E)
          (fun i _ => hR₀ X i) (fun i _ => hRle X i))
    change ‖((∏ i, R X i) * P X) * f X‖ ≤ _
    rw [mul_assoc, norm_mul, Real.norm_of_nonneg h₀]
    exact (mul_le_mul hh (hbase X) (norm_nonneg _) (pow_nonneg (zero_le_one.trans hE) _)).trans_eq (by ring)
  have htr : freeTransfer 1 r t f Z = ∫ X, P' X * f X ∂μ := by
    rw [freeTransfer, ite_eq_left hrt]
    apply integral_congr_ae
    refine ae_of_all _ fun X => ?_
    apply congrArg (· * f X)
    simp only [transferDensity, P', R, P, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro w _
    ring
  change |freeTransfer 1 r t f Z - b| ≤ _
  rw [htr]
  change |(∫ X, P' X * f X ∂μ) - (∫ X, P X * f X ∂μ)| ≤ _
  have hbi' : Integrable (fun X => P X * f X) μ := hbi
  rw [← integral_sub hPi hbi', ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hdi := (hPi.sub hbi).norm
  refine (integral_mono hdi (hPm.const_mul (M*(n : ℝ)*E^n*L*q^k)) (fun X => ?_)).trans_eq
    (hPconst _)
  change ‖P' X * f X - P X * f X‖ ≤ _
  change ‖((∏ i, R X i) * P X) * f X - P X * f X‖ ≤ _
  rw [mul_assoc, ← sub_one_mul, norm_mul, Real.norm_eq_abs]
  have h₀ : 0 ≤ ((n : ℝ)*E^n*L)*q^k := by positivity
  exact (mul_le_mul (hprod X) (hbase X) (norm_nonneg _) h₀).trans_eq (by ring)

public theorem late_tests :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧ ∀ n : ℕ, ∃ B : ℝ, 0 < B ∧
      ∀ l : ℝ≥0∞, 1 ≤ l → l < ⊤ → ∀ u ∈ Set.Icc (1 : ℝ) 2, ∀ i j : ℕ, i < j →
        ∀ f : (Fin n → Plane) → ℝ, Measurable f → (∀ X, |f X| ≤ 1+n) →
          ∃ b : ℝ, |b| ≤ B ∧ ∀ Z : Fin n → Plane,
            |freeTransfer l ((u+i)*l.toReal^2) ((u+j)*l.toReal^2) f Z - b| ≤ B*q^(j-i) := by
  obtain ⟨q,D,a,hq,hq₁,hD,ha,hp⟩ := unit_heat_mixing
  refine ⟨q,hq,hq₁,fun n => ?_⟩
  let E := 1+2*D/a
  let A := (1+(n : ℝ))*n*E^n*(2*D/a)
  let B := 1+(n : ℝ)+A/q
  have hA : 0 ≤ A := by dsimp only [A,E]; positivity
  have hAq := div_nonneg hA hq.le
  refine ⟨B,by dsimp only [B]; positivity,?_⟩
  intro l hl hlt u hu i j hij f hf hb
  let L := l.toReal
  let g := fun X : Fin n → Plane => f (L • X)
  have hL : 0 < L := ENNReal.toReal_pos (zero_lt_one.trans_le hl).ne' hlt.ne
  obtain ⟨b,hb₀,hbZ⟩ := unit_transfer_comparison hq hq₁ hD ha hp hu hij g
    (hf.comp (measurable_const_smul L))
    (fun X => hb (L • X))
  change ∀ Z, |freeTransfer 1 (u+i) (u+j) g Z-b| ≤ A*q^(j-i-1) at hbZ
  refine ⟨b, hb₀.trans (le_add_of_nonneg_right hAq), fun Z => ?_⟩
  have hr : 0 < (u+(i : ℝ))*L^2 := mul_pos
    (add_pos_of_pos_of_nonneg (zero_lt_one.trans_le hu.1) (Nat.cast_nonneg _)) (pow_pos hL _)
  rw [OneStep.freeTransfer_rescale hlt hL hr, ENNReal.ofReal_toReal hlt.ne, ENNReal.div_self
    (zero_lt_one.trans_le hl).ne' hlt.ne, mul_div_cancel_right₀ _ (pow_ne_zero _ hL.ne'),
    mul_div_cancel_right₀ _ (pow_ne_zero _ hL.ne')]
  refine (hbZ (L⁻¹ • Z)).trans ?_
  have he : j-i = (j-i-1)+1 := by omega
  nth_rw 2 [he]
  rw [pow_succ]
  calc
    _ = (A/q)*(q^(j-i-1)*q) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (show A/q ≤ B from le_add_of_nonneg_left (by positivity)) (by positivity)

end KPZ.Contraction
