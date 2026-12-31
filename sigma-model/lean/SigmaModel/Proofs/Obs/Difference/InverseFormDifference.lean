module

public import SigmaModel.Statements.Obs.Difference
public import SigmaModel.Proofs.Obs.FreeStep.Taylor
public import SigmaModel.Proofs.Loc.LogDetCorrection.Integrability
public import SigmaModel.Proofs.Bg.Lattice.GreenBounds.IntegrationByParts
public import SigmaModel.Proofs.Drift.MapFolding.CoarseBounds

/-! InverseFormDifference, the initial and interpolated estimates at L6779, L6784–L6788.
-/

public section

open MeasureTheory

namespace SigmaModel

open FreeStep

private theorem reduce_real_momentum (p : Fin 2 → ℝ) :
    ∃ q : Fin 2 → ℝ, (∀ i, |q i| ≤ Real.pi) ∧ latticeSymbol p = latticeSymbol q ∧
      ∀ κ : Lattice → ℝ, formSymbol κ p = formSymbol κ q := by
  let m : Lattice := fun i => toIocDiv Real.two_pi_pos (-Real.pi) (p i)
  let q : Fin 2 → ℝ := fun i => toIocMod Real.two_pi_pos (-Real.pi) (p i)
  have hq (i : Fin 2) : p i = q i + (m i : ℝ) * (2 * Real.pi) := by
    have h := toIocMod_add_toIocDiv_zsmul Real.two_pi_pos (-Real.pi) (p i)
    rw [zsmul_eq_mul] at h
    exact h.symm
  refine ⟨q, fun i => ?_, ?_, fun κ => ?_⟩
  · have h := toIocMod_mem_Ioc Real.two_pi_pos (-Real.pi) (p i)
    exact abs_le.mpr ⟨h.1.le, by dsimp [q]; linarith [h.2]⟩
  · unfold latticeSymbol
    exact Finset.sum_congr rfl fun i _ => by rw [hq i, Real.cos_add_int_mul_two_pi]
  · unfold formSymbol
    refine tsum_congr fun x => ?_
    have he : ∑ i, p i * (x i : ℝ) = ∑ i, q i * (x i : ℝ) +
        ((∑ i, m i * x i : ℤ) : ℝ) * (2 * Real.pi) := by
      push_cast
      simp only [Fin.sum_univ_two, hq]
      ring
    rw [he, Real.cos_add_int_mul_two_pi]

private theorem lattice_symbol_nonneg (p : Fin 2 → ℝ) : 0 ≤ latticeSymbol p :=
  Finset.sum_nonneg fun i _ => by linarith [Real.cos_le_one (p i)]

private theorem inverse_bound {F : FormClass} {κ κ' : Lattice → ℝ}
    (hκ : IsForm F κ) (hκ' : IsForm F κ') :
    InverseFormDiffLe κ κ' (2 * max 1 F.upper / (F.lower * (4 / Real.pi ^ 2)) ^ 2) := by
  intro p hp
  obtain ⟨q, hq, hω, hform⟩ := reduce_real_momentum p
  rw [hform, hform]
  let r := ∑ i, q i ^ 2
  let a := F.lower * (4 / Real.pi ^ 2)
  let U := max 1 F.upper
  have ha : 0 < a := mul_pos F.lower_pos (by positivity)
  have hr : 0 < r := by
    have hn : 0 ≤ r := Finset.sum_nonneg fun _ _ => sq_nonneg _
    apply lt_of_le_of_ne hn
    intro hz
    have hle : latticeSymbol q ≤ r := latticeSymbol_le_square q
    rw [← hz] at hle
    exact hp (hω.trans (le_antisymm hle (lattice_symbol_nonneg q)))
  have hlo : a * r ≤ formSymbol κ q := by
    dsimp only [a, r]
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (latticeSymbol_ge_square q hq)
      F.lower_pos.le).trans (hκ.elliptic q hq).1
  have hlo' : a * r ≤ formSymbol κ' q := by
    dsimp only [a, r]
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (latticeSymbol_ge_square q hq)
      F.lower_pos.le).trans (hκ'.elliptic q hq).1
  have hpos := (mul_pos ha hr).trans_le hlo
  have hpos' := (mul_pos ha hr).trans_le hlo'
  have hdiff : |formSymbol κ' q - formSymbol κ q| ≤ 2 * U * r ^ 2 := by
    rw [show formSymbol κ' q - formSymbol κ q =
      (formSymbol κ' q - latticeSymbol q) - (formSymbol κ q - latticeSymbol q) by ring]
    refine (abs_sub _ _).trans ?_
    have h1 := (hκ.expand q hq).trans
      (mul_le_mul_of_nonneg_right (le_max_right 1 F.upper) (sq_nonneg r))
    have h2 := (hκ'.expand q hq).trans
      (mul_le_mul_of_nonneg_right (le_max_right 1 F.upper) (sq_nonneg r))
    linarith only [h1, h2]
  rw [show (formSymbol κ q)⁻¹ - (formSymbol κ' q)⁻¹ =
    (formSymbol κ' q - formSymbol κ q) / (formSymbol κ q * formSymbol κ' q) by
      field_simp [hpos.ne', hpos'.ne']]
  rw [abs_div, abs_of_pos (mul_pos hpos hpos')]
  apply (div_le_iff₀ (mul_pos hpos hpos')).mpr
  change _ ≤ (2 * U / a ^ 2) * (formSymbol κ q * formSymbol κ' q)
  refine hdiff.trans ?_
  have hh := mul_le_mul hlo hlo' (mul_nonneg ha.le hr.le) hpos.le
  calc
    _ = (2 * U / a ^ 2) * ((a * r) * (a * r)) := by field_simp [ha.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left hh (by dsimp [U]; positivity)

private theorem inverse_t_nonneg {κ κ' : Lattice → ℝ} {t : ℝ}
    (hd : InverseFormDiffLe κ κ' t) : 0 ≤ t := by
  have h : latticeSymbol (fun _ => Real.pi) ≠ 0 := by
    norm_num [latticeSymbol, Fin.sum_univ_two]
  exact (abs_nonneg _).trans (hd _ h)

private theorem symbol_difference {F : FormClass} {κ κ' : Lattice → ℝ} {t : ℝ}
    (hκ : IsForm F κ) (hκ' : IsForm F κ') (hd : InverseFormDiffLe κ κ' t)
    (p : Fin 2 → ℝ) : |formSymbol κ p - formSymbol κ' p| ≤ (max 1 F.upper) ^ 2 * t := by
  obtain ⟨q, hq, hω, hform⟩ := reduce_real_momentum p
  have ht := inverse_t_nonneg hd
  have hU : 0 ≤ max 1 F.upper := (by norm_num : (0 : ℝ) ≤ 1).trans (le_max_left _ _)
  by_cases hp : latticeSymbol p = 0
  · have hz : latticeSymbol q = 0 := hω ▸ hp
    have h1 := hκ.elliptic q hq
    have h2 := hκ'.elliptic q hq
    rw [hz, mul_zero, mul_zero] at h1 h2
    rw [hform, hform, le_antisymm h1.2 h1.1, le_antisymm h2.2 h2.1, sub_zero, abs_zero]
    positivity
  · have hpos : 0 < latticeSymbol q :=
      lt_of_le_of_ne (lattice_symbol_nonneg q) (Ne.symm (show latticeSymbol q ≠ 0 from hω ▸ hp))
    have h1 := (mul_pos F.lower_pos hpos).trans_le (hκ.elliptic q hq).1
    have h2 := (mul_pos F.lower_pos hpos).trans_le (hκ'.elliptic q hq).1
    have bound (k : Lattice → ℝ) (hk : IsForm F k) : formSymbol k q ≤ max 1 F.upper := by
      have h := (waveSymbol_of_sums F.rate_pos hk.decay).1.2.2 (realMomentum q)
        (fun i => by simpa [realMomentum] using half_pos F.rate_pos)
      rw [waveSymbol_real (even_of_turn hk.turn)
        (summable_abs_of_decay F.rate_pos.le hk.decay), Complex.norm_real, Real.norm_eq_abs] at h
      exact (le_abs_self _).trans (h.trans (le_max_right _ _))
    rw [hform, hform, show formSymbol κ q - formSymbol κ' q =
        (formSymbol κ q * formSymbol κ' q) *
          ((formSymbol κ' q)⁻¹ - (formSymbol κ q)⁻¹) by field_simp [h1.ne', h2.ne'],
      abs_mul, abs_of_pos (mul_pos h1 h2), abs_sub_comm]
    have hprod : formSymbol κ q * formSymbol κ' q ≤ (max 1 F.upper) ^ 2 := by
      rw [pow_two]
      exact mul_le_mul (bound κ hκ) (bound κ' hκ') h2.le hU
    exact mul_le_mul hprod (hd q (hω ▸ hp)) (abs_nonneg _) (sq_nonneg _)

private theorem coefficient_difference {F : FormClass} {κ κ' : Lattice → ℝ} {t : ℝ}
    (hκ : IsForm F κ) (hκ' : IsForm F κ') (hd : InverseFormDiffLe κ κ' t)
    (x : Lattice) : |κ x - κ' x| ≤ (max 1 F.upper) ^ 2 * t := by
  let δ := fun x => κ x - κ' x
  have hδ (S : Finset Lattice) :
      ∑ x ∈ S, Real.exp (F.rate * euclNorm x) * |δ x| ≤ 2 * F.upper := by
    calc
      _ ≤ ∑ x ∈ S, Real.exp (F.rate * euclNorm x) * (|κ x| + |κ' x|) :=
        Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (abs_sub _ _)
          (Real.exp_pos _).le
      _ ≤ _ := by simp only [mul_add, Finset.sum_add_distrib]; linarith [hκ.decay S, hκ'.decay S]
  let f (p : Fin 2 → ℝ) := waveSymbol δ (realMomentum p)
  have hcf : Bg.planeCoeff f = fun x => (δ x : ℂ) :=
    (waveSymbol_of_sums F.rate_pos hδ).2.2
  have hf (p : Fin 2 → ℝ) : f p = ((formSymbol κ p - formSymbol κ' p : ℝ) : ℂ) := by
    have hs (k : Lattice → ℝ) (hk : IsForm F k) :
        Summable (fun x => (k x : ℂ) * Bg.latticeWave (realMomentum p) x) := by
      apply Summable.of_norm
      simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs, wave_real_norm, mul_one]
        using summable_abs_of_decay F.rate_pos.le hk.decay
    change waveSymbol δ (realMomentum p) = _
    rw [show waveSymbol δ (realMomentum p) =
      waveSymbol κ (realMomentum p) - waveSymbol κ' (realMomentum p) by
        simp only [waveSymbol, δ, Complex.ofReal_sub, sub_mul]
        exact (hs κ hκ).tsum_sub (hs κ' hκ')]
    rw [waveSymbol_real (even_of_turn hκ.turn) (summable_abs_of_decay F.rate_pos.le hκ.decay),
      waveSymbol_real (even_of_turn hκ'.turn) (summable_abs_of_decay F.rate_pos.le hκ'.decay),
      Complex.ofReal_sub]
  have hc : Continuous f := by
    rw [show f = fun p => ((formSymbol κ p - formSymbol κ' p : ℝ) : ℂ) from funext hf]
    exact Complex.continuous_ofReal.comp
      ((LocLogDetCorrectionAnalysis.formSymbol_continuous hκ).sub
        (LocLogDetCorrectionAnalysis.formSymbol_continuous hκ'))
  have hb (p : Fin 2 → ℝ) : ‖f p‖ ≤ (max 1 F.upper) ^ 2 * t := by
    rw [hf, Complex.norm_real, Real.norm_eq_abs]
    exact symbol_difference hκ hκ' hd p
  have hi : IntegrableOn (fun u : Fin 2 → ℝ => ‖f (fun i => 2 * Real.pi * u i)‖)
      Bg.unitMomentumCube :=
    (hc.comp (continuous_pi fun i => continuous_const.mul (continuous_apply i))).norm
      |>.continuousOn.integrableOn_compact isCompact_Icc
  have hm : IntegrableOn (fun _ : Fin 2 → ℝ => (max 1 F.upper) ^ 2 * t)
      Bg.unitMomentumCube := integrableOn_const isCompact_Icc.measure_lt_top.ne
  have h := (Bg.GreenBounds.planeCoeff_norm_le f x).trans
    (setIntegral_mono_on hi hm measurableSet_Icc fun u _ => hb _)
  rw [hcf, Complex.norm_real, Real.norm_eq_abs] at h
  have hv : volume Bg.unitMomentumCube = 1 := by
    norm_num [Bg.unitMomentumCube, Real.volume_Icc_pi]
  simpa only [setIntegral_const, Measure.real, hv, ENNReal.toReal_one, one_smul, δ] using h

private theorem interpolation {F : FormClass} {κ κ' : Lattice → ℝ} {t : ℝ}
    (hκ : IsForm F κ) (hκ' : IsForm F κ') (hd : InverseFormDiffLe κ κ' t) :
    FormDistLe κ κ' F.narrow.rate
      ((max 1 F.upper + 1) ^ 2 *
        (∑' x : Lattice, Real.exp (-(F.rate / 6) * euclNorm x)) * √t) := by
  let U := max 1 F.upper
  let M := (U + 1) ^ 2
  have hU : 1 ≤ U := le_max_left _ _
  have ht := inverse_t_nonneg hd
  have hM : 0 ≤ M := sq_nonneg _
  have hb (x : Lattice) : |κ x - κ' x| ≤ M * √t *
      Real.exp (-(F.rate / 2) * euclNorm x) := by
    let e := Real.exp (-(F.rate / 2) * euclNorm x)
    have he : 0 < e := Real.exp_pos _
    have hdec (k : Lattice → ℝ) (hk : IsForm F k) :
        |k x| ≤ U * e ^ 2 := by
      have h := hk.decay {x}
      simp only [Finset.sum_singleton] at h
      rw [show e ^ 2 = (Real.exp (F.rate * euclNorm x))⁻¹ by
        dsimp [e]; rw [pow_two, ← Real.exp_add, ← Real.exp_neg]; congr 1; ring]
      rw [← div_eq_mul_inv]
      apply (le_div_iff₀ (Real.exp_pos _)).mpr
      rw [mul_comm]
      exact h.trans (le_max_right _ _)
    have h1 : |κ x - κ' x| ≤ M * t :=
      (coefficient_difference hκ hκ' hd x).trans
        (mul_le_mul_of_nonneg_right (by dsimp [M]; nlinarith) ht)
    have h2 : |κ x - κ' x| ≤ M * e ^ 2 :=
      (abs_sub _ _).trans (by
        have ha := hdec κ hκ
        have hb := hdec κ' hκ'
        have hh : 2 * U ≤ M := by dsimp [M]; nlinarith
        linarith only [ha, hb, mul_le_mul_of_nonneg_right hh (sq_nonneg e)])
    apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
    have h := mul_le_mul h1 h2 (abs_nonneg _) (mul_nonneg hM ht)
    rw [← pow_two] at h
    convert h using 1
    rw [mul_pow, mul_pow, Real.sq_sqrt ht]
    ring
  intro S
  have hs := DriftMapFold.summable_lattice_exp (div_pos F.rate_pos (by norm_num : 0 < (6 : ℝ)))
  calc
    _ ≤ ∑ x ∈ S, M * √t * Real.exp (-(F.rate / 6) * euclNorm x) := by
      apply Finset.sum_le_sum
      intro x _
      refine (mul_le_mul_of_nonneg_left (hb x) (Real.exp_pos _).le).trans_eq ?_
      change Real.exp (F.rate / 3 * euclNorm x) *
        (M * √t * Real.exp (-(F.rate / 2) * euclNorm x)) = _
      calc
        _ = M * √t * (Real.exp (F.rate / 3 * euclNorm x) *
            Real.exp (-(F.rate / 2) * euclNorm x)) := by ring
        _ = _ := by rw [← Real.exp_add]; congr 2; ring
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      change _ ≤ M * (∑' x : Lattice, Real.exp (-(F.rate / 6) * euclNorm x)) * √t
      calc
        _ ≤ (M * √t) * ∑' x : Lattice, Real.exp (-(F.rate / 6) * euclNorm x) :=
          mul_le_mul_of_nonneg_left (hs.sum_le_tsum S (fun _ _ => (Real.exp_pos _).le))
            (mul_nonneg hM (Real.sqrt_nonneg _))
        _ = _ := by ring

theorem InverseFormDifference.proof : InverseFormDifference.Stmt := by
  intro F
  let B₁ := 2 * max 1 F.upper / (F.lower * (4 / Real.pi ^ 2)) ^ 2
  let B₂ := (max 1 F.upper + 1) ^ 2 *
    (∑' x : Lattice, Real.exp (-(F.rate / 6) * euclNorm x))
  have hB₁ : 0 < B₁ := by dsimp [B₁]; have := F.lower_pos; positivity
  refine ⟨max B₁ B₂, hB₁.trans_le (le_max_left _ _), fun κ κ' hκ hκ' => ?_⟩
  exact ⟨fun p hp => (inverse_bound hκ hκ' p hp).trans (le_max_left _ _),
    fun t hd S => (interpolation hκ hκ' hd S).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _))⟩

end SigmaModel
