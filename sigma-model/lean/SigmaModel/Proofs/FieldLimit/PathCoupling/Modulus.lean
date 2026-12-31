module

public import SigmaModel.Proofs.Bg.Paths.Limit.PathModulus
public import SigmaModel.Statements.FieldLimit.PathRates
public import Mathlib.MeasureTheory.Integral.MeanInequalities

/-! Coordinate modulus estimates for FieldProfilePathCoupling (L8274–L8278). -/

public section

open Set MeasureTheory
open scoped ENNReal NNReal

namespace SigmaModel.FieldPathCoupling

/-- Extend an increment estimate at distances at most one to a bounded interval. -/
theorem extend_increment {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H]
    (P : Measure Ω) {T : ℝ} (j : ℕ) (hj : T ≤ 2 ^ j)
    (Y : Ω → C(Icc (0 : ℝ) T, H))
    (p : ℝ≥0∞) (hp : 1 ≤ p) {D : ℝ} (hD : 0 ≤ D)
    (h : ∀ s t : Icc (0 : ℝ) T, (s : ℝ) ≤ t → (t : ℝ) - s ≤ 1 →
      eLpNorm (fun o => Y o t - Y o s) p P ≤
        ENNReal.ofReal (D * ((t : ℝ) - s) ^ (1 / 4 : ℝ))) :
    ∀ s t : Icc (0 : ℝ) T,
      eLpNorm (fun o => Y o t - Y o s) p P ≤
        ENNReal.ofReal ((2 : ℝ) ^ j * D * dist s t ^ (1 / 4 : ℝ)) := by
  have hpow (j : ℕ) (s t : Icc (0 : ℝ) T) (hst : (s : ℝ) ≤ t)
      (hd : (t : ℝ) - s ≤ 2 ^ j) :
      eLpNorm (fun o => Y o t - Y o s) p P ≤
        ENNReal.ofReal ((2 : ℝ) ^ j * D * ((t : ℝ) - s) ^ (1 / 4 : ℝ)) := by
    induction j generalizing s t with
    | zero => simpa using h s t hst (by simpa using hd)
    | succ j ih =>
      let u : Icc (0 : ℝ) T := ⟨((s : ℝ) + t) / 2, by
        constructor <;> linarith [s.2.1, t.2.1, s.2.2, t.2.2]⟩
      have hsu : (s : ℝ) ≤ u := by dsimp [u]; linarith
      have hut : (u : ℝ) ≤ t := by dsimp [u]; linarith
      rw [pow_succ] at hd
      have hs := ih s u hsu (by dsimp [u]; linarith)
      have ht := ih u t hut (by dsimp [u]; linarith)
      have he : (fun o => Y o t - Y o s) =
          (fun o => Y o t - Y o u) + (fun o => Y o u - Y o s) := by
        funext o
        simp only [Pi.add_apply]
        abel
      rw [he]
      refine (eLpNorm_add_le hp).trans ((add_le_add ht hs).trans ?_)
      have h₁ : ((t : ℝ) - u) ^ (1 / 4 : ℝ) ≤ ((t : ℝ) - s) ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow (sub_nonneg.mpr hut) (by linarith) (by norm_num)
      have h₂ : ((u : ℝ) - s) ^ (1 / 4 : ℝ) ≤ ((t : ℝ) - s) ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow (sub_nonneg.mpr hsu) (by linarith) (by norm_num)
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      rw [pow_succ]
      nlinarith [mul_le_mul_of_nonneg_left h₁ (show 0 ≤ (2 : ℝ)^j * D by positivity),
        mul_le_mul_of_nonneg_left h₂ (show 0 ≤ (2 : ℝ)^j * D by positivity)]
  intro s t
  rcases le_total (s : ℝ) t with hst | hts
  · rw [dist_comm, Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hst)]
    exact hpow j s t hst (by linarith [s.2.1, t.2.2])
  · rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hts)]
    have he : (fun o => Y o t - Y o s) = -(fun o => Y o s - Y o t) := by
      funext o
      simp
    rw [he, eLpNorm_neg]
    exact hpow j t s hts (by linarith [t.2.1, s.2.2])

/-- The modulus of one coordinate of a continuous vector-valued path. -/
@[expose] noncomputable def coordModulus {ι : Type*} [Fintype ι] {T : ℝ}
    (N : ℕ) (i : ι) (y : C(Icc (0 : ℝ) T, EuclideanSpace ℝ ι)) : ℝ≥0∞ :=
  ⨆ (s : Icc (0 : ℝ) T) (t : Icc (0 : ℝ) T) (_ : dist s t ≤ T / N),
    ‖y t i - y s i‖ₑ

theorem measurable_coordModulus {ι : Type*} [Fintype ι] {T : ℝ} (N : ℕ) (i : ι) :
    Measurable (coordModulus (T := T) N i) := by
  apply LowerSemicontinuous.measurable
  unfold coordModulus
  refine lowerSemicontinuous_iSup fun s => lowerSemicontinuous_iSup fun t =>
    lowerSemicontinuous_iSup fun _ => Continuous.lowerSemicontinuous ?_
  exact (((EuclideanSpace.proj i).continuous.comp (continuous_eval_const t)).sub
    ((EuclideanSpace.proj i).continuous.comp (continuous_eval_const s))).enorm

private theorem lower_moment {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Ω → ℝ≥0∞) (hF : AEMeasurable F P) :
    (∫⁻ o, F o ^ 2 ∂P) ≤ (∫⁻ o, F o ^ (32 : ℝ) ∂P) ^ (1 / 16 : ℝ) := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq P
    (p := 16) (q := 16 / 15) (Real.holderConjugate_iff.mpr (by norm_num))
    (f := fun o => F o ^ (2 : ℝ)) (g := fun _ => 1)
    (hF.pow_const _) aemeasurable_const
  have he (o : Ω) : (F o ^ (2 : ℝ)) ^ (16 : ℝ) = F o ^ (32 : ℝ) := by
    rw [← ENNReal.rpow_mul]
    norm_num
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, measure_univ] at h
  simp_rw [he] at h
  simpa only [ENNReal.rpow_two] using h

theorem modulus_moment {T : ℝ} (hT : 0 < T) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ι : Type*} [Fintype ι] {Ω : Type*} [MeasurableSpace Ω]
      (P : Measure Ω) [IsProbabilityMeasure P]
      (Y : Ω → C(Icc (0 : ℝ) T, EuclideanSpace ℝ ι)),
      AEMeasurable Y P → ∀ (D : ℝ), 0 ≤ D →
      (∀ i s t, eLpNorm (fun o => Y o t i - Y o s i) 32 P ≤
        ENNReal.ofReal (D * dist s t ^ (1 / 4 : ℝ))) →
      ∀ N : ℕ, 0 < N → ∀ i,
        (∫⁻ o, coordModulus N i (Y o) ^ 2 ∂P) ≤
          ENNReal.ofReal (C * D ^ 2 * (N : ℝ) ^ (-(7 / 16 : ℝ))) := by
  obtain ⟨A, hA⟩ := Bg.PathModulus.proof 32 8 (by norm_num) (by norm_num)
  let C := (A : ℝ) ^ (1 / 16 : ℝ) * T ^ (1 / 2 : ℝ) + 1
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro ι _ Ω _ P _ Y hY D hD hinc N hN i
  let Z : Ω → C(Icc (0 : ℝ) T, ℝ) := fun o =>
    ⟨fun t => Y o t i, (EuclideanSpace.proj i).continuous.comp (Y o).continuous⟩
  have hz (t : Icc (0 : ℝ) T) : AEMeasurable (fun o => Z o t) P :=
    ((EuclideanSpace.proj i).continuous.comp
      (continuous_eval_const t)).measurable.comp_aemeasurable hY
  let d : ℝ≥0 := ⟨D ^ 32, by positivity⟩
  have hi (s t : Icc (0 : ℝ) T) :
      (∫⁻ o, ‖Z o t - Z o s‖ₑ ^ (32 : ℝ) ∂P) ≤ (d : ℝ≥0∞) * edist s t ^ (8 : ℝ) := by
    have hm := hinc i s t
    rw [eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num),
      show (32 : ℝ≥0∞).toReal = 32 by norm_num] at hm
    rw [lintegral_rpow_enorm_eq_rpow_eLpNorm' (by norm_num : (0 : ℝ) < 32)]
    change eLpNorm' (fun o => Y o t i - Y o s i) 32 P ^ (32 : ℝ) ≤ _
    refine (ENNReal.rpow_le_rpow hm (by norm_num)).trans_eq ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
      Real.mul_rpow hD (by positivity), ← Real.rpow_mul (dist_nonneg), edist_dist,
      ENNReal.ofReal_rpow_of_nonneg dist_nonneg (by norm_num),
      show (1 / 4 : ℝ) * 32 = 8 by norm_num,
      ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_coe_nnreal]
    congr 2
    change D ^ (32 : ℝ) = D ^ (32 : ℕ)
    norm_num
    exact ((hz t).sub (hz s)).aestronglyMeasurable
  have hmod := hA P T hT.le Z d hz hi N hN
  change (∫⁻ o, coordModulus N i (Y o) ^ (32 : ℝ) ∂P) ≤ _ at hmod
  refine (lower_moment P _ ((measurable_coordModulus N i).comp_aemeasurable hY)).trans ?_
  refine (ENNReal.rpow_le_rpow hmod (by norm_num)).trans ?_
  have hd : (d : ℝ≥0∞) = ENNReal.ofReal (D ^ 32) := by
    rw [← ENNReal.ofReal_coe_nnreal]
    rfl
  rw [hd, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_rpow_of_nonneg (by positivity)
      (by norm_num)]
  apply ENNReal.ofReal_le_ofReal
  rw [Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_natCast, ← Real.rpow_mul hD,
    ← Real.rpow_mul hT.le, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ N)]
  norm_num
  have hC : (A : ℝ) ^ (1 / 16 : ℝ) * T ^ (1 / 2 : ℝ) ≤ C := by
    dsimp [C]; linarith
  calc
    _ = ((A : ℝ) ^ (1 / 16 : ℝ) * T ^ (1 / 2 : ℝ)) * D ^ 2 *
        (N : ℝ) ^ (-(7 / 16 : ℝ)) := by ring
    _ ≤ _ := by gcongr

end SigmaModel.FieldPathCoupling
