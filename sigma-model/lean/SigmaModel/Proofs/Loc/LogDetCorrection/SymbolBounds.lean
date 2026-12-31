module

public import SigmaModel.Proofs.Obs.FreeStep.Taylor
public import SigmaModel.Proofs.Obs.Fold.LaplaceForm
public import Mathlib.Analysis.Complex.Basic

/-! Disk bounds for `LocLogDetCorrection.Stmt` (L3136). -/

public section

namespace SigmaModel.LocLogDetCorrectionAnalysis

open FreeStep

/-- Vector of real momenta embedded in the complex momentum space. -/
@[expose] noncomputable def realEmbedding : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℂ) :=
  ContinuousLinearMap.pi fun i => Complex.ofRealCLM.comp (ContinuousLinearMap.proj i)

@[simp] theorem realEmbedding_apply (p : Fin 2 → ℝ) : realEmbedding p = realMomentum p := rfl

theorem norm_realEmbedding_apply (p : Fin 2 → ℝ) : ‖realEmbedding p‖ = ‖p‖ := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg p)).2
    intro i
    simpa [realMomentum] using norm_le_pi_norm p i
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg (realEmbedding p))).2
    intro i
    simpa [realMomentum] using norm_le_pi_norm (realEmbedding p) i

theorem norm_sq_le_sum_sq (p : Fin 2 → ℝ) : ‖p‖ ^ 2 ≤ ∑ i, p i ^ 2 := by
  have h : ‖p‖ ≤ √(∑ i, p i ^ 2) := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).2
    intro i
    exact Real.abs_le_sqrt (Finset.single_le_sum (fun j _ => sq_nonneg (p j)) (Finset.mem_univ i))
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq (Real.sq_sqrt (by positivity))

theorem latticeSymbol_norm_lower (p : Fin 2 → ℝ) (hp : ∀ i, |p i| ≤ Real.pi) :
    (4 / Real.pi ^ 2) * ‖p‖ ^ 2 ≤ latticeSymbol p :=
  (mul_le_mul_of_nonneg_left (norm_sq_le_sum_sq p) (by positivity)).trans
    (latticeSymbol_ge_square p hp)

theorem formSymbol_cube_pos {F : FormClass} {κ : Lattice → ℝ}
    (hκ : IsForm F κ) {p : Fin 2 → ℝ} (hp : ∀ i, |p i| ≤ Real.pi) (hp₀ : p ≠ 0) :
    0 < formSymbol κ p :=
  (mul_pos F.lower_pos (mul_pos (by positivity : 0 < 4 / Real.pi ^ 2)
    (sq_pos_of_pos (norm_pos_iff.mpr hp₀)))).trans_le
    ((mul_le_mul_of_nonneg_left (latticeSymbol_norm_lower p hp) F.lower_pos.le).trans
      (hκ.elliptic p hp).1)

private theorem norm_momentumSquare (z : Fin 2 → ℂ) : ‖momentumSquare z‖ ≤ 2 * ‖z‖ ^ 2 := by
  unfold momentumSquare
  refine (norm_sum_le _ _).trans ?_
  rw [Fin.sum_univ_two]
  have h (i : Fin 2) : ‖z i ^ 2‖ ≤ ‖z‖ ^ 2 := by
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm z i) 2
  linarith only [h 0, h 1]

private theorem momentumSquare_add_bound (z v : Fin 2 → ℂ) :
    ‖momentumSquare (z + v) - momentumSquare z‖ ≤ 2 * ‖v‖ * (2 * ‖z‖ + ‖v‖) := by
  unfold momentumSquare
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have h (i : Fin 2) : ‖((z + v) i) ^ 2 - z i ^ 2‖ ≤ ‖v‖ * (2 * ‖z‖ + ‖v‖) := by
    rw [Pi.add_apply, show (z i + v i) ^ 2 - z i ^ 2 =
      v i * (2 * z i + v i) by ring, norm_mul]
    apply mul_le_mul (norm_le_pi_norm v i) _ (norm_nonneg _) (norm_nonneg _)
    refine (norm_add_le _ _).trans (add_le_add ?_ (norm_le_pi_norm v i))
    simpa [norm_mul] using
      mul_le_mul_of_nonneg_left (norm_le_pi_norm z i) (by norm_num : (0 : ℝ) ≤ 2)
  rw [Fin.sum_univ_two]
  linarith only [h 0, h 1]

theorem waveSymbol_realEmbedding {F : FormClass} {κ : Lattice → ℝ} (hκ : IsForm F κ)
    (p : Fin 2 → ℝ) : waveSymbol κ (realEmbedding p) = (formSymbol κ p : ℂ) := by
  rw [realEmbedding_apply, waveSymbol_real (even_of_turn hκ.turn)
    (summable_abs_of_decay F.rate_pos.le hκ.decay)]

theorem waveSymbol_disk_bounds (F : FormClass) :
    ∃ d c A : ℝ, 0 < d ∧ 0 < c ∧ 0 ≤ A ∧
      ∀ κ, IsForm F κ → ∀ (p : Fin 2 → ℝ) (v : Fin 2 → ℂ),
        (∀ i, |p i| ≤ Real.pi) → ‖v‖ ≤ d * ‖p‖ →
        realEmbedding p + v ∈ Bg.momentumStrip (F.rate / 8) ∧
        c * ‖p‖ ^ 2 ≤ (waveSymbol κ (realEmbedding p + v)).re ∧
        ‖waveSymbol κ (realEmbedding p + v) - momentumSquare (realEmbedding p + v)‖ ≤
          A * ‖p‖ ^ 4 := by
  have hr := F.rate_pos
  let U := max 1 F.upper
  let T := 8 * U / F.rate
  let Q := (24 / (F.rate / 4) ^ 4) * U
  let a := F.lower * (4 / Real.pi ^ 2)
  have hU : 0 < U := zero_lt_one.trans_le (le_max_left _ _)
  have hT : 0 < T := by dsimp [T]; positivity
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have ha : 0 < a := by dsimp [a]; have := F.lower_pos; positivity
  let s := min (F.rate / 8) (min 1 (1 / (64 * (Q + 1))))
  have hs : 0 < s := lt_min (by positivity) (lt_min zero_lt_one (by positivity))
  let d := min (1 / 24) (min (F.rate / (16 * Real.pi)) (a * s / (2 * T)))
  have hd : 0 < d := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hd₁ : d ≤ 1 / 24 := min_le_left _ _
  have hd₂ : d ≤ F.rate / (16 * Real.pi) := (min_le_right _ _).trans (min_le_left _ _)
  have hd₃ : d ≤ a * s / (2 * T) := (min_le_right _ _).trans (min_le_right _ _)
  have hdle : d ≤ 1 := hd₁.trans (by norm_num)
  let c := min (1 / 2) (a / 2)
  have hc : 0 < c := lt_min (by norm_num) (by positivity)
  let A := 16 * Q + (U + 8 * Real.pi ^ 2) / s ^ 4
  have hA : 0 ≤ A := by dsimp [A]; positivity
  refine ⟨d, c, A, hd, hc, hA, ?_⟩
  intro κ hκ p v hp hv
  let r := ‖p‖
  let z := realEmbedding p + v
  have hr₀ : 0 ≤ r := norm_nonneg p
  have hrπ : r ≤ Real.pi := (pi_norm_le_iff_of_nonneg Real.pi_pos.le).mpr hp
  have hv₁ : ‖v‖ ≤ r := hv.trans (mul_le_of_le_one_left hr₀ hdle)
  have hz : ‖z‖ ≤ 2 * r := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_realEmbedding_apply]
    linarith only [hv₁]
  have hvstrip : ‖v‖ ≤ F.rate / 16 := by
    refine hv.trans ((mul_le_mul hd₂ hrπ hr₀ (by positivity)).trans_eq ?_)
    field_simp
  have hstrip : z ∈ Bg.momentumStrip (F.rate / 8) := by
    intro i
    change |((realEmbedding p + v) i).im| < F.rate / 8
    simp only [Pi.add_apply, Complex.add_im, realEmbedding_apply, realMomentum,
      Complex.ofReal_im, zero_add]
    exact ((Complex.abs_im_le_norm _).trans ((norm_le_pi_norm v i).trans hvstrip)).trans_lt
      (by linarith)
  refine ⟨hstrip, ?_⟩
  by_cases hrs : r ≤ s
  · have hzr : ‖z‖ ≤ F.rate / 4 := hz.trans (by
      have h := hrs.trans (min_le_left (F.rate / 8) _)
      linarith)
    have hrem : ‖waveSymbol κ z - momentumSquare z‖ ≤ (16 * Q) * r ^ 4 := by
      refine (waveSymbol_quartic hκ hzr).trans ?_
      calc
        _ ≤ Q * (2 * r) ^ 4 := by
          apply mul_le_mul _ (pow_le_pow_left₀ (norm_nonneg _) hz 4) (by positivity) hQ.le
          exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
        _ = _ := by ring
    have hrem₂ : (16 * Q) * r ^ 4 ≤ r ^ 2 / 4 := by
      have hr₁ : r ≤ 1 := hrs.trans ((min_le_right _ _).trans (min_le_left _ _))
      have hsmall : r ≤ 1 / (64 * (Q + 1)) :=
        hrs.trans ((min_le_right _ _).trans (min_le_right _ _))
      have hQr := (le_div_iff₀ (by positivity : 0 < 64 * (Q + 1))).mp hsmall
      have hh : (16 * Q) * r ^ 2 ≤ 1 / 4 := by
        have hle := mul_le_of_le_one_right hr₀ hr₁
        nlinarith only [hQr, hr₀, mul_le_mul_of_nonneg_left hle hQ.le]
      nlinarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg r)]
    have hq : ‖momentumSquare z - momentumSquare (realEmbedding p)‖ ≤ r ^ 2 / 4 := by
      refine (momentumSquare_add_bound _ _).trans ?_
      rw [norm_realEmbedding_apply]
      have hquarter : ‖v‖ ≤ r / 24 :=
        hv.trans ((mul_le_mul_of_nonneg_right hd₁ hr₀).trans_eq (by ring))
      calc
        _ ≤ 2 * (r / 24) * (3 * r) := by
          apply mul_le_mul
          · exact mul_le_mul_of_nonneg_left hquarter (by norm_num)
          · linarith only [hv₁]
          · positivity
          · positivity
        _ = _ := by ring
    have hqr : r ^ 2 ≤ (momentumSquare (realEmbedding p)).re := by
      simpa [momentumSquare, realMomentum, Complex.mul_re, pow_two] using norm_sq_le_sum_sq p
    have hqr' := (Complex.abs_re_le_norm _).trans hq
    have hKr := (Complex.abs_re_le_norm _).trans (hrem.trans hrem₂)
    simp only [Complex.sub_re] at hqr' hKr
    constructor
    · have hh : r ^ 2 / 2 ≤ (waveSymbol κ z).re := by
        linarith only [hqr, (abs_le.mp hqr').1, (abs_le.mp hKr).1]
      exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg r)).trans
        (by linarith only [hh])
    · have hAq : 16 * Q ≤ A := le_add_of_nonneg_right (by positivity)
      exact hrem.trans (mul_le_mul_of_nonneg_right hAq (by positivity))
  · have hsr : s ≤ r := (lt_of_not_ge hrs).le
    have hreal : a * r ^ 2 ≤ (waveSymbol κ (realEmbedding p)).re := by
      rw [waveSymbol_realEmbedding hκ, Complex.ofReal_re, mul_assoc]
      exact (mul_le_mul_of_nonneg_left (latticeSymbol_norm_lower p hp) F.lower_pos.le).trans
        (hκ.elliptic p hp).1
    have htilt := waveSymbol_tilt hκ p (hvstrip.trans (by linarith : F.rate / 16 ≤ F.rate / 8))
    have htilt' : ‖waveSymbol κ z - waveSymbol κ (realEmbedding p)‖ ≤ (a / 2) * r ^ 2 := by
      rw [realEmbedding_apply]
      refine htilt.trans ?_
      have hTd : T * d ≤ a * s / 2 := by
        have h := (le_div_iff₀ (by positivity : 0 < 2 * T)).mp hd₃
        linarith only [h]
      calc
        _ ≤ T * (d * r) := by
          apply mul_le_mul _ hv (norm_nonneg _) hT.le
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)) hr.le
        _ = (T * d) * r := by ring
        _ ≤ (a * s / 2) * r := mul_le_mul_of_nonneg_right hTd hr₀
        _ ≤ (a / 2) * r ^ 2 := by
          nlinarith only [mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hsr ha.le) hr₀]
    have hdiff := (Complex.abs_re_le_norm _).trans htilt'
    rw [Complex.sub_re] at hdiff
    constructor
    · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg r)).trans (by
        linarith only [hreal, (abs_le.mp hdiff).1])
    · have hstrip' : z ∈ Bg.momentumStrip (F.rate / 2) := fun i =>
        (hstrip i).trans (by linarith)
      have hsymbol : ‖waveSymbol κ z‖ ≤ U :=
        ((waveSymbol_of_sums hr hκ.decay).1.2.2 z hstrip').trans (le_max_right _ _)
      have hq : ‖momentumSquare z‖ ≤ 8 * Real.pi ^ 2 := by
        refine (norm_momentumSquare z).trans ?_
        have hlarge : 2 * r ≤ 2 * Real.pi := by linarith
        have h := pow_le_pow_left₀ (norm_nonneg z) (hz.trans hlarge) 2
        nlinarith only [h]
      refine ((norm_sub_le _ _).trans (add_le_add hsymbol hq)).trans ?_
      have hh := pow_le_pow_left₀ hs.le hsr 4
      have he : U + 8 * Real.pi ^ 2 ≤ (U + 8 * Real.pi ^ 2) / s ^ 4 * r ^ 4 := by
        calc
          U + 8 * Real.pi ^ 2 = (U + 8 * Real.pi ^ 2) / s ^ 4 * s ^ 4 := by
            field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_left hh (by positivity)
      exact he.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity))
        (by positivity))

end SigmaModel.LocLogDetCorrectionAnalysis
