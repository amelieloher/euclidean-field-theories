module

public import SigmaModel.Proofs.Cost.AngleChord.PathData

/-! Specialize SpinPrediction to a short degree-one path, L5005–L5011. -/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace SigmaModel.CostAngleChord

/-- The strength comparison used to convert the prediction's moments to the endpoint scale. -/
private theorem noise_bias_bound {B b : ℝ} (hB : 1 ≤ B) (hb : 1 ≤ b) (h : B / 2 ≤ b) :
    spinNoise b ≤ 2 * (Real.sqrt B)⁻¹ ∧
    b ^ (-5 : ℝ) ≤ 2 * (Real.sqrt B)⁻¹ ^ 2 := by
  have hBp : 0 < B := by linarith
  have hbp : 0 < b := by linarith
  have hr := SpinPredictionBounds.noise_sq hBp
  refine ⟨?_, ?_⟩
  · apply (sq_le_sq₀ (SpinPredictionBounds.noise_pos hbp).le (by positivity)).mp
    rw [mul_pow, SpinPredictionBounds.noise_sq hbp,
      ← show spinNoise B = (Real.sqrt B)⁻¹ from rfl, hr]
    rw [← one_div b, ← one_div B, mul_one_div]
    exact (div_le_div_iff₀ hbp hBp).mpr (by norm_num; linarith)
  · calc
      _ ≤ b ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hb (by norm_num)
      _ = b⁻¹ := Real.rpow_neg_one _
      _ ≤ 2 * (Real.sqrt B)⁻¹ ^ 2 := by
        rw [← show spinNoise B = (Real.sqrt B)⁻¹ from rfl, hr, ← one_div b,
          ← one_div B, mul_one_div]
        exact (div_le_div_iff₀ hbp hBp).mpr (by linarith)

/-- Package the degree-one estimates with common constants for the reverse martingale step. -/
theorem make_path {n L J l h : ℕ} {X : TorusChain} {g : ℕ → StepGrid}
    {β : ℝ} {b B : ℕ → ℝ} {Ag : ℕ → ℝ} {p : ℝ≥0} {x : Lattice}
    (hn : 3 ≤ n) (hL : 2 ≤ L) (hk : l + h ≤ J) (hp : 2 ≤ (p : ℝ))
    (compat : X.IsCompatible g J) (regular : ∀ i < J, (g i).IsRegular Ag ∧ 0 < b i)
    (lawful : ∀ i < J, (g i).IsLawful)
    (Cfree : ℕ → Lattice → Lattice → ℝ) (A C Cpar M₀ : ℝ)
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hCpar : 0 ≤ Cpar) (hM : 0 ≤ M₀)
    (hB : ∀ i ≤ l + h, IsRemaining n β ((L : ℝ) ^ i) (B i))
    (hb : ∀ i ≤ l + h, 1 ≤ b i ∧ |b i - B i| ≤ M₀)
    (hBmin : 2 * M₀ + 2 ≤ B (l + h))
    (D : SpinPredictionData n 1 g b l) (K' : ℕ)
    (tests : SpinPredictionTests Cfree B (l + h) A K' D)
    (moments : SpinPredictionMoments Cfree B (l + h) β p 5 C X D)
    (parent : ∀ (m : ℕ) (hm : m < h), let i : Fin J := ⟨l + m, by omega⟩
      eLpNorm (fun v : X.LocHistory J n =>
        (v i.castSucc ((X.per i).proj (ancestor g l x m)) : Amb n) -
        v i.succ ((X.per i).blockOf (g i) (X.per (i + 1))
          ((X.per i).proj (ancestor g l x m)))) (p : ℝ≥0∞)
        (X.locHistoryLaw g b β J) ≤ ENNReal.ofReal (Cpar / Real.sqrt (B (l + h)))) :
    ∃ R : PathData n J l h X g β b Ag p x,
      R.D = D ∧ R.r = (Real.sqrt (B (l + h)))⁻¹ ∧ R.A = A ∧ R.C = 2 * C ∧
      R.Cpar = Cpar ∧ R.Cz = 2 * A + 2 * stiffGamma n L ∧
      |R.D.amplitude h x - 1| ≤ (A + 2 * stiffGamma n L * h) / B (l + h) := by
  let r := (Real.sqrt (B (l + h)))⁻¹
  have hB₁ : 1 ≤ B (l + h) := by linarith
  have hBpos : 0 < B (l + h) := by linarith
  have hr : 0 < r := inv_pos.mpr (Real.sqrt_pos.mpr hBpos)
  have hr₁ : r ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr hB₁)
  have hr₂ : r ^ 2 = (B (l + h))⁻¹ := by dsimp [r]; rw [inv_pow, Real.sq_sqrt hBpos.le]
  have hnoise (m : ℕ) (hm : m ≤ h) :
      spinNoise (b (l + m)) ≤ 2 * r ∧ b (l + m) ^ (-5 : ℝ) ≤ 2 * r ^ 2 := by
    have hm' : l + m ≤ l + h := by omega
    have hm₀ := SpinPredictionBounds.remaining_anti hn hL (hB _ hm') (hB _ le_rfl) hm'
    have hd := abs_le.mp (hb _ hm').2
    exact noise_bias_bound hB₁ (hb _ hm').1 (by linarith)
  have hscale : 0 ≤ 2 * A + 2 * stiffGamma n L := by
    linarith [SpinPredictionBounds.gamma_pos hn hL]
  obtain ⟨hz, hd, hend⟩ := amplitude_path hn hL β B (fun m => D.amplitude m x) A hA hB hB₁
    (fun m hm => by
      obtain ⟨_, _, _, _, _, ha, _, _⟩ := tests m (by omega) x
      exact ha)
  let R : PathData n J l h X g β b Ag p x :=
    { D := D
      hn := hn
      hk := hk
      compat := compat
      regular := regular
      lawful := lawful
      hp := hp
      r := r
      hr := hr
      A := A
      hA := hA
      C := 2 * C
      hC := by positivity
      Cpar := Cpar
      hCpar := hCpar
      Cz := 2 * A + 2 * stiffGamma n L
      hCz := hscale
      zBound := hz
      zDiff := fun m hm => (hd m hm).trans (by
        rw [div_eq_mul_inv, ← hr₂]
        exact mul_le_mul_of_nonneg_left
          (by nlinarith [mul_nonneg hr.le (sub_nonneg.mpr hr₁)]) hscale)
      evalBound := by
        intro m hm v
        obtain ⟨_, _, _, _, _, _, _, hbound⟩ := tests m (by omega) x
        exact (hbound (spinRestrict (X.per (l + m)) (spinPredWindow g b l m x) v)).1
      initial := by
        intro v
        obtain ⟨_, _, hinit, _, _, _, _, _⟩ := tests 0 (by omega) x
        let z : spinPredWindow g b l 0 x := ⟨x, spinWindow_centre x _⟩
        exact hinit rfl (spinRestrict (X.per l) _ v) z rfl
      close := by
        intro m hm
        obtain ⟨hmom, _, _, _, _⟩ := moments m (by omega) x
        exact ⟨hmom.1, hmom.2.trans (ENNReal.ofReal_le_ofReal (by
          have := mul_le_mul_of_nonneg_left (hnoise m hm).1 hC
          linarith only [this]))⟩
      bias := by
        intro m hm
        obtain ⟨_, _, _, hbias, _⟩ := moments m (by omega) x
        have hh := hbias (by omega)
        exact ⟨hh.1, hh.2.trans (ENNReal.ofReal_le_ofReal (by
          have := mul_le_mul_of_nonneg_left (hnoise m hm.le).2 hC
          linarith only [this]))⟩
      parent := by
        intro m hm
        simpa only [div_eq_mul_inv, r] using parent m hm }
  exact ⟨R, rfl, rfl, rfl, rfl, rfl, rfl, hend⟩

end SigmaModel.CostAngleChord
