module

public import SigmaModel.Statements.Lift.Product
public import SigmaModel.Proofs.Tools.Chain.Scales
public import SigmaModel.Proofs.Tools.Chain.Setup
public import SigmaModel.Proofs.Spin.Prediction.PeriodScales
public import SigmaModel.Proofs.Spin.Smoothing.Scales

/-! Scale comparisons and the patch margin used at L4289. -/

public section

namespace SigmaModel.LiftProductError

open SpinPredictionBounds Filter

structure ScaleBounds (X : TorusChain) (b B : ℕ → ℝ) (J m : ℕ) (T : ℝ) : Prop where
  strength : ∀ j ≤ m, T ≤ b j
  positive : ∀ j ≤ J, 1 ≤ b j
  remaining : ∀ j ≤ m, 1 < B j ∧ B j / 2 ≤ b j ∧ B m ≤ B j
  anti : ∀ j l, j ≤ l → l ≤ m → B l ≤ B j
  ratio : ∀ j < m, b j / 2 ≤ b (j+1) ∧ b (j+1) ≤ 2*b j
  period : ∀ j ≤ m, (X.per j).Long (Real.log (b j)^30)

theorem scales {n L : ℕ} (hn : 3 ≤ n) (hL : 3 ≤ L)
    {φ : ℝ → ℝ} {M₀ Pper : ℝ} (hM₀ : 0 < M₀) (hPper : 2 ≤ Pper) (T : ℝ) :
    ∃ B₀ : ℝ, 1 < B₀ ∧
      ∀ {β P Dlog H : ℝ} {s : StepScales n} {b B : ℕ → ℝ} {J m : ℕ}
        {t w : ℕ → ℕ} [∀ i, NeZero (t i)] [∀ i, NeZero (w i)],
        2 ≤ H → J ≤ s.N → m < J →
        LocChordScales s L P Dlog H M₀ β b B →
        (rectChain t w).IsCompatible (fun _ => ordinaryGrid φ L) J →
        LocMargin L s.N m (t 0) (w 0) (B m) Pper →
        B₀ ≤ B m → ScaleBounds (rectChain t w) b B J m T := by
  have hL₂ : 2 ≤ L := by omega
  have hLr : (2 : ℝ) ≤ L := by exact_mod_cast hL₂
  have hγ := gamma_pos hn hL₂
  have hlogL : 0 < Real.log L := Real.log_pos (by linarith)
  obtain ⟨Tlog, htlog⟩ := eventually_atTop.mp
    (Tools.eventually_log_rpow_le 30 (a := 1) (ε := 1) zero_lt_one zero_lt_one)
  let E := 2*stiffGamma n L+2*M₀
  let B₀ := max (2*M₀+4)
    (max (2*max Tlog (max T 2)) (max (4*E) (2*stiffGamma n L*Pper / Real.log L)))
  have hB₀ : 2*M₀+4 ≤ B₀ := le_max_left _ _
  refine ⟨B₀, by linarith, ?_⟩
  intro β P Dlog H s b B J m t w _ _ hH hJ hm hsc hcomp hmargin hbig
  have hbdata : 2*M₀+4 ≤ B m ∧ 2*max Tlog (max T 2) ≤ B m ∧
      4*E ≤ B m ∧ 2*stiffGamma n L*Pper / Real.log L ≤ B m := by
    simpa only [B₀, max_le_iff] using hbig
  have hmN := hm.le.trans hJ
  have hrem i (hi : i ≤ s.N) := (hsc.2.2.2 i hi).2
  obtain ⟨hscale, hinc, hmar⟩ := period_scales hn hL₂ hM₀.le (by linarith : 0 ≤ Pper)
    b B hrem hmN hbdata.1 ((div_le_iff₀ hlogL).mp hbdata.2.2.2)
  have hanti (i j : ℕ) (hij : i ≤ j) (hj : j ≤ m) : B j ≤ B i :=
    remaining_anti hn hL₂ (hrem i (hij.trans (hj.trans hmN))).1
      (hrem j (hj.trans hmN)).1 hij
  have hBi (i : ℕ) (hi : i ≤ m) : B m ≤ B i := hanti i m hi le_rfl
  have hbT (i : ℕ) (hi : i ≤ m) : max Tlog (max T 2) ≤ b i := by
    linarith [hbdata.2.1.trans (hBi i hi), (hscale i hi).2.2.2.1]
  have hside := rectChain_sides φ L t w J hcomp
  refine ⟨fun i hi => (le_max_left T 2).trans ((le_max_right _ _).trans (hbT i hi)),
    ?_, fun i hi => ⟨(hscale i hi).2.2.1, (hscale i hi).2.2.2.1, hBi i hi⟩,
    hanti, ?_, ?_⟩
  · intro i hi
    exact Tools.one_le_strength
      (by rw [congrArg StepScales.L hsc.1]; exact hγ.le)
      (by rwa [congrArg StepScales.H hsc.1]) (hsc.2.2.2 i (hi.trans hJ)).1
  · intro i hi
    have hb : 2*E ≤ b i := by
      linarith [hbdata.2.2.1, hBi i hi.le, (hscale i hi.le).2.2.2.1]
    obtain ⟨hl, hu⟩ := abs_le.mp (hinc i hi)
    dsimp [E] at hb
    constructor <;> linarith
  · intro i hi
    have hlog : Real.log (b i)^30 ≤ b i := by
      have h := htlog (b i) ((le_max_left _ _).trans (hbT i hi))
      rw [show (30 : ℝ) = ((30 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        Real.rpow_one, one_mul] at h
      exact h
    have hBB : 2 ≤ B i := by linarith [hbdata.1, hBi i hi]
    have hsq : b i ≤ B i ^ 2 := by
      have hu := (abs_le.mp (hrem i (hi.trans hmN)).2).2
      nlinarith [hBB, hBi i hi, hbdata.1, sq_nonneg (B i - 2)]
    obtain ⟨ht, hw⟩ := SpinSmoothing.margin_patch_sides hL hPper hBB hsq
      (fun k hk => hside k (hk.trans_le (hi.trans hm.le)))
      (hmar (t 0) (w 0) hmargin i hi)
    exact Periods.long_square (t i) (w i) _ (hlog.trans ht) (hlog.trans hw)

/-- A history with a larger margin is also admissible at a smaller margin. -/
theorem margin_mono {n L J m₀ : ℕ} {K : StepRules} {H P Dlog C_L M₀ β Pper P' : ℝ}
    {s : StepScales n} {b B : ℕ → ℝ} {Y : ℕ → BulkPart ℝ n}
    {t w : ℕ → ℕ} [∀ j, NeZero (t j)] [∀ j, NeZero (w j)]
    (h : LiftRegularHistory (L := L) K H P Dlog C_L M₀ β Pper s b B Y t w J m₀)
    (hB : 1 ≤ B m₀) (hP : P' ≤ Pper) :
    LiftRegularHistory (L := L) K H P Dlog C_L M₀ β P' s b B Y t w J m₀ := by
  obtain ⟨hs, ha, ht, hw, hm, ⟨j, hj, hmar⟩, hy⟩ := h
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hmar
  exact ⟨hs, ha, ht, hw, hm, ⟨j, hj, h₁, h₂, h₃, h₄,
    (Real.rpow_le_rpow_of_exponent_le hB hP).trans h₅⟩, hy⟩

/-- The offset tolerance loses a root at the even moment, and the remaining
power pays for the product growth at the larger moment. -/
theorem error_power {b B a G T C r W : ℝ} (hb : 1 ≤ b) (hB : 1 ≤ B)
    (hcomp : B / 2 ≤ b) (ha : 0 < a) (hG : 0 < G) (hT : 0 ≤ T) (hC : 0 < C)
    (hr : 0 < r) (hW : W ≤ b) :
    let d := r * (a + G)
    let ε := b ^ (-d)
    0 ≤ ε ∧ ε ≤ 1 ∧ W * b ^ (-(d+1)) ≤ ε ∧
      C * ε ^ (1/r) * (T + 4*G*B^G) ≤
        C * (T+4*G) * (2:ℝ)^(a+G) * B^(-a) := by
  dsimp only
  have hb' : 0 < b := by linarith
  have hB' : 0 < B := by linarith
  have hd : 0 < r * (a + G) := by positivity
  have he : 0 < b ^ (-(r * (a + G))) := Real.rpow_pos_of_pos hb' _
  refine ⟨he.le, ?_, ?_, ?_⟩
  · simpa using Real.rpow_le_rpow_of_exponent_le hb (show -(r * (a + G)) ≤ 0 by linarith)
  · calc
      _ ≤ b * b ^ (-(r * (a + G) + 1)) :=
        mul_le_mul_of_nonneg_right hW (Real.rpow_nonneg hb'.le _)
      _ = _ := by
        nth_rw 1 [← Real.rpow_one b]
        rw [← Real.rpow_add hb']
        congr 1
        ring
  · have hroot : (b ^ (-(r * (a + G)))) ^ (1/r) = b ^ (-(a+G)) := by
      rw [← Real.rpow_mul hb'.le]
      congr 1
      field_simp
    rw [hroot]
    have hbase : b ^ (-(a+G)) ≤ (B/2) ^ (-(a+G)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hcomp (by linarith)
    have hsum : T + 4*G*B^G ≤ (T+4*G)*B^G := by
      have hh : 1 ≤ B^G := Real.one_le_rpow hB hG.le
      nlinarith [mul_le_mul_of_nonneg_left hh hT]
    calc
      _ ≤ C * (B/2) ^ (-(a+G)) * ((T+4*G)*B^G) := by
        gcongr
      _ = _ := by
        rw [Real.div_rpow hB'.le (by norm_num : (0:ℝ) ≤ 2), Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
        rw [div_inv_eq_mul]
        calc
          _ = C * (T+4*G) * 2^(a+G) * (B^(-(a+G))*B^G) := by ring
          _ = _ := by rw [← Real.rpow_add hB']; congr 2; ring

end SigmaModel.LiftProductError
