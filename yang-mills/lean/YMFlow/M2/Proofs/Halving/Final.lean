module

public import YMFlow.M2.Proofs.Halving.Case
public import YMFlow.Lib.Gaussian.Gaussian02
import YMFlow.Lib.Gaussian.Gaussian05
import YMFlow.Lib.Graphs.Graphs04
import YMFlow.Lib.Misc.Misc12
public import YMFlow.Lib.Torus.Torus08

/-!
# x.halving: the row norm of `D³𝓡_m(A)` at one link (10:334-341)

Three cases: `j ≤ m` and `log β_m ≥ L*` (Steps 1-4: `≤ ½‖D³𝓡_{m-j}‖_* + Cβ_m^{x}`), `j ≤ m` and
`log β_m < L*` (l.localisation `Bound`), and `m < j` (`𝓡_0 = 0`: (e.telescope) alone).
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal NNReal

namespace YMFlow.M2.Proofs.Halving

open YMFlow YMFlow.M2

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {u cdec Cdec : ℝ} {C2 C3 : ℝ → ℝ → ℝ} {D ε₁ : ℝ}

/-- The number of pairs: `|Y_m(e)|² ≤ (324 L^{16})²`. -/
theorem near_card_sq {β : ℝ} (hβ : 3 ≤ β) (e : Link ℤ) :
    ((nearF β e).card : ℝ) ^ 2 ≤ (324 * Real.log β ^ 16) ^ 2 := by
  have hL := Lib.Gaussian.one_le_log hβ
  have h := Lib.Graphs.card_nearFin_le (x := Real.log β ^ 4) (one_le_pow₀ hL) e
  rw [← pow_mul] at h
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) h 2

theorem isPoly_N : IsPoly fun L => (324 * L ^ 16) ^ 2 :=
  (IsPoly.mul (IsPoly.const (k := 324 ^ 2) (by norm_num)) (IsPoly.npow 32)).mono
    (fun _ _ => by positivity) fun _ _ => le_of_eq (by ring)

theorem ofReal_half : ENNReal.ofReal (1 / 2) = 1 / 2 := by
  rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp

/-- `β^y = e^{y log β}`. -/
theorem rpow_eq_exp {β y : ℝ} (hβ : 0 < β) : β ^ y = Real.exp (y * Real.log β) := by
  rw [Real.rpow_def_of_pos hβ, mul_comm]

/-- The real inequality of the first case. -/
theorem final_real {β x0 x eh CB c Cloc CF K1 K2 Q1 Q2 u : ℝ} (hβ : 3 ≤ β)
    (hQ1 : Q1 ≤ K1 * β ^ eh) (hQ2 : Q2 * Real.exp (max (CB - x) 0 * Real.log β -
      c / 2 * Real.log β ^ 4) ≤ K2) (hQ20 : 0 ≤ Q2) (hx : x0 + eh ≤ x) (hux : -(u + 1) ≤ x)
    (hCloc : 0 ≤ Cloc) (hCF : 0 ≤ CF) (hK1 : 0 ≤ K1) :
    Cloc * β ^ (-(u + 1)) + (Q1 * β ^ x0 + Q2 * Real.exp (-(c / 2 * Real.log β ^ 4)) * β ^ CB) +
        CF * β ^ (-(u + 1)) ≤ (Cloc + CF + K1 + K2) * β ^ x := by
  have hβ1 : (1 : ℝ) ≤ β := by linarith
  have hβ0 : (0 : ℝ) < β := by linarith
  have hL : 0 ≤ Real.log β := Real.log_nonneg hβ1
  have h1 : β ^ (-(u + 1)) ≤ β ^ x := Real.rpow_le_rpow_of_exponent_le hβ1 hux
  have h2 : Q1 * β ^ x0 ≤ K1 * β ^ x := by
    have hx0 : 0 ≤ β ^ x0 := by positivity
    calc Q1 * β ^ x0 ≤ K1 * β ^ eh * β ^ x0 := mul_le_mul_of_nonneg_right hQ1 hx0
      _ = K1 * β ^ (x0 + eh) := by rw [Real.rpow_add hβ0]; ring
      _ ≤ K1 * β ^ x := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hβ1 hx) hK1
  have h3 : Q2 * Real.exp (-(c / 2 * Real.log β ^ 4)) * β ^ CB ≤ K2 * β ^ x := by
    set w := max (CB - x) 0
    have e : Q2 * Real.exp (-(c / 2 * Real.log β ^ 4)) * β ^ CB =
        Q2 * Real.exp (w * Real.log β - c / 2 * Real.log β ^ 4) * Real.exp ((CB - w) * Real.log β) := by
      rw [rpow_eq_exp hβ0, mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]; ring_nf
    have h4 : Real.exp ((CB - w) * Real.log β) ≤ β ^ x := by
      rw [rpow_eq_exp hβ0]
      refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right ?_ hL)
      have := le_max_left (CB - x) 0; linarith
    rw [e]
    exact mul_le_mul hQ2 h4 (Real.exp_pos _).le ((mul_nonneg hQ20 (Real.exp_pos _).le).trans hQ2)
  have h5 : Cloc * β ^ (-(u + 1)) ≤ Cloc * β ^ x := mul_le_mul_of_nonneg_left h1 hCloc
  have h6 : CF * β ^ (-(u + 1)) ≤ CF * β ^ x := mul_le_mul_of_nonneg_left h1 hCF
  nlinarith

/-- **Case `j ≤ m`, `log β_m ≥ L*`** (Steps 1-4). -/
theorem caseA (S : Setup K u cdec Cdec C2 C3 D ε₁) (hu : 0 ≤ u) {K1 K2 : ℝ} (hK1 : 0 ≤ K1)
    (hQ1 : ∀ β : ℝ, 3 ≤ β → (324 * Real.log β ^ 16) ^ 2 * P1of S (Real.log β) ≤ K1 * β ^ Lib.Torus.rA ε₁)
    (hQ2 : ∀ L : ℝ, 1 ≤ L → (324 * L ^ 16) ^ 2 * P2of S L *
      Real.exp (max (S.CB - (-(u + 1 / 2) + ε₁)) 0 * L - S.c / 2 * L ^ 4) ≤ K2)
    (Dt : ContractionData K u cdec Cdec C2 C3) {m : ℕ} (hm : m ≤ Dt.M) {j : ℕ}
    (hj : IsHalvingDepth K.b (Dt.βs m) j) (hjm : j ≤ m)
    (hL : 12 * max S.C 1 ≤ Real.log (Dt.βs m))
    (hL2 : 2 * 324 ^ 2 * Kc (cB K) S.C ≤ Real.log (Dt.βs m))
    (A : Field ℤ (Lie N)) (hA : ∀ f, ‖A f‖ ≤ Real.log (Dt.βs m) ^ D) (e₁ : Link ℤ) :
    wlRowNorm (Dt.R m) 2 A e₁ 0 ≤ 1 / 2 * starNorm (Dt.R (m - j)) D +
      ENNReal.ofReal ((S.Cloc + S.CF + K1 + K2) * Dt.βs m ^ (-(u + 1 / 2) + ε₁)) := by
  have hβ := Dt.hyp.three_le m hm
  have hβ0 : 0 < Dt.βs m := by linarith
  have hL1 := Lib.Gaussian.one_le_log hβ
  have hP1 := (isPoly_P1 S).1 _ hL1
  have hP2 := (isPoly_P2 S).1 _ hL1
  have h1 := step1 (Dt.R m) A e₁ (Q := ENNReal.ofReal (Kc (cB K) S.C / Real.log (Dt.βs m) ^ 76) *
      starNorm (Dt.R (m - j)) D + ENNReal.ofReal (P1of S (Real.log (Dt.βs m)) *
        Dt.βs m ^ (-(u + 1 / 2) + Lib.Torus.rA ε₁) + P2of S (Real.log (Dt.βs m)) *
          Real.exp (-(S.c / 2 * Real.log (Dt.βs m) ^ 4)) * Dt.βs m ^ S.CB))
    (fun q _ as => pair_final S hu Dt hm hj hjm hL A hA e₁ q as)
  have hloc := S.loc Dt m hm 2 (by norm_num) A (cutField (Dt.βs m) A e₁) e₁ (fun f hf => cut_eq hf)
  have hfar := S.far Dt m hm 2 (by norm_num) (cutField (Dt.βs m) A e₁) e₁
  have hn := near_card_sq hβ e₁
  have hNp : ((nearF (Dt.βs m) e₁).card : ℝ≥0∞) ^ 2 =
      ENNReal.ofReal (((nearF (Dt.βs m) e₁).card : ℝ) ^ 2) := by
    rw [ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  have hKc := Kc_nonneg (cB := cB K) S.C_pos.le
  have hhalf : ENNReal.ofReal (((nearF (Dt.βs m) e₁).card : ℝ) ^ 2) *
      ENNReal.ofReal (Kc (cB K) S.C / Real.log (Dt.βs m) ^ 76) ≤ 1 / 2 := by
    rw [← ENNReal.ofReal_mul (by positivity), ← ofReal_half]
    exact ENNReal.ofReal_le_ofReal (pairs_half hL1 hKc hL2 hn)
  have := S.Cloc_nonneg; have := S.CF_nonneg
  have hreal := final_real (Q1 := (324 * Real.log (Dt.βs m) ^ 16) ^ 2 * P1of S (Real.log (Dt.βs m)))
    (Q2 := (324 * Real.log (Dt.βs m) ^ 16) ^ 2 * P2of S (Real.log (Dt.βs m))) (u := u) (c := S.c)
    (x0 := -(u + 1 / 2) + Lib.Torus.rA ε₁) (x := -(u + 1 / 2) + ε₁) (eh := Lib.Torus.rA ε₁) (CB := S.CB)
    hβ (hQ1 _ hβ) (hQ2 _ hL1) (by positivity) (by have := two_eh_le ε₁; linarith)
    (by have := S.eps_pos; linarith) S.Cloc_nonneg S.CF_nonneg hK1
  rw [hNp] at h1
  refine (h1.trans (add_le_add hloc (add_le_add le_rfl hfar))).trans ?_
  set n2 := ((nearF (Dt.βs m) e₁).card : ℝ) ^ 2
  set a := Kc (cB K) S.C / Real.log (Dt.βs m) ^ 76
  set r := P1of S (Real.log (Dt.βs m)) * Dt.βs m ^ (-(u + 1 / 2) + Lib.Torus.rA ε₁) +
    P2of S (Real.log (Dt.βs m)) * Real.exp (-(S.c / 2 * Real.log (Dt.βs m) ^ 4)) * Dt.βs m ^ S.CB
  have hr0 : 0 ≤ r := by positivity
  calc ENNReal.ofReal (S.Cloc * Dt.βs m ^ (-(u + 1))) + (ENNReal.ofReal n2 *
        (ENNReal.ofReal a * starNorm (Dt.R (m - j)) D + ENNReal.ofReal r) +
          ENNReal.ofReal (S.CF * Dt.βs m ^ (-(u + 1))))
      = (ENNReal.ofReal n2 * ENNReal.ofReal a) * starNorm (Dt.R (m - j)) D +
          (ENNReal.ofReal (S.Cloc * Dt.βs m ^ (-(u + 1))) + ENNReal.ofReal n2 * ENNReal.ofReal r +
            ENNReal.ofReal (S.CF * Dt.βs m ^ (-(u + 1)))) := by ring
    _ = (ENNReal.ofReal n2 * ENNReal.ofReal a) * starNorm (Dt.R (m - j)) D +
          ENNReal.ofReal (S.Cloc * Dt.βs m ^ (-(u + 1)) + n2 * r + S.CF * Dt.βs m ^ (-(u + 1))) := by
        congr 1
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
    _ ≤ _ := add_le_add (mul_le_mul_left hhalf _) (ENNReal.ofReal_le_ofReal ?_)
  refine le_trans ?_ hreal
  have hr : n2 * r ≤ (324 * Real.log (Dt.βs m) ^ 16) ^ 2 * r := mul_le_mul_of_nonneg_right hn hr0
  have e : (324 * Real.log (Dt.βs m) ^ 16) ^ 2 * r =
      (324 * Real.log (Dt.βs m) ^ 16) ^ 2 * P1of S (Real.log (Dt.βs m)) *
          Dt.βs m ^ (-(u + 1 / 2) + Lib.Torus.rA ε₁) +
        (324 * Real.log (Dt.βs m) ^ 16) ^ 2 * P2of S (Real.log (Dt.βs m)) *
          Real.exp (-(S.c / 2 * Real.log (Dt.βs m) ^ 4)) * Dt.βs m ^ S.CB := by ring
  linarith

/-- **Case `j ≤ m`, `log β_m ≤ L*`**: l.localisation `Bound`, `C_B β^{C_B} ≤ C_B e^{w L*} β^x`. -/
theorem caseS (S : Setup K u cdec Cdec C2 C3 D ε₁) (Dt : ContractionData K u cdec Cdec C2 C3)
    {m : ℕ} (hm : m ≤ Dt.M) {Ls x : ℝ} (hL : Real.log (Dt.βs m) ≤ Ls) (A : Field ℤ (Lie N))
    (e₁ : Link ℤ) :
    wlRowNorm (Dt.R m) 2 A e₁ 0 ≤
      ENNReal.ofReal (S.CB * Real.exp (max (S.CB - x) 0 * Ls) * Dt.βs m ^ x) := by
  have hβ := Dt.hyp.three_le m hm
  have hβ0 : 0 < Dt.βs m := by linarith
  have hL0 : 0 ≤ Real.log (Dt.βs m) := Real.log_nonneg (by linarith)
  have hCB : 0 ≤ S.CB := by have := S.one_le_CB; linarith
  refine ((Lib.Misc.coefRowNorm_mono _ e₁ zero_le_one).trans (S.bound Dt m hm 2 (by norm_num) A e₁).1).trans
    (ENNReal.ofReal_le_ofReal ?_)
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hCB
  have hw := le_max_left (S.CB - x) 0
  have hw0 := le_max_right (S.CB - x) 0
  rw [rpow_eq_exp hβ0, rpow_eq_exp hβ0, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  nlinarith [mul_le_mul_of_nonneg_left hL hw0]

/-- `D³𝓡_0 = 0`: the pairing vanishes. -/
theorem pairing3_zero (Dt : ContractionData K u cdec Cdec C2 C3) {k : ℕ} (hk : k = 0)
    (X : Field ℤ (Lie N)) (As : Fin 3 → Field ℤ (Lie N)) : pairing3 (Dt.R k) X As = 0 := by
  subst hk
  unfold pairing3
  exact (tsum_congr fun fs => Dt.hyp.zero 2 X fs _ (by norm_num)).trans tsum_zero

/-- One pair for `m < j`: (e.telescope) alone, `𝓡_0 = 0`. -/
theorem pair_zero (S : Setup K u cdec Cdec C2 C3 D ε₁) (Dt : ContractionData K u cdec Cdec C2 C3)
    {m : ℕ} (hm : m ≤ Dt.M) {j : ℕ} (hj : IsHalvingDepth K.b (Dt.βs m) j) (hmj : m < j)
    (A : Field ℤ (Lie N)) (hA : ∀ f, ‖A f‖ ≤ Real.log (Dt.βs m) ^ D) (e₁ : Link ℤ)
    (q : Link ℤ × Link ℤ) (as : Fin 3 → LieIdx N) :
    ‖(Dt.R m).deriv (cutField (Dt.βs m) A e₁) ![e₁, q.1, q.2] (Lib.Gaussian.bas as)‖ₑ ≤
      ENNReal.ofReal (S.CT * Dt.βs m ^ (-(u + 1 / 2) + Lib.Torus.rA ε₁)) := by
  obtain ⟨Ω, hΩ, P, Z, hZ⟩ := S.cov 0 m
  have hZ' := levelFamily_of hZ
  have h0 : m - j = 0 := by omega
  have hn : m - (m - j) = m := by omega
  have hZn : IsLevelFamily K.params (m - j) (m - (m - j)) P (natFam Z) := by
    rw [hn, h0]; exact hZ'
  have htel := S.tele Dt m hm j hj (m - j) rfl _ (norm_cut_le (β := Dt.βs m) (e := e₁) hA)
    ![e₁, q.1, q.2] (Lib.Gaussian.bas as) (bas_norm as) Ω P (natFam Z) hZn
  simp only [pairing3_zero Dt h0, MeasureTheory.integral_zero, sub_zero] at htel
  rw [Real.enorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal htel

/-- **Case `m < j`**. -/
theorem caseB (S : Setup K u cdec Cdec C2 C3 D ε₁) {K3 : ℝ} (hK3 : 0 ≤ K3)
    (hQ3 : ∀ β : ℝ, 3 ≤ β → (324 * Real.log β ^ 16) ^ 2 ≤ K3 * β ^ Lib.Torus.rA ε₁)
    (Dt : ContractionData K u cdec Cdec C2 C3) {m : ℕ} (hm : m ≤ Dt.M) {j : ℕ}
    (hj : IsHalvingDepth K.b (Dt.βs m) j) (hmj : m < j)
    (A : Field ℤ (Lie N)) (hA : ∀ f, ‖A f‖ ≤ Real.log (Dt.βs m) ^ D) (e₁ : Link ℤ) :
    wlRowNorm (Dt.R m) 2 A e₁ 0 ≤
      ENNReal.ofReal ((S.Cloc + S.CF + K3 * S.CT + 0) * Dt.βs m ^ (-(u + 1 / 2) + ε₁)) := by
  have hβ := Dt.hyp.three_le m hm
  have hβ0 : 0 < Dt.βs m := by linarith
  have h1 := step1 (Dt.R m) A e₁ (Q := ENNReal.ofReal (S.CT * Dt.βs m ^ (-(u + 1 / 2) + Lib.Torus.rA ε₁)))
    (fun q _ as => pair_zero S Dt hm hj hmj A hA e₁ q as)
  have hloc := S.loc Dt m hm 2 (by norm_num) A (cutField (Dt.βs m) A e₁) e₁ (fun f hf => cut_eq hf)
  have hfar := S.far Dt m hm 2 (by norm_num) (cutField (Dt.βs m) A e₁) e₁
  have hn := near_card_sq hβ e₁
  have hNp : ((nearF (Dt.βs m) e₁).card : ℝ≥0∞) ^ 2 =
      ENNReal.ofReal (((nearF (Dt.βs m) e₁).card : ℝ) ^ 2) := by
    rw [ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  have := S.Cloc_nonneg; have := S.CF_nonneg; have := S.CT_nonneg
  have hreal := final_real (Q1 := (324 * Real.log (Dt.βs m) ^ 16) ^ 2 * S.CT)
    (Q2 := 0) (u := u) (c := S.c) (K1 := K3 * S.CT) (K2 := 0)
    (x0 := -(u + 1 / 2) + Lib.Torus.rA ε₁) (x := -(u + 1 / 2) + ε₁) (eh := Lib.Torus.rA ε₁) (CB := S.CB)
    hβ (by have := hQ3 _ hβ; nlinarith) (by simp) le_rfl (by have := two_eh_le ε₁; linarith)
    (by have := S.eps_pos; linarith) S.Cloc_nonneg S.CF_nonneg (by positivity)
  rw [hNp] at h1
  refine (h1.trans (add_le_add hloc (add_le_add le_rfl hfar))).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_trans ?_ hreal)
  have hr : ((nearF (Dt.βs m) e₁).card : ℝ) ^ 2 * (S.CT * Dt.βs m ^ (-(u + 1 / 2) + Lib.Torus.rA ε₁)) ≤
      (324 * Real.log (Dt.βs m) ^ 16) ^ 2 * (S.CT * Dt.βs m ^ (-(u + 1 / 2) + Lib.Torus.rA ε₁)) :=
    mul_le_mul_of_nonneg_right hn (by positivity)
  simp only [zero_mul, add_zero]
  linarith

end YMFlow.M2.Proofs.Halving
