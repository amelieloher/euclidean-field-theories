module

public import YMFlow.M2.Proofs.ThirdGauge.TeleSum
public import YMFlow.M2.Proofs.ThirdGauge.Growth
public import YMFlow.Lib.Gaussian.Gaussian02
public import YMFlow.Lib.Laplace.Laplace02
import YMFlow.Lib.Misc.Misc14
import YMFlow.Lib.Taylor.Taylor24

/-!
# x.thirdgauge: (e.telescope) (10:278-287)

The bound of each step (l.thirdstep (i) on the event of (e.growth), the bound `Cβ^C` off it) and the
arithmetic of the orders: "There are at most `j` terms. Hence (e.telescope)".
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace YMFlow.M2.Proofs.ThirdGauge

open YMFlow YMFlow.M2

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {u cdec Cdec : ℝ} {C2 C3 : ℝ → ℝ → ℝ}

theorem measurable_weightedSup (e : Link ℤ) (D : ℝ) :
    Measurable fun A : Field ℤ (Lie N) => weightedSup A e D := by
  unfold weightedSup
  exact Measurable.iSup fun f => ENNReal.measurable_ofReal.comp
    (((measurable_pi_apply f).norm).div_const _)

theorem slot_summand {β : ℝ} (R : WeaklyLocal N β) (p : BlockParams) (m' n : ℕ) (Y : Field ℤ (Lie N))
    (es : Fin 3 → Link ℤ) (Xs : Fin 3 → Lie N) (fs : Fin 3 → Link ℤ) :
    R.deriv Y fs (fun s => slotFields p m' n es Xs s (fs s)) =
      (∏ s, colA p m' n es 0 s (fs s)) * R.deriv Y fs Xs := by
  unfold slotFields
  simp_rw [Lib.Taylor.act_atLink]
  exact Lib.Taylor.deriv_smul R le_rfl Y fs (fun s => Jmulti p m' n (fs s) (es s)) Xs

/-- **The bound of one step** (10:283). -/
theorem xi_step (Dt : ContractionData K u cdec Cdec C2 C3) {m' n j : ℕ} (hmn : m' + n ≤ Dt.M)
    (hj : IsHalvingDepth K.b (Dt.βs (m' + n)) j) (hnj : n ≤ j) {Ω₀ : Type} [MeasurableSpace Ω₀]
    {P : Measure Ω₀} {Z : ℕ → Ω₀ → Field ℤ (Lie N)} (hZ : IsLevelFamily K.params m' n P Z) {T : ℝ}
    (hT : 1 ≤ T) (hJc : ∀ ℓ g, ∑' f, ENNReal.ofReal |Jseq K.params ℓ f g| ≤ ENNReal.ofReal T)
    (B : Field ℤ (Lie N)) (es : Fin 3 → Link ℤ) {D' : ℝ} (hD' : 1 ≤ D') {x CO CB pbr : ℝ}
    (hO : ∀ L < Dt.M, ∀ e A, weightedSup A e D' ≤ ENNReal.ofReal (Real.log (Dt.βs L) ^ D') →
      coefRowNorm (l' := 2) (XiDeriv K.params L (Dt.R L) (Dt.R (L + 1)) A) e D' ≤
        ENNReal.ofReal (CO * Dt.βs L ^ x))
    (hBd : ∀ L < Dt.M, ∀ e A, HasPolyGrowth A →
      coefRowNorm (l' := 2) (XiDeriv K.params L (Dt.R L) (Dt.R (L + 1)) A) e D' ≤
        ENNReal.ofReal (CB * Dt.βs L ^ CB))
    (hpoly : ∀ᵐ ω ∂P, ∀ k ≤ n, HasPolyGrowth (telescopeField K.params m' n B Z k ω))
    (hgr : ∀ k ≤ n, ∀ f, P {ω | ENNReal.ofReal (Real.log (Dt.βs (m' + k)) ^ D') <
      weightedSup (telescopeField K.params m' n B Z k ω) f D'} ≤ ENNReal.ofReal pbr)
    {k : ℕ} (hk : k < n) (as : Fin 3 → LieIdx N) :
    ∫⁻ ω, ‖xiPair K.params (m' + k) (Dt.R (m' + k)) (Dt.R (m' + k + 1)) (colA K.params m' n es (k + 1))
        (telescopeField K.params m' n B Z (k + 1) ω) (Lib.Gaussian.bas as)‖ₑ ∂P ≤
      ENNReal.ofReal (T ^ n) * ENNReal.ofReal (T ^ n) * (ENNReal.ofReal (T ^ n) *
        (ENNReal.ofReal (max CO 0 * Lib.Laplace.Cbeta K ^ |x| * Dt.βs (m' + n) ^ x) +
          ENNReal.ofReal (max CB 1 * (Lib.Laplace.Cbeta K * Dt.βs (m' + n)) ^ max CB 1) * ENNReal.ofReal pbr)) := by
  haveI := hZ.1
  have hβ := Dt.hyp.three_le _ hmn
  obtain ⟨hL1, hL2⟩ := Lib.Laplace.levels_between Dt hmn hj hnj (k := k) hk.le
  have hLM : m' + k < Dt.M := by omega
  have hβL : 3 ≤ Dt.βs (m' + k) := hβ.trans hL1
  refine lintegral_pair_le (fun ω => XiDeriv K.params (m' + k) (Dt.R (m' + k)) (Dt.R (m' + k + 1))
    (telescopeField K.params m' n B Z (k + 1) ω)) _ (colA_col hT hJc es (k + 1) 0)
    (colA_entry hT hJc es (k + 1) 1) (colA_entry hT hJc es (k + 1) 2) as (D := D') (by linarith)
    (fun g => {ω | ENNReal.ofReal (Real.log (Dt.βs (m' + (k + 1))) ^ D') <
      weightedSup (telescopeField K.params m' n B Z (k + 1) ω) g D'})
    (fun g => measurableSet_lt measurable_const
      ((measurable_weightedSup g D').comp (measurable_X hZ B (k + 1))))
    (fun g => hgr (k + 1) hk g) ?_ ?_
  · refine Filter.Eventually.of_forall fun ω g hg => ?_
    have hw : weightedSup (telescopeField K.params m' n B Z (k + 1) ω) g D' ≤
        ENNReal.ofReal (Real.log (Dt.βs (m' + (k + 1))) ^ D') := not_lt.1 hg
    have hlog : Real.log (Dt.βs (m' + (k + 1))) ^ D' ≤ Real.log (Dt.βs (m' + k)) ^ D' := by
      have h1 := Lib.Laplace.beta_succ_le Dt hLM
      have h2 : 3 ≤ Dt.βs (m' + (k + 1)) := hβ.trans (Lib.Laplace.levels_between Dt hmn hj hnj (k := k + 1) hk).1
      exact Real.rpow_le_rpow (Lib.Laplace.log_pos_of_three h2).le (Real.log_le_log (by linarith) h1) (by linarith)
    refine (hO _ hLM g _ (hw.trans (ENNReal.ofReal_le_ofReal hlog))).trans (ENNReal.ofReal_le_ofReal ?_)
    have h3 := Lib.Misc.rpow_between (x := x) (by linarith) hL1 hL2 (Lib.Laplace.one_le_Cbeta K)
    have h4 : 0 ≤ Dt.βs (m' + k) ^ x := Real.rpow_nonneg (by linarith) _
    calc CO * Dt.βs (m' + k) ^ x ≤ max CO 0 * Dt.βs (m' + k) ^ x :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) h4
      _ ≤ max CO 0 * (Lib.Laplace.Cbeta K ^ |x| * Dt.βs (m' + n) ^ x) :=
          mul_le_mul_of_nonneg_left h3 (le_max_right _ _)
      _ = _ := by ring
  · filter_upwards [hpoly] with ω hω g
    refine (hBd _ hLM g _ (hω (k + 1) hk)).trans (ENNReal.ofReal_le_ofReal ?_)
    exact Lib.Misc.bound_pow (by linarith) hL2

/-- The arithmetic of (e.telescope). -/
theorem tele_arith (K : Construction N ε) {β T nn W CO CB Cw ε' card x w : ℝ} (hβ : 3 ≤ β)
    (hT : 1 ≤ T) (hε : 0 < ε') (hCw : 0 ≤ Cw) (hcard : 0 ≤ card) (hn0 : 0 ≤ nn)
    (hn : nn ≤ Lib.Laplace.Ch * Real.log β) (hW0 : 0 ≤ W) (hW : W ≤ T * Real.log β ^ Lib.Laplace.aOf K T)
    (hxw : max CB 1 - w ≤ x) :
    card * (nn * (W * W * (W * (max CO 0 * Lib.Laplace.Cbeta K ^ |x| * β ^ x +
        max CB 1 * (Lib.Laplace.Cbeta K * β) ^ max CB 1 * (Cw * β ^ (-w)))))) ≤
      card * (Lib.Laplace.Ch / ε' * T ^ 3 * ((3 * Lib.Laplace.aOf K T + 1) / ε') ^ (3 * Lib.Laplace.aOf K T) *
        (max CO 0 * Lib.Laplace.Cbeta K ^ |x| + max CB 1 * Lib.Laplace.Cbeta K ^ max CB 1 * Cw)) * β ^ (x + 2 * ε') := by
  have hβ0 : 0 < β := by linarith
  have hC := Lib.Laplace.one_le_Cbeta K
  have hB1 : (1 : ℝ) ≤ max CB 1 := le_max_right _ _
  have h1 : max CB 1 * (Lib.Laplace.Cbeta K * β) ^ max CB 1 * (Cw * β ^ (-w)) ≤
      max CB 1 * Lib.Laplace.Cbeta K ^ max CB 1 * Cw * β ^ x := by
    rw [Real.mul_rpow (by linarith) hβ0.le]
    have h2 : β ^ max CB 1 * β ^ (-w) ≤ β ^ x := by
      rw [← Real.rpow_add hβ0]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have h3 : 0 ≤ max CB 1 * Lib.Laplace.Cbeta K ^ max CB 1 * Cw :=
      mul_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg (by linarith) _)) hCw
    calc max CB 1 * (Lib.Laplace.Cbeta K ^ max CB 1 * β ^ max CB 1) * (Cw * β ^ (-w))
        = max CB 1 * Lib.Laplace.Cbeta K ^ max CB 1 * Cw * (β ^ max CB 1 * β ^ (-w)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 h3
  have hK1 : 0 ≤ max CO 0 * Lib.Laplace.Cbeta K ^ |x| + max CB 1 * Lib.Laplace.Cbeta K ^ max CB 1 * Cw := by
    have := le_max_right CO 0
    have := Real.rpow_nonneg (show (0 : ℝ) ≤ Lib.Laplace.Cbeta K by linarith) |x|
    have := Real.rpow_nonneg (show (0 : ℝ) ≤ Lib.Laplace.Cbeta K by linarith) (max CB 1)
    positivity
  have h4 := Lib.Laplace.arith_tele (x := x) hβ hT (Lib.Laplace.aOf_nonneg K hT) hε hK1 hn hW0 hW
  have h5 : W * W * (W * (max CO 0 * Lib.Laplace.Cbeta K ^ |x| * β ^ x +
      max CB 1 * (Lib.Laplace.Cbeta K * β) ^ max CB 1 * (Cw * β ^ (-w)))) ≤
      W ^ 3 * ((max CO 0 * Lib.Laplace.Cbeta K ^ |x| + max CB 1 * Lib.Laplace.Cbeta K ^ max CB 1 * Cw) * β ^ x) := by
    have : W * W * W = W ^ 3 := by ring
    rw [← mul_assoc, this]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    linarith
  calc card * (nn * (W * W * (W * (max CO 0 * Lib.Laplace.Cbeta K ^ |x| * β ^ x +
        max CB 1 * (Lib.Laplace.Cbeta K * β) ^ max CB 1 * (Cw * β ^ (-w))))))
      ≤ card * (nn * W ^ 3 * ((max CO 0 * Lib.Laplace.Cbeta K ^ |x| + max CB 1 * Lib.Laplace.Cbeta K ^ max CB 1 * Cw) * β ^ x)) := by
        rw [mul_assoc nn]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h5 hn0) hcard
    _ ≤ _ := by
        rw [mul_assoc card]
        exact mul_le_mul_of_nonneg_left h4 hcard

end YMFlow.M2.Proofs.ThirdGauge
