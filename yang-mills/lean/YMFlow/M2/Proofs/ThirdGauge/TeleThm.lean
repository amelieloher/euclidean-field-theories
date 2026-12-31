module

public import YMFlow.M2.Proofs.ThirdGauge.TeleMain
import YMFlow.Lib.Laplace.Laplace02
import YMFlow.Lib.Taylor.Taylor24

/-!
# x.thirdgauge: the clause `Telescope` (e.telescope, 10:278-287)
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace YMFlow.M2.Proofs.ThirdGauge

open YMFlow YMFlow.M2

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

/-- `‖x‖ₑ ≤ c₁(n(W W (W (a + b p))))` as one `ofReal`. -/
theorem ofReal_combine {card nn W c1 c2 pb : ℝ} (hcard : 0 ≤ card) (hn : 0 ≤ nn) (hW : 0 ≤ W)
    (h1 : 0 ≤ c1) (h2 : 0 ≤ c2) (hp : 0 ≤ pb) :
    ENNReal.ofReal card * (ENNReal.ofReal nn * (ENNReal.ofReal W * ENNReal.ofReal W *
      (ENNReal.ofReal W * (ENNReal.ofReal c1 + ENNReal.ofReal c2 * ENNReal.ofReal pb)))) =
      ENNReal.ofReal (card * (nn * (W * W * (W * (c1 + c2 * pb))))) := by
  rw [← ENNReal.ofReal_mul h2, ← ENNReal.ofReal_add h1 (by positivity), ← ENNReal.ofReal_mul hW,
    ← ENNReal.ofReal_mul hW, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hn,
    ← ENNReal.ofReal_mul hcard]

/-- **`Telescope`** (e.telescope). -/
theorem telescope (hL : _root_.YMFlow.M2.Localisation.Stmt N ε K)
    (hTS : _root_.YMFlow.M2.ThirdStep.Stmt N ε K) (hU : _root_.YMFlow.Uniform.Stmt N ε K)
    (hC : _root_.YMFlow.Covariance.Stmt N ε K) : ThirdGauge.Telescope N ε K := by
  obtain ⟨T, CU, hT, -, hJr, hJc, hG⟩ := setupJ hU
  obtain ⟨T₁, CU₁, -, -, hgr⟩ := growth_core hL hU hC
  have hdom := domain hU hC
  intro u cdec Cdec C2 C3 D hD ε₁ hε₁
  have hε' : 0 < ε₁ / 3 := by positivity
  have hD' : 1 ≤ max (Lib.Laplace.D0Of K T₁ CU₁ D) 1 := le_max_right _ _
  obtain ⟨CLb, hLb⟩ := hL.1 u cdec Cdec C2 C3 1 le_rfl
  obtain ⟨CB, hCB⟩ := hTS.1 u cdec Cdec C2 C3 _ hD'
  obtain ⟨CO, hCO⟩ := hTS.2.1 u cdec Cdec C2 C3 _ hD' _ hε'
  obtain ⟨Cw, hCw0, hCw⟩ := hgr u cdec Cdec C2 C3 D hD (max (Lib.Laplace.D0Of K T₁ CU₁ D) 1) (le_max_left _ _)
    (max (max CB 1 + u + 3 / 2) 0) (le_max_right _ _)
  refine ⟨(Fintype.card (Fin 3 → LieIdx N) : ℝ) * (Lib.Laplace.Ch / (ε₁ / 3) * T ^ 3 *
    ((3 * Lib.Laplace.aOf K T + 1) / (ε₁ / 3)) ^ (3 * Lib.Laplace.aOf K T) * (max CO 0 * Lib.Laplace.Cbeta K ^ |-(u + 1 / 2) + ε₁ / 3| +
      max CB 1 * Lib.Laplace.Cbeta K ^ max CB 1 * Cw)),
    fun Dt m hm j hj m' hm' B hB es Xs hX Ω₀ _ P Z hZ => ?_⟩
  obtain ⟨n, hn⟩ : ∃ n, m - m' = n := ⟨_, rfl⟩
  have hmn : m' + n = m := by omega
  have hnj : n ≤ j := by omega
  have hdom' := (hdom u cdec Cdec C2 C3 D hD Dt m hm j hj m' hm' B hB Ω₀ P Z hZ).2.2
  have hgr' : ∀ k ≤ n, ∀ f, P {ω | ENNReal.ofReal (Real.log (Dt.βs (m' + k)) ^ max (Lib.Laplace.D0Of K T₁ CU₁ D) 1) <
      weightedSup (telescopeField K.params m' n B Z k ω) f (max (Lib.Laplace.D0Of K T₁ CU₁ D) 1)} ≤
      ENNReal.ofReal (Cw * Dt.βs m ^ (-max (max CB 1 + u + 3 / 2) 0)) := fun k hk f => by
    have h := hCw Dt m hm j hj m' hm' B hB Ω₀ P Z hZ k (by omega) f
    rwa [hn] at h
  rw [hn] at hZ hdom' ⊢
  subst hmn
  haveI := hZ.1
  have hβ := Dt.hyp.three_le _ hm
  have hR : ∀ ℓ ≤ Dt.M, ∀ A e, ∑' es : Fin 2 → Link ℤ, ∑' t, dirDerivSup ((Dt.R ℓ).term t) A
      (Fin.cons e es : Fin 3 → Link ℤ) ≤ ENNReal.ofReal (CLb * Dt.βs ℓ ^ CLb) := fun ℓ hℓ A e =>
    (rowG_le_termRowSum _ A e).trans (hLb Dt ℓ hℓ 2 (by norm_num) A e).2
  have hcore := tele_core Dt hm hZ hT hJr hJc hG hB es Xs hX hR fun k hk as =>
    xi_step Dt hm hj hnj hZ hT hJc B es hD' (x := -(u + 1 / 2) + ε₁ / 3)
      (fun L hL e A hA => hCO Dt L hL e A hA) (fun L hL e A hA => (hCB Dt L hL e A hA).2) hdom' hgr' hk as
  refine ⟨Filter.Eventually.of_forall fun ω => ?_, ?_, ?_⟩
  · simp_rw [slot_summand]
    exact summable_qform_colA hT hJc _ (hR m' (by omega)) es 0 Xs _
  · simp_rw [Lib.Taylor.pairing3_slot]
    show Integrable (fun ω => Lib.Taylor.qform (Dt.R m') (telescopeField K.params m' n B Z 0 ω)
      (colA K.params m' n es 0) Xs) P
    exact Integrable.of_bound ((measurable_qform (Dt.R m') (colA K.params m' n es 0) Xs).comp (measurable_X hZ B 0)).aestronglyMeasurable
      _ (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs]; exact abs_qform_colA_le hT hJc _ (hR m' (by omega)) es 0 Xs _)
  · have hW0 : 0 ≤ T ^ n := by positivity
    have hc1 : 0 ≤ max CO 0 * Lib.Laplace.Cbeta K ^ |-(u + 1 / 2) + ε₁ / 3| * Dt.βs (m' + n) ^ (-(u + 1 / 2) + ε₁ / 3) := by
      have := Lib.Laplace.one_le_Cbeta K
      have := Real.rpow_nonneg (show (0 : ℝ) ≤ Dt.βs (m' + n) by linarith) (-(u + 1 / 2) + ε₁ / 3)
      have := Real.rpow_nonneg (show (0 : ℝ) ≤ Lib.Laplace.Cbeta K by linarith) |-(u + 1 / 2) + ε₁ / 3|
      have := le_max_right CO 0
      positivity
    have hc2 : 0 ≤ max CB 1 * (Lib.Laplace.Cbeta K * Dt.βs (m' + n)) ^ max CB 1 := by
      have := Lib.Laplace.one_le_Cbeta K
      have := le_max_right CB 1
      have := Real.rpow_nonneg (show (0 : ℝ) ≤ Lib.Laplace.Cbeta K * Dt.βs (m' + n) by nlinarith) (max CB 1)
      positivity
    have hpb : 0 ≤ Cw * Dt.βs (m' + n) ^ (-max (max CB 1 + u + 3 / 2) 0) :=
      mul_nonneg hCw0 (Real.rpow_nonneg (by linarith) _)
    rw [← ENNReal.ofReal_natCast (Fintype.card _), ← ENNReal.ofReal_natCast n,
      ofReal_combine (Nat.cast_nonneg _) (Nat.cast_nonneg _) hW0 hc1 hc2 hpb] at hcore
    rw [Real.enorm_eq_ofReal_abs] at hcore
    refine ((ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hcore |>.trans ?_)
    have h := tele_arith K (CO := CO) (CB := CB) (Cw := Cw) (ε' := ε₁ / 3)
      (x := -(u + 1 / 2) + ε₁ / 3) (w := max (max CB 1 + u + 3 / 2) 0) hβ hT hε' hCw0
      (Nat.cast_nonneg (Fintype.card (Fin 3 → LieIdx N))) (Nat.cast_nonneg n)
      ((Nat.cast_le.2 hnj).trans (Lib.Laplace.halving_le_log K.three_le_b hβ hj)) hW0
      (Lib.Laplace.pow_le_of_halving hβ hj hT hnj) (by have := le_max_left (max CB 1 + u + 3 / 2) 0; linarith)
    refine h.trans (le_of_eq ?_)
    congr 2
    ring

end YMFlow.M2.Proofs.ThirdGauge
