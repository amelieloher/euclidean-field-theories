module

public import YMFlow.M2.Proofs.ThirdGauge.Xi
public import YMFlow.Lib.Gaussian.Gaussian02
import YMFlow.Lib.Taylor.Taylor16
import YMFlow.Lib.Taylor.Taylor24

/-!
# x.thirdgauge: the telescoping sum (10:278-287)

"We use (e.third) for the levels `m, m-1, …, m'+1` one after the other." The difference of the third
derivative at the level `m` and the expectation at the level `m'` is the sum of the steps; the directions
`X_s` are expanded in the basis, so that each step is a pairing in basis directions.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace YMFlow.M2.Proofs.ThirdGauge

open YMFlow YMFlow.M2

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

theorem tele_sum (Q : ℕ → ℝ) : ∀ n : ℕ,
    ‖Q n - Q 0‖ₑ ≤ ∑ k ∈ Finset.range n, ‖Q (k + 1) - Q k‖ₑ
  | 0 => by simp
  | n + 1 => by
    rw [Finset.sum_range_succ]
    calc ‖Q (n + 1) - Q 0‖ₑ = ‖(Q (n + 1) - Q n) + (Q n - Q 0)‖ₑ := by ring_nf
      _ ≤ ‖Q (n + 1) - Q n‖ₑ + ‖Q n - Q 0‖ₑ := enorm_add_le _ _
      _ ≤ _ := by rw [add_comm]; exact add_le_add (tele_sum Q n) le_rfl

theorem telescopeField_last (p : BlockParams) (m' n : ℕ) (B : Field ℤ (Lie N)) {Ω₀ : Type}
    (Z : ℕ → Ω₀ → Field ℤ (Lie N)) (ω : Ω₀) : telescopeField p m' n B Z n ω = B := by
  unfold telescopeField
  rw [Nat.sub_self, Finset.range_zero]
  funext e
  simp only [Finset.sum_empty, Pi.add_apply, add_zero]
  exact congrFun (Lib.Taylor.idK_act B) e

theorem colA_last (p : BlockParams) (m' n : ℕ) (es : Fin 3 → Link ℤ) :
    colA p m' n es n = fun s f => Kern.idK f (es s) := by
  funext s f
  unfold colA
  rw [Nat.sub_self]
  rfl

variable {u cdec Cdec : ℝ} {C2 C3 : ℝ → ℝ → ℝ}

/-- **The telescoping**, with a bound `E` for the expectation of every step in basis directions. -/
theorem tele_core (Dt : ContractionData K u cdec Cdec C2 C3) {m' n : ℕ} (hmn : m' + n ≤ Dt.M)
    {Ω₀ : Type} [MeasurableSpace Ω₀] {P : Measure Ω₀} {Z : ℕ → Ω₀ → Field ℤ (Lie N)}
    (hZ : IsLevelFamily K.params m' n P Z) {T CU : ℝ} (hT : 1 ≤ T)
    (hJr : ∀ ℓ f, ∑' g, ENNReal.ofReal |Jseq K.params ℓ f g| ≤ ENNReal.ofReal T)
    (hJc : ∀ ℓ g, ∑' f, ENNReal.ofReal |Jseq K.params ℓ f g| ≤ ENNReal.ofReal T)
    (hG : ∀ ℓ e e', |Gseq K.params ℓ e e'| ≤ CU) {B : Field ℤ (Lie N)} {M : ℝ}
    (hB : ∀ g, ‖B g‖ ≤ M) (es : Fin 3 → Link ℤ) (Xs : Fin 3 → Lie N) (hX : ∀ s, ‖Xs s‖ ≤ 1)
    {KR : ℕ → ℝ}
    (hR : ∀ ℓ ≤ Dt.M, ∀ A e, ∑' es : Fin 2 → Link ℤ, ∑' t, dirDerivSup ((Dt.R ℓ).term t) A
      (Fin.cons e es : Fin 3 → Link ℤ) ≤ ENNReal.ofReal (KR ℓ)) {E : ℝ≥0∞}
    (hstep : ∀ k < n, ∀ as : Fin 3 → LieIdx N,
      ∫⁻ ω, ‖xiPair K.params (m' + k) (Dt.R (m' + k)) (Dt.R (m' + k + 1)) (colA K.params m' n es (k + 1))
        (telescopeField K.params m' n B Z (k + 1) ω) (Lib.Gaussian.bas as)‖ₑ ∂P ≤ E) :
    ‖(Dt.R (m' + n)).deriv B es Xs -
        ∫ ω, pairing3 (Dt.R m') (telescopeField K.params m' n B Z 0 ω)
          (slotFields K.params m' n es Xs) ∂P‖ₑ ≤
      Fintype.card (Fin 3 → LieIdx N) * (n * E) := by
  haveI := hZ.1
  set Q : (Fin 3 → Lie N) → ℕ → ℝ := fun Ys j =>
    ∫ ω, Lib.Taylor.qform (Dt.R (m' + j)) (telescopeField K.params m' n B Z j ω) (colA K.params m' n es j) Ys ∂P
  -- the steps
  have hQ : ∀ as : Fin 3 → LieIdx N, ‖Q (Lib.Gaussian.bas as) n - Q (Lib.Gaussian.bas as) 0‖ₑ ≤ n * E := by
    intro as
    refine (tele_sum (Q (Lib.Gaussian.bas as)) n).trans ?_
    calc ∑ k ∈ Finset.range n, ‖Q (Lib.Gaussian.bas as) (k + 1) - Q (Lib.Gaussian.bas as) k‖ₑ ≤ ∑ _k ∈ Finset.range n, E :=
          Finset.sum_le_sum fun k hk => by
            have hk' := Finset.mem_range.1 hk
            exact (step_diff (Dt.R (m' + k)) (Dt.R (m' + (k + 1))) hZ hT hJr hJc hG hB es (Lib.Gaussian.bas as)
              (Dt.hyp.decay (m' + k) (by omega)) (hR _ (by omega)) (hR _ (by omega)) hk').trans
              (hstep k hk' as)
      _ = n * E := by simp
  -- the expansion in the basis
  have hdec : ∀ ℓ ≤ Dt.M, HasDecayOf (Dt.R ℓ).a (Dt.βs ℓ) cdec Cdec := fun ℓ hℓ => Dt.hyp.decay ℓ hℓ
  have hexp : ∀ j ≤ n, ∀ A : Field ℤ (Lie N),
      Lib.Taylor.qform (Dt.R (m' + j)) A (colA K.params m' n es j) Xs =
        ∑ as : Fin 3 → LieIdx N, cf Xs as * Lib.Taylor.qform (Dt.R (m' + j)) A (colA K.params m' n es j) (Lib.Gaussian.bas as) := by
    intro j hj A
    refine qform_expand _ A _ Xs (fun as => summable_qform_colA hT hJc _ (hR _ (by omega)) es j _ A)
      fun fs as => Summable.of_enorm (ne_top_of_le_ne_top (ENNReal.mul_ne_top (Lib.Taylor.prod_enorm_ne_top _)
        ENNReal.ofReal_ne_top) (Lib.Taylor.tsum_enorm_dirDeriv_le _ (hdec _ (by omega)) (j' := 2) (by norm_num)
          A fs (Lib.Gaussian.bas as)))
  have hint : ∀ j ≤ n, ∀ as : Fin 3 → LieIdx N, Integrable (fun ω =>
      Lib.Taylor.qform (Dt.R (m' + j)) (telescopeField K.params m' n B Z j ω) (colA K.params m' n es j) (Lib.Gaussian.bas as)) P :=
    fun j hj as => Integrable.of_bound ((measurable_qform _ _ _).comp (measurable_X hZ B j)).aestronglyMeasurable
      _ (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs]; exact abs_qform_colA_le hT hJc _ (hR _ (by omega)) es j _ _)
  have hQexp : ∀ j ≤ n, ∫ ω, Lib.Taylor.qform (Dt.R (m' + j)) (telescopeField K.params m' n B Z j ω)
      (colA K.params m' n es j) Xs ∂P = ∑ as : Fin 3 → LieIdx N, cf Xs as * Q (Lib.Gaussian.bas as) j := by
    intro j hj
    simp only [Q]
    simp_rw [hexp j hj]
    rw [integral_finsetSum _ fun as _ => (hint j hj as).const_mul _]
    exact Finset.sum_congr rfl fun as _ => integral_const_mul _ _
  have hn : (Dt.R (m' + n)).deriv B es Xs = ∑ as : Fin 3 → LieIdx N, cf Xs as * Q (Lib.Gaussian.bas as) n := by
    rw [← hQexp n le_rfl]
    simp_rw [telescopeField_last, colA_last, qform_idK]
    rw [integral_const]
    simp
  have h0 : ∫ ω, pairing3 (Dt.R m') (telescopeField K.params m' n B Z 0 ω)
      (slotFields K.params m' n es Xs) ∂P = ∑ as : Fin 3 → LieIdx N, cf Xs as * Q (Lib.Gaussian.bas as) 0 := by
    rw [← hQexp 0 (Nat.zero_le _)]
    simp_rw [Lib.Taylor.pairing3_slot]
    rfl
  rw [hn, h0, ← Finset.sum_sub_distrib]
  refine (enorm_sum_le _ _).trans ?_
  calc ∑ as : Fin 3 → LieIdx N, ‖cf Xs as * Q (Lib.Gaussian.bas as) n - cf Xs as * Q (Lib.Gaussian.bas as) 0‖ₑ
      ≤ ∑ _as : Fin 3 → LieIdx N, n * E := Finset.sum_le_sum fun as _ => by
        rw [← mul_sub, enorm_mul]
        have h1 : ‖cf Xs as‖ₑ ≤ 1 := by
          rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (abs_cf_le hX as)
        calc ‖cf Xs as‖ₑ * ‖Q (Lib.Gaussian.bas as) n - Q (Lib.Gaussian.bas as) 0‖ₑ ≤ 1 * (n * E) := mul_le_mul' h1 (hQ as)
          _ = n * E := one_mul _
    _ = _ := by simp

end YMFlow.M2.Proofs.ThirdGauge
