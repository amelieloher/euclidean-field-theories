module

public import Phi44Eps.Proofs.S9.LinearEquation.Cumulant
public import Phi44Eps.Proofs.S10.Calculus.Tests
import Phi44Eps.Proofs.S9.LinearEquation.Localise
import Phi44Eps.Proofs.S9.BackwardPath.Extension
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# One partial series of the forcing

Paper `paper/phi44eps.tex`, lines 3270–3272. For a family of directions and a function `g` whose derivatives of order at most two at `w` are at most `E e^{-|z-w|}`, the value `∂^{k+1}W(f^r)[v₁,…,v_k,g^r]` of one law is at most `12 E P` times
`pushWeight z = ∫ ∏|a_s(b_s)| (1+[f]_{b_1})^{40} blur(b,z) db` (`HasCumulants.series_le`).
-/

public section

open MeasureTheory Finset
open scoped ENNReal

namespace Phi44Eps.Proofs.LinearEq

open KernelNorm BackPath

variable {ε : ℝ} {N : Fin 2 → ℝ} {g : Fin 2 → ℝ≥0∞} {lam : Fin 2 → ℝ} {r K c : ℝ} {k : ℕ}

/-- `(1 + [f]_{b_1})^{40}`. -/
@[expose] noncomputable def firstAmp (f : Space → ℝ) (hk : 0 < k) (b : Fin k → Space) : ℝ≥0∞ := ENNReal.ofReal ((1 + c2Amplitude f (b ⟨0, hk⟩)) ^ 40)

private theorem measurable_firstAmp {f : Space → ℝ} (hf : IsC2Source f) (hk : 0 < k) : Measurable (firstAmp f hk) :=
  ((((continuous_c2Amplitude hf).measurable.comp (measurable_pi_apply (⟨0, hk⟩ : Fin k))).const_add 1).pow_const 40).ennreal_ofReal

/-- `∫ ∏|a_s(b_s)| (1+[f]_{b_1})^{40} blur(b,z) db`. -/
@[expose] noncomputable def pushWeight (K c γ : ℝ) (hk : 0 < k) (f : Space → ℝ) (a : Fin k → Space → ℝ) (z : Space) : ℝ≥0∞ :=
  ∫⁻ b : Fin k → Space, (∏ s, ENNReal.ofReal |a s (b s)|) * (firstAmp f hk b * blur K c γ (join b z))

theorem measurable_weights {a : Fin k → Space → ℝ} (ha : ∀ s, Measurable (a s)) : Measurable fun b : Fin k → Space => ∏ s, ENNReal.ofReal |a s (b s)| :=
  Finset.measurable_prod _ fun s _ => ((ha s).comp (measurable_pi_apply s)).norm.ennreal_ofReal

theorem measurable_pushIntegrand (K c γ : ℝ) (hk : 0 < k) {f : Space → ℝ} (hf : IsC2Source f) {a : Fin k → Space → ℝ} (ha : ∀ s, Measurable (a s)) :
    Measurable fun p : Space × (Fin k → Space) => (∏ s, ENNReal.ofReal |a s (p.2 s)|) * (firstAmp f hk p.2 * blur K c γ (join p.2 p.1)) :=
  ((measurable_weights ha).comp measurable_snd).mul (((measurable_firstAmp hf hk).comp measurable_snd).mul ((measurable_blur K c γ).comp (measurable_join.comp measurable_swap)))

theorem measurable_pushWeight (K c γ : ℝ) (hk : 0 < k) {f : Space → ℝ} (hf : IsC2Source f) {a : Fin k → Space → ℝ} (ha : ∀ s, Measurable (a s)) : Measurable (pushWeight K c γ hk f a) :=
  (measurable_pushIntegrand K c γ hk hf ha).lintegral_prod_right'

theorem pushWeight_near (K c γ : ℝ) (hk : 0 < k) (f : Space → ℝ) (a : Fin k → Space → ℝ) {z z' : Space} (h : ‖z - z'‖ ≤ 1) : pushWeight K c γ hk f a z ≤ ENNReal.ofReal (Real.exp 1) * pushWeight K c γ hk f a z' := by
  rw [pushWeight, pushWeight, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun b => ?_
  have h1 : blur K c γ (join b z) ≤ ENNReal.ofReal (Real.exp 1) * blur K c γ (join b z') := by
    rw [blur_join, blur_join, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun y => ?_
    rw [← mul_assoc]
    exact mul_le_mul_left (tail_near zero_le_one (by rwa [sub_sub_sub_cancel_right])) _
  calc _ ≤ (∏ s, ENNReal.ofReal |a s (b s)|) * (firstAmp f hk b * (ENNReal.ofReal (Real.exp 1) * blur K c γ (join b z'))) := mul_le_mul_right (mul_le_mul_right h1 _) _
    _ = _ := by ring

/-- **The value of one partial series.** -/
theorem HasCumulants.series_le (hC : HasCumulants ε N g lam r K c) (H : IsGoodLength ε N g lam r) (HJ : JetSeriesIntegral.Stmt) (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (O : Fin 2 → Space ≃ₗᵢ[ℝ] Space) (i : Fin 2)
    (hk : 2 ≤ k) (hk8 : k ≤ 8) {f : Space → ℝ} (hf : IsC2Source f) {a : Fin k → Space → ℝ} {q : Fin k → Space → Space → ℝ} (haq : IsFamily a q) {ψ : Space → ℝ} {P : ℝ} (hψ : IsLocProfile ψ P)
    {u : Space → ℝ} (hu : ContDiff ℝ 2 u) {E : ℝ} (hE : 0 ≤ E) {z : Space} (hj : ∀ w, HasJet (E * Real.exp (-‖z - w‖)) u w) :
    ENNReal.ofReal |jetSeries (lawJet ε N g lam i r) (lawSource ε N O i (scaled ε r f)) (Fin.snoc (α := fun _ => Field) (fun s => lawSource ε N O i (direction ε r a q s)) (lawSource ε N O i (scaled ε r u)))| ≤
      ENNReal.ofReal (12 * E * P) * pushWeight K c (coupling ε N g lam r ^ (k / 2)) (by omega) f a z := by
  have hP : 0 ≤ P := (hψ.jet 0).nonneg
  have he : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  let w : Space → ℝ := fun b => 3 * E * Real.exp (-‖z - b‖)
  have hw : Measurable w := (by fun_prop : Continuous w).measurable
  obtain ⟨q', hq1, hq2, hq3⟩ := exists_tests hψ hu hw fun b x hx => (hj x).mono (by
    have h1 : ‖z - b‖ ≤ ‖z - x‖ + 1 := (norm_sub_le_norm_sub_add_norm_sub z x b).trans (by linarith)
    have h2 : Real.exp (-‖z - x‖) ≤ Real.exp 1 * Real.exp (-‖z - b‖) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith)
    calc _ ≤ E * (3 * Real.exp (-‖z - b‖)) := mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_right he (Real.exp_pos _).le)) hE
      _ = _ := by simp only [w]; ring)
  let a' : Space → ℝ := fun b => 4 * w b * P
  have ha' (b : Space) : a' b = 12 * E * P * Real.exp (-(1 * ‖z - b‖)) := by
    simp only [a', w, one_mul]
    ring
  have hfam := haq.snoc ((hw.const_mul 4).mul_const P : Measurable a') hq1 hq2 ⟨12 * E * P * Real.exp ‖z‖, 1, one_pos, fun b => by
    change |a' b| ≤ _
    rw [ha', abs_of_nonneg (by positivity), mul_assoc (12 * E * P), ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
    have h1 : ‖b‖ ≤ ‖z‖ + ‖z - b‖ := by simpa using norm_sub_le z (z - b)
    linarith⟩
  have h1 := jetSeries_rotate HJ hε (H.one_le i) (O i) (Nat.le_add_left 1 k) (H.linear i (Nat.le_add_left 1 k)) (H.norm i (k + 1) (by omega) (by omega)) hf hfam
  have h2 : (Fin.snoc (α := fun _ => Field) (fun s => lawSource ε N O i (direction ε r a q s)) (lawSource ε N O i (scaled ε r u)) : Fin (k + 1) → Field) =
      fun s x => ∫ b, (Fin.snoc (α := fun _ => Space → ℝ) a a' : Fin (k + 1) → Space → ℝ) s b * unitSource ε (N i * r) ((Fin.snoc (α := fun _ => Space → Space → ℝ) q q' : Fin (k + 1) → Space → Space → ℝ) s b ∘ O i) x := by
    funext s
    rw [← lawSource_direction O i (H.pos_law i) H.pos, direction_snoc]
    refine Fin.lastCases ?_ (fun s => ?_) s
    · rw [Fin.snoc_last, Fin.snoc_last, hq3 ε r]
    · rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
  rw [h2, lawSource_scaled O i (H.pos_law i) H.pos, h1.2.2, ← Real.enorm_eq_ofReal_abs]
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  have hm : Measurable fun b : Fin (k + 1) → Space => (∏ s, ENNReal.ofReal |(Fin.snoc (α := fun _ => Space → ℝ) a a' : Fin (k + 1) → Space → ℝ) s (b s)|) *
      (cum K c (coupling ε N g lam r ^ (k / 2)) b * ENNReal.ofReal ((1 + c2Amplitude f (b 0)) ^ 40)) :=
    (measurable_weights hfam.measurable_weight).mul ((measurable_cum _ _ _).mul (measurable_firstAmp hf (Nat.succ_pos k)))
  refine (lintegral_mono fun b => ?_).trans ((lintegral_join hm).trans_le ?_)
  · rw [enorm_mul, Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs, abs_prod, ENNReal.ofReal_prod_of_nonneg fun _ _ => abs_nonneg _]
    exact mul_le_mul_right (hC.value_le H O i hk hk8 hf fun s => hfam.test s (b s)) _
  · rw [pushWeight, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun b => ?_
    have h4 (x : Space) : join b x 0 = b ⟨0, by omega⟩ := join_castSucc b x ⟨0, by omega⟩
    have h5 (x : Space) : ENNReal.ofReal |a' x| = ENNReal.ofReal (12 * E * P) * tail 1 (z - x) := by
      rw [ha', abs_of_nonneg (by positivity), ENNReal.ofReal_mul (by positivity), tail]
    have h6 (x : Space) : (∏ s, ENNReal.ofReal |(Fin.snoc (α := fun _ => Space → ℝ) a a' : Fin (k + 1) → Space → ℝ) s (join b x s)|) * (cum K c (coupling ε N g lam r ^ (k / 2)) (join b x) * ENNReal.ofReal ((1 + c2Amplitude f (join b x 0)) ^ 40)) =
        ENNReal.ofReal (12 * E * P) * ((∏ s, ENNReal.ofReal |a s (b s)|) * firstAmp f (by omega) b) * (tail 1 (z - x) * cum K c (coupling ε N g lam r ^ (k / 2)) (join b x)) := by
      rw [Fin.prod_univ_castSucc, h4]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, join_castSucc, join_last, h5, firstAmp]
      ring
    simp only [h6]
    have hne : ENNReal.ofReal (12 * E * P) * ((∏ s, ENNReal.ofReal |a s (b s)|) * firstAmp f (by omega) b) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top (ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top) (by rw [firstAmp]; exact ENNReal.ofReal_ne_top))
    rw [lintegral_const_mul' _ _ hne, ← blur_join]
    exact le_of_eq (by ring)

end Phi44Eps.Proofs.LinearEq
