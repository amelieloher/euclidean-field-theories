module

public import YMFlow.M2.Proofs.Contraction.Step3
import YMFlow.Lib.Gaussian.Gaussian02
import YMFlow.Lib.Gaussian.Gaussian05
public import YMFlow.Lib.Graphs.Graphs04
import YMFlow.Lib.Misc.Misc05
import YMFlow.Lib.SUChart.SUChart04
import YMFlow.Lib.Taylor.Taylor04

/-!
# t.contraction, Steps 3 and 4 (10:392-410): the row norms of the first and second derivatives

The row norm of `F_m` with the weight `D`: the links of `Y_m(e)` are at most `324 L^16`, with weights at most
`(1 + L⁴)^D`, and Step 3 bounds each coefficient; the other links come from far terms only
(l.localisation, `Far`). The second and then the first derivative at `|A| ≤ L^D` follow from the
comparison with `A = 0` (`cmp`), l.thirdorder and `D𝓡_m(0) = 0`.
-/

public section

noncomputable section

open scoped ENNReal NNReal

namespace YMFlow.M2.Proofs.Contraction

open YMFlow YMFlow.M2

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

/-- Each coefficient of a form with the invariances of l.quadratic is at most its scalar kernel. -/
theorem coord_le_kern (hQF : _root_.YMFlow.M2.QuadForm.Stmt N) {F : Form N 2} (hQ : Q2 F)
    (hfin : QuadForm.formNorm4 F ≠ ⊤) (e e' : Link ℤ) :
    (coordDerivMax fun Xs => F ![e, e'] Xs) ≤ ENNReal.ofReal |QuadForm.formKern F e e'| := by
  obtain ⟨⟨C, -, hC⟩, -⟩ := hQF
  have h := (hC F hQ.1 hQ.2.2.2.2 hQ.2.1 hQ.2.2.1 hQ.2.2.2.1 hfin).1 e e'
  unfold coordDerivMax
  refine iSup_le fun as => ?_
  have e1 : (fun i => lieBasis N (as i)) = ![lieBasis N (as 0), lieBasis N (as 1)] := by
    funext i; fin_cases i <;> rfl
  rw [e1]
  beta_reduce
  rw [h, ← enorm_eq_nnnorm, Real.enorm_eq_ofReal_abs]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [abs_mul]
  refine mul_le_of_le_one_right (abs_nonneg _) ((abs_real_inner_le_norm _ _).trans ?_)
  rw [Lib.SUChart.norm_lieBasis, Lib.SUChart.norm_lieBasis, one_mul]

/-- The row norm of degree two at `A`: the links of `Y(e)` and the far terms. -/
theorem row_split {β : ℝ} (R : WeaklyLocal N β) (hβ : 3 ≤ β) (A : Field ℤ (Lie N)) (e : Link ℤ) {D : ℝ}
    (hD : 0 ≤ D) {B : ℝ≥0∞} (hB : ∀ e', (coordDerivMax fun Xs => R.deriv A ![e, e'] Xs) ≤ B) :
    wlRowNorm R 1 A e D ≤ ((Lib.Graphs.nearFin ⌊Real.log β ^ 4⌋₊ e).card : ℝ≥0∞) *
      (ENNReal.ofReal ((1 + Real.log β ^ 4) ^ D) * B) + termRowSum R (farTerms β e) 1 A e D := by
  classical
  set S := Lib.Graphs.nearFin ⌊Real.log β ^ 4⌋₊ e
  set c := ENNReal.ofReal ((1 + Real.log β ^ 4) ^ D) * B
  have hL : 0 ≤ Real.log β := by linarith [Lib.Gaussian.one_le_log hβ]
  have hS : ∑' es : Fin 1 → Link ℤ, (if es 0 ∈ S then c else 0) = (S.card : ℝ≥0∞) * c := by
    rw [← (Equiv.funUnique (Fin 1) (Link ℤ)).symm.tsum_eq]
    have : ∀ f : Link ℤ, (if (Equiv.funUnique (Fin 1) (Link ℤ)).symm f 0 ∈ S then c else 0) =
        if f ∈ S then c else 0 := fun f => rfl
    simp_rw [this]
    rw [tsum_eq_sum (s := S) fun f hf => if_neg hf, Finset.sum_congr rfl fun f hf => if_pos hf,
      Finset.sum_const, nsmul_eq_mul]
  rw [← hS]
  unfold wlRowNorm coefRowNorm termRowSum
  rw [← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun es => ?_
  by_cases hnear : es 0 ∈ nearLinks β e
  · refine le_add_right ?_
    rw [if_pos (Lib.Graphs.mem_nearFin hnear), tupleDiam_pair, cons_one]
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (by positivity) ?_ hD)) (hB _)
    have : (ldist e (es 0) : ℝ) ≤ Real.log β ^ 4 := hnear
    simpa using this
  · refine le_add_left (mul_le_mul_right ?_ _)
    refine (Lib.Taylor.coordDerivMax_deriv_le R A _).trans ?_
    rw [tsum_subtype (farTerms β e)
      (fun t => dirDerivSup (R.term t) A (Fin.cons e es : Fin (1 + 1) → Link ℤ))]
    refine ENNReal.tsum_le_tsum fun t => ?_
    by_cases ht : t ∈ farTerms β e
    · rw [Set.indicator_of_mem ht]
    · have hs : (Lib.Misc.supp t : Set (Link ℤ)) ⊆ nearLinks β e := by simpa [farTerms] using ht
      have h0 : dirDerivSup (R.term t) A (Fin.cons e es : Fin (1 + 1) → Link ℤ) = 0 :=
        Lib.Taylor.dirDerivSup_term_eq_zero R t A _ 1 (fun h => hnear (hs h))
      rw [h0]
      exact zero_le

/-- The weights and the number of the links of `Y_m(e)` cost a power of `L` only. -/
theorem near_factor {D δ : ℝ} (hD : 0 ≤ D) (hδ : 0 < δ) : ∃ Cg : ℝ, 0 ≤ Cg ∧ ∀ β : ℝ, 3 ≤ β →
    324 * (Real.log β ^ 4) ^ 4 * (1 + Real.log β ^ 4) ^ D ≤ Cg * β ^ δ := by
  obtain ⟨Cg, hCg0, hCg⟩ := Lib.Misc.log_rpow_le (by positivity : 0 ≤ 4 * D + 16) hδ
  refine ⟨324 * 2 ^ D * Cg, by positivity, fun β hβ => ?_⟩
  have hL := Lib.Gaussian.one_le_log hβ
  have hL0 : 0 < Real.log β := by linarith
  have h4 : 1 ≤ Real.log β ^ 4 := one_le_pow₀ hL
  have h1 : (1 + Real.log β ^ 4) ^ D ≤ 2 ^ D * Real.log β ^ (4 * D) := by
    rw [Real.rpow_mul hL0.le, ← Real.mul_rpow (by norm_num) (by positivity)]
    refine Real.rpow_le_rpow (by positivity) ?_ hD
    have : Real.log β ^ (4 : ℝ) = Real.log β ^ 4 := by exact_mod_cast Real.rpow_natCast (Real.log β) 4
    rw [this]; linarith
  have h2 : (Real.log β ^ 4) ^ 4 = Real.log β ^ (16 : ℝ) := by
    rw [← pow_mul]; exact_mod_cast (Real.rpow_natCast (Real.log β) 16).symm
  calc 324 * (Real.log β ^ 4) ^ 4 * (1 + Real.log β ^ 4) ^ D
      ≤ 324 * (Real.log β ^ 4) ^ 4 * (2 ^ D * Real.log β ^ (4 * D)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = 324 * 2 ^ D * Real.log β ^ (4 * D + 16) := by rw [h2, Real.rpow_add hL0]; ring
    _ ≤ 324 * 2 ^ D * (Cg * β ^ δ) := mul_le_mul_of_nonneg_left (hCg β (by linarith)) (by positivity)
    _ = _ := by ring

section Orders

variable (h3 : _root_.YMFlow.M2.ThirdOrder.Stmt N ε K)
  (hloc : _root_.YMFlow.M2.Localisation.Stmt N ε K) (hQF : _root_.YMFlow.M2.QuadForm.Stmt N)
  (hS : ScalingAll.PartII4 N K.params)
  (hKm : _root_.YMFlow.M2.KmAll.Stmt N ε K) (hPb : _root_.YMFlow.M2.Pullback.Stmt N ε K)
  (hO : _root_.YMFlow.M2.Orbit.Stmt N) (hC : _root_.YMFlow.Covariance.Stmt N ε K)
  (hU : _root_.YMFlow.Uniform.Stmt N ε K)

include h3 hloc hQF hS hKm hPb hO hC hU

/-- The row norm of `F_m` is of order `u + 1/2`, for `ε₁ ≤ 1/2`. -/
theorem row0 (u cdec Cdec : ℝ) (C2 C3 : ℝ → ℝ → ℝ) {D : ℝ} (hD : 1 ≤ D) {ε₁ : ℝ} (hε : 0 < ε₁)
    (hε2 : ε₁ ≤ 1 / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Dt : ContractionData K u cdec Cdec C2 C3), ∀ m ≤ Dt.M, ∀ e : Link ℤ,
      wlRowNorm (Dt.R m) 1 0 e D ≤ ENNReal.ofReal (C * Dt.βs m ^ (-(u + 1 / 2) + ε₁)) := by
  obtain ⟨Ck, hCk0, hCk⟩ := step3 h3 hloc hS hKm hPb hO hC hU u cdec Cdec C2 C3 (half_pos hε)
    (by linarith)
  obtain ⟨CF, hCF⟩ := hloc.2.1 u cdec Cdec C2 C3 D hD (max (u + 1 / 2) 0) (le_max_right _ _)
  obtain ⟨Cg, hCg0, hCg⟩ := near_factor (by linarith : 0 ≤ D) (half_pos hε)
  refine ⟨Cg * Ck + max CF 0, by positivity, fun Dt m hm e => ?_⟩
  have hβ3 := Dt.hyp.three_le m hm
  have hu := Dt.hyp.u_nonneg
  obtain ⟨hQ, hfin, -⟩ := hess_ok hO Dt hm
  have hfar := hCF Dt m hm 1 (by norm_num) 0 e
  rw [max_eq_left (by linarith : (0 : ℝ) ≤ u + 1 / 2)] at hfar
  set β := Dt.βs m
  have hβ0 : 0 < β := by linarith
  have hL := Lib.Gaussian.one_le_log hβ3
  have hB : ∀ e', (coordDerivMax fun Xs => (Dt.R m).deriv 0 ![e, e'] Xs) ≤
      ENNReal.ofReal (Ck * β ^ (-(u + 1 / 2) + ε₁ / 2)) := fun e' => by
    have h1 := coord_le_kern hQF hQ hfin e e'
    simp only [hessF_apply _ (Dt.hyp.decay m hm)] at h1
    exact h1.trans (ENNReal.ofReal_le_ofReal (hCk Dt m hm e e'))
  refine (row_split (Dt.R m) hβ3 0 e (by linarith) hB).trans ?_
  have hp : 0 ≤ β ^ (-(u + 1 / 2) + ε₁) := Real.rpow_nonneg hβ0.le _
  have hp2 : 0 ≤ β ^ (-(u + 1 / 2) + ε₁ / 2) := Real.rpow_nonneg hβ0.le _
  rw [add_mul, ENNReal.ofReal_add (by positivity) (by positivity)]
  refine add_le_add ?_ (hfar.trans
    (ofReal_pow_mono (by linarith) (le_max_left _ _) (le_max_right _ _) (by linarith)))
  have hw : 0 ≤ (1 + Real.log β ^ 4) ^ D := Real.rpow_nonneg (by positivity) _
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hw, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc _ ≤ 324 * (Real.log β ^ 4) ^ 4 * ((1 + Real.log β ^ 4) ^ D *
          (Ck * β ^ (-(u + 1 / 2) + ε₁ / 2))) :=
        mul_le_mul_of_nonneg_right (Lib.Graphs.card_nearFin_le (one_le_pow₀ hL) e) (by positivity)
    _ = 324 * (Real.log β ^ 4) ^ 4 * (1 + Real.log β ^ 4) ^ D *
          (Ck * β ^ (-(u + 1 / 2) + ε₁ / 2)) := by ring
    _ ≤ Cg * β ^ (ε₁ / 2) * (Ck * β ^ (-(u + 1 / 2) + ε₁ / 2)) :=
        mul_le_mul_of_nonneg_right (hCg β hβ3) (by positivity)
    _ = Cg * Ck * (β ^ (ε₁ / 2) * β ^ (-(u + 1 / 2) + ε₁ / 2)) := by ring
    _ = _ := by
        rw [← Real.rpow_add hβ0]
        congr 2
        ring

/-- The second derivative is of order `u + 1/2` at `|A| ≤ L^D`. -/
theorem order2 (u cdec Cdec : ℝ) (C2 C3 : ℝ → ℝ → ℝ) {D : ℝ} (hD : 1 ≤ D) {ε₁ : ℝ} (hε : 0 < ε₁) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Dt : ContractionData K u cdec Cdec C2 C3), ∀ m ≤ Dt.M, ∀ (e : Link ℤ)
      (A : Field ℤ (Lie N)), (∀ f, ‖A f‖ ≤ Real.log (Dt.βs m) ^ D) →
        wlRowNorm (Dt.R m) 1 A e D ≤ ENNReal.ofReal (C * Dt.βs m ^ (-(u + 1 / 2) + ε₁)) := by
  obtain ⟨C0, hC00, hC0⟩ := row0 h3 hloc hQF hS hKm hPb hO hC hU u cdec Cdec C2 C3 hD
    (lt_min hε (by norm_num : (0 : ℝ) < 1 / 2)) (min_le_right _ _)
  obtain ⟨Cc, hCc0, hCc⟩ := cmp hloc (l' := 1) (by norm_num) u cdec Cdec C2 C3 hD
    (by linarith : 0 ≤ D) hε (third_next h3 u cdec Cdec C2 C3 hD D (half_pos hε))
  refine ⟨Cc + C0, by positivity, fun Dt m hm e A hA => ?_⟩
  have hβ3 := Dt.hyp.three_le m hm
  have hp : 0 ≤ Dt.βs m ^ (-(u + 1 / 2) + ε₁) := Real.rpow_nonneg (by linarith) _
  have h := Lib.Gaussian.coefRowNorm_le_add (l' := 1) (d := fun es Xs => (Dt.R m).deriv A es Xs)
    (d1 := fun es Xs => (Dt.R m).deriv A es Xs - (Dt.R m).deriv 0 es Xs)
    (d2 := fun es Xs => (Dt.R m).deriv 0 es Xs) (a1 := 1) (a2 := 1) e D fun es as => by
      rw [one_mul, one_mul]
      refine le_trans (le_of_eq ?_) (enorm_add_le _ _)
      rw [sub_add_cancel]
  rw [one_mul, one_mul] at h
  refine h.trans ?_
  rw [add_mul, ENNReal.ofReal_add (by positivity) (by positivity)]
  refine add_le_add (hCc Dt m hm e A fun g _ => hA g) ((hC0 Dt m hm e).trans ?_)
  exact ofReal_pow_mono (by linarith) le_rfl hC00 (by linarith [min_le_left ε₁ (1 / 2 : ℝ)])

/-- The first derivative is of order `u + 1/2` at `|A| ≤ L^D`. -/
theorem order1 (u cdec Cdec : ℝ) (C2 C3 : ℝ → ℝ → ℝ) {D : ℝ} (hD : 1 ≤ D) {ε₁ : ℝ} (hε : 0 < ε₁) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Dt : ContractionData K u cdec Cdec C2 C3), ∀ m ≤ Dt.M, ∀ (e : Link ℤ)
      (A : Field ℤ (Lie N)), (∀ f, ‖A f‖ ≤ Real.log (Dt.βs m) ^ D) →
        wlRowNorm (Dt.R m) 0 A e D ≤ ENNReal.ofReal (C * Dt.βs m ^ (-(u + 1 / 2) + ε₁)) := by
  obtain ⟨Cn, -, hCn⟩ := order2 h3 hloc hQF hS hKm hPb hO hC hU u cdec Cdec C2 C3 hD (half_pos hε)
  obtain ⟨Cc, hCc0, hCc⟩ := cmp hloc (l' := 0) (by norm_num) u cdec Cdec C2 C3 hD
    (by linarith : 0 ≤ D) hε ⟨Cn, hCn⟩
  refine ⟨Cc, hCc0, fun Dt m hm e A hA => ?_⟩
  have h := hCc Dt m hm e A fun g _ => hA g
  have h0 : ∀ (es : Fin (0 + 1) → Link ℤ) (Xs : Fin (0 + 1) → Lie N), (Dt.R m).deriv 0 es Xs = 0 :=
    fun es Xs => by
      have e1 : es = ![es 0] := by funext i; fin_cases i; rfl
      have e2 : Xs = ![Xs 0] := by funext i; fin_cases i; rfl
      rw [e1, e2]
      exact Dt.hyp.first m hm _ _
  simp only [h0, sub_zero] at h
  exact h

end Orders

end YMFlow.M2.Proofs.Contraction
