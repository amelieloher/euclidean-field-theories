module

public import YMFlow.M1.Proofs.Kcompare.Gauge
import YMFlow.Lib.SUChart.SUChart07
import YMFlow.Lib.Taylor.Taylor03

/-!
# Kcompare, helper: Statement 6.4(e) for `V(B')` (Step 3(a),(b))

`iotaV P W U` is `U` on the links with `P` and `W` elsewhere; `V(B') = ι(exp(sB'))` with `P` the links
of the cube and `W = g(V)V`. `dataE_bound` is Statement 6.4(e) for `G ∘ ι`; `em_part` bounds the
second derivative of `B' ↦ E_{m+1}(V(B'))` by the bound on the terms of `E_{m+1}` (Definition
d.admissible, `E_bound`), without `S̄`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Kcompare

open YMFlow
open scoped ENNReal NNReal

variable {N : ℕ}

/-- `U` on the links with `P`, `W` on the others. -/
def iotaV {L : ℕ+} (P : Link (Torus L) → Prop) [DecidablePred P] (W U : Field (Torus L) (SU N)) :
    Field (Torus L) (SU N) := fun e => if P e then U e else W e

theorem chart_iotaV {L : ℕ+} (G : Field (Torus L) (SU N) → ℝ) (P : Link (Torus L) → Prop)
    [DecidablePred P] (W : Field (Torus L) (SU N)) (X : Finset (Link (Torus L)))
    (hX : ∀ e ∈ X, P e) (U : Field (Torus L) (SU N)) :
    chart (fun U' => G (iotaV P W U')) X U = chart G X (iotaV P W U) := by
  funext a
  simp only [chart]
  congr 1
  funext e
  by_cases hP : P e
  · simp [iotaV, expMul, hP]
  · have he : e ∉ X := fun h => hP (hX e h)
    simp [iotaV, expMul, hP, extendZero, he, Lib.SUChart.expSU_zero']

theorem image_two_mem {L : ℕ+} {P : Link (Torus L) → Prop} {e₁ e₂ : Link (Torus L)} (h1 : P e₁)
    (h2 : P e₂) : ∀ e ∈ Finset.univ.image ![e₁, e₂], P e := by
  intro e he
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 he
  fin_cases i
  · exact h1
  · exact h2

/-- **Statement 6.4(e) for `G ∘ ι`** at two links of `P`. -/
theorem dataE_bound (hE : Data.PartE N) : ∃ CE : ℝ, ∀ {L : ℕ+} (G : Field (Torus L) (SU N) → ℝ),
    IsCk ((2 : ℕ) : WithTop ℕ∞) G Finset.univ → ∀ (P : Link (Torus L) → Prop) [DecidablePred P]
    (W : Field (Torus L) (SU N)) (e₁ e₂ : Link (Torus L)), P e₁ → P e₂ → ∀ X₁ X₂ : Lie N,
    ‖X₁‖ ≤ 1 → ‖X₂‖ ≤ 1 → ∀ lam : ℝ, 0 < lam → lam ≤ 1 → ∀ B : Field (Torus L) (Lie N),
      ContDiffAt ℝ 2 (fun t : Fin 2 → ℝ => G (iotaV P W (expField (lam • (B +
        ∑ i, t i • atLink (![e₁, e₂] i) (![X₁, X₂] i)))))) 0 ∧
      |dirDeriv (fun B' => G (iotaV P W (expField (lam • B')))) B ![e₁, e₂] ![X₁, X₂]| ≤
        CE * lam ^ 2 * ∑ i ∈ Finset.Icc 1 2,
          ‖derivX G (Finset.univ.image ![e₁, e₂]) (iotaV P W (expField (lam • B))) i‖ := by
  obtain ⟨CE, h⟩ := hE
  refine ⟨CE, fun {L} G hG P _ W e₁ e₂ h1 h2 X₁ X₂ hX₁ hX₂ lam hl0 hl1 B => ?_⟩
  have hX := image_two_mem h1 h2
  have hck : IsCk ((2 : ℕ) : WithTop ℕ∞) (fun U' => G (iotaV P W U'))
      (Finset.univ.image ![e₁, e₂]) := by
    intro U
    rw [chart_iotaV G P W _ hX U]
    exact chart_contDiffAt hG _ _
  have hXs : ∀ i, ‖(![X₁, X₂] : Fin 2 → Lie N) i‖ ≤ 1 := by
    intro i; fin_cases i
    · exact hX₁
    · exact hX₂
  obtain ⟨hc, hb⟩ := h (Torus L) 2 (by norm_num) (by norm_num) (fun U' => G (iotaV P W U')) ![e₁, e₂]
    ![X₁, X₂] hck hXs lam hl0 hl1 B
  refine ⟨hc, hb.trans (le_of_eq ?_)⟩
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold derivX
  rw [chart_iotaV G P W _ hX]

/-- `a ↦ (extendZero Xs a)|_X`. -/
def trL {L : ℕ+} (Xs X : Finset (Link (Torus L))) : (Xs → Lie N) →L[ℝ] (X → Lie N) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun a e => extendZero Xs a e.1
      map_add' := fun a b => by
        funext e; by_cases h : e.1 ∈ Xs <;> simp [extendZero, h]
      map_smul' := fun c a => by
        funext e; by_cases h : e.1 ∈ Xs <;> simp [extendZero, h] }

theorem chart_dep {L : ℕ+} (f : Field (Torus L) (SU N) → ℝ) (X : Finset (Link (Torus L)))
    (hf : DependsOn f (X : Set (Link (Torus L)))) (Xs : Finset (Link (Torus L)))
    (U : Field (Torus L) (SU N)) : chart f Xs U = chart f X U ∘ trL Xs X := by
  funext a
  simp only [chart, Function.comp]
  apply hf
  intro e he
  have he' : e ∈ X := he
  simp [expMul, extendZero, he', trL]

theorem norm_trL_le {L : ℕ+} (Xs X : Finset (Link (Torus L))) : ‖trL (N := N) Xs X‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a => ?_
  rw [one_mul]
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg a)).2 fun e => ?_
  change ‖extendZero Xs a e.1‖ ≤ ‖a‖
  by_cases h : e.1 ∈ Xs
  · simp only [extendZero, h, dif_pos]; exact norm_le_pi_norm a _
  · simp only [extendZero, h, dif_neg, not_false_eq_true, norm_zero]; exact norm_nonneg _

theorem trL_eq_zero {L : ℕ+} (Xs X : Finset (Link (Torus L))) (h : ∀ e ∈ Xs, e ∉ X) :
    trL (N := N) Xs X = 0 := by
  ext a e : 2
  change extendZero Xs a e.1 = 0
  have : e.1 ∉ Xs := fun h' => h _ h' e.2
  simp [extendZero, this]

theorem derivX_dep_le {L : ℕ+} (f : Field (Torus L) (SU N) → ℝ) (X : Finset (Link (Torus L)))
    (hf : DependsOn f (X : Set (Link (Torus L)))) (Xs : Finset (Link (Torus L)))
    (U : Field (Torus L) (SU N)) (i : ℕ) (hc : ContDiffAt ℝ i (chart f X U) 0) :
    ‖derivX f Xs U i‖ ≤ ‖derivX f X U i‖ * ‖trL (N := N) Xs X‖ ^ i := by
  unfold derivX
  rw [chart_dep f X hf Xs U]
  have hc' : ContDiffAt ℝ i (chart f X U) (trL Xs X 0) := by rw [map_zero]; exact hc
  rw [Lib.Taylor.iteratedFDeriv_comp_clm_at_Taylor _ hc', map_zero]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans (le_of_eq ?_)
  simp

/-- The terms of `E` are `C⁶` in all links. -/
theorem isCk_sumE {L : ℕ+} {c C α : ℝ} {Cj : ℕ → ℝ} {H : Field (Torus L) (SU N) → ℝ}
    (d : AdmissibleData N c C Cj L α H) :
    IsCk 6 (fun U => ∑ X, d.E X U) Finset.univ := by
  intro U
  have e1 : chart (fun U => ∑ X, d.E X U) Finset.univ U =
      fun a => ∑ X, (chart (d.E X) X U ∘ trL Finset.univ X) a := by
    funext a
    simp only [chart, Function.comp]
    refine Finset.sum_congr rfl fun X _ => ?_
    exact congrFun (chart_dep (d.E X) X (d.E_dep X) Finset.univ U) a
  rw [e1]
  refine ContDiffAt.sum fun X _ => ?_
  have h : ContDiffAt ℝ 6 (chart (d.E X) X U) (trL Finset.univ X 0) := by
    rw [map_zero]; exact d.E_smooth X U
  exact h.comp 0 (trL Finset.univ X).contDiff.contDiffAt

/-- The derivatives of `E` on `Xs` from the bound on the terms (Definition d.admissible). -/
theorem derivX_sumE_le {L : ℕ+} {c C α : ℝ} {Cj : ℕ → ℝ} {H : Field (Torus L) (SU N) → ℝ}
    (d : AdmissibleData N c C Cj L α H) (hc : 0 ≤ c) (hτ : 0 < d.τ) (Xs : Finset (Link (Torus L)))
    (U : Field (Torus L) (SU N)) (i : ℕ) (hi : 1 ≤ i) (hi6 : i ≤ 6) :
    ‖derivX (fun U => ∑ X, d.E X U) Xs U i‖ ≤ Xs.card * (α ^ (-1 - c) / d.τ ^ i) := by
  have hcX : ∀ X, ContDiffAt ℝ i (chart (d.E X) X U) 0 := fun X =>
    (d.E_smooth X U).of_le (by exact_mod_cast hi6)
  -- the derivative of the sum
  have hsum : derivX (fun U => ∑ X, d.E X U) Xs U i = ∑ X, derivX (d.E X) Xs U i := by
    unfold derivX
    have e1 : chart (fun U => ∑ X, d.E X U) Xs U = fun a => ∑ X, chart (d.E X) Xs U a := rfl
    rw [e1]
    refine iteratedFDeriv_fun_sum_apply (𝕜 := ℝ) (u := Finset.univ) (x := (0 : Xs → Lie N)) ?_
    intro X _
    rw [chart_dep (d.E X) X (d.E_dep X) Xs U]
    have h : ContDiffAt ℝ i (chart (d.E X) X U) (trL Xs X 0) := by rw [map_zero]; exact hcX X
    exact h.comp 0 (trL Xs X).contDiff.contDiffAt
  rw [hsum]
  refine (norm_sum_le (Finset.univ : Finset (Finset (Link (Torus L))))
    (fun X => derivX (d.E X) Xs U i)).trans ?_
  -- each term, at most `‖D^i E_X‖` if `X` meets `Xs`
  have hterm : ∀ X, ‖derivX (d.E X) Xs U i‖ ≤
      ∑ e ∈ Xs, if e ∈ X then ‖derivX (d.E X) X U i‖ else 0 := by
    intro X
    refine (derivX_dep_le (d.E X) X (d.E_dep X) Xs U i (hcX X)).trans ?_
    by_cases hX : ∃ e ∈ Xs, e ∈ X
    · obtain ⟨e, he, heX⟩ := hX
      have h1 : ‖trL (N := N) Xs X‖ ^ i ≤ 1 :=
        pow_le_one₀ (ContinuousLinearMap.opNorm_nonneg _) (norm_trL_le Xs X)
      calc ‖derivX (d.E X) X U i‖ * ‖trL (N := N) Xs X‖ ^ i ≤ ‖derivX (d.E X) X U i‖ * 1 :=
            mul_le_mul_of_nonneg_left h1 (norm_nonneg (derivX (d.E X) X U i))
        _ = if e ∈ X then ‖derivX (d.E X) X U i‖ else 0 := by rw [if_pos heX, mul_one]
        _ ≤ _ := Finset.single_le_sum (f := fun e => if e ∈ X then ‖derivX (d.E X) X U i‖ else 0)
              (fun e _ => by split_ifs <;> positivity) he
    · push Not at hX
      have h0 : ‖trL (N := N) Xs X‖ = 0 := by rw [trL_eq_zero Xs X hX]; exact ContinuousLinearMap.opNorm_zero
      rw [h0, zero_pow (by omega), mul_zero]
      exact Finset.sum_nonneg fun e _ => by split_ifs <;> positivity
  refine (Finset.sum_le_sum fun X _ => hterm X).trans ?_
  rw [Finset.sum_comm]
  -- for one link, the bound of Definition d.admissible
  have hone : ∀ e, (∑ X, if e ∈ X then ‖derivX (d.E X) X U i‖ else 0) ≤ α ^ (-1 - c) / d.τ ^ i := by
    intro e
    have hb := d.E_bound e i hi6
    have hτi : 0 < d.τ ^ i := pow_pos hτ i
    rw [le_div_iff₀ hτi]
    have h1 : ENNReal.ofReal ((∑ X, if e ∈ X then ‖derivX (d.E X) X U i‖ else 0) * d.τ ^ i) ≤
        ENNReal.ofReal (α ^ (-1 - c)) := by
      refine le_trans ?_ hb
      rw [Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg (fun X _ => by
        split_ifs <;> positivity)]
      rw [Finset.sum_filter]
      refine Finset.sum_le_sum fun X _ => ?_
      split_ifs with hX
      · rw [ENNReal.ofReal_mul' (pow_nonneg hτ.le i), mul_comm]
        refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) ?_
        · exact le_mul_of_one_le_left (by positivity) (Real.one_le_exp (by positivity))
        · exact (le_of_eq (ofReal_norm (derivX (d.E X) X U i))).trans
            (le_iSup (fun U => (‖derivX (d.E X) X U i‖₊ : ℝ≥0∞)) U)
      · simp
    exact (ENNReal.ofReal_le_ofReal_iff (by
      have := d.three_le
      exact Real.rpow_nonneg (by linarith) _)).1 h1
  calc ∑ e ∈ Xs, ∑ X, (if e ∈ X then ‖derivX (d.E X) X U i‖ else 0)
      ≤ ∑ _e ∈ Xs, α ^ (-1 - c) / d.τ ^ i := Finset.sum_le_sum fun e _ => hone e
    _ = Xs.card * (α ^ (-1 - c) / d.τ ^ i) := by rw [Finset.sum_const, nsmul_eq_mul]

/-- The real inequality of the bound of `E_{m+1}`. -/
theorem em_real {β τ c s : ℝ} (hβ : 1 ≤ β) (hc : 0 < c) (hτ : c * β ^ (-(1 / 2 : ℝ)) ≤ τ)
    (hs : s ^ 2 ≤ β⁻¹) :
    s ^ 2 * ∑ i ∈ Finset.Icc 1 2, 2 * (β ^ (-1 - c) / τ ^ i) ≤ 2 * (1 / c + 1 / c ^ 2) * β⁻¹ := by
  have hβ0 : 0 < β := by linarith
  set q := β ^ (1 / 2 : ℝ) with hq
  have hq0 : 0 < q := Real.rpow_pos_of_pos hβ0 _
  have hqq : q * q = β := by
    rw [hq, ← Real.rpow_add hβ0]; norm_num
  have hq1 : 1 ≤ q := Real.one_le_rpow hβ (by norm_num)
  have hqβ : q ≤ β := by nlinarith
  have hqinv : β ^ (-(1 / 2 : ℝ)) = q⁻¹ := by rw [hq, Real.rpow_neg hβ0.le]
  rw [hqinv] at hτ
  have hτ0 : 0 < τ := lt_of_lt_of_le (by positivity) hτ
  have hu : 1 / τ ≤ q / c := by
    rw [div_le_div_iff₀ hτ0 hc]
    have := mul_le_mul_of_nonneg_left hτ hq0.le
    rw [mul_comm q (c * q⁻¹), mul_assoc, inv_mul_cancel₀ hq0.ne', mul_one] at this
    linarith
  have hr : β ^ (-1 - c) ≤ β⁻¹ := by
    rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le hβ (by linarith)
  have hr0 : 0 ≤ β ^ (-1 - c) := Real.rpow_nonneg hβ0.le _
  have hs0 : 0 ≤ s ^ 2 := sq_nonneg s
  have hsum : ∑ i ∈ Finset.Icc 1 2, 2 * (β ^ (-1 - c) / τ ^ i) =
      2 * (β ^ (-1 - c) * (1 / τ)) + 2 * (β ^ (-1 - c) * (1 / τ) ^ 2) := by
    rw [show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) by decide, Finset.sum_pair (by norm_num)]
    simp [div_eq_mul_inv]
  rw [hsum]
  have hu0 : 0 ≤ 1 / τ := by positivity
  have h1 : s ^ 2 * (β ^ (-1 - c) * (1 / τ)) ≤ β⁻¹ * (β⁻¹ * (q / c)) := by gcongr
  have h2 : s ^ 2 * (β ^ (-1 - c) * (1 / τ) ^ 2) ≤ β⁻¹ * (β⁻¹ * (q / c) ^ 2) := by gcongr
  have e1 : β⁻¹ * (β⁻¹ * (q / c)) ≤ 1 / c * β⁻¹ := by
    have : β⁻¹ * q ≤ 1 := by rw [inv_mul_le_iff₀ hβ0]; linarith
    calc β⁻¹ * (β⁻¹ * (q / c)) = (β⁻¹ * q) * (1 / c * β⁻¹) := by ring
      _ ≤ 1 * (1 / c * β⁻¹) := by gcongr
      _ = 1 / c * β⁻¹ := one_mul _
  have e2 : β⁻¹ * (β⁻¹ * (q / c) ^ 2) = 1 / c ^ 2 * β⁻¹ := by
    field_simp
    rw [← hqq]; ring
  calc s ^ 2 * (2 * (β ^ (-1 - c) * (1 / τ)) + 2 * (β ^ (-1 - c) * (1 / τ) ^ 2))
      = 2 * (s ^ 2 * (β ^ (-1 - c) * (1 / τ))) + 2 * (s ^ 2 * (β ^ (-1 - c) * (1 / τ) ^ 2)) := by ring
    _ ≤ 2 * (1 / c * β⁻¹) + 2 * (1 / c ^ 2 * β⁻¹) := by linarith
    _ = 2 * (1 / c + 1 / c ^ 2) * β⁻¹ := by ring

variable {ε : ℝ} {K : Construction N ε}

/-- **Step 3(b)**: the second derivative of `B' ↦ E_{m+1}(ι(exp(sB')))` is `O(β_{m+1}⁻¹)`. -/
theorem em_part (hE : Data.PartE N) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1)),
    F.βs (m + 1) ≤ F.βs m → ∀ (P : Link (Torus (F.side (m + 1))) → Prop) [DecidablePred P]
    (W : Field (Torus (F.side (m + 1))) (SU N)) (e₁ e₂ : Link (Torus (F.side (m + 1)))),
    P e₁ → P e₂ → ∀ X₁ X₂ : Lie N, ‖X₁‖ ≤ 1 → ‖X₂‖ ≤ 1 → ∀ B : Field (Torus (F.side (m + 1))) (Lie N),
      ContDiffAt ℝ 2 (fun t : Fin 2 → ℝ => F.Em (m + 1) hm1 (iotaV P W (expField (F.βs m ^ (-(1 / 2 : ℝ)) •
        (B + ∑ i, t i • atLink (![e₁, e₂] i) (![X₁, X₂] i)))))) 0 ∧
      |dirDeriv (fun B' => F.Em (m + 1) hm1 (iotaV P W (expField (F.βs m ^ (-(1 / 2 : ℝ)) • B')))) B
        ![e₁, e₂] ![X₁, X₂]| ≤ C * (F.βs (m + 1))⁻¹ := by
  obtain ⟨CE, hCE⟩ := dataE_bound hE
  refine ⟨max CE 0 * (2 * (1 / K.c + 1 / K.c ^ 2)), by have := K.c_pos; positivity,
    fun F m hm1 hβα P _ W e₁ e₂ h1 h2 X₁ X₂ hX₁ hX₂ B => ?_⟩
  set d := F.adm (m + 1) hm1
  have hG : IsCk ((2 : ℕ) : WithTop ℕ∞) (F.Em (m + 1) hm1) Finset.univ := fun U =>
    (isCk_sumE d U).of_le (by norm_num)
  have hα3 : 3 ≤ F.βs m := (F.adm m hm1.prev).three_le
  have hβ3 : 3 ≤ F.βs (m + 1) := d.three_le
  have hα0 : 0 < F.βs m := by linarith
  set lam := F.βs m ^ (-(1 / 2 : ℝ)) with hlam
  have hl0 : 0 < lam := Real.rpow_pos_of_pos hα0 _
  have hl1 : lam ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  obtain ⟨hc, hb⟩ := hCE (F.Em (m + 1) hm1) hG P W e₁ e₂ h1 h2 X₁ X₂ hX₁ hX₂ lam hl0 hl1 B
  refine ⟨hc, hb.trans ?_⟩
  -- the bound on the derivatives of `E_{m+1}`
  have hτb := d.tau_bounds.1
  have hcK := K.c_pos
  have hβ0 : 0 < F.βs (m + 1) := by linarith
  have hsq : 0 < F.βs (m + 1) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hβ0 _
  have hexp1 : Real.exp (-(Real.log (Real.log (F.βs (m + 1))) ^ 2)) ≤ 1 :=
    Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg (Real.log (Real.log (F.βs (m + 1))))])
  have hτ0 : 0 < d.τ := by
    by_contra h
    push Not at h
    have : d.τ * F.βs (m + 1) ^ (1 / 2 : ℝ) * Real.exp (-(Real.log (Real.log (F.βs (m + 1))) ^ 2)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg h hsq.le) (Real.exp_pos _).le
    linarith
  have hτ' : K.c * F.βs (m + 1) ^ (-(1 / 2 : ℝ)) ≤ d.τ := by
    have h1 : K.c ≤ d.τ * F.βs (m + 1) ^ (1 / 2 : ℝ) := by
      refine hτb.trans ?_
      have := mul_le_mul_of_nonneg_left hexp1 (mul_nonneg hτ0.le hsq.le)
      linarith
    rw [Real.rpow_neg hβ0.le, ← div_eq_mul_inv, div_le_iff₀ hsq]
    exact h1
  have hderiv : ∀ i ∈ Finset.Icc 1 2,
      ‖derivX (F.Em (m + 1) hm1) (Finset.univ.image ![e₁, e₂])
        (iotaV P W (expField (lam • B))) i‖ ≤ 2 * (F.βs (m + 1) ^ (-1 - K.c) / d.τ ^ i) := by
    intro i hi
    obtain ⟨hi1, hi2⟩ := Finset.mem_Icc.1 hi
    refine (derivX_sumE_le d hcK.le hτ0 _ _ i hi1 (by omega)).trans ?_
    have hc2 : ((Finset.univ.image ![e₁, e₂]).card : ℝ) ≤ 2 := by
      have := Finset.card_image_le (s := (Finset.univ : Finset (Fin 2))) (f := ![e₁, e₂])
      simp only [Finset.card_univ, Fintype.card_fin] at this
      exact_mod_cast this
    have h0 : 0 ≤ F.βs (m + 1) ^ (-1 - K.c) / d.τ ^ i := by
      have : 0 ≤ F.βs (m + 1) ^ (-1 - K.c) := Real.rpow_nonneg hβ0.le _
      positivity
    exact mul_le_mul_of_nonneg_right hc2 h0
  have hl2 : lam ^ 2 ≤ (F.βs (m + 1))⁻¹ := by
    have : lam ^ 2 = (F.βs m)⁻¹ := by
      rw [hlam, ← Real.rpow_natCast, ← Real.rpow_mul hα0.le,
        show (-(1 / 2 : ℝ)) * ((2 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one]
    rw [this]
    exact inv_anti₀ hβ0 hβα
  have hreal := em_real (by linarith) hcK hτ' hl2
  have hsum := Finset.sum_le_sum hderiv
  calc CE * lam ^ 2 * ∑ i ∈ Finset.Icc 1 2, ‖derivX (F.Em (m + 1) hm1)
        (Finset.univ.image ![e₁, e₂]) (iotaV P W (expField (lam • B))) i‖
      ≤ max CE 0 * lam ^ 2 * ∑ i ∈ Finset.Icc 1 2, ‖derivX (F.Em (m + 1) hm1)
        (Finset.univ.image ![e₁, e₂]) (iotaV P W (expField (lam • B))) i‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
          (Finset.sum_nonneg fun i _ => norm_nonneg (derivX (F.Em (m + 1) hm1)
            (Finset.univ.image ![e₁, e₂]) (iotaV P W (expField (lam • B))) i))
    _ ≤ max CE 0 * (lam ^ 2 * ∑ i ∈ Finset.Icc 1 2, 2 * (F.βs (m + 1) ^ (-1 - K.c) / d.τ ^ i)) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum (sq_nonneg _))
          (le_max_right _ _)
    _ ≤ max CE 0 * (2 * (1 / K.c + 1 / K.c ^ 2) * (F.βs (m + 1))⁻¹) :=
        mul_le_mul_of_nonneg_left hreal (le_max_right _ _)
    _ = max CE 0 * (2 * (1 / K.c + 1 / K.c ^ 2)) * (F.βs (m + 1))⁻¹ := by ring

end YMFlow.M1.Kcompare
