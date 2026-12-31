module

public import KPZ.Statements.Window
public import KPZ.Proofs.SHF.Junction.MultiActive
public import KPZ.Proofs.SHF.Junction.MultiBochner
import KPZ.Proofs.SHF.Junction.MultiSplit
import KPZ.Proofs.SHF.Junction.MultiStep
import Mathlib.Algebra.Order.Chebyshev

/-!
# Corollary 3.5 of the SHF paper: the telescoping sum

`paper-shf/sections/03-junction.tex:236–243`. With `G_j = ∫ (A(x₀) B(x_m) ∏_i K^{I_j}_i(x)) ψ(x) dx`
(`multiG`, measurable in `ω`), which is `β 𝐌^{I_j}(ψ)` almost surely, the removal of
`[τ_{j+1}, τ_{j+1} + ς]` (the middle half of `[τ_{j+1} - ς/2, τ_{j+1} + 3ς/2]`) gives
`E[(G_j - G_{j+1})²] ≤ C M² (1 + log(2/ς))⁻¹ e^{C(τ_{k+1} - τ₀)} ‖A‖² ‖B‖²` (`multi_steps`), and
`E[(∑_{j<k} D_j)²] ≤ k² max_j E[D_j²]` (`multi_sum_sq_lintegral`).
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.SHF

/-- `G_j(ω) = ∫ (A(x₀) B(x_{k+1}) ∏_i K^{I_j}_{τ_i,τ_{i+1}}(x_i, x_{i+1})) ψ(x) dx`. -/
@[expose] public noncomputable def multiG {Ω : Type} {l : ℝ≥0∞} (η : Mollifier) (d v : ℝ)
    (ξ : NoiseSpace l → Ω → ℝ) {k : ℕ} (τ : Fin (k + 2) → ℝ) (ς : ℝ) (A B : Plane → ℝ≥0∞)
    (ψ : (Fin (k + 2) → Plane) → ℝ) (j : ℕ) (ω : Ω) : ℝ :=
  ∫ x : Fin (k + 2) → Plane, (A (x 0) * B (x (Fin.last (k + 1))) *
    ∏ i : Fin (k + 1), transitionKernel η d v ξ (multiActive τ ς j) (τ i.castSucc) (τ i.succ)
      (x i.castSucc) (x i.succ) ω).toReal * ψ x

variable {Ω : Type} [MeasurableSpace Ω] {l : ℝ≥0∞} {ξ : NoiseSpace l → Ω → ℝ} (η : Mollifier)
  {d v : ℝ}

/-- `G_j` is measurable in `ω`. -/
public theorem multi_measurable_G (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l)
    (hm : Measurable (Function.uncurry ξ)) {k : ℕ} (τ : Fin (k + 2) → ℝ) (ς : ℝ)
    {A B : Plane → ℝ≥0∞} (hA : Measurable A) (hB : Measurable B)
    {ψ : (Fin (k + 2) → Plane) → ℝ} (hψ : Measurable ψ) (j : ℕ) :
    Measurable (multiG η d v ξ τ ς A B ψ j) := by
  have hK (i : Fin (k + 1)) : Measurable fun p : Ω × (Fin (k + 2) → Plane) =>
      transitionKernel η d v ξ (multiActive τ ς j) (τ i.castSucc) (τ i.succ)
        (p.2 i.castSucc) (p.2 i.succ) p.1 := by
    have h₁ : Measurable fun x : Fin (k + 2) → Plane => x i.castSucc :=
      measurable_pi_apply i.castSucc
    have h₂ : Measurable fun x : Fin (k + 2) → Plane => x i.succ := measurable_pi_apply i.succ
    exact ((multi_measurable_transitionKernel η hd hv hl hm (multiActive_measurableSet τ ς j)
      _ _).comp (((h₁.comp measurable_snd).prodMk (h₂.comp measurable_snd)).prodMk
        measurable_fst) : _)
  have h0 : Measurable fun x : Fin (k + 2) → Plane => x 0 := measurable_pi_apply 0
  have hlast : Measurable fun x : Fin (k + 2) → Plane => x (Fin.last (k + 1)) :=
    measurable_pi_apply (Fin.last (k + 1))
  have hF : Measurable fun p : Ω × (Fin (k + 2) → Plane) =>
      (A (p.2 0) * B (p.2 (Fin.last (k + 1))) *
        ∏ i : Fin (k + 1), transitionKernel η d v ξ (multiActive τ ς j) (τ i.castSucc)
          (τ i.succ) (p.2 i.castSucc) (p.2 i.succ) p.1).toReal * ψ p.2 :=
    (((((hA.comp (h0.comp measurable_snd)).mul (hB.comp (hlast.comp measurable_snd))).mul
      (Finset.measurable_prod _ fun i _ => hK i)).ennreal_toReal).mul
        (hψ.comp measurable_snd) : _)
  exact (hF.stronglyMeasurable.integral_prod_right'
    (ν := (volume : Measure (Fin (k + 2) → Plane)))).measurable

omit [MeasurableSpace Ω] in
/-- `E[(∑_{j<k} D_j)²] ≤ k² c` when `E[D_j²] ≤ c` for every `j < k`. -/
public theorem multi_sum_sq_lintegral [MeasurableSpace Ω] {P : Measure Ω} {k : ℕ}
    (D : ℕ → Ω → ℝ) (hD : ∀ j, Measurable (D j)) {c : ℝ≥0∞}
    (hc : ∀ j < k, ∫⁻ ω, ENNReal.ofReal (D j ω ^ 2) ∂P ≤ c) :
    ∫⁻ ω, ENNReal.ofReal ((∑ j ∈ Finset.range k, D j ω) ^ 2) ∂P ≤ (k : ℝ≥0∞) ^ 2 * c := by
  have hDm (j : ℕ) : Measurable fun ω => (k : ℝ≥0∞) * ENNReal.ofReal (D j ω ^ 2) :=
    (ENNReal.measurable_ofReal.comp ((hD j).pow_const 2)).const_mul _
  calc ∫⁻ ω, ENNReal.ofReal ((∑ j ∈ Finset.range k, D j ω) ^ 2) ∂P
      ≤ ∫⁻ ω, ∑ j ∈ Finset.range k, (k : ℝ≥0∞) * ENNReal.ofReal (D j ω ^ 2) ∂P := by
        refine lintegral_mono fun ω => ?_
        have h := sq_sum_le_card_mul_sum_sq (s := Finset.range k) (f := fun j => D j ω)
        rw [Finset.card_range] at h
        calc ENNReal.ofReal ((∑ j ∈ Finset.range k, D j ω) ^ 2)
            ≤ ENNReal.ofReal (k * ∑ j ∈ Finset.range k, D j ω ^ 2) := ENNReal.ofReal_le_ofReal h
          _ = ∑ j ∈ Finset.range k, (k : ℝ≥0∞) * ENNReal.ofReal (D j ω ^ 2) := by
              rw [ENNReal.ofReal_mul (Nat.cast_nonneg k),
                ENNReal.ofReal_sum_of_nonneg (fun j _ => sq_nonneg _), Finset.mul_sum,
                ENNReal.ofReal_natCast]
    _ = ∑ j ∈ Finset.range k, (k : ℝ≥0∞) * ∫⁻ ω, ENNReal.ofReal (D j ω ^ 2) ∂P := by
        rw [lintegral_finsetSum _ fun j _ => hDm j]
        exact Finset.sum_congr rfl fun j _ =>
          lintegral_const_mul _ (ENNReal.measurable_ofReal.comp ((hD j).pow_const 2))
    _ ≤ ∑ j ∈ Finset.range k, (k : ℝ≥0∞) * c :=
        Finset.sum_le_sum fun j hj => mul_le_mul' le_rfl (hc j (Finset.mem_range.1 hj))
    _ = (k : ℝ≥0∞) ^ 2 * c := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring

/-- **The removals one at a time**: `E[(G_j - G_{j+1})²] ≤ C M² (1 + log(2/ς))⁻¹ e^{CT} ‖A‖²‖B‖²`
for `j < k`. -/
public theorem multi_steps (η : Mollifier) (V' : ℝ) (hV : 1 ≤ V') : ∃ C : ℝ, 0 < C ∧
    ∀ (d v : ℝ), Window V' d v →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace ⊤ → Ω → ℝ), IsRegularWhiteNoise ⊤ ξ P →
    ∀ (k : ℕ) (τ : Fin (k + 2) → ℝ), StrictMono τ → ∀ ς : ℝ, 0 < ς → ς ≤ 2 →
      (∀ i : Fin (k + 1), 3 * ς / 2 ≤ τ i.succ - τ i.castSucc) →
    ∀ (A B : Plane → ℝ≥0∞), Measurable A → Measurable B →
      multiEnds A B (τ (Fin.last (k + 1)) - τ 0) univ ≠ 0 →
      multiEnds A B (τ (Fin.last (k + 1)) - τ 0) univ ≠ ⊤ →
      (∫⁻ x, A x ^ 2) * (∫⁻ y, B y ^ 2) ≠ 0 → (∫⁻ x, A x ^ 2) * (∫⁻ y, B y ^ 2) ≠ ⊤ →
    ∀ (ψ : (Fin (k + 2) → Plane) → ℝ) (M : ℝ), Measurable ψ → (∀ x, |ψ x| ≤ M) →
    ∀ j < k, ∫⁻ ω, ENNReal.ofReal ((multiG η d v ξ τ ς A B ψ j ω -
        multiG η d v ξ τ ς A B ψ (j + 1) ω) ^ 2) ∂P ≤
      ENNReal.ofReal (C * M ^ 2 / (1 + Real.log (2 / ς)) *
        Real.exp (C * (τ (Fin.last (k + 1)) - τ 0))) * ((∫⁻ x, A x ^ 2) * ∫⁻ y, B y ^ 2) := by
  obtain ⟨C, hC, hstep⟩ := multi_step η V' hV
  refine ⟨C, hC, ?_⟩
  intro d v hw Ω _ P _ ξ hξ k τ hτ ς hς hς2 hgap A B hA hB hβ0 hβt hQ0 hQt ψ M hψ hM j hj
  have hj' : j + 1 < k + 2 := by omega
  set i : Fin (k + 2) := ⟨j + 1, hj'⟩ with hi
  set a := τ i - ς / 2 with ha
  set b := τ i + 3 * ς / 2 with hb
  -- the times
  have h₀ : τ 0 + 3 * ς / 2 ≤ τ i := by
    have h := hgap 0
    have h' : τ (Fin.succ (0 : Fin (k + 1))) ≤ τ i :=
      hτ.monotone (Fin.le_def.2 (by simp only [Fin.val_succ, Fin.val_zero, hi]; omega))
    simp only [Fin.castSucc_zero] at h
    linarith
  have h₁ : τ i + 3 * ς / 2 ≤ τ (Fin.last (k + 1)) := by
    have h := hgap ⟨j + 1, by omega⟩
    have hcs : Fin.castSucc (⟨j + 1, by omega⟩ : Fin (k + 1)) = i := Fin.ext rfl
    have h' : τ (Fin.succ (⟨j + 1, by omega⟩ : Fin (k + 1))) ≤ τ (Fin.last (k + 1)) :=
      hτ.monotone (Fin.le_last _)
    rw [hcs] at h
    linarith
  have hsa : τ 0 ≤ a := by rw [ha]; linarith
  have hab : a < b := by rw [ha, hb]; linarith
  have hbt : b ≤ τ (Fin.last (k + 1)) := by rw [hb]; linarith
  have hba : b - a ≤ 4 := by rw [ha, hb]; linarith
  have hst : τ 0 < τ (Fin.last (k + 1)) := by linarith
  have hmid : middleHalf a b = Icc (τ i) (τ i + ς) := by
    simp only [middleHalf, ha, hb]
    congr 1 <;> ring
  have hlog : 4 / (b - a) = 2 / ς := by
    rw [ha, hb, show τ i + 3 * ς / 2 - (τ i - ς / 2) = 2 * ς by ring]
    field_simp
    norm_num
  have hI := multiActive_measurableSet τ ς j
  have hsucc : multiActive τ ς j \ middleHalf a b = multiActive τ ς (j + 1) := by
    rw [hmid, multiActive_succ τ ς hj']
  have hΦ : Measurable fun X : Path => ψ (fun i => X (τ i)) := hψ.comp (multi_measurable_eval τ)
  have h := hstep d v hw ⊤ le_top le_top Ω P ξ hξ (multiActive τ ς j) hI
    (multiActive_isBounded τ ς j) (τ 0) (τ (Fin.last (k + 1))) hst A B hA hB hβ0 hβt hQ0 hQt
    a b hsa hab hbt hba (fun X => ψ (fun i => X (τ i))) M hΦ (fun X => hM _)
  rw [hsucc, hlog] at h
  refine le_of_eq_of_le (lintegral_congr_ae ?_) h
  filter_upwards [multi_bochner η hξ.toIsWhiteNoise hw.d_pos hw.v_pos.le le_top hI τ hτ hA hB
      hβ0 hβt hψ hM,
    multi_bochner η hξ.toIsWhiteNoise hw.d_pos hw.v_pos.le le_top
      (multiActive_measurableSet τ ς (j + 1)) τ hτ hA hB hβ0 hβt hψ hM] with ω h₁ h₂
  simp only [multiG, h₁, h₂]

end KPZ.SHF
