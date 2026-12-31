module

public import KPZ.Statements.SHF.JunctionMulti
import KPZ.Proofs.SHF.Junction.MultiEnds
import KPZ.Proofs.SHF.Junction.MultiIdent
import KPZ.Proofs.SHF.Junction.MultiTelescope
import KPZ.Proofs.SHF.Junction.MultiBochner
import KPZ.Proofs.SHF.Junction.MultiActive
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Normalization

/-!
# Corollary 3.5 of the SHF paper on the plane

Proof of `KPZ.SHF.Multi.partPlane.Stmt` (`paper-shf/sections/03-junction.tex`, Corollary 3.5,
(e.multi)), following the paper (03:226–243). Write `m = k + 1`, `f = s_f |f|`, `g = s_g |g|`
(after changing `f`, `g` on null sets to make them measurable), `A = |f|`, `B = |g|` and
`ψ' = s_f(x₀) ψ s_g(x_m)`. If `f = 0` or `g = 0` almost everywhere both sides vanish. Otherwise
the law of ends `β⁻¹ A(x) p_T(y-x) B(y)` has `0 < β < ∞`, and almost surely
`𝒵(Φ) = β 𝐌^{I_0}(ψ') = G_0` and `𝒵^ς(Φ) = β 𝐌^{I_k}(ψ') = G_k` (`multi_Z_eq`, `multi_Zς_eq`,
`multi_bochner`), where `I_j` is `[τ₀, τ_m]` without `[τ_i, τ_i + ς]`, `1 ≤ i ≤ j`. The
difference telescopes, `𝒵(Φ) - 𝒵^ς(Φ) = ∑_{j<k} (G_j - G_{j+1})`, each removal is bounded by
Proposition 3.4 and the third moment (`multi_steps`), and `(∑_{j<k} D_j)² ≤ k ∑_{j<k} D_j²`.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.SHF

/-- The final constant: `k² C_s M² L⁻¹ e^{C_s T} F G ≤ (C k e^{CT})² L⁻¹ F G M²` with
`C = max C_s 1`. -/
private theorem multi_final_const {Cs k M L T F G : ℝ} (hL : 0 < L) (hT : 0 ≤ T)
    (hF : 0 ≤ F) (hG : 0 ≤ G) :
    k ^ 2 * (Cs * M ^ 2 / L * Real.exp (Cs * T) * (F * G)) ≤
      (max Cs 1 * k * Real.exp (max Cs 1 * T)) ^ 2 / L * F * G * M ^ 2 := by
  have hC1 : (1 : ℝ) ≤ max Cs 1 := le_max_right _ _
  have hCs : Cs ≤ max Cs 1 ^ 2 :=
    (le_max_left _ _).trans (by nlinarith)
  have he : Real.exp (Cs * T) ≤ Real.exp (max Cs 1 * T) ^ 2 := by
    rw [sq, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h1 : Cs * T ≤ max Cs 1 * T := mul_le_mul_of_nonneg_right (le_max_left _ _) hT
    have h2 : 0 ≤ max Cs 1 * T := mul_nonneg (zero_le_one.trans hC1) hT
    linarith
  have hX : 0 ≤ k ^ 2 * M ^ 2 * F * G / L :=
    div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg k) (sq_nonneg M)) hF) hG) hL.le
  have hCe : Cs * Real.exp (Cs * T) ≤ max Cs 1 ^ 2 * Real.exp (max Cs 1 * T) ^ 2 := by
    rcases le_or_gt Cs 0 with h | h
    · exact (mul_nonpos_of_nonpos_of_nonneg h (Real.exp_pos _).le).trans
        (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    · exact mul_le_mul hCs he (Real.exp_pos _).le (sq_nonneg _)
  calc k ^ 2 * (Cs * M ^ 2 / L * Real.exp (Cs * T) * (F * G))
      = Cs * Real.exp (Cs * T) * (k ^ 2 * M ^ 2 * F * G / L) := by ring
    _ ≤ max Cs 1 ^ 2 * Real.exp (max Cs 1 * T) ^ 2 * (k ^ 2 * M ^ 2 * F * G / L) :=
        mul_le_mul_of_nonneg_right hCe hX
    _ = _ := by ring

/-- Corollary 3.5 on the plane for measurable `f`, `g`, with `m = k + 1`. -/
private theorem multi_core (η : Mollifier) (V' : ℝ) (hV : 1 ≤ V') : ∃ C : ℝ, 0 < C ∧
    ∀ (d v : ℝ), Window V' d v →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace ⊤ → Ω → ℝ), IsRegularWhiteNoise ⊤ ξ P →
    ∀ (k : ℕ) (τ : Fin (k + 2) → ℝ), StrictMono τ → ∀ ς : ℝ, 0 < ς → ς ≤ 2 →
      (∀ i : Fin (k + 1), 3 * ς / 2 ≤ τ i.succ - τ i.castSucc) →
    ∀ (f g : Plane → ℝ) (ψ : (Fin (k + 2) → Plane) → ℝ) (M : ℝ),
      MemLp f 2 → MemLp g 2 → Measurable f → Measurable g → Measurable ψ →
      (∀ x, |ψ x| ≤ M) →
      (∫⁻ ω, ENNReal.ofReal (((∫ x : Fin (k + 2) → Plane,
          (∏ i : Fin (k + 1), (transitionKernel η d v ξ (Icc (τ i.castSucc) (τ i.succ))
              (τ i.castSucc) (τ i.succ) (x i.castSucc) (x i.succ) ω).toReal) *
            (f (x 0) * ψ x * g (x (Fin.last (k + 1))))) -
        ∫ x : Fin (k + 2) → Plane,
          (∏ i : Fin (k + 1), if i.val = 0 then
              (transitionKernel η d v ξ (Icc (τ i.castSucc) (τ i.succ)) (τ i.castSucc)
                (τ i.succ) (x i.castSucc) (x i.succ) ω).toReal
            else ∫ x' : Plane, heatKernel ς (x' - x i.castSucc) *
              (transitionKernel η d v ξ (Icc (τ i.castSucc + ς) (τ i.succ))
                  (τ i.castSucc + ς) (τ i.succ) x' (x i.succ) ω).toReal) *
            (f (x 0) * ψ x * g (x (Fin.last (k + 1))))) ^ 2) ∂P) ≤
        ENNReal.ofReal ((C * k * Real.exp (C * (τ (Fin.last (k + 1)) - τ 0))) ^ 2 /
          (1 + Real.log (2 / ς)) * (∫ x, f x ^ 2) * (∫ x, g x ^ 2) * M ^ 2) := by
  obtain ⟨Cs, hCs, hsteps⟩ := multi_steps η V' hV
  refine ⟨max Cs 1, lt_max_of_lt_right one_pos, ?_⟩
  intro d v hw Ω _ P _ ξ hξ k τ hτ ς hς hς2 hgap f g ψ M hf hg hfm hgm hψ hM
  have hT : 0 < τ (Fin.last (k + 1)) - τ 0 := sub_pos.2 (hτ (Fin.last_pos))
  have hL : 0 < 1 + Real.log (2 / ς) := by
    have : 1 ≤ 2 / ς := (one_le_div hς).2 hς2
    linarith [Real.log_nonneg this]
  set A : Plane → ℝ≥0∞ := fun y => ENNReal.ofReal |f y| with hAdef
  set B : Plane → ℝ≥0∞ := fun y => ENNReal.ofReal |g y| with hBdef
  have hA : Measurable A := ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp hfm)
  have hB : Measurable B := ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp hgm)
  have hA2 : ∫⁻ x, A x ^ 2 = ENNReal.ofReal (∫ x, f x ^ 2) := multi_lintegral_sq hf
  have hB2 : ∫⁻ y, B y ^ 2 = ENNReal.ofReal (∫ x, g x ^ 2) := multi_lintegral_sq hg
  have hF0 : 0 ≤ ∫ x, f x ^ 2 := integral_nonneg fun x => sq_nonneg _
  have hG0 : 0 ≤ ∫ x, g x ^ 2 := integral_nonneg fun x => sq_nonneg _
  -- the degenerate case
  by_cases hdeg : (∫⁻ x, A x ^ 2) = 0 ∨ (∫⁻ y, B y ^ 2) = 0
  · have hzero {F : Plane → ℝ} (hFm : Measurable F)
        (h : ∫⁻ x, ENNReal.ofReal |F x| ^ 2 = 0) : F =ᵐ[volume] 0 := by
      have hFm' : Measurable fun x => ENNReal.ofReal |F x| ^ 2 :=
        (ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp hFm)).pow_const 2
      rw [lintegral_eq_zero_iff hFm'] at h
      filter_upwards [h] with x hx
      have hx' : ENNReal.ofReal |F x| ^ 2 = 0 := hx
      rw [pow_eq_zero_iff two_ne_zero, ENNReal.ofReal_eq_zero, abs_nonpos_iff] at hx'
      exact hx'
    have hvan : ∀ (F : (Fin (k + 2) → Plane) → ℝ),
        ∫ x : Fin (k + 2) → Plane, F x * (f (x 0) * ψ x * g (x (Fin.last (k + 1)))) = 0 := by
      intro F
      rcases hdeg with h | h
      · rw [multi_integral_congr_ends F ψ (hzero hfm h) (EventuallyEq.refl _ g)]
        simp only [Pi.zero_apply, zero_mul, mul_zero, integral_zero]
      · rw [multi_integral_congr_ends F ψ (EventuallyEq.refl _ f) (hzero hgm h)]
        simp only [Pi.zero_apply, mul_zero, integral_zero]
    simp only [hvan, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      ENNReal.ofReal_zero, lintegral_zero, zero_le]
  rw [not_or] at hdeg
  obtain ⟨hA0, hB0⟩ := hdeg
  have hβ0 := multiEnds_univ_ne_zero hA hB hT hA0 hB0
  have hβt : multiEnds A B (τ (Fin.last (k + 1)) - τ 0) univ ≠ ⊤ :=
    ((multiEnds_univ_le hA hB hT).trans_lt (ENNReal.add_lt_top.2
      ⟨by rw [hA2]; exact ENNReal.ofReal_lt_top, by rw [hB2]; exact ENNReal.ofReal_lt_top⟩)).ne
  have hQ0 : (∫⁻ x, A x ^ 2) * (∫⁻ y, B y ^ 2) ≠ 0 := mul_ne_zero hA0 hB0
  have hQt : (∫⁻ x, A x ^ 2) * (∫⁻ y, B y ^ 2) ≠ ⊤ := by
    rw [hA2, hB2]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hgap' (i : Fin (k + 1)) : τ i.castSucc + ς < τ i.succ := by
    have := hgap i
    linarith
  -- the signs go into `ψ`
  set sf : Plane → ℝ := fun y => if 0 ≤ f y then 1 else -1 with hsf
  set sg : Plane → ℝ := fun y => if 0 ≤ g y then 1 else -1 with hsg
  set ψ' : (Fin (k + 2) → Plane) → ℝ := fun x => sf (x 0) * ψ x * sg (x (Fin.last (k + 1)))
    with hψ'def
  have hsfm : Measurable sf :=
    Measurable.ite (measurableSet_le measurable_const hfm) measurable_const measurable_const
  have hsgm : Measurable sg :=
    Measurable.ite (measurableSet_le measurable_const hgm) measurable_const measurable_const
  have h0 : Measurable fun x : Fin (k + 2) → Plane => x 0 := measurable_pi_apply 0
  have hlast : Measurable fun x : Fin (k + 2) → Plane => x (Fin.last (k + 1)) :=
    measurable_pi_apply (Fin.last (k + 1))
  have hψ' : Measurable ψ' := (((hsfm.comp h0).mul hψ).mul (hsgm.comp hlast) : _)
  have hM' (x : Fin (k + 2) → Plane) : |ψ' x| ≤ M := by
    simp only [hψ'def, abs_mul]
    calc |sf (x 0)| * |ψ x| * |sg (x (Fin.last (k + 1)))| ≤ 1 * M * 1 :=
          mul_le_mul (mul_le_mul (multi_abs_sign_le _) (hM x) (abs_nonneg _) zero_le_one)
            (multi_abs_sign_le _) (abs_nonneg _) (mul_nonneg zero_le_one
              ((abs_nonneg _).trans (hM x)))
      _ = M := by ring
  have hφ (x : Fin (k + 2) → Plane) : f (x 0) * ψ x * g (x (Fin.last (k + 1))) =
      (A (x 0) * B (x (Fin.last (k + 1)))).toReal * ψ' x := by
    calc f (x 0) * ψ x * g (x (Fin.last (k + 1)))
        = (sf (x 0) * |f (x 0)|) * ψ x *
            (sg (x (Fin.last (k + 1))) * |g (x (Fin.last (k + 1)))|) := by
          simp only [hsf, hsg, ← multi_sign_mul_abs]
      _ = _ := by
          simp only [hAdef, hBdef, hψ'def, ENNReal.toReal_mul,
            ENNReal.toReal_ofReal (abs_nonneg _)]
          ring
  -- `𝒵(Φ) = G_0` and `𝒵^ς(Φ) = G_k`
  have hm := hξ.toIsWhiteNoise
  have hZ := multi_Z_eq η (P := P) hm hw.d_pos hw.v_pos.le le_top τ hτ ς hA hB hβ0 hβt
    hψ' hM' (φ := fun x => f (x 0) * ψ x * g (x (Fin.last (k + 1)))) hφ
  have hZς := multi_Zς_eq η (P := P) hm hw.d_pos hw.v_pos.le le_top τ hτ hς hgap' hA hB hβ0
    hβt hψ' hM' (φ := fun x => f (x 0) * ψ x * g (x (Fin.last (k + 1)))) hφ
  have hGz := multi_bochner η (P := P) hm hw.d_pos hw.v_pos.le le_top
    (multiActive_measurableSet τ ς 0) τ hτ hA hB hβ0 hβt hψ' hM'
  have hGk := multi_bochner η (P := P) hm hw.d_pos hw.v_pos.le le_top
    (multiActive_measurableSet τ ς k) τ hτ hA hB hβ0 hβt hψ' hM'
  set D : ℕ → Ω → ℝ := fun j ω =>
    multiG η d v ξ τ ς A B ψ' j ω - multiG η d v ξ τ ς A B ψ' (j + 1) ω with hD
  have hDm (j : ℕ) : Measurable (D j) :=
    (multi_measurable_G η hw.d_pos hw.v_pos.le ENNReal.zero_lt_top hξ.measurable_uncurry τ ς
      hA hB hψ' j).sub (multi_measurable_G η hw.d_pos hw.v_pos.le ENNReal.zero_lt_top
        hξ.measurable_uncurry τ ς hA hB hψ' (j + 1))
  have htel := multi_sum_sq_lintegral (P := P) D hDm
    (hsteps d v hw Ω P ξ hξ k τ hτ ς hς hς2 hgap A B hA hB hβ0 hβt hQ0 hQt ψ' M hψ' hM')
  have hc₁ : 0 ≤ Cs * M ^ 2 / (1 + Real.log (2 / ς)) *
      Real.exp (Cs * (τ (Fin.last (k + 1)) - τ 0)) :=
    mul_nonneg (div_nonneg (mul_nonneg hCs.le (sq_nonneg M)) hL.le) (Real.exp_pos _).le
  rw [hA2, hB2, ← ENNReal.ofReal_mul hF0, ← ENNReal.ofReal_mul hc₁, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_pow (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (sq_nonneg _)] at htel
  refine le_of_eq_of_le (lintegral_congr_ae ?_) (htel.trans (ENNReal.ofReal_le_ofReal
    (multi_final_const hL hT.le hF0 hG0)))
  filter_upwards [hZ, hZς, hGz, hGk] with ω h₁ h₂ h₃ h₄
  rw [h₁, h₂, Finset.sum_range_sub' (fun j => multiG η d v ξ τ ς A B ψ' j ω)]
  simp only [multiG, h₃, h₄]

/-- **Corollary 3.5 (`c.multi`)** of the SHF paper, on the plane. -/
public theorem multi_partPlane : Multi.partPlane.Stmt := by
  intro η V' hV
  obtain ⟨C, hC, hcore⟩ := multi_core η V' hV
  refine ⟨C, hC, ?_⟩
  intro d v hw Ω _ P _ ξ hξ m hm τ Δ₀ ς hΔ hgaps hς hςΔ hς2 f g ψ M hf hg hψ hM Z Zς
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have hτ : StrictMono τ := Fin.strictMono_iff_lt_succ.2 fun i => by
    have := hgaps i
    linarith
  have hgap (i : Fin (k + 1)) : 3 * ς / 2 ≤ τ i.succ - τ i.castSucc := by
    have := hgaps i
    linarith
  set f' := hf.aestronglyMeasurable.mk f with hf'
  set g' := hg.aestronglyMeasurable.mk g with hg'
  have hff' : f =ᵐ[volume] f' := hf.aestronglyMeasurable.ae_eq_mk
  have hgg' : g =ᵐ[volume] g' := hg.aestronglyMeasurable.ae_eq_mk
  have h := hcore d v hw Ω P ξ hξ k τ hτ ς hς hς2 hgap f' g' ψ M (hf.ae_eq hff') (hg.ae_eq hgg')
    hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
    hg.aestronglyMeasurable.stronglyMeasurable_mk.measurable hψ hM
  have hk : ((k + 1 : ℕ) : ℝ) - 1 = k := by push_cast; ring
  have hf2 : ∫ x, f x ^ 2 = ∫ x, f' x ^ 2 :=
    integral_congr_ae (hff'.mono fun x hx => congrArg (· ^ 2) hx)
  have hg2 : ∫ x, g x ^ 2 = ∫ x, g' x ^ 2 :=
    integral_congr_ae (hgg'.mono fun x hx => congrArg (· ^ 2) hx)
  rw [hk, hf2, hg2]
  refine le_of_eq_of_le (lintegral_congr fun ω => ?_) h
  simp only [Z, Zς]
  rw [multi_integral_congr_ends _ ψ hff' hgg', multi_integral_congr_ends _ ψ hff' hgg']

end KPZ.SHF
