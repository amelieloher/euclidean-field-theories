module

public import YMFlow.M1.Proofs.Data.ECore
public import YMFlow.M1.Proofs.Data.PartDW
public import YMFlow.M1.Statements.FlowBounds
public import Mathlib.Analysis.Complex.ExponentialBounds
import YMFlow.Lib.Gaussian.Gaussian05

/-!
# Statement 6.4(b), and the level data of the family of 2.17(a)
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace YMFlow.M1.Data

open YMFlow

variable {N : ℕ} {ε : ℝ}

/-- `s = α_n^{-1/2} ≤ q τ` for `α' ≤ α_n`, from `c ≤ τ α'^{1/2} exp(-(log log α')²)`. -/
theorem s_le_q_tau {c τ α' αn : ℝ} (hc : 0 < c) (hα : 3 ≤ α') (hαn : α' ≤ αn)
    (hτ : c ≤ τ * α' ^ (1 / 2 : ℝ) * Real.exp (-(Real.log (Real.log α') ^ 2))) :
    0 < τ ∧ αn ^ (-(1 / 2 : ℝ)) ≤ max 1 c⁻¹ * τ := by
  have hα0 : 0 < α' := by linarith
  have hp : 0 < α' ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hα0 _
  have hex : Real.exp (-(Real.log (Real.log α') ^ 2)) ≤ 1 :=
    Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg (Real.log (Real.log α'))])
  have hexp : 0 < Real.exp (-(Real.log (Real.log α') ^ 2)) := Real.exp_pos _
  have h1 : 0 < τ * α' ^ (1 / 2 : ℝ) := by
    by_contra h
    push Not at h
    have : τ * α' ^ (1 / 2 : ℝ) * Real.exp (-(Real.log (Real.log α') ^ 2)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg h hexp.le
    linarith
  have hτ0 : 0 < τ := by
    by_contra h
    push Not at h
    nlinarith
  have h2 : c ≤ τ * α' ^ (1 / 2 : ℝ) := hτ.trans (mul_le_of_le_one_right h1.le hex)
  refine ⟨hτ0, ?_⟩
  have h3 : αn ^ (-(1 / 2 : ℝ)) ≤ α' ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hα0 hαn (by norm_num)
  have h4 : α' ^ (-(1 / 2 : ℝ)) = (α' ^ (1 / 2 : ℝ))⁻¹ := Real.rpow_neg hα0.le _
  have h5 : (α' ^ (1 / 2 : ℝ))⁻¹ ≤ c⁻¹ * τ := by
    rw [inv_mul_eq_div, inv_le_comm₀ hp (by positivity)]
    rw [inv_div, div_le_iff₀ hτ0]
    linarith
  calc αn ^ (-(1 / 2 : ℝ)) ≤ c⁻¹ * τ := by rw [h4] at h3; exact h3.trans h5
    _ ≤ max 1 c⁻¹ * τ := mul_le_mul_of_nonneg_right (le_max_right _ _) hτ0.le

/-- The `EHyp` of a level `m` of a flow, for the field scale `s = α_n^{-1/2}` with `α_n ≥ β_m`. -/
theorem ehyp_of_family {K : Construction N ε} (F : Flow K) (m : ℕ) (hm : F.Def m) {c Cf : ℝ}
    (hc : 0 < c) {e : Finset (Link ℤ) → Field ℤ (SU N) → ℝ} (hfe : Sbar.Family F m hm c Cf e)
    (αn : ℝ) (hα : F.βs m ≤ αn) (B : ℝ) (hB : max Cf 0 * F.βs m ^ (-1 - c) ≤ B) :
    EHyp (F.side m) e (F.Ebar m hm) (αn ^ (-(1 / 2 : ℝ))) c (Real.log αn) (Real.log (F.βs m))
      (max 1 K.c⁻¹) (F.tau m hm) B := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hfe
  have h3' := (F.adm m hm).three_le
  have h3n : 3 ≤ αn := h3'.trans hα
  obtain ⟨hτ0, hs⟩ := s_le_q_tau K.c_pos h3' hα (F.adm m hm).tau_bounds.1
  obtain ⟨hs0, hs1⟩ := beta_rpow_pos_le h3n
  have hβ0 : 0 < F.βs m := by linarith
  refine ⟨fun Y => (h3 Y).2.2.1, fun Y V => ?_, fun V => ?_, h1, hs0, hs1, hc,
    Lib.Gaussian.one_le_log h3n, ?_, Real.log_le_log hβ0 hα, le_max_left _ _, hs, ?_, ?_⟩
  · exact_mod_cast (h3 Y).2.1 V
  · have hd := (h3 ∅).2.2.1
    have := hd V 1 (fun e he => absurd he (by simp))
    rw [this]
    exact (h3 ∅).2.2.2
  · have := Lib.Gaussian.one_le_log h3'
    linarith
  · exact le_trans (by positivity) hB
  · intro f l hl
    refine (h7 f l hl).trans (ENNReal.ofReal_le_ofReal ?_)
    refine le_trans ?_ hB
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hβ0.le _)

theorem rpow_comp {α α' μ c : ℝ} (hα : 0 < α) (hα' : 0 < α') (hμ : 0 < μ) (h : α ≤ μ * α')
    (hc : 0 ≤ c) : α' ^ (-1 - c) ≤ μ ^ (1 + c) * α ^ (-1 - c) := by
  have e1 : (-1 - c) = -(1 + c) := by ring
  rw [e1, Real.rpow_neg hα'.le, Real.rpow_neg hα.le]
  have h1 : α ^ (1 + c) ≤ μ ^ (1 + c) * α' ^ (1 + c) := by
    rw [← Real.mul_rpow hμ.le hα'.le]
    exact Real.rpow_le_rpow hα.le h (by linarith)
  have h2 : 0 < α' ^ (1 + c) := Real.rpow_pos_of_pos hα' _
  have h3 : 0 < α ^ (1 + c) := Real.rpow_pos_of_pos hα _
  have h4 : 0 < μ ^ (1 + c) := Real.rpow_pos_of_pos hμ _
  calc (α' ^ (1 + c))⁻¹ = μ ^ (1 + c) * (μ ^ (1 + c) * α' ^ (1 + c))⁻¹ := by field_simp
    _ ≤ μ ^ (1 + c) * (α ^ (1 + c))⁻¹ := mul_le_mul_of_nonneg_left (inv_anti₀ h3 h1) h4.le

/-- **Statement 6.4(b)**. -/
theorem partB (hS : Facts.SU.Stmt N) (hE : Facts.Calc.ExpBoundsStmt N) (K : Construction N ε)
    (hA : Data.PartA N ε K) (hSb : Sbar.Stmt N ε K) : Data.PartB N ε K := by
  obtain ⟨Cm, hC⟩ := Lib.OneStep.exists_CmProp hE 6
  obtain ⟨⟨c, Cf, hc, hfam⟩, -⟩ := hSb
  have hb : (0 : ℝ) ≤ Real.log K.b :=
    Real.log_nonneg (by exact_mod_cast (by have := K.three_le_b; omega : 1 ≤ K.b))
  have hκ0 : 0 ≤ kappa N := by unfold kappa; positivity
  have hκb : 0 ≤ kappa N * Real.log K.b := mul_nonneg hκ0 hb
  set μ : ℝ := 1 + 2 * (kappa N * Real.log K.b) / 3 with hμ_def
  have h23 : 0 ≤ 2 * (kappa N * Real.log K.b) / 3 := by positivity
  have hμ : 1 ≤ μ := by rw [hμ_def]; linarith
  refine ⟨c, hc, fun D hD => ⟨CEtot c Cm (max 1 K.c⁻¹) D * max Cf 0 * μ ^ (1 + c), ?_⟩⟩
  intro F m hm
  have hα3 := (F.adm m hm).three_le
  have hα0 : 0 < F.βs m := by linarith
  have hμ1 : 1 ≤ μ ^ (1 + c) := Real.one_le_rpow hμ (by linarith)
  set B : ℝ := max Cf 0 * μ ^ (1 + c) * F.βs m ^ (-1 - c) with hB
  have hfin : ∀ {Lt : ℕ+} {Eb : Field (Torus Lt) (SU N) → ℝ}
      {e : Finset (Link ℤ) → Field ℤ (SU N) → ℝ} {ℓ' τ : ℝ}
      (hh : EHyp Lt e Eb (F.βs m ^ (-(1 / 2 : ℝ))) c (Real.log (F.βs m)) ℓ' (max 1 K.c⁻¹) τ B),
      SmoothSlices 6 (fun A : Field (Torus Lt) (Lie N) => Eb (expField (F.βs m ^ (-(1 / 2 : ℝ)) • A))) ∧
      normD (fun A : Field (Torus Lt) (Lie N) => Eb (expField (F.βs m ^ (-(1 / 2 : ℝ)) • A))) (F.βs m) D ≤
        ENNReal.ofReal (CEtot c Cm (max 1 K.c⁻¹) D * max Cf 0 * μ ^ (1 + c) *
          Real.log (F.βs m) ^ (2 * D + 16) * F.βs m ^ (-1 - c)) := by
    intro Lt Eb e ℓ' τ hh
    refine ⟨(hh.termwise hS hC).2.1, (hh.normD_le hS hC (F.βs m) D (by linarith)).trans
      (le_of_eq ?_)⟩
    rw [hB]
    ring_nf
  obtain ⟨e, hfe⟩ := hfam F m hm
  refine ⟨?_, ?_, fun hm1 => ?_⟩
  · exact (hfin (ehyp_of_family F m hm hc hfe (F.βs m) le_rfl B (by
      rw [hB]
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (le_max_right _ _) hμ1)
        (Real.rpow_nonneg hα0.le _)))).1
  · exact (hfin (ehyp_of_family F m hm hc hfe (F.βs m) le_rfl B (by
      rw [hB]
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (le_max_right _ _) hμ1)
        (Real.rpow_nonneg hα0.le _)))).2
  · obtain ⟨e', hfe'⟩ := hfam F (m + 1) hm1
    have hα1 := hA.1 F m hm1
    have hα'3 := (F.adm (m + 1) hm1).three_le
    have hh := ehyp_of_family F (m + 1) hm1 hc hfe' (F.βs m) hα1.2.le B (by
      have h1 : F.βs m ≤ μ * F.βs (m + 1) := by
        rw [hμ_def]
        nlinarith [hα1.1]
      have := rpow_comp hα0 (by linarith) (by linarith) h1 hc.le
      rw [hB]
      exact mul_le_mul_of_nonneg_left (by
        calc F.βs (m + 1) ^ (-1 - c) ≤ μ ^ (1 + c) * F.βs m ^ (-1 - c) := this
          ) (le_max_right _ _) |>.trans (le_of_eq (by ring)))
    exact hfin hh

end YMFlow.M1.Data
