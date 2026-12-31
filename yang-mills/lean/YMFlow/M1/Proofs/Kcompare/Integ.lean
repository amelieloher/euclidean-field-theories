module

public import YMFlow.M1.Proofs.Kcompare.Gap
public import YMFlow.M1.Proofs.Kcompare.Event
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import YMFlow.Lib.Misc.Misc04
import YMFlow.Lib.Misc.Misc10

/-!
# Kcompare, helper: integration over `𝒰` (Step 4)

A constant bounded on `𝒰` by `k₀ + Σ_j k_j |Z_j| + |Z'|`, with `Z_j` a.e. measurable, is bounded by
`k₀ + Σ_j k_j ‖Z_j‖_{1,𝒰} + ‖Z'‖_{1,𝒰}`. And `‖Σ |coordinate derivatives|‖_{1,𝒰}` is bounded by
SmoothEnergy's `L^D` bound (Hölder on a probability space) divided by `P(𝒰) ≥ e^{-(log α)^D}`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Kcompare

open MeasureTheory YMFlow
open scoped ENNReal

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {F : Flow K} {m : ℕ} {hm1 : F.Def (m + 1)}
  {c₁ : ℝ} {χ₀ : ℝ → ℝ} {D : ℝ} (S : EventSetting F m hm1 c₁ χ₀ D)

theorem lint_le_of_norm1U {Z : Field (Torus (F.side (m + 1))) (SU N) → ℝ} {b : ℝ}
    (h : S.norm1U Z ≤ ENNReal.ofReal b) :
    ∫⁻ V in S.𝒰, ‖Z V‖ₑ ∂(F.law (m + 1) hm1) ≤ ENNReal.ofReal b * F.law (m + 1) hm1 S.𝒰 := by
  unfold EventSetting.norm1U at h
  rwa [ENNReal.div_le_iff (Lib.Misc.law_ne_zero S) (Lib.Misc.law_ne_top S)] at h

/-- **Integration over `𝒰`.** -/
theorem const_le_integ {n : ℕ} (c k₀ b' : ℝ) (k b : Fin n → ℝ)
    (Z : Fin n → Field (Torus (F.side (m + 1))) (SU N) → ℝ)
    (Z' : Field (Torus (F.side (m + 1))) (SU N) → ℝ)
    (hk : ∀ j, 0 ≤ k j) (hb : ∀ j, 0 ≤ b j) (hk₀ : 0 ≤ k₀) (hb' : 0 ≤ b')
    (hZ : ∀ j, AEMeasurable (Z j) (F.law (m + 1) hm1))
    (hZb : ∀ j, S.norm1U (Z j) ≤ ENNReal.ofReal (b j)) (hZ'b : S.norm1U Z' ≤ ENNReal.ofReal b')
    (h : ∀ V ∈ S.𝒰, |c| ≤ k₀ + ∑ j, k j * |Z j V| + |Z' V|) :
    |c| ≤ k₀ + ∑ j, k j * b j + b' := by
  set μ := F.law (m + 1) hm1
  set P := μ S.𝒰
  have hP0 := Lib.Misc.law_ne_zero S
  have hPt := Lib.Misc.law_ne_top S
  have hpt : ∀ V ∈ S.𝒰, ENNReal.ofReal |c| ≤
      (ENNReal.ofReal k₀ + ∑ j, ENNReal.ofReal (k j) * ‖Z j V‖ₑ) + ‖Z' V‖ₑ := by
    intro V hV
    refine (ENNReal.ofReal_le_ofReal (h V hV)).trans ?_
    have hs : 0 ≤ ∑ j, k j * |Z j V| := Finset.sum_nonneg fun j _ => mul_nonneg (hk j) (abs_nonneg _)
    rw [ENNReal.ofReal_add (by positivity) (abs_nonneg _), ENNReal.ofReal_add hk₀ hs,
      ENNReal.ofReal_sum_of_nonneg fun j _ => mul_nonneg (hk j) (abs_nonneg _),
      Real.enorm_eq_ofReal_abs]
    refine le_of_eq ?_
    congr 2
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ENNReal.ofReal_mul (hk j), Real.enorm_eq_ofReal_abs]
  have hm : AEMeasurable (fun V => ENNReal.ofReal k₀ + ∑ j, ENNReal.ofReal (k j) * ‖Z j V‖ₑ)
      (μ.restrict S.𝒰) :=
    aemeasurable_const.fun_add (Finset.aemeasurable_fun_sum _ fun j _ =>
      aemeasurable_const.fun_mul ((hZ j).enorm.restrict))
  have hint : ∫⁻ V in S.𝒰, ((ENNReal.ofReal k₀ + ∑ j, ENNReal.ofReal (k j) * ‖Z j V‖ₑ) + ‖Z' V‖ₑ) ∂μ
      = ENNReal.ofReal k₀ * P + ∑ j, ENNReal.ofReal (k j) * ∫⁻ V in S.𝒰, ‖Z j V‖ₑ ∂μ +
        ∫⁻ V in S.𝒰, ‖Z' V‖ₑ ∂μ := by
    rw [lintegral_add_left' hm, lintegral_add_left' aemeasurable_const,
      lintegral_finsetSum' _ fun j _ => aemeasurable_const.fun_mul ((hZ j).enorm.restrict)]
    simp only [lintegral_const, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    congr 2
    exact Finset.sum_congr rfl fun j _ => lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  have hlhs : ∫⁻ _V in S.𝒰, ENNReal.ofReal |c| ∂μ = ENNReal.ofReal |c| * P := by
    rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
  have key : ENNReal.ofReal |c| * P ≤
      (ENNReal.ofReal k₀ + ∑ j, ENNReal.ofReal (k j) * ENNReal.ofReal (b j) + ENNReal.ofReal b') * P := by
    rw [← hlhs]
    calc ∫⁻ _V in S.𝒰, ENNReal.ofReal |c| ∂μ
        ≤ ∫⁻ V in S.𝒰, ((ENNReal.ofReal k₀ + ∑ j, ENNReal.ofReal (k j) * ‖Z j V‖ₑ) + ‖Z' V‖ₑ) ∂μ :=
          setLIntegral_mono' S.𝒰_meas hpt
      _ = _ := hint
      _ ≤ ENNReal.ofReal k₀ * P + ∑ j, ENNReal.ofReal (k j) * (ENNReal.ofReal (b j) * P) +
          ENNReal.ofReal b' * P := by
          gcongr with j
          · exact lint_le_of_norm1U S (hZb j)
          · exact lint_le_of_norm1U S hZ'b
      _ = _ := by
          rw [add_mul, add_mul, Finset.sum_mul]
          congr 2
          exact Finset.sum_congr rfl fun j _ => by rw [mul_assoc]
  have key2 := (ENNReal.mul_le_mul_iff_left hP0 hPt).1 key
  have hR : ENNReal.ofReal k₀ + ∑ j, ENNReal.ofReal (k j) * ENNReal.ofReal (b j) + ENNReal.ofReal b' =
      ENNReal.ofReal (k₀ + ∑ j, k j * b j + b') := by
    have hsb : 0 ≤ ∑ j, k j * b j := Finset.sum_nonneg fun j _ => mul_nonneg (hk j) (hb j)
    rw [ENNReal.ofReal_add (add_nonneg hk₀ hsb) hb', ENNReal.ofReal_add hk₀
      (Finset.sum_nonneg fun j _ => mul_nonneg (hk j) (hb j)),
      ENNReal.ofReal_sum_of_nonneg fun j _ => mul_nonneg (hk j) (hb j)]
    congr 2
    exact Finset.sum_congr rfl fun j _ => (ENNReal.ofReal_mul (hk j)).symm
  rw [hR] at key2
  exact (ENNReal.ofReal_le_ofReal_iff (by
    have : 0 ≤ ∑ j, k j * b j := Finset.sum_nonneg fun j _ => mul_nonneg (hk j) (hb j)
    positivity)).1 key2

/-! ## The coordinate derivatives -/

/-- A bound of the number of terms of `coordSum`. -/
def Ncnt (N : ℕ) : ℝ := ∑ i ∈ Finset.Icc 1 2, ((2 * Module.finrank ℝ (Lie N) : ℕ) : ℝ) ^ i

theorem Ncnt_nonneg (N : ℕ) : 0 ≤ Ncnt N := Finset.sum_nonneg fun _ _ => by positivity

theorem card_coord_le (e₁ e₂ : Link (Torus (F.side (m + 1)))) (i : ℕ) :
    (Fintype.card (Fin i → (Finset.univ.image ![e₁, e₂]) × LieIdx N) : ℝ) ≤
      ((2 * Module.finrank ℝ (Lie N) : ℕ) : ℝ) ^ i := by
  rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, Fintype.card_fin]
  have h : (Finset.univ.image ![e₁, e₂]).card ≤ 2 :=
    Finset.card_image_le.trans (by simp)
  push_cast
  gcongr
  exact_mod_cast h

theorem coordD_L1 {D' Cc : ℝ} (hD' : 1 ≤ D')
    (hcb : SmoothEnergy.CoordBody F (m + 1) hm1 (lieBasis N) D' Cc) (i : ℕ) (hi : i ∈ Finset.Icc 1 2)
    (es : Fin i → Link (Torus (F.side (m + 1)))) (as : Fin i → LieIdx N) :
    AEStronglyMeasurable (coordD F m hm1 i es as) (F.law (m + 1) hm1) ∧
      eLpNorm (coordD F m hm1 i es as) 1 (F.law (m + 1) hm1) ≤
        ENNReal.ofReal (max Cc 0 * Real.exp (-(Real.log (F.βs (m + 1)) ^ D'))) := by
  haveI := Lib.Misc.isProbabilityMeasure_law F (m + 1) hm1
  have hi' := Finset.mem_Icc.1 hi
  obtain ⟨h1, h2⟩ := hcb i hi'.1 (by omega) es as
  refine ⟨h1, ?_⟩
  have h3 : eLpNorm (coordD F m hm1 i es as) 1 (F.law (m + 1) hm1) ≤
      eLpNorm (coordD F m hm1 i es as) (ENNReal.ofReal D') (F.law (m + 1) hm1) :=
    eLpNorm_le_eLpNorm_of_exponent_le (by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hD') h1
  refine h3.trans (h2.trans ?_)
  unfold SmoothEnergy.bound
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)

theorem coordSum_meas {D' Cc : ℝ} (hD' : 1 ≤ D')
    (hcb : SmoothEnergy.CoordBody F (m + 1) hm1 (lieBasis N) D' Cc)
    (e₁ e₂ : Link (Torus (F.side (m + 1)))) :
    AEMeasurable (coordSum F m hm1 e₁ e₂) (F.law (m + 1) hm1) := by
  unfold coordSum
  exact Finset.aemeasurable_fun_sum _ fun i hi => Finset.aemeasurable_fun_sum _ fun t _ =>
    (coordD_L1 hD' hcb i hi _ _).1.aemeasurable.abs

theorem coordSum_lint {D' Cc : ℝ} (hD' : 1 ≤ D')
    (hcb : SmoothEnergy.CoordBody F (m + 1) hm1 (lieBasis N) D' Cc)
    (e₁ e₂ : Link (Torus (F.side (m + 1)))) :
    ∫⁻ V, ‖coordSum F m hm1 e₁ e₂ V‖ₑ ∂(F.law (m + 1) hm1) ≤ ENNReal.ofReal (Ncnt N * (max Cc 0 *
      Real.exp (-(Real.log (F.βs (m + 1)) ^ D')))) := by
  set μ := F.law (m + 1) hm1
  set bnd := max Cc 0 * Real.exp (-(Real.log (F.βs (m + 1)) ^ D'))
  have hbnd : 0 ≤ bnd := mul_nonneg (le_max_right _ _) (Real.exp_pos _).le
  have hT := fun i hi es as => coordD_L1 (F := F) (m := m) (hm1 := hm1) hD' hcb i hi es as
  calc ∫⁻ V, ‖coordSum F m hm1 e₁ e₂ V‖ₑ ∂μ
      ≤ ∫⁻ V, ∑ i ∈ Finset.Icc 1 2, ∑ t : Fin i → (Finset.univ.image ![e₁, e₂]) × LieIdx N,
            ‖coordD F m hm1 i (fun k => (t k).1.1) (fun k => (t k).2) V‖ₑ ∂μ := by
          refine lintegral_mono fun V => ?_
          unfold coordSum
          refine (enorm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
          refine (enorm_sum_le _ _).trans (Finset.sum_le_sum fun t _ => ?_)
          rw [Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs, abs_abs]
    _ = ∑ i ∈ Finset.Icc 1 2, ∑ t : Fin i → (Finset.univ.image ![e₁, e₂]) × LieIdx N,
            eLpNorm (coordD F m hm1 i (fun k => (t k).1.1) (fun k => (t k).2)) 1 μ := by
          rw [lintegral_finsetSum' _ fun i hi => Finset.aemeasurable_fun_sum _ fun t _ =>
            (hT i hi _ _).1.aemeasurable.enorm]
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [lintegral_finsetSum' _ fun t _ => (hT i hi _ _).1.aemeasurable.enorm]
          exact Finset.sum_congr rfl fun t _ => eLpNorm_one_eq_lintegral_enorm.symm
    _ ≤ ∑ i ∈ Finset.Icc 1 2, ∑ _t : Fin i → (Finset.univ.image ![e₁, e₂]) × LieIdx N,
            ENNReal.ofReal bnd :=
          Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun t _ => (hT i hi _ _).2
    _ = ENNReal.ofReal (∑ i ∈ Finset.Icc 1 2,
            (Fintype.card (Fin i → (Finset.univ.image ![e₁, e₂]) × LieIdx N) : ℝ) * bnd) := by
          rw [ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) hbnd]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
            ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (Ncnt N * bnd) := by
          refine ENNReal.ofReal_le_ofReal ?_
          unfold Ncnt
          rw [Finset.sum_mul]
          exact Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_right (card_coord_le e₁ e₂ i) hbnd

theorem coordSum_norm1U {D' Cc : ℝ} (hD' : 1 ≤ D')
    (hcb : SmoothEnergy.CoordBody F (m + 1) hm1 (lieBasis N) D' Cc)
    (e₁ e₂ : Link (Torus (F.side (m + 1)))) :
    S.norm1U (coordSum F m hm1 e₁ e₂) ≤ ENNReal.ofReal (Ncnt N * (max Cc 0 *
      Real.exp (-(Real.log (F.βs (m + 1)) ^ D'))) / Real.exp (-(Real.log (F.βs m) ^ D))) := by
  have hlint := (setLIntegral_le_lintegral S.𝒰 _).trans (coordSum_lint hD' hcb e₁ e₂)
  have hP : ENNReal.ofReal (Real.exp (-(Real.log (F.βs m) ^ D))) ≤ F.law (m + 1) hm1 S.𝒰 := by
    have h := ENNReal.ofReal_le_ofReal S.prob
    rwa [ENNReal.ofReal_toReal (Lib.Misc.law_ne_top S)] at h
  unfold EventSetting.norm1U
  exact (ENNReal.div_le_div hlint hP).trans_eq (ENNReal.ofReal_div_of_pos (Real.exp_pos _)).symm

end YMFlow.M1.Kcompare
