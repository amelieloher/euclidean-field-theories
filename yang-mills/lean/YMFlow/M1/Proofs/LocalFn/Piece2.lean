module

public import YMFlow.M1.Proofs.LocalFn.Telescope
public import YMFlow.M1.Proofs.LocalFn.Top
public import YMFlow.M1.Proofs.LocalFn.Const
import YMFlow.Lib.Misc.Misc10
import YMFlow.Lib.OneStep.OneStep01
import YMFlow.Lib.Poly.Poly01

/-!
# LocalFn, helper: Steps 2 and 3 of the note for a fixed level `M` and a fixed number `I` of steps
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.LocalFn

open YMFlow MeasureTheory
open scoped ENNReal NNReal

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

theorem sc_norm_one {Q : Poly N 4} {ν cn : ℝ} (hcn : 0 < cn) (h : Q.wnorm ν ≤ ENNReal.ofReal cn) :
    (polySc cn⁻¹ Q).wnorm ν ≤ 1 := by
  refine (sc_wnorm_le _ (inv_pos.2 hcn).le Q ν).trans ?_
  calc ENNReal.ofReal cn⁻¹ * Q.wnorm ν ≤ ENNReal.ofReal cn⁻¹ * ENNReal.ofReal cn := by gcongr
    _ = 1 := by rw [← ENNReal.ofReal_mul (inv_pos.2 hcn).le, inv_mul_cancel₀ hcn.ne']; simp

theorem piece2 (F : Flow K) (β c₁ : ℝ) (X₀ : Lie N) (M I : ℕ)
    (hdef : ∀ m ≤ M + I + 1, F.Def m) {ν' Cm c'' C₀ CB : ℝ} {Cp : ℝ → ℝ} (hν' : 0 < ν') (hc'' : 0 < c'')
    (hCB : 0 < CB) (hb0 : 0 < F.βs M) (P : Poly N 4) (hP1 : P.wnorm 1 ≤ 1) (hPv : P.VanishesOnGrad)
    (hMS : ∀ (m' i : ℕ) (P : Poly N 4), P.wnorm 1 ≤ 1 → P.VanishesOnGrad →
      ∃ Q : Poly N 4, Q.VanishesOnGrad ∧
        (∀ B : Field ℤ (Lie N), GrowsPoly B → Jexp K.params m' i P B = Q.eval B) ∧
        |Q.const| ≤ Cm ∧ Q.wnormNC ν' ≤ ENNReal.ofReal (Cm * Real.exp (-(c'' * i))) ∧
        ∀ (i' : ℕ) (B : Field ℤ (Lie N)), GrowsPoly B →
          Jexp K.params (m' + i) i' Q B = Jexp K.params m' (i + i') P B)
    (hBM : ∀ m', M ≤ m' → m' ≤ M + I → ∀ hm : F.Def m',
      Measurable (Bfield (F.βs m') c₁ X₀ (Backstep.radiusY F β) :
        Field (Torus (F.side m')) (SU N) → Field ℤ (Lie N)) ∧
      (∀ (U : Field (Torus (F.side m')) (SU N)) (e : Link ℤ),
        ‖Bfield (F.βs m') c₁ X₀ (Backstep.radiusY F β) U e‖ ≤ C₀ * Real.sqrt (F.βs m')) ∧
      ∫⁻ U, (1 + supNormE (Bfield (F.βs m') c₁ X₀ (Backstep.radiusY F β) U)) ^ (4 : ℝ) ∂(F.law m' hm) ≤
        ENNReal.ofReal (Cp 4 * Real.log (F.βs M) ^ (9 * (4 : ℝ))))
    (hBS : ∀ m', M ≤ m' → m' < M + I → ∀ (hm1 : F.Def (m' + 1)) (P : Poly N 4), P.wnorm ν' ≤ 1 →
      P.VanishesOnGrad → Backstep.lhs F β c₁ X₀ m' hm1 P ≤
        ENNReal.ofReal (CB * F.βs M ^ (-(1 / 2 : ℝ) + 2 * (1 / 24 : ℝ)))) :
    ∃ qc : ℝ, qc = gaussPolyExp P 0 (covMulti K.params M I) ∧
      |(∫ U, P.eval (Bfield (F.βs M) c₁ X₀ (Backstep.radiusY F β) U) ∂(F.law M (hdef M (by omega)))) - qc| ≤
        I * ((2 * |Cm| + 1) * (CB * F.βs M ^ (-(1 / 2 : ℝ) + 2 * (1 / 24 : ℝ)))) +
          |Cm| * Real.exp (-(c'' * I)) * (Cp 4 * Real.log (F.βs M) ^ 36) := by
  choose Q hQv hQJ hQc hQn hQt using fun i => hMS M i P hP1 hPv
  set cn : ℝ := 2 * |Cm| + 1 with hcn_def
  have hcn : 0 < cn := by positivity
  have hQw : ∀ n, (Q n).wnorm ν' ≤ ENNReal.ofReal cn := fun n =>
    (wnorm_le_of_const (Q n) hc''.le (hQc n) (hQn n)).trans
      (ENNReal.ofReal_le_ofReal (by rw [hcn_def]; linarith))
  have hE0 : 0 ≤ CB * F.βs M ^ (-(1 / 2 : ℝ) + 2 * (1 / 24 : ℝ)) :=
    mul_nonneg hCB.le (Real.rpow_nonneg hb0.le _)
  have hJ : ∀ n < I, ∀ B : Field ℤ (Lie N), GrowsPoly B →
      Jexp K.params (M + n) 1 (Q n) B = (Q (n + 1)).eval B := fun n _ B hB => by
    rw [hQt n 1 B hB, ← hQJ (n + 1) B hB]
  have hbd := fun n (hn : n ≤ I) => (hBM (M + n) (by omega) (by omega) (hdef (M + n) (by omega))).2.1
  have hch := chain_bound F β c₁ X₀ M I hdef Q hν'.le hcn hE0 (fun n _ => hQw n) hJ
    (fun n hn => (hBM (M + n) (by omega) (by omega) (hdef (M + n) (by omega))).1) hbd
    (fun n hn => hBS (M + n) (by omega) (by omega) _ _ (sc_norm_one hcn (hQw n))
      (sc_vanishes _ (hQv n)))
  have hQ0 : (Q I).wnorm 0 ≠ ⊤ := wnorm_zero_ne_top (Q I) hν'.le (hQw I)
  haveI := Lib.Misc.isProbabilityMeasure_law F (M + I) (hdef (M + I) (by omega))
  obtain ⟨hS, htop⟩ := top_bound (F.law (M + I) (hdef (M + I) (by omega))) hQ0
    (hBM (M + I) (by omega) le_rfl (hdef (M + I) (by omega))).1 (hbd I le_rfl)
    (S := Cp 4 * Real.log (F.βs M) ^ 36) (by
      have h := (hBM (M + I) (by omega) le_rfl (hdef (M + I) (by omega))).2.2
      have h9 : (9 * (4 : ℝ)) = ((36 : ℕ) : ℝ) := by norm_num
      rwa [h9, Real.rpow_natCast] at h)
  refine ⟨(Q I).const, const_eq_gauss _ _ _ P (Q I) (hQJ I), ?_⟩
  have h0 : (∫ U, P.eval (Bfield (F.βs M) c₁ X₀ (Backstep.radiusY F β) U)
      ∂(F.law M (hdef M (by omega)))) =
      ∫ U, (Q 0).eval (Bfield (F.βs M) c₁ X₀ (Backstep.radiusY F β) U)
        ∂(F.law M (hdef M (by omega))) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
    have hg : GrowsPoly (Bfield (F.βs M) c₁ X₀ (Backstep.radiusY F β) U) :=
      Lib.Poly.growsPoly_of_bound (hbd 0 (by omega) U)
    show P.eval _ = (Q 0).eval _
    rw [← hQJ 0 _ hg, jexp_zero]
  rw [h0]
  have hN := wnormNC_toReal_le (Q I) hν'.le (hQn I)
  have hfin : (Q I).wnormNC 0 ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    ((Lib.OneStep.wnormNC_mono (Q I) hν'.le).trans (hQn I))
  calc _ ≤ |(∫ U, (Q 0).eval (Bfield (F.βs M) c₁ X₀ (Backstep.radiusY F β) U)
          ∂(F.law M (hdef M (by omega)))) -
        ∫ U, (Q I).eval (Bfield (F.βs (M + I)) c₁ X₀ (Backstep.radiusY F β) U)
          ∂(F.law (M + I) (hdef (M + I) (by omega)))| +
      |(∫ U, (Q I).eval (Bfield (F.βs (M + I)) c₁ X₀ (Backstep.radiusY F β) U)
          ∂(F.law (M + I) (hdef (M + I) (by omega)))) - (Q I).const| := abs_sub_le _ _ _
    _ ≤ _ := add_le_add hch (htop.trans (mul_le_mul_of_nonneg_right hN hS))

end YMFlow.M1.LocalFn
