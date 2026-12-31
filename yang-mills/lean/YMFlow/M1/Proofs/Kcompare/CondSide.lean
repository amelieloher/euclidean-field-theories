module

public import YMFlow.M1.Proofs.Kcompare.Cond
public import YMFlow.M1.Proofs.Kcompare.Score
import YMFlow.Lib.Misc.Misc08
import YMFlow.Lib.Misc.Misc11
import YMFlow.Lib.Misc.Misc20

/-!
# Kcompare, helper: the conditional side at one coarse field (Step 2)

`cond_bound` for `P̃_V` with the weight `χ(·, V)`, the scores `L_1, L_2, L_{12}` and
`F_i = f_i(A, B)`: `HF(V) = ⟨L_{12}⟩ - ⟨L_1L_2⟩ + ⟨L_1⟩⟨L_2⟩` is close to `K'^Λ(e_1,e_2)` up to the
errors of the averages of the local polynomials `f_i/M`, `f_1f_2/M²` (PolyZero) and of `⟨1⟩`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Kcompare

open MeasureTheory YMFlow

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {F : Flow K} {m : ℕ} {hm1 : F.Def (m + 1)} {c₁ : ℝ}
  {χ₀ : ℝ → ℝ} {D : ℝ}

theorem measurable_fF (f₀ : Link (Torus (F.side (m + 1)))) (X : Lie N)
    (B : Field (Torus (F.side (m + 1))) (Lie N)) :
    Measurable (fun A : Field (Torus (F.side m)) (Lie N) => fF K.params f₀ X A B) := by
  unfold fF
  refine measurable_const.sub (Finset.measurable_sum _ fun e _ => measurable_const.mul ?_)
  exact (continuous_const.inner (continuous_apply e.1)).measurable

theorem avg_eq_integral (S : EventSetting F m hm1 c₁ χ₀ D)
    (g : Field (Torus (F.side m)) (Lie N) → Field (Torus (F.side (m + 1))) (Lie N) → ℝ)
    (V : Field (Torus (F.side (m + 1))) (SU N)) :
    S.avg g V = ∫ p, S.chi p.1 V * g (S.Afld p.1 V) (S.Bfld V) ∂(F.condLaw m hm1 V) := by
  unfold EventSetting.avg
  simp only [smul_eq_mul]

variable (hL : LogRadius N c₁) (S : EventSetting F m hm1 c₁ χ₀ D)
  (V : Field (Torus (F.side (m + 1))) (SU N))
  (μ : Measure (Field (Torus (F.side m)) (SU N) × Ω (F.side (m + 1))))

include hL in
theorem chi_meas (hχ : CutoffSpec χ₀) :
    Measurable (fun p : Field (Torus (F.side m)) (SU N) × Ω (F.side (m + 1)) => S.chi p.1 V) := by
  have hf : Measurable (fun p : Field (Torus (F.side m)) (SU N) × Ω (F.side (m + 1)) => (p.1, V)) :=
    measurable_fst.prodMk measurable_const
  have hg := Lib.Misc.measurable_chi_joint hL hχ.1.continuous S
  have h3 := hg.comp hf
  exact h3

include hL in
theorem afld_meas :
    Measurable (fun p : Field (Torus (F.side m)) (SU N) × Ω (F.side (m + 1)) => S.Afld p.1 V) := by
  have hf : Measurable (fun p : Field (Torus (F.side m)) (SU N) × Ω (F.side (m + 1)) => (p.1, V)) :=
    measurable_fst.prodMk measurable_const
  have hg := Lib.Misc.measurable_Afld_joint hL S
  have h3 := hg.comp hf
  exact h3

include hL in
theorem aesm_chi_score (hχ : CutoffSpec χ₀) (H : HaarChart N)
    (hflat : ∀ U, S.chi U V ≠ 0 → ∀ q : Plaq (Torus (F.side m)),
      absSU (hol (expField (S.s • S.Afld U V)) q) ≤ K.δ₀)
    {k : ℕ} (hk : k ≠ 0) (es : Fin k → Link (Torus (F.side (m + 1)))) (Xs : Fin k → Lie N) :
    AEStronglyMeasurable (fun p => S.chi p.1 V *
      dirDeriv (fun B' => F.Ys m hm1 H S.s (S.Afld p.1 V) B') (S.Bfld V) es Xs) μ :=
  aesm_chi_mul (chi_meas hL S V hχ) (aesm_scoreQ hL S V es Xs μ)
    (fun p hp => dirDeriv_eq_scoreQ H S V hk es Xs p (hflat p.1 hp))

include hL in
theorem aesm_chi_score_mul (hχ : CutoffSpec χ₀) (H : HaarChart N)
    (hflat : ∀ U, S.chi U V ≠ 0 → ∀ q : Plaq (Torus (F.side m)),
      absSU (hol (expField (S.s • S.Afld U V)) q) ≤ K.δ₀)
    (e₁ e₂ : Link (Torus (F.side (m + 1)))) (X₁ X₂ : Lie N) :
    AEStronglyMeasurable (fun p => S.chi p.1 V *
      (dirDeriv (fun B' => F.Ys m hm1 H S.s (S.Afld p.1 V) B') (S.Bfld V) ![e₁] ![X₁] *
        dirDeriv (fun B' => F.Ys m hm1 H S.s (S.Afld p.1 V) B') (S.Bfld V) ![e₂] ![X₂])) μ := by
  have hψ := (aesm_scoreQ hL S V ![e₁] ![X₁] μ).mul (aesm_scoreQ hL S V ![e₂] ![X₂] μ)
  have hχm := chi_meas hL S V hχ
  have key : ∀ p : Field (Torus (F.side m)) (SU N) × Ω (F.side (m + 1)), S.chi p.1 V ≠ 0 →
      dirDeriv (fun B' => F.Ys m hm1 H S.s (S.Afld p.1 V) B') (S.Bfld V) ![e₁] ![X₁] *
        dirDeriv (fun B' => F.Ys m hm1 H S.s (S.Afld p.1 V) B') (S.Bfld V) ![e₂] ![X₂] =
      (scoreQ S V ![e₁] ![X₁] * scoreQ S V ![e₂] ![X₂]) p := by
    intro p hp
    rw [dirDeriv_eq_scoreQ H S V one_ne_zero ![e₁] ![X₁] p (hflat p.1 hp),
      dirDeriv_eq_scoreQ H S V one_ne_zero ![e₂] ![X₂] p (hflat p.1 hp), Pi.mul_apply]
  have h := aesm_chi_mul hχm hψ key
  exact h

include hL in
theorem meas_chi_fF (hχ : CutoffSpec χ₀) (f₀ : Link (Torus (F.side (m + 1)))) (X : Lie N) :
    Measurable (fun p : Field (Torus (F.side m)) (SU N) × Ω (F.side (m + 1)) =>
      S.chi p.1 V * fF K.params f₀ X (S.Afld p.1 V) (S.Bfld V)) := by
  have h1 := (measurable_fF f₀ X (S.Bfld V)).comp (afld_meas hL S V)
  have h2 := (chi_meas hL S V hχ).mul h1
  exact h2

include hL in
theorem meas_chi_fF2 (hχ : CutoffSpec χ₀) (f₁ f₂ : Link (Torus (F.side (m + 1)))) (X : Lie N) :
    Measurable (fun p : Field (Torus (F.side m)) (SU N) × Ω (F.side (m + 1)) =>
      S.chi p.1 V * (fF K.params f₁ X (S.Afld p.1 V) (S.Bfld V) *
        fF K.params f₂ X (S.Afld p.1 V) (S.Bfld V))) := by
  have h1 := (measurable_fF f₁ X (S.Bfld V)).comp (afld_meas hL S V)
  have h2 := (measurable_fF f₂ X (S.Bfld V)).comp (afld_meas hL S V)
  have h3 := (chi_meas hL S V hχ).mul (h1.mul h2)
  exact h3

theorem avg_polyF (f₀ : Link (Torus (F.side (m + 1)))) (X : Lie N) (M : ℝ) :
    S.avg (localEval (polyF (Lf := F.side m) K.params f₀ X M)) V =
      M⁻¹ * ∫ p, S.chi p.1 V * fF K.params f₀ X (S.Afld p.1 V) (S.Bfld V) ∂(F.condLaw m hm1 V) := by
  rw [avg_eq_integral, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  simp only [localEval_polyF]
  ring

theorem avg_polyF2 (f₁ f₂ : Link (Torus (F.side (m + 1)))) (X : Lie N) (M : ℝ) :
    S.avg (localEval (polyF2 (Lf := F.side m) K.params f₁ f₂ X M)) V =
      M⁻¹ * M⁻¹ * ∫ p, S.chi p.1 V * (fF K.params f₁ X (S.Afld p.1 V) (S.Bfld V) *
        fF K.params f₂ X (S.Afld p.1 V) (S.Bfld V)) ∂(F.condLaw m hm1 V) := by
  rw [avg_eq_integral, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  simp only [localEval_polyF2]
  ring

theorem mul_abs_eq' {c : ℝ} (hc : 0 ≤ c) (x : ℝ) : c * |x| = |c * x| := by
  rw [abs_mul, abs_of_nonneg hc]

theorem abs_avg_polyF (f₀ : Link (Torus (F.side (m + 1)))) (X : Lie N) {M : ℝ} (hM : 0 < M) :
    M * |S.avg (localEval (polyF (Lf := F.side m) K.params f₀ X M)) V -
      F.ZExp m hm1 (localEval (polyF (Lf := F.side m) K.params f₀ X M)) (S.Bfld V)| =
    |∫ p, S.chi p.1 V * fF K.params f₀ X (S.Afld p.1 V) (S.Bfld V) ∂(F.condLaw m hm1 V) -
      ∑ f, primeT K.params (F.side (m + 1)) (F.side m) (F.Kt m hm1.prev) f₀ f *
        inner ℝ X (S.Bfld V f)| := by
  rw [avg_polyF, ZExp_polyF, mul_abs_eq' hM.le]
  congr 1
  field_simp

theorem abs_avg_polyF2 (hpsd : (covMatT (N := N) (F.GammaL m hm1)).PosSemidef)
    (f₁ f₂ : Link (Torus (F.side (m + 1)))) (X : Lie N) {M : ℝ} (hM : 0 < M) :
    M ^ 2 * |S.avg (localEval (polyF2 (Lf := F.side m) K.params f₁ f₂ X M)) V -
      F.ZExp m hm1 (localEval (polyF2 (Lf := F.side m) K.params f₁ f₂ X M)) (S.Bfld V)| =
    |∫ p, S.chi p.1 V * (fF K.params f₁ X (S.Afld p.1 V) (S.Bfld V) *
        fF K.params f₂ X (S.Afld p.1 V) (S.Bfld V)) ∂(F.condLaw m hm1 V) -
      ((∑ f, primeT K.params (F.side (m + 1)) (F.side m) (F.Kt m hm1.prev) f₁ f *
        inner ℝ X (S.Bfld V f)) * (∑ f, primeT K.params (F.side (m + 1)) (F.side m)
          (F.Kt m hm1.prev) f₂ f * inner ℝ X (S.Bfld V f)) +
        ‖X‖ ^ 2 * ((if f₁ = f₂ then 1 else 0) -
          primeT K.params (F.side (m + 1)) (F.side m) (F.Kt m hm1.prev) f₁ f₂))| := by
  rw [avg_polyF2, ZExp_polyF2 F m hm1 hpsd, ZExp_polyF, ZExp_polyF, mul_abs_eq' (pow_pos hM 2).le]
  congr 1
  field_simp

theorem target_eq {X : Lie N} (hX : ‖X‖ = 1) (f₁ f₂ : Link (Torus (F.side (m + 1)))) (Z₁ Z₂ : ℝ) :
    (if f₁ = f₂ then inner ℝ X X else (0 : ℝ)) - ((Z₁ * Z₂ + ‖X‖ ^ 2 * ((if f₁ = f₂ then 1 else 0) -
      primeT K.params (F.side (m + 1)) (F.side m) (F.Kt m hm1.prev) f₁ f₂)) - Z₁ * Z₂) =
    primeT K.params (F.side (m + 1)) (F.side m) (F.Kt m hm1.prev) f₁ f₂ := by
  rw [real_inner_self_eq_norm_sq, hX]
  split_ifs <;> ring

/-- **The conditional side at `V`.** -/
theorem cond_side (hL : LogRadius N c₁) (hχ : CutoffSpec χ₀) (H : HaarChart N)
    (S : EventSetting F m hm1 c₁ χ₀ D) (V : Field (Torus (F.side (m + 1))) (SU N))
    (e₁ e₂ : Link (Torus (F.side (m + 1)))) (X : Lie N) (hX : ‖X‖ = 1)
    {E P₀ PZ M : ℝ} (hM : 0 < M) (hE : 0 ≤ E) (hP : 0 ≤ P₀)
    (hpsd : (covMatT (N := N) (F.GammaL m hm1)).PosSemidef)
    (hflat : ∀ U, S.chi U V ≠ 0 → ∀ q : Plaq (Torus (F.side m)),
      absSU (hol (expField (S.s • S.Afld U V)) q) ≤ K.δ₀)
    (hsc : ∀ U, S.chi U V ≠ 0 →
      |Hessian.scoreL F m hm1 H S.s e₁ X (S.Afld U V) (S.Bfld V) -
          fF K.params e₁ X (S.Afld U V) (S.Bfld V)| ≤ E ∧
      |Hessian.scoreL F m hm1 H S.s e₂ X (S.Afld U V) (S.Bfld V) -
          fF K.params e₂ X (S.Afld U V) (S.Bfld V)| ≤ E ∧
      |Hessian.scoreL2 F m hm1 H S.s e₁ e₂ X X (S.Afld U V) (S.Bfld V) -
          (if e₁ = e₂ then inner ℝ X X else 0)| ≤ E)
    (hF : ∀ U, S.chi U V ≠ 0 →
      |fF K.params e₁ X (S.Afld U V) (S.Bfld V)| ≤ P₀ ∧ |fF K.params e₂ X (S.Afld U V) (S.Bfld V)| ≤ P₀)
    (hZ : |∑ f, primeT K.params (F.side (m + 1)) (F.side m) (F.Kt m hm1.prev) e₁ f *
      inner ℝ X (S.Bfld V f)| ≤ PZ) :
    |(S.avg (Hessian.scoreL2 F m hm1 H S.s e₁ e₂ X X) V -
        S.avg (fun A B => Hessian.scoreL F m hm1 H S.s e₁ X A B *
          Hessian.scoreL F m hm1 H S.s e₂ X A B) V +
        S.avg (Hessian.scoreL F m hm1 H S.s e₁ X) V * S.avg (Hessian.scoreL F m hm1 H S.s e₂ X) V) -
      primeT K.params (F.side (m + 1)) (F.side m) (F.Kt m hm1.prev) e₁ e₂| ≤
    E + |S.avg (fun _ _ => (1 : ℝ)) V - 1| + E * (2 * P₀ + E) +
      M ^ 2 * |S.avg (localEval (polyF2 (Lf := F.side m) K.params e₁ e₂ X M)) V -
        F.ZExp m hm1 (localEval (polyF2 (Lf := F.side m) K.params e₁ e₂ X M)) (S.Bfld V)| +
      (E + M * |S.avg (localEval (polyF (Lf := F.side m) K.params e₁ X M)) V -
        F.ZExp m hm1 (localEval (polyF (Lf := F.side m) K.params e₁ X M)) (S.Bfld V)|) * (P₀ + E) +
      PZ * (E + M * |S.avg (localEval (polyF (Lf := F.side m) K.params e₂ X M)) V -
        F.ZExp m hm1 (localEval (polyF (Lf := F.side m) K.params e₂ X M)) (S.Bfld V)|) := by
  haveI := Lib.Misc.isProbabilityMeasure_condLaw F m hm1 V
  have hχm := chi_meas hL S V hχ
  have m1 : AEStronglyMeasurable (fun p => S.chi p.1 V *
      Hessian.scoreL F m hm1 H S.s e₁ X (S.Afld p.1 V) (S.Bfld V)) (F.condLaw m hm1 V) :=
    aesm_chi_score hL S V _ hχ H hflat one_ne_zero ![e₁] ![X]
  have m2 : AEStronglyMeasurable (fun p => S.chi p.1 V *
      Hessian.scoreL F m hm1 H S.s e₂ X (S.Afld p.1 V) (S.Bfld V)) (F.condLaw m hm1 V) :=
    aesm_chi_score hL S V _ hχ H hflat one_ne_zero ![e₂] ![X]
  have m12 : AEStronglyMeasurable (fun p => S.chi p.1 V *
      Hessian.scoreL2 F m hm1 H S.s e₁ e₂ X X (S.Afld p.1 V) (S.Bfld V)) (F.condLaw m hm1 V) :=
    aesm_chi_score hL S V _ hχ H hflat two_ne_zero ![e₁, e₂] ![X, X]
  have mL : AEStronglyMeasurable (fun p => S.chi p.1 V *
      (Hessian.scoreL F m hm1 H S.s e₁ X (S.Afld p.1 V) (S.Bfld V) *
        Hessian.scoreL F m hm1 H S.s e₂ X (S.Afld p.1 V) (S.Bfld V))) (F.condLaw m hm1 V) :=
    aesm_chi_score_mul hL S V _ hχ H hflat e₁ e₂ X X
  have mF1 := (meas_chi_fF hL S V hχ e₁ X).aestronglyMeasurable (μ := F.condLaw m hm1 V)
  have mF2 := (meas_chi_fF hL S V hχ e₂ X).aestronglyMeasurable (μ := F.condLaw m hm1 V)
  have mF := (meas_chi_fF2 hL S V hχ e₁ e₂ X).aestronglyMeasurable (μ := F.condLaw m hm1 V)
  have hδ : |(if e₁ = e₂ then inner ℝ X X else (0 : ℝ))| ≤ 1 := by
    split_ifs
    · rw [real_inner_self_eq_norm_sq, hX]; simp
    · simp
  have key := cond_bound (μ := F.condLaw m hm1 V) (χ := fun p => S.chi p.1 V)
    (L₁ := fun p => Hessian.scoreL F m hm1 H S.s e₁ X (S.Afld p.1 V) (S.Bfld V))
    (L₂ := fun p => Hessian.scoreL F m hm1 H S.s e₂ X (S.Afld p.1 V) (S.Bfld V))
    (L₁₂ := fun p => Hessian.scoreL2 F m hm1 H S.s e₁ e₂ X X (S.Afld p.1 V) (S.Bfld V))
    (F₁ := fun p => fF K.params e₁ X (S.Afld p.1 V) (S.Bfld V))
    (F₂ := fun p => fF K.params e₂ X (S.Afld p.1 V) (S.Bfld V))
    (Z₂ := ∑ f, primeT K.params (F.side (m + 1)) (F.side m) (F.Kt m hm1.prev) e₂ f *
      inner ℝ X (S.Bfld V f))
    (Z₁₂ := (∑ f, primeT K.params (F.side (m + 1)) (F.side m) (F.Kt m hm1.prev) e₁ f *
        inner ℝ X (S.Bfld V f)) * (∑ f, primeT K.params (F.side (m + 1)) (F.side m)
          (F.Kt m hm1.prev) e₂ f * inner ℝ X (S.Bfld V f)) +
        ‖X‖ ^ 2 * ((if e₁ = e₂ then 1 else 0) -
          primeT K.params (F.side (m + 1)) (F.side m) (F.Kt m hm1.prev) e₁ e₂))
    (fun p => Lib.Misc.chi_nonneg hχ S p.1 V) (fun p => Lib.Misc.chi_le_one hχ S p.1 V)
    m1 m2 m12 mL mF1 mF2 mF hχm.aestronglyMeasurable
    (fun p hp => (hsc p.1 hp).1) (fun p hp => (hsc p.1 hp).2.1) (fun p hp => (hsc p.1 hp).2.2)
    (fun p hp => (hF p.1 hp).1) (fun p hp => (hF p.1 hp).2) hδ hE hP hZ
  rw [target_eq (hm1 := hm1) hX] at key
  have e1' : S.avg (fun _ _ => (1 : ℝ)) V = ∫ p, S.chi p.1 V ∂(F.condLaw m hm1 V) := by
    rw [avg_eq_integral]; simp
  rw [abs_avg_polyF S V e₁ X hM, abs_avg_polyF S V e₂ X hM, abs_avg_polyF2 S V hpsd e₁ e₂ X hM, e1',
    avg_eq_integral S (Hessian.scoreL2 F m hm1 H S.s e₁ e₂ X X),
    avg_eq_integral S (fun A B => Hessian.scoreL F m hm1 H S.s e₁ X A B *
      Hessian.scoreL F m hm1 H S.s e₂ X A B),
    avg_eq_integral S (Hessian.scoreL F m hm1 H S.s e₁ X),
    avg_eq_integral S (Hessian.scoreL F m hm1 H S.s e₂ X)]
  exact key

end YMFlow.M1.Kcompare
