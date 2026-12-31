module

public import YMFlow.M2.Proofs.Comparison.Norm
public import YMFlow.Lib.OneStep.XM2
public import YMFlow.M2.Statements.OneStep
public import YMFlow.M2.Statements.Heat
public import YMFlow.M2.Statements.Contraction
public import YMFlow.M1.Statements.Gauss
public import YMFlow.M1.Statements.Basics
public import YMFlow.M1.Statements.Facts
public import YMFlow.Lib.SUChart.SUChart03
public import YMFlow.Lib.Laplace.Laplace01
public import YMFlow.Lib.Gaussian.PJ2

/-!
# Proposition 9.6 (p.comparison)

The function `Ψ` of (e.comparison) on `ℤ⁴` is of order `v = min{u + 1/2, (n+1)/2}`: its norm (e.norm) with
`β_m` is at most `C β_m^{-v+ε₁}`, and at the fields of the norm its derivatives are the paper's.

* The constants of the hypotheses (`Cst`) come from x.remainder ((e.everyfield) for `S̄` and `𝓡`),
  Statement 4.9(i) (`K'`, `J`) and l.graphs (i) (`G'`), with one `η` for all data
  (library `YMFlow.Lib.OneStep.inputs_unif`); the bounds hold at every level (`exists_hyp`).
* The domain clauses: `domain` with l.gaussaverage.
* The norm: for `β_m ≥ A₀` the far tuples (`psi_tail`) and the near tuples (l.smallball, l.onevent and the
  variation `psi_lip`; `large_bound`); below `A₀` the crude bound (`small_as`, `small_real`). If the Lie
  algebra is `0` there is no direction and the norm is `0`.
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace YMFlow.M2.Proofs.Comparison

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

/-- **The hypotheses at every level**, with constants chosen before the data. -/
theorem exists_hyp (hRem : M2.Remainder.Stmt N ε K) (hGB : M2.GraphsBound.Stmt N ε K)
    (hFl : Fluctuation.Stmt N ε K) {c : ℝ} (hc : 0 < c) (Cj : ℕ → ℝ) (q n : ℕ) (CW : ℝ) :
    ∃ k : Cst, ∀ (H : HaarChart N) (W : (F : Flow K) → (m : ℕ) → F.Def m → Fin (q + 1) → LocalAction N c Cj),
      (∀ (F : Flow K) (m : ℕ) (hm : F.Def m), SecondDerivBounds (W F m hm 0).toLocalTerms CW) →
      ∀ (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1)) (Ω₀ : Type) [MeasurableSpace Ω₀] (P : Measure Ω₀)
        (Z : Ω₀ → Field ℤ (Lie N)),
        IsCentredGaussianField P Z (scalarCov ((W F m hm1.prev 0).kernel.gamma K.params)) →
        Hyp k F m hm1 (W F m hm1.prev) H n P := by
  obtain ⟨hT, -, -, -, hSb, -, hRe, -⟩ := hRem
  obtain ⟨cS, CS, hcS, hCS, hS⟩ := hSb
  obtain ⟨cR, CR, hcR, hCR, hR⟩ := hRe q c Cj
  obtain ⟨η, hη, hη1, hI⟩ := YMFlow.Lib.OneStep.inputs_unif (N := N) hc Cj q n CW
  obtain ⟨cF, CF, hcF, hF⟩ := hFl η (c / 2) hη hη1 (half_pos hc)
  obtain ⟨ν', CG, hν', hG, -⟩ := hGB.2 n η (c / 2) hη hη1 (half_pos hc)
  refine ⟨⟨cS, CS, cR, CR, cF, max CF 0, cF, max CF 0, ν', max CG 0, hcS, hCS, hcR, hCR, hcF,
    le_max_right _ _, hcF, le_max_right _ _, hν', le_max_right _ _⟩,
    fun H W hW F m hm1 Ω₀ _ P Z hZ => ?_⟩
  obtain ⟨hIn, hGI⟩ := hI (W F m hm1.prev) (hW F m hm1.prev)
  obtain ⟨hI1, -, -, -, -, -⟩ := hF _ hIn
  obtain ⟨-, -, -, -, hJ, hK'⟩ := hI1
  obtain ⟨hHeat, hGw⟩ := hG H q _ _ hIn hGI
  refine ⟨sbar_everyField hS F hm1, fun i => sbar_dep hT F hm1 (W F m hm1.prev) _ i,
    hR F m hm1.prev (W F m hm1.prev), rem_dep hT F hm1.prev (W F m hm1.prev),
    hK'.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)), fun f e => ?_, hHeat,
    fun h l h1 h2 h3 => (hGw h l h1 h2 h3).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)),
    YMFlow.Lib.Gaussian.isProb_of_field hZ⟩
  exact (hJ f e).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)

/-- The clauses of l.gaussaverage at a field. -/
theorem avgAt_of {F : Flow K} {m : ℕ} {hm1 : F.Def (m + 1)} {c : ℝ} {Cj : ℕ → ℝ} {q : ℕ}
    {W : Fin (q + 1) → LocalAction N c Cj} {Ω₀ : Type} [MeasurableSpace Ω₀] {P : Measure Ω₀}
    {Z : Ω₀ → Field ℤ (Lie N)} {B : Field ℤ (Lie N)}
    (h : (∀ e, Summable fun f => ‖(W 0).kernel.jmap K.params e f • B f‖) ∧
      (∀ (i : F.RemIdx m q) (ω : Ω₀), SmoothSlicesAt 3 (F.remTerm m hm1.prev q W i)
        (((W 0).kernel.jmap K.params).act B + Z ω)) ∧
      ∀ j ∈ Finset.range 3, ∀ (es : Fin (j + 1) → Link ℤ) (Xs : Fin (j + 1) → Lie N),
        (∀ (i : F.RemIdx m q) (e' : Fin (j + 1) → Link ℤ), Integrable (fun ω =>
          dirDeriv (F.remTerm m hm1.prev q W i)
            (((W 0).kernel.jmap K.params).act B + Z ω) e' Xs) P) ∧
        (Summable fun p : F.RemIdx m q × (Fin (j + 1) → Link ℤ) =>
          |remGaussTerm F m hm1.prev W P Z ((W 0).kernel.jmap K.params) B es Xs p.1 p.2|) ∧
        RemGaussAbsSummable F m hm1.prev W P Z ((W 0).kernel.jmap K.params) B es Xs) :
    AvgAt F m hm1 W P Z B :=
  ⟨h.1, h.2.1, h.2.2⟩

theorem add_one_le_rpow_succ {L D : ℝ} (hL : 2 ≤ L) (hD : 0 ≤ D) : L ^ D + 1 ≤ L ^ (D + 1) := by
  rw [Real.rpow_add_one (by linarith)]
  have := Real.one_le_rpow (by linarith : (1 : ℝ) ≤ L) hD
  nlinarith

/-- If the Lie algebra has no basis vector, the norm is `0`. -/
theorem norm_empty [IsEmpty (LieIdx N)] {F : Flow K} {m : ℕ} {hm1 : F.Def (m + 1)} {c : ℝ}
    {Cj : ℕ → ℝ} {q : ℕ} {W : Fin (q + 1) → LocalAction N c Cj} {H : HaarChart N} {n : ℕ}
    {Ω₀ : Type} [MeasurableSpace Ω₀] {P : Measure Ω₀} {Z : Ω₀ → Field ℤ (Lie N)} (D x : ℝ) :
    psiNormD F m hm1 W H n P Z D ≤ ENNReal.ofReal (0 * F.βs m ^ x) := by
  refine (psiNorm_le le_rfl fun j' _ A _ e₁ as => isEmptyElim (as 0)).trans ?_
  simp

theorem isEmpty_lieIdx (h : ¬ (2 ≤ N ∧ Nonempty (LieIdx N))) : IsEmpty (LieIdx N) := by
  by_cases hN : 2 ≤ N
  · exact not_nonempty_iff.1 fun h' => h ⟨hN, h'⟩
  · have hs : Subsingleton (Lie N) := ⟨fun X Y => Subtype.ext (by
      change X.mat = Y.mat
      rw [YMFlow.Lib.SUChart.lie_mat_eq_zero (by omega) X,
        YMFlow.Lib.SUChart.lie_mat_eq_zero (by omega) Y])⟩
    have h0 : Module.finrank ℝ (Lie N) = 0 := Module.finrank_zero_of_subsingleton
    exact ⟨fun i => by
      have : (i : ℕ) < Module.finrank ℝ (Lie N) := i.isLt
      omega⟩

/-- **The norm**, the Lie algebra not `0`. -/
theorem norm_main (hOE : M2.OnEvent.Stmt N ε K) (hSB : M2.SmallBall.Stmt N ε K)
    (hSide : Side.Stmt N ε K) (hN : 2 ≤ N) (i₀ : LieIdx N) {c₁ : ℝ} (hc₁ : LogRadius N c₁) (k : Cst)
    {c : ℝ} {Cj : ℕ → ℝ} {q : ℕ} {u CW : ℝ} {CR : ℝ → ℝ → ℝ} (H : HaarChart N) (n : ℕ) {D : ℝ}
    (hD : 1 ≤ D) {ε₁ : ℝ} (hε₁ : 0 < ε₁)
    (hk : ∀ W : (F : Flow K) → (m : ℕ) → F.Def m → Fin (q + 1) → LocalAction N c Cj,
      OneStepDataWith K q W u CW CR → ∀ (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1)) (Ω₀ : Type)
        [MeasurableSpace Ω₀] (P : Measure Ω₀) (Z : Ω₀ → Field ℤ (Lie N)),
        IsCentredGaussianField P Z (scalarCov ((W F m hm1.prev 0).kernel.gamma K.params)) →
        Hyp k F m hm1 (W F m hm1.prev) H n P ∧
        ∀ B : Field ℤ (Lie N), (∀ e, ‖B e‖ ≤ Real.log (F.βs m) ^ (D + 1)) →
          AvgAt F m hm1 (W F m hm1.prev) P Z B) :
    ∃ C : ℝ, ∀ W : (F : Flow K) → (m : ℕ) → F.Def m → Fin (q + 1) → LocalAction N c Cj,
      OneStepDataWith K q W u CW CR → ∀ (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1)) (Ω₀ : Type)
        [MeasurableSpace Ω₀] (P : Measure Ω₀) (Z : Ω₀ → Field ℤ (Lie N)),
        IsCentredGaussianField P Z (scalarCov ((W F m hm1.prev 0).kernel.gamma K.params)) →
        psiNormD F m hm1 (W F m hm1.prev) H n P Z D ≤
          ENNReal.ofReal (C * F.βs m ^ (-min (u + 1 / 2) (((n : ℝ) + 1) / 2) + ε₁)) := by
  obtain ⟨χ₀, hχ₀⟩ := exists_cutoffSpec
  have hKP := one_le_KP k
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  set D₀ : ℝ := 2 * D + k.KP + n + 10 with hD₀
  obtain ⟨Cbar, hCbar⟩ := hSB c₁ hc₁ D₀ (by linarith)
  obtain ⟨C₀, COE, hOEc⟩ := hOE c Cj q u CW CR H n c₁ hc₁ χ₀ hχ₀ (6 * D₀ + 9) (by linarith) 1 le_rfl
    (ε₁ / 2) (by linarith)
  set v := min (u + 1 / 2) (((n : ℝ) + 1) / 2) with hv
  have hκN := YMFlow.Lib.Laplace.kappa_pos N hN
  obtain ⟨A₀, hA₀⟩ := good_beta D D₀ (6 * D₀ + 9) (2 * (kappa N * Real.log K.b))
    (K.βstar + kappa N * Real.log K.b) (kappa N) C₀ Cbar (max (k.TA N n D K.params.b) 0) (k.TP D) k.κT
    (max (k.KA N n K.params.b) 0) k.KP k.κ v ε₁ n hκN k.κT_pos k.κ_pos hε₁
  set A₁ := max A₀ 3 with hA₁
  have hA₁3 : 3 ≤ A₁ := le_max_right _ _
  set CSm := max (k.TA N n D K.params.b) 0 * A₁ ^ k.TP D * (Real.log A₁ ^ D + 1) ^ (n + 3) *
    A₁ ^ |-v + ε₁| with hCSm
  have hCSm0 : 0 ≤ CSm := by
    have := Real.rpow_nonneg (Real.log_nonneg (by linarith : (1 : ℝ) ≤ A₁)) D
    have := Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ A₁) (k.TP D)
    have := Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ A₁) |-v + ε₁|
    have := le_max_right (k.TA N n D K.params.b) 0
    positivity
  refine ⟨((Fintype.card (LieIdx N) : ℝ) + 1) ^ 3 * (max COE 0 + 2 + CSm),
    fun W hW F m hm1 Ω₀ _ P Z hZ => ?_⟩
  obtain ⟨hy, hAvg⟩ := hk W hW F m hm1 Ω₀ P Z hZ
  have hCOE := le_max_right COE 0
  obtain ⟨hβ'3, hβ'β⟩ := beta_ge hm1
  have hpow : 0 ≤ F.βs m ^ (-v + ε₁) := Real.rpow_nonneg (by linarith) _
  rw [mul_assoc]
  refine psiNorm_le (mul_nonneg (by linarith) hpow) fun j' hj A hA e₁ as => ?_
  by_cases hβ : A₀ ≤ F.βs m
  · have g := hA₀ _ hβ
    have hβK := YMFlow.Lib.OneStep.beta_le_succ F hm1
    have hside : Real.exp ((F.βs (m + 1) / 2 - (K.βstar + kappa N * Real.log K.b)) / kappa N) ≤
        ((F.side (m + 1) : ℕ) : ℝ) := by
      obtain ⟨-, h2, h3⟩ := hSide F (m + 1) hm1
      refine le_trans (le_of_eq ?_) (h3.trans h2)
      congr 2; ring
    have hL2 : 2 ≤ Real.log (F.βs m) := by linarith [g.gL]
    refine (large_bound k hy hc₁ χ₀ (COE := COE) hD hD₀ rfl hκN (min_le_right _ _) hε₁ (lieBasis N i₀)
      (by rw [OrthonormalBasis.norm_eq_one])
      (fun B hB => hAvg B fun e => (hB e).trans (add_one_le_rpow_succ hL2 (by linarith))) ?_ hj as ?_ g
      hβK hside hA e₁).trans ?_
    · intro o d hd B hB
      exact (hCbar F (m + 1) hm1 (by omega) (by linarith [g.gCbar]) o d hd B hB).2.2
    · intro S o' ho' es hes
      obtain ⟨h1, h2⟩ := (hOEc W hW F m hm1 S g.gC0 Ω₀ P Z hZ o' ho' j' (Finset.mem_range.2 hj) es
        hes).2 as
      exact ⟨h1, h2.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Real.rpow_nonneg (by linarith) _)))⟩
    · exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by linarith) hpow)
  · replace hβ := lt_of_not_ge hβ
    refine (small_as k hy (by linarith) hA e₁ hj as).trans (ENNReal.ofReal_le_ofReal ?_)
    refine (small_real (x := -v + ε₁) (A₀ := A₁) n (k.TP_nonneg (by linarith)) (by linarith)
      (by linarith : 3 ≤ F.βs m) (hβ.le.trans (le_max_left A₀ 3))).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith) hpow

end YMFlow.M2.Proofs.Comparison

namespace YMFlow.M2.Proofs.Comparison

open YMFlow.M2.Proofs.Comparison in
/-- **Proposition 9.6 (p.comparison).** -/
theorem proof : ∀ (N : ℕ) (ε : ℝ) (K : _root_.YMFlow.Construction N ε),
    (_root_.YMFlow.M2.OnEvent.Stmt N ε K) → (_root_.YMFlow.M2.SmallBall.Stmt N ε K) →
    (_root_.YMFlow.M2.Remainder.Stmt N ε K) → (_root_.YMFlow.M2.GraphsBound.Stmt N ε K) →
    (_root_.YMFlow.M2.GraphsTorus.Stmt N ε K) → (_root_.YMFlow.M2.GaussAverage.Stmt N ε K) →
    (_root_.YMFlow.Fluctuation.Stmt N ε K) → (_root_.YMFlow.Side.Stmt N ε K) →
    (_root_.YMFlow.Facts.SU.Stmt N) → _root_.YMFlow.M2.Comparison.Stmt N ε K := by
  intro N ε K hOE hSB hRem hGB _hGT hGA hFl hSide hSU c Cj q u CW CR H n D hD ε₁ hε₁
  by_cases hc : 0 < c
  swap
  · exact ⟨0, fun W _ F m hm1 => absurd (W F m hm1.prev 0).toLocalTerms.c_pos hc⟩
  obtain ⟨k, hk⟩ := exists_hyp hRem hGB hFl hc Cj q n CW
  obtain ⟨CA, hCA⟩ := hGA.2.2 c Cj q u CW CR D hD ε₁ hε₁
  obtain ⟨CB, hCB⟩ := hGA.2.2 c Cj q u CW CR (D + 1) (by linarith) ε₁ hε₁
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ W : (F : Flow K) → (m : ℕ) → F.Def m → Fin (q + 1) → LocalAction N c Cj,
      OneStepDataWith K q W u CW CR → ∀ (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1)) (Ω₀ : Type)
        [MeasurableSpace Ω₀] (P : Measure Ω₀) (Z : Ω₀ → Field ℤ (Lie N)),
        IsCentredGaussianField P Z (scalarCov ((W F m hm1.prev 0).kernel.gamma K.params)) →
        psiNormD F m hm1 (W F m hm1.prev) H n P Z D ≤
          ENNReal.ofReal (C * F.βs m ^ (-min (u + 1 / 2) (((n : ℝ) + 1) / 2) + ε₁)) := by
    by_cases hmain : 2 ≤ N ∧ Nonempty (LieIdx N)
    · obtain ⟨hN, ⟨i₀⟩⟩ := hmain
      obtain ⟨c₁, hc₁⟩ := (hSU hN).2.2.2.2.2.1
      exact norm_main hOE hSB hSide hN i₀ hc₁ k H n hD hε₁ fun W hW F m hm1 Ω₀ _ P Z hZ =>
        ⟨hk H W hW.2.2.1 F m hm1 Ω₀ P Z hZ,
          fun B hB => avgAt_of (((hCB W hW F m hm1).2 Ω₀ P Z hZ).1 B hB)⟩
    · haveI := isEmpty_lieIdx hmain
      exact ⟨0, fun W _ F m hm1 Ω₀ _ P Z _ => norm_empty D _⟩
  refine ⟨C, fun W hW F m hm1 Ω₀ _ P Z hZ => ⟨fun B hB => ?_, hC W hW F m hm1 Ω₀ P Z hZ⟩⟩
  have hy := hk H W hW.2.2.1 F m hm1 Ω₀ P Z hZ
  exact domain F m hm1 (W F m hm1.prev) H n P Z B hB k.hcS k.hCS (by linarith [(beta_ge hm1).1])
    hy.hS k.hcF.le k.hCF hy.hK' hy.hHeat k.hνG.le k.hCG hy.hG (((hCA W hW F m hm1).2 Ω₀ P Z hZ).1 B hB)

end YMFlow.M2.Proofs.Comparison
