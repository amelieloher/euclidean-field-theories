module

public import YMFlow.M2.Proofs.Halving.Step1
public import YMFlow.M1.Statements.Covariance
public import YMFlow.Lib.Torus.Torus08

/-!
# x.halving: the constants of the used statements

For `u, cdec, Cdec, C2, C3`, `D ≥ 3` and `ε₁ > 0` we fix, once and for all, the constants of l.lift,
l.localisation (`Bound` at `D = 1`, `Far` at `D = 2`, `Local` at `D = 1`, both with `w = u + 1`),
x.thirdgauge (`Growth` at `D' ≥ D₀`, `Telescope`, `Reset`), l.gauge (at `D'`) and a realization of
l.covariance. The exponent used inside is `x₀ = -(u+1/2) + ε` with `ε = min(ε₁,1)/2`.
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal NNReal

namespace YMFlow.M2.Proofs.Halving

open YMFlow YMFlow.M2

variable {N : ℕ} {ε : ℝ}

theorem eh_le_half (ε₁ : ℝ) : Lib.Torus.rA ε₁ ≤ 1 / 2 := by
  unfold Lib.Torus.rA; have := min_le_right ε₁ 1; linarith

theorem two_eh_le (ε₁ : ℝ) : 2 * Lib.Torus.rA ε₁ ≤ ε₁ := by
  unfold Lib.Torus.rA; have := min_le_left ε₁ 1; linarith

/-- The exponent `a_C = 100 log max(C,1) / log b` of `C^j ≤ max(C,1)(log β)^{a_C}`. -/
@[expose] def aCof (K : Construction N ε) (C : ℝ) : ℝ := 100 * Real.log (max C 1) / Real.log K.b

/-- The constants of the used statements. -/
structure Setup (K : Construction N ε) (u cdec Cdec : ℝ) (C2 C3 : ℝ → ℝ → ℝ) (D ε₁ : ℝ) where
  eps_pos : 0 < ε₁
  c : ℝ
  C : ℝ
  c_pos : 0 < c
  C_pos : 0 < C
  lift : ∀ j m : ℕ,
    LiftAll.BodyOf K.params c C (Kseq K.params m) (Kseq K.params (m + j)) (Jmulti K.params m j) j
  D' : ℝ
  one_le_D' : 1 ≤ D'
  aC_le : aCof K C + 1 ≤ D'
  CB : ℝ
  one_le_CB : 1 ≤ CB
  bound : ∀ (Dt : ContractionData K u cdec Cdec C2 C3), ∀ m ≤ Dt.M, ∀ l' : ℕ, l' < 3 →
    ∀ (A : Field ℤ (Lie N)) (e : Link ℤ),
      wlRowNorm (Dt.R m) l' A e 1 ≤ ENNReal.ofReal (CB * Dt.βs m ^ CB) ∧
        termRowSum (Dt.R m) Set.univ l' A e 1 ≤ ENNReal.ofReal (CB * Dt.βs m ^ CB)
  CF : ℝ
  CF_nonneg : 0 ≤ CF
  far : ∀ (Dt : ContractionData K u cdec Cdec C2 C3), ∀ m ≤ Dt.M, ∀ l' : ℕ, l' < 3 →
    ∀ (A : Field ℤ (Lie N)) (e : Link ℤ),
      termRowSum (Dt.R m) (farTerms (Dt.βs m) e) l' A e 2 ≤ ENNReal.ofReal (CF * Dt.βs m ^ (-(u + 1)))
  Cloc : ℝ
  Cloc_nonneg : 0 ≤ Cloc
  loc : ∀ (Dt : ContractionData K u cdec Cdec C2 C3), ∀ m ≤ Dt.M, ∀ l' : ℕ, l' < 3 →
    ∀ (A A' : Field ℤ (Lie N)) (e : Link ℤ), (∀ f ∈ nearLinks (Dt.βs m) e, A f = A' f) →
      coefRowNorm (l' := l') (fun es Xs => (Dt.R m).deriv A es Xs - (Dt.R m).deriv A' es Xs) e 1 ≤
        ENNReal.ofReal (Cloc * Dt.βs m ^ (-(u + 1)))
  CG : ℝ
  CG_nonneg : 0 ≤ CG
  growth : ∀ (Dt : ContractionData K u cdec Cdec C2 C3), ∀ m ≤ Dt.M, ∀ j : ℕ,
    IsHalvingDepth K.b (Dt.βs m) j →
      ∀ m' : ℕ, m' = m - j → ∀ B : Field ℤ (Lie N), (∀ f, ‖B f‖ ≤ Real.log (Dt.βs m) ^ D) →
      ∀ (Ω₀ : Type) [MeasurableSpace Ω₀] (P : Measure Ω₀) (Z : ℕ → Ω₀ → Field ℤ (Lie N)),
        IsLevelFamily K.params m' (m - m') P Z → ∀ k ≤ m - m', ∀ f : Link ℤ,
          P {ω | ENNReal.ofReal (Real.log (Dt.βs (m' + k)) ^ D') <
              weightedSup (telescopeField K.params m' (m - m') B Z k ω) f D'} ≤
            ENNReal.ofReal (CG * Dt.βs m ^ (-(CB + u + 1)))
  Cg : ℝ
  Cg_nonneg : 0 ≤ Cg
  gauge : ∀ (Dt : ContractionData K u cdec Cdec C2 C3), ∀ m ≤ Dt.M, ∀ (e : Link ℤ) (φ : Pt ℤ → Lie N),
      (∀ y, ‖φ y‖ ≤ Real.log (Dt.βs m) ^ D' * (1 + (pdist e.1 y : ℝ)) ^ D') →
      ∀ A A₂ : Field ℤ (Lie N), weightedSup A e D' ≤ ENNReal.ofReal (Real.log (Dt.βs m) ^ D') →
        weightedSup A₂ e D' ≤ ENNReal.ofReal (Real.log (Dt.βs m) ^ D') → ∀ X₁ : Lie N, ‖X₁‖ ≤ 1 →
          |∑' p : Link ℤ × Link ℤ, (Dt.R m).deriv A ![e, p.1, p.2] ![X₁, A₂ p.1, grad φ p.2]| ≤
            Cg * Dt.βs m ^ (-(u + 1 / 2) + Lib.Torus.rA ε₁)
  CT : ℝ
  CT_nonneg : 0 ≤ CT
  tele : ∀ (Dt : ContractionData K u cdec Cdec C2 C3), ∀ m ≤ Dt.M, ∀ j : ℕ,
    IsHalvingDepth K.b (Dt.βs m) j →
      ∀ m' : ℕ, m' = m - j → ∀ B : Field ℤ (Lie N), (∀ f, ‖B f‖ ≤ Real.log (Dt.βs m) ^ D) →
      ∀ (es : Fin 3 → Link ℤ) (Xs : Fin 3 → Lie N), (∀ s, ‖Xs s‖ ≤ 1) →
      ∀ (Ω₀ : Type) [MeasurableSpace Ω₀] (P : Measure Ω₀) (Z : ℕ → Ω₀ → Field ℤ (Lie N)),
        IsLevelFamily K.params m' (m - m') P Z →
          |(Dt.R m).deriv B es Xs -
              ∫ ω, pairing3 (Dt.R m') (telescopeField K.params m' (m - m') B Z 0 ω)
                (slotFields K.params m' (m - m') es Xs) ∂P| ≤
            CT * Dt.βs m ^ (-(u + 1 / 2) + Lib.Torus.rA ε₁)
  CR : ℝ
  CR_nonneg : 0 ≤ CR
  reset : ∀ (Dt : ContractionData K u cdec Cdec C2 C3), ∀ m ≤ Dt.M, ∀ j : ℕ,
    IsHalvingDepth K.b (Dt.βs m) j →
      j ≤ m → ∀ (e₁ : Link ℤ) (B : Field ℤ (Lie N)), (∀ f, ‖B f‖ ≤ Real.log (Dt.βs m) ^ D) →
      (∀ f, f ∉ nearLinks (Dt.βs m) e₁ → B f = 0) →
      ∀ (Ω₀ : Type) [MeasurableSpace Ω₀] (P : Measure Ω₀) (Z : ℕ → Ω₀ → Field ℤ (Lie N)),
        IsLevelFamily K.params (m - j) j P Z → ∀ f : Link ℤ,
          AEMeasurable (fun ω => wlRowNorm (Dt.R (m - j)) 2 (telescopeField K.params (m - j) j B Z 0 ω) f 0)
              P ∧
            ∫⁻ ω, wlRowNorm (Dt.R (m - j)) 2 (telescopeField K.params (m - j) j B Z 0 ω) f 0 ∂P ≤
              starNorm (Dt.R (m - j)) D + ENNReal.ofReal (CR * Dt.βs m ^ (-(u + 1 / 2) + Lib.Torus.rA ε₁))
  cov : ∀ m j : ℕ, ∃ (Ω₀ : Type) (_ : MeasurableSpace Ω₀) (P : Measure Ω₀)
    (Z : Fin j → Ω₀ → Field ℤ (Lie N)), Covariance.Realization K.params m j P Z

/-- `C β^C ≤ C' β^{C'}` with `C' = max C 1`, `β ≥ 1`. -/
theorem le_max_rpow {C β : ℝ} (hβ : 1 ≤ β) : C * β ^ C ≤ max C 1 * β ^ max C 1 := by
  have h1 : β ^ C ≤ β ^ max C 1 := Real.rpow_le_rpow_of_exponent_le hβ (le_max_left _ _)
  have h0 : 0 ≤ β ^ C := Real.rpow_nonneg (by linarith) _
  rcases le_or_gt 0 C with hC | hC
  · exact mul_le_mul (le_max_left _ _) h1 h0 (by positivity)
  · have : 0 ≤ max C 1 * β ^ max C 1 :=
      mul_nonneg (by positivity) (Real.rpow_nonneg (by linarith) _)
    nlinarith

/-- **The constants exist.** -/
theorem setup_exists (K : Construction N ε) (hTG : ThirdGauge.Stmt N ε K) (hLA : LiftAll.Stmt N ε K)
    (hGS : GaugeStep.Stmt N ε K) (hLoc : Localisation.Stmt N ε K) (hCov : Covariance.Stmt N ε K)
    {u : ℝ} (hu : 0 ≤ u) (cdec Cdec : ℝ) (C2 C3 : ℝ → ℝ → ℝ) {D ε₁ : ℝ} (hD : 3 ≤ D)
    (hε₁ : 0 < ε₁) : Nonempty (Setup K u cdec Cdec C2 C3 D ε₁) := by
  obtain ⟨c, C, hc, hC, hlift⟩ := hLA
  obtain ⟨hGr, -, hTe, hRe⟩ := hTG
  obtain ⟨hBo, hFa, hLo, -⟩ := hLoc
  obtain ⟨C0, -, hC0⟩ := hCov
  obtain ⟨CB0, hCB0⟩ := hBo u cdec Cdec C2 C3 1 le_rfl
  obtain ⟨CF, hCF⟩ := hFa u cdec Cdec C2 C3 2 (by norm_num) (u + 1) (by linarith)
  obtain ⟨Cloc, hCloc⟩ := hLo u cdec Cdec C2 C3 1 le_rfl (u + 1) (by linarith)
  obtain ⟨D₀, hD₀⟩ := hGr u cdec Cdec C2 C3 D (by linarith)
  have hD'1 : 1 ≤ max (max D₀ 1) (aCof K C + 1) := le_trans (le_max_right _ _) (le_max_left _ _)
  have hCB1 : 1 ≤ max CB0 1 := le_max_right _ _
  obtain ⟨CG, hCG⟩ := hD₀ (max (max D₀ 1) (aCof K C + 1))
    (le_trans (le_max_left _ _) (le_max_left _ _)) (max CB0 1 + u + 1) (by linarith)
  obtain ⟨Cg, hCg⟩ := hGS u cdec Cdec C2 C3 _ hD'1 (Lib.Torus.rA ε₁) (Lib.Torus.rA_pos hε₁)
  obtain ⟨CT, hCT⟩ := hTe u cdec Cdec C2 C3 D (by linarith) (Lib.Torus.rA ε₁) (Lib.Torus.rA_pos hε₁)
  obtain ⟨CR, hCR⟩ := hRe u cdec Cdec C2 C3 D hD (Lib.Torus.rA ε₁) (Lib.Torus.rA_pos hε₁)
  have mx : ∀ {C0 y : ℝ}, 0 ≤ y → C0 * y ≤ max C0 0 * y := fun hy =>
    mul_le_mul_of_nonneg_right (le_max_left _ _) hy
  have rp : ∀ (Dt : ContractionData K u cdec Cdec C2 C3) (m : ℕ), m ≤ Dt.M → ∀ w : ℝ,
      0 ≤ Dt.βs m ^ w := fun Dt m hm w =>
    Real.rpow_nonneg (le_trans (by norm_num) (Dt.hyp.three_le m hm)) _
  exact ⟨{
    eps_pos := hε₁
    c := c, C := C, c_pos := hc, C_pos := hC, lift := fun j m => (hlift j).1 m
    D' := max (max D₀ 1) (aCof K C + 1), one_le_D' := hD'1, aC_le := le_max_right _ _
    CB := max CB0 1, one_le_CB := hCB1
    bound := fun Dt m hm l' hl A e => by
      have hβ : 1 ≤ Dt.βs m := by linarith [Dt.hyp.three_le m hm]
      obtain ⟨h1, h2⟩ := hCB0 Dt m hm l' hl A e
      exact ⟨h1.trans (ENNReal.ofReal_le_ofReal (le_max_rpow hβ)),
        h2.trans (ENNReal.ofReal_le_ofReal (le_max_rpow hβ))⟩
    CF := max CF 0, CF_nonneg := le_max_right _ _
    far := fun Dt m hm l' hl A e =>
      (hCF Dt m hm l' hl A e).trans (ENNReal.ofReal_le_ofReal (mx (rp Dt m hm _)))
    Cloc := max Cloc 0, Cloc_nonneg := le_max_right _ _
    loc := fun Dt m hm l' hl A A' e h =>
      (hCloc Dt m hm l' hl A A' e h).trans (ENNReal.ofReal_le_ofReal (mx (rp Dt m hm _)))
    CG := max CG 0, CG_nonneg := le_max_right _ _
    growth := fun Dt m hm j hj m' hm' B hB Ω₀ _ P Z hZ k hk f =>
      (hCG Dt m hm j hj m' hm' B hB Ω₀ P Z hZ k hk f).trans
        (ENNReal.ofReal_le_ofReal (mx (rp Dt m hm _)))
    Cg := max Cg 0, Cg_nonneg := le_max_right _ _
    gauge := fun Dt m hm e φ hφ A A₂ hA hA₂ X₁ hX₁ =>
      (hCg Dt m hm e φ hφ A A₂ hA hA₂ X₁ hX₁).1.2.trans (mx (rp Dt m hm _))
    CT := max CT 0, CT_nonneg := le_max_right _ _
    tele := fun Dt m hm j hj m' hm' B hB es Xs hXs Ω₀ _ P Z hZ =>
      (hCT Dt m hm j hj m' hm' B hB es Xs hXs Ω₀ P Z hZ).2.2.trans (mx (rp Dt m hm _))
    CR := max CR 0, CR_nonneg := le_max_right _ _
    reset := fun Dt m hm j hj hjm e₁ B hB hB0 Ω₀ _ P Z hZ f => by
      obtain ⟨h1, h2⟩ := hCR Dt m hm j hj hjm e₁ B hB hB0 Ω₀ P Z hZ f
      exact ⟨h1, h2.trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal (mx (rp Dt m hm _))))⟩
    cov := fun m j => (hC0 m j).1 }⟩

end YMFlow.M2.Proofs.Halving
